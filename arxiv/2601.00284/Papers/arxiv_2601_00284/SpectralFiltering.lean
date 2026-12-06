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

public import Papers.arxiv_2601_00284.SpectralClasses

import Papers.arxiv_2601_00284.FiniteFilteredApprox
import Papers.arxiv_2601_00284.IsometricSpectralFilter
import Papers.arxiv_2601_00284.MeasurableSpectral
import Papers.arxiv_2601_00284.UnconditionalAndRealNN

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Proposition 2: Constructive Mean-Square Neural Random Field Approximation

This module completes the proof of Proposition 2 and its real-valued
Remark 1 specialization over arbitrary measurable finite-measure spatial
domains $\mathcal{Q} \subseteq \mathbb{R}^d$ and finite-measure probability spaces $(\Omega, \mu)$.

## Main declarations

* `exists_neuralFieldProcess_seq_of_prop2`: full $(M, L)$-indexed `NeuralFieldProcess` family
  satisfying Assumption 3 with $\sup_{t \in \mathbb{Z}} \mathbb{E}\|X_t -
  \widetilde{\mathfrak{X}}_t^{M, L}\|_{L^2(\mathcal{Q})}^2 \to 0$.
* `exists_real_neuralFieldProcess_seq_of_prop2`: real-valued Remark 1
  $(M, L)$-indexed family when `IsRealValuedProcess P`.
* `exists_neuralFieldProcess_l2_approx_lt`, `exists_real_neuralFieldProcess_l2_approx_lt`:
  $\varepsilon$-formulation of Proposition C.1.

## Source correspondence

* `spectral_NN.tex` (Proposition C.1, lines 1591–1708;
  Remark 3.1, lines 616–628).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

private theorem neg_pi_le_pi_sf : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private noncomputable abbrev fMuSF : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private theorem fmSF : IsFiniteMeasure fMuSF :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private theorem frac_mul_le_inv {a b c S : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hS : 0 ≤ S) : (a * b * S) / ((a + 1) * b * c * (S + 1) + 1) ≤ 1 / c := by
  have hden : 0 < (a + 1) * b * c * (S + 1) + 1 := by positivity
  rw [div_le_div_iff₀ hden hc]
  nlinarith [mul_pos hb hc, mul_nonneg ha hS]

section PropositionTwoSection

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem exists_infDim_filtered_data
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P)
    (hD_herm : IsRealValuedProcess P → ∀ m θ, D.eigfun m (-θ) = star (D.eigfun m θ))
    {kind : ArchKind} {σ : ℝ → ℝ} (hUA : HasUniversalApprox kind σ Q)
    (B_sup : ℝ) (hB_pos : 0 < B_sup) (M L : ℕ) :
    ∃ (gSeq : Fin M → ℤ → L2Q Q) (ξ : Fin M → ℤ → Ω → ℂ) (covDiag : Fin M → ℤ → ℂ),
      (∀ m h, |h| ≤ (L : ℤ) → InNNClass kind σ (gSeq m h)) ∧
      (∀ m h, (L : ℤ) < |h| → gSeq m h = 0) ∧
      (∀ m h, |h| ≤ (L : ℤ) → ‖freqEigenCoeffs D m.1 h - gSeq m h‖ <
        1 / ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
          (4 * Real.sqrt (Real.pi * B_sup)) + 1)) ∧
      (∀ m t, MemLp (ξ m t) 2 μ) ∧
      (∀ m t, ∫ ω, ξ m t ω ∂μ = 0) ∧
      (∀ {m m' : Fin M}, m ≠ m' → ∀ t s : ℤ, ∫ ω, ξ m t ω * star (ξ m' s ω) ∂μ = 0) ∧
      (∀ m t h, ∫ ω, ξ m (t + h) ω * star (ξ m t ω) ∂μ = covDiag m h) ∧
      Summable (fun h : ℤ ↦ √(∑ m : Fin M, ‖covDiag m h‖ ^ 2)) ∧
      (∀ m : Fin M, ∀ t : ℤ, ∫ ω, ‖dynamicScore P D m.1 t ω - ξ m t ω‖ ^ 2 ∂μ <
        1 / ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
          (∑ m' : Fin M, ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖gSeq m' l‖ ^ 2 + 1) + 1)) ∧
      (IsRealValuedProcess P →
        (∀ m h, |h| ≤ (L : ℤ) → star (gSeq m h) = gSeq m h) ∧
        (∀ m t ω, star (ξ m t ω) = ξ m t ω)) := by
  classical
  have hmean_star : star P.mean = P.mean := by have hm : P.mean = 0 := h0; rw [hm, star_zero]
  let FPC : DynamicFPCRepresentation P D := canonicalDynamicFPCRepresentation h0 hP D
  let tol_g : ℝ := 1 / ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
    (4 * Real.sqrt (Real.pi * B_sup)) + 1)
  have htol_g : 0 < tol_g := by positivity
  have hg_ex (m : Fin M) (h : ℤ) : ∃ g : L2Q Q, InNNClass kind σ g ∧
      ‖freqEigenCoeffs D m.1 h - g‖ < tol_g ∧
      (IsRealValuedProcess P → star g = g) := by
    by_cases hr : IsRealValuedProcess P
    · have hstar_φ := star_freqEigenCoeffs_of_hermitian D m.1 (hD_herm hr m.1) h
      obtain ⟨g, hg_real, hnorm⟩ := exists_inRealNNClass_norm_sub_lt hUA hstar_φ htol_g
      have ⟨hg_in, hg_star⟩ := inRealNNClass_iff.mp hg_real
      exact ⟨g, hg_in, hnorm, fun _ ↦ hg_star⟩
    · obtain ⟨g, hg_in, hnorm⟩ :=
        (hasUniversalApprox_iff.mp hUA) (freqEigenCoeffs D m.1 h) tol_g htol_g
      exact ⟨g, hg_in, hnorm, fun hr' ↦ absurd hr' hr⟩
  choose gRaw hg_in hg_err hg_real using hg_ex
  let gSeq : Fin M → ℤ → L2Q Q := fun m h ↦ if |h| ≤ (L : ℤ) then gRaw m h else 0
  let tol_ξ : ℝ := 1 / ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
    (∑ m' : Fin M, ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖gSeq m' l‖ ^ 2 + 1) + 1)
  have htol_ξ : 0 < tol_ξ := by positivity
  have hy_cov (m m' : ℕ) (t s : ℤ) : ⟪dynamicScoreLp P D m' s, dynamicScoreLp P D m t⟫_ℂ =
      if m = m' then ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (D.eigval m θ : ℂ)
      else 0 := by
    have hin : ⟪dynamicScoreLp P D m' s, dynamicScoreLp P D m t⟫_ℂ =
        ∫ ω, FPC.score m t ω * star (FPC.score m' s ω) ∂μ := by
      rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [FPC]
        simp only [RCLike.inner_apply, RCLike.star_def, canonicalDynamicFPCRepresentation_score,
          dynamicScore_def])
    rw [hin, integral_score_mul_star_score h0 hP FPC m m' t s]
  obtain ⟨ξ, covDiag, hξ_mem, hξ_mean, hξ_unc, hξ_cov, hξ_sum, hξ_err, hξ_real⟩ :=
    exists_filtered_scores_system M (lam := D.eigval)
      (fun m _ ↦ continuous_eigval D hP m) (fun m _ ↦ eigval_periodic D m)
      (fun m _ θ ↦ D.eigval_nonneg m θ)
      (fun m _ t ↦ by
        simpa only [dynamicScore_def] using integral_dynamicScore_eq_zero h0 hP D m t)
      (fun m _ m' _ t s ↦ hy_cov m m' t s) htol_ξ
  refine ⟨gSeq, ξ, covDiag, fun m h hh ↦ by simp [gSeq, hh, hg_in],
    fun m h hh ↦ by simp [gSeq, hh.not_ge], fun m h hh ↦ by
      simpa only [gSeq, hh, ↓reduceIte] using hg_err m h,
    hξ_mem, hξ_mean, hξ_unc, hξ_cov, hξ_sum,
    fun m t ↦ by simpa only [dynamicScore_def] using hξ_err m t, fun hr ↦ ⟨?_, ?_⟩⟩
  · intro m h hh; simp only [gSeq, hh, ↓reduceIte]; exact hg_real m h hr
  · refine hξ_real ⟨fun m _ θ ↦ eigval_neg D hP hr hmean_star m θ, fun m _ t ↦ ?_⟩
    have hsc := ae_star_score_eq_of_real FPC hr
      (star_freqEigenCoeffs_of_hermitian D m (hD_herm hr m)) t
    dsimp only [FPC] at hsc
    simpa only [canonicalDynamicFPCRepresentation_score, dynamicScore_def] using hsc

private theorem prop2_infDim_fpc_err
    (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P)
    (FPC : DynamicFPCRepresentation P D)
    {M L : ℕ} {gSeq : Fin M → ℤ → L2Q Q} {B_sup ε : ℝ} (hB_pos : 0 < B_sup) (hε : 0 < ε)
    (hB_ge : (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖ ≤ B_sup)
    (hg_err : ∀ (m : Fin M) (h : ℤ), |h| ≤ (L : ℤ) → ‖freqEigenCoeffs D m.1 h - gSeq m h‖ <
      1 / ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
        (4 * Real.sqrt (Real.pi * B_sup)) + 1))
    {L_fn : ℕ → ℕ}
    (hL_fn : ∀ (m : ℕ) (L : ℕ), L_fn m ≤ L →
      ∫ θ in (-Real.pi)..Real.pi,
        ‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2 <
        ε / (32 * ((M : ℝ) + 1) * B_sup))
    (hL_sup : Finset.sup (Finset.range M) L_fn ≤ L)
    (hL_inv : 1 / ((L : ℝ) + 1) < ε / 16)
    (htail_M : ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, D.eigval (k + M) θ < ε / 8)
    (t : ℤ) :
    ∫ ω, ‖P.X t ω - finiteFilteredFPCProcess P D FPC
      (fun m l ↦ if hm : m < M then gSeq ⟨m, hm⟩ l else 0) M L t ω‖ ^ 2 ∂μ < ε / 4 := by
  have := fmSF
  let gExt : ℕ → ℤ → L2Q Q := fun m l ↦ if hm : m < M then gSeq ⟨m, hm⟩ l else 0
  rw [iNSDT_gammaFilter h0 hP D gExt M L t]
  have hm_bound (m : ℕ) (_hm : m ∈ Finset.range M) :
      ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ *
          ‖D.eigfun m θ - nnFourierTransform L (gExt m) θ‖ ^ 2 ≤
        2 * B_sup * (∫ θ in (-Real.pi)..Real.pi,
            ‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2) +
          2 * B_sup * (∫ θ in (-Real.pi)..Real.pi,
            ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
              nnFourierTransform L (gExt m) θ‖ ^ 2) := by
    have hI1 : IntervalIntegrable (fun θ ↦ ‖D.eigfun m θ -
        nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2) volume (-Real.pi) Real.pi := by
      have hsub_m : AEStronglyMeasurable (fun θ ↦ D.eigfun m θ -
          nnFourierTransform L (freqEigenCoeffs D m) θ) fMuSF :=
        ((D.aestronglyMeasurable_eigfun m).mono_set Set.Ioc_subset_Icc_self).sub
          (continuous_nnFourierTransform L (freqEigenCoeffs D m)).aestronglyMeasurable
      have hmem : MemLp (fun θ ↦ D.eigfun m θ -
          nnFourierTransform L (freqEigenCoeffs D m) θ) 2 fMuSF :=
        MemLp.of_bound hsub_m
          (1 + ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖freqEigenCoeffs D m l‖)
          (Eventually.of_forall fun θ ↦ by
            refine (norm_sub_le _ _).trans (add_le_add (D.norm_eigfun m θ).le ?_)
            rw [nnFourierTransform_def]
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ ?_)
            rw [norm_smul, Complex.norm_exp]
            simp [Complex.mul_re, Complex.I_re, Complex.I_im])
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi_sf).mpr
        (hmem.integrable_norm_pow two_ne_zero)
    have hI2 : IntervalIntegrable (fun θ ↦ ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
        nnFourierTransform L (gExt m) θ‖ ^ 2) volume (-Real.pi) Real.pi :=
      (((continuous_nnFourierTransform L _).sub
        (continuous_nnFourierTransform L _)).norm.pow 2).intervalIntegrable _ _
    have hIl : IntervalIntegrable (fun θ ↦ D.eigval m θ *
        ‖D.eigfun m θ - nnFourierTransform L (gExt m) θ‖ ^ 2) volume (-Real.pi) Real.pi := by
      have hsub_m : AEStronglyMeasurable (fun θ ↦
          D.eigfun m θ - nnFourierTransform L (gExt m) θ) fMuSF :=
        ((D.aestronglyMeasurable_eigfun m).mono_set Set.Ioc_subset_Icc_self).sub
          (continuous_nnFourierTransform L _).aestronglyMeasurable
      have hmem : MemLp (fun θ ↦ D.eigfun m θ - nnFourierTransform L (gExt m) θ) 2 fMuSF :=
        MemLp.of_bound hsub_m (1 + ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖gExt m l‖)
          (Eventually.of_forall fun θ ↦ by
            refine (norm_sub_le _ _).trans (add_le_add (D.norm_eigfun m θ).le ?_)
            rw [nnFourierTransform_def]
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ ?_)
            rw [norm_smul, Complex.norm_exp]
            simp [Complex.mul_re, Complex.I_re, Complex.I_im])
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi_sf).mpr
        ((hmem.integrable_norm_pow two_ne_zero).const_mul B_sup |>.mono'
          ((continuous_eigval D hP m).aestronglyMeasurable.mul
            (hmem.aestronglyMeasurable.norm.pow 2))
          (Eventually.of_forall fun θ ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (D.eigval_nonneg m θ) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right
              ((eigval_le_tsum_autocovKernel D hP m θ).trans hB_ge) (sq_nonneg _)))
    have hmono := intervalIntegral.integral_mono_on neg_pi_le_pi_sf hIl
      ((hI1.const_mul (2 * B_sup)).add (hI2.const_mul (2 * B_sup))) fun θ _ ↦ by
        have h2ab : ‖D.eigfun m θ - nnFourierTransform L (gExt m) θ‖ ^ 2 ≤
            2 * ‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2 +
            2 * ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
              nnFourierTransform L (gExt m) θ‖ ^ 2 := by
          nlinarith [norm_sub_le_norm_sub_add_norm_sub (D.eigfun m θ)
            (nnFourierTransform L (freqEigenCoeffs D m) θ) (nnFourierTransform L (gExt m) θ),
            sq_nonneg (‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ -
              ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
                nnFourierTransform L (gExt m) θ‖),
            norm_nonneg (D.eigfun m θ - nnFourierTransform L (gExt m) θ)]
        calc D.eigval m θ * ‖D.eigfun m θ - nnFourierTransform L (gExt m) θ‖ ^ 2
            ≤ B_sup * (2 * ‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2 +
                2 * ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
                  nnFourierTransform L (gExt m) θ‖ ^ 2) :=
              mul_le_mul ((eigval_le_tsum_autocovKernel D hP m θ).trans hB_ge) h2ab
                (sq_nonneg _) hB_pos.le
          _ = 2 * B_sup * ‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2 +
                2 * B_sup * ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
                  nnFourierTransform L (gExt m) θ‖ ^ 2 := by ring
    have hadd := intervalIntegral.integral_add
      (hI1.const_mul (2 * B_sup)) (hI2.const_mul (2 * B_sup))
    rwa [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hterm1 : (∑ m ∈ Finset.range M, 2 * B_sup * ∫ θ in (-Real.pi)..Real.pi,
      ‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2) < ε / 16 := by
    rcases Nat.eq_zero_or_pos M with rfl | hMp
    · simpa using by positivity
    · have hL1 : ∀ m ∈ Finset.range M, L_fn m ≤ L := fun m hm ↦ (Finset.le_sup hm).trans hL_sup
      have hlt (m : ℕ) (hm : m ∈ Finset.range M) :
          2 * B_sup * (∫ θ in (-Real.pi)..Real.pi,
            ‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2) <
            (ε / 16) / ((M : ℝ) + 1) := by
        have h1 := hL_fn m L (hL1 m hm)
        have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * B_sup)
        refine h2.trans_eq ?_; field_simp [hB_pos.ne']; ring
      have hs := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hMp⟩ hlt
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hle1 : (M : ℝ) * ((ε / 16) / ((M : ℝ) + 1)) ≤ ε / 16 := by
        rw [mul_div_assoc', div_le_iff₀ hM1]; nlinarith
      exact hs.trans_le hle1
  have hterm2 : (∑ m ∈ Finset.range M, 2 * B_sup * ∫ θ in (-Real.pi)..Real.pi,
      ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
        nnFourierTransform L (gExt m) θ‖ ^ 2) < ε / 16 := by
    have hpt_g (m : ℕ) (hm : m ∈ Finset.range M) (θ : ℝ) :
        ‖nnFourierTransform L (freqEigenCoeffs D m) θ - nnFourierTransform L (gExt m) θ‖ ≤
          1 / (((M : ℝ) + 1) * ((L : ℝ) + 1) * (4 * Real.sqrt (Real.pi * B_sup))) := by
      have hmm := Finset.mem_range.mp hm
      rw [nnFourierTransform_def, nnFourierTransform_def, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ‖Complex.exp ((l : ℂ) * (θ : ℂ) * Complex.I) • freqEigenCoeffs D m l -
            Complex.exp ((l : ℂ) * (θ : ℂ) * Complex.I) • gExt m l‖ <
            1 / ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
              (4 * Real.sqrt (Real.pi * B_sup)) + 1) := fun l hl ↦ by
        rw [← smul_sub, norm_smul,
          show ‖Complex.exp ((l : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 by
            rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im], one_mul]
        simpa only [gExt, hmm, ↓reduceDIte] using
          hg_err ⟨m, hmm⟩ l (abs_le.mpr (Finset.mem_Icc.mp hl))
      have hcard : ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) = 2 * (L : ℝ) + 1 := by
        rw [Int.card_Icc, show (L : ℤ) + 1 - -(L : ℤ) = (2 * L + 1 : ℕ) by omega,
          Int.toNat_natCast]
        push_cast; ring
      have hsum_le : ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ‖Complex.exp ((l : ℂ) * (θ : ℂ) * Complex.I) • freqEigenCoeffs D m l -
            Complex.exp ((l : ℂ) * (θ : ℂ) * Complex.I) • gExt m l‖ ≤
          (2 * (L : ℝ) + 1) * (1 / ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
            (4 * Real.sqrt (Real.pi * B_sup)) + 1)) := by
        calc _ ≤ ∑ _l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              (1 / ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
                (4 * Real.sqrt (Real.pi * B_sup)) + 1)) :=
              Finset.sum_le_sum fun l hl ↦ (hterm_le l hl).le
          _ = (2 * (L : ℝ) + 1) * _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      refine hsum_le.trans ?_
      have h2L : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
      have hden : 0 < (((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
          (4 * Real.sqrt (Real.pi * B_sup)) := by positivity
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [mul_pos h2L (by positivity : 0 < ((M : ℝ) + 1) * ((L : ℝ) + 1) *
        (4 * Real.sqrt (Real.pi * B_sup)))]
    have hm_int (m : ℕ) (hm : m ∈ Finset.range M) :
        2 * B_sup * ∫ θ in (-Real.pi)..Real.pi,
            ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
              nnFourierTransform L (gExt m) θ‖ ^ 2 ≤
          (1 / 4) / (((M : ℝ) + 1) * ((L : ℝ) + 1)) := by
      have hint_sq := intervalIntegral.integral_mono_on neg_pi_le_pi_sf
        ((((continuous_nnFourierTransform L _).sub
          (continuous_nnFourierTransform L _)).norm.pow 2).intervalIntegrable
            (μ := volume) (-Real.pi) Real.pi)
        intervalIntegrable_const fun θ _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hpt_g m hm θ) 2
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show Real.pi - -Real.pi = 2 * Real.pi by ring] at hint_sq
      have hsq : (1 / (((M : ℝ) + 1) * ((L : ℝ) + 1) *
          (4 * Real.sqrt (Real.pi * B_sup)))) ^ 2 =
          1 / (16 * Real.pi * B_sup * (((M : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ 2)) := by
        rw [div_pow, one_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hprod : 2 * B_sup * (2 * Real.pi *
          (1 / (16 * Real.pi * B_sup * (((M : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ 2)))) =
          (1 / 4) / (((M : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ 2) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hM0 : (M : ℝ) + 1 ≠ 0 := by positivity
        have hL0 : (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpi, hB_pos.ne', hM0, hL0]; ring
      have hge1 : ((M : ℝ) + 1) * ((L : ℝ) + 1) ≤ ((M : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ 2 := by
        have hM1 : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ 2 := by
          have : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
          nlinarith
        have hL1 : (L : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ 2 := by
          have : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
          nlinarith
        exact mul_le_mul hM1 hL1 (by positivity) (by positivity)
      calc 2 * B_sup * ∫ θ in (-Real.pi)..Real.pi,
            ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
              nnFourierTransform L (gExt m) θ‖ ^ 2
          ≤ 2 * B_sup * (2 * Real.pi * (1 / (((M : ℝ) + 1) * ((L : ℝ) + 1) *
              (4 * Real.sqrt (Real.pi * B_sup)))) ^ 2) :=
            mul_le_mul_of_nonneg_left hint_sq (by positivity)
        _ = (1 / 4) / (((M : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ 2) := by rw [hsq, hprod]
        _ ≤ (1 / 4) / (((M : ℝ) + 1) * ((L : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hge1
    calc ∑ m ∈ Finset.range M, 2 * B_sup * ∫ θ in (-Real.pi)..Real.pi,
            ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
              nnFourierTransform L (gExt m) θ‖ ^ 2
        ≤ ∑ _m ∈ Finset.range M, (1 / 4) / (((M : ℝ) + 1) * ((L : ℝ) + 1)) :=
          Finset.sum_le_sum fun m hm ↦ hm_int m hm
      _ = ((M : ℝ) / ((M : ℝ) + 1)) * ((1 / 4) * (1 / ((L : ℝ) + 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
      _ ≤ 1 * ((1 / 4) * (1 / ((L : ℝ) + 1))) := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ < ε / 16 := by linarith [hL_inv]
  have hsum_m : ∑ m ∈ Finset.range M, ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ *
      ‖D.eigfun m θ - nnFourierTransform L (gExt m) θ‖ ^ 2 < ε / 8 := by
    calc _ ≤ ∑ m ∈ Finset.range M, (2 * B_sup * (∫ θ in (-Real.pi)..Real.pi,
              ‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2) +
            2 * B_sup * (∫ θ in (-Real.pi)..Real.pi,
              ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
                nnFourierTransform L (gExt m) θ‖ ^ 2)) :=
          Finset.sum_le_sum fun m hm ↦ hm_bound m hm
      _ = (∑ m ∈ Finset.range M, 2 * B_sup * ∫ θ in (-Real.pi)..Real.pi,
              ‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2) +
            (∑ m ∈ Finset.range M, 2 * B_sup * ∫ θ in (-Real.pi)..Real.pi,
              ‖nnFourierTransform L (freqEigenCoeffs D m) θ -
                nnFourierTransform L (gExt m) θ‖ ^ 2) := Finset.sum_add_distrib
      _ < ε / 16 + ε / 16 := add_lt_add hterm1 hterm2
      _ = ε / 8 := by ring
  linarith [hsum_m, htail_M]

private theorem prop2_infDim_score_err
    (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P)
    {M L : ℕ} (gSeq : Fin M → ℤ → L2Q Q) (ξ : Fin M → ℤ → Ω → ℂ)
    (hξ_mem : ∀ m t, MemLp (ξ m t) 2 μ)
    (hξ_err : ∀ (m : Fin M) (t : ℤ), ∫ ω, ‖dynamicScore P D m.1 t ω - ξ m t ω‖ ^ 2 ∂μ <
      1 / ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
        (∑ m' : Fin M, ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖gSeq m' l‖ ^ 2 + 1) + 1))
    {ε : ℝ} (hε : 0 < ε) (hL_inv : 1 / ((L : ℝ) + 1) < ε / 16) (t : ℤ) :
    let FPC := canonicalDynamicFPCRepresentation h0 hP D
    let gExt : ℕ → ℤ → L2Q Q := fun m l ↦ if hm : m < M then gSeq ⟨m, hm⟩ l else 0
    ∫ ω, ‖finiteFilteredFPCProcess P D FPC gExt M L t ω -
      ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ m : Fin M, ξ m (t + l) ω • gSeq m l‖ ^ 2 ∂μ <
      ε / 4 := by
  intro FPC gExt
  let I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let P_idx : Finset (Fin M × ℤ) := Finset.univ ×ˢ I
  let NX (ω : Ω) : L2Q Q := ∑ l ∈ I, ∑ m : Fin M, ξ m (t + l) ω • gSeq m l
  have hY_eq (ω : Ω) : finiteFilteredFPCProcess P D FPC gExt M L t ω - NX ω =
      ∑ p ∈ P_idx, (dynamicScore P D p.1.1 (t + p.2) ω - ξ p.1 (t + p.2) ω) •
        gSeq p.1 p.2 := by
    dsimp only [NX]
    rw [finiteFilteredFPCProcess_apply, ← Fin.sum_univ_eq_sum_range,
      Finset.sum_comm (s := I) (t := (Finset.univ : Finset (Fin M))),
      ← Finset.sum_sub_distrib]
    change (∑ x : Fin M, (∑ l ∈ I, FPC.score x.1 (t + l) ω • gExt x.1 l -
        ∑ l ∈ I, ξ x (t + l) ω • gSeq x l)) = _
    simp_rw [← Finset.sum_sub_distrib]
    dsimp only [P_idx]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [FPC]
    rw [canonicalDynamicFPCRepresentation_score]
    simp only [gExt, p.1.isLt, ↓reduceDIte, Fin.eta, sub_smul]
  have hcard : (P_idx.card : ℝ) = (M : ℝ) * (2 * (L : ℝ) + 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc,
      show (L : ℤ) + 1 - -(L : ℤ) = (2 * L + 1 : ℕ) by omega, Int.toNat_natCast]
    push_cast; ring
  have hpt_cs (ω : Ω) : ‖finiteFilteredFPCProcess P D FPC gExt M L t ω - NX ω‖ ^ 2 ≤
      ((M : ℝ) * (2 * (L : ℝ) + 1)) * ∑ p ∈ P_idx,
        ‖dynamicScore P D p.1.1 (t + p.2) ω - ξ p.1 (t + p.2) ω‖ ^ 2 *
          ‖gSeq p.1 p.2‖ ^ 2 := by
    rw [hY_eq ω]
    have hle1 : ‖∑ p ∈ P_idx, (dynamicScore P D p.1.1 (t + p.2) ω -
        ξ p.1 (t + p.2) ω) • gSeq p.1 p.2‖ ^ 2 ≤
        (∑ p ∈ P_idx, ‖dynamicScore P D p.1.1 (t + p.2) ω - ξ p.1 (t + p.2) ω‖ *
          ‖gSeq p.1 p.2‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun p _ ↦ norm_smul _ _)) 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P_idx (fun _ ↦ (1 : ℝ))
      (fun p ↦ ‖dynamicScore P D p.1.1 (t + p.2) ω - ξ p.1 (t + p.2) ω‖ * ‖gSeq p.1 p.2‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, mul_pow] at hcs
    exact hle1.trans hcs
  have hp_int (p : Fin M × ℤ) : Integrable (fun ω ↦
      ‖dynamicScore P D p.1.1 (t + p.2) ω - ξ p.1 (t + p.2) ω‖ ^ 2 * ‖gSeq p.1 p.2‖ ^ 2) μ :=
    (((memLp_dynamicScore P D p.1.1 (t + p.2)).sub
      (hξ_mem p.1 (t + p.2))).integrable_norm_pow two_ne_zero).mul_const _
  have hY_mem : MemLp (fun ω ↦ finiteFilteredFPCProcess P D FPC gExt M L t ω) 2 μ := by
    simp only [finiteFilteredFPCProcess_def]
    exact memLp_finsetSum _ fun m _ ↦ memLp_finsetSum _ fun l _ ↦
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (gExt m l)).comp_memLp' (FPC.memLp_score m (t + l))
  have hNX_mem : MemLp NX 2 μ :=
    memLp_finsetSum _ fun l _ ↦ memLp_finsetSum _ fun m _ ↦
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (gSeq m l)).comp_memLp' (hξ_mem m (t + l))
  have hlhs_int : Integrable (fun ω ↦
      ‖finiteFilteredFPCProcess P D FPC gExt M L t ω - NX ω‖ ^ 2) μ :=
    (hY_mem.sub hNX_mem).integrable_norm_pow two_ne_zero
  have hmono := integral_mono hlhs_int ((integrable_finsetSum P_idx fun p _ ↦
    hp_int p).const_mul ((M : ℝ) * (2 * (L : ℝ) + 1))) hpt_cs
  rw [integral_const_mul, integral_finsetSum P_idx fun p _ ↦ hp_int p] at hmono
  have htol : ∀ p ∈ P_idx, ∫ ω, ‖dynamicScore P D p.1.1 (t + p.2) ω -
      ξ p.1 (t + p.2) ω‖ ^ 2 * ‖gSeq p.1 p.2‖ ^ 2 ∂μ ≤
      (1 / ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
        (∑ m' : Fin M, ∑ l ∈ I, ‖gSeq m' l‖ ^ 2 + 1) + 1)) * ‖gSeq p.1 p.2‖ ^ 2 := fun p _ ↦ by
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hξ_err p.1 (t + p.2)).le (sq_nonneg _)
  have hsum_g : ∑ p ∈ P_idx, ‖gSeq p.1 p.2‖ ^ 2 =
      ∑ m' : Fin M, ∑ l ∈ I, ‖gSeq m' l‖ ^ 2 :=
    Finset.sum_product' (s := (Finset.univ : Finset (Fin M))) (t := I)
      (f := fun m' l ↦ ‖gSeq m' l‖ ^ 2)
  have hle_inv : ((M : ℝ) * (2 * (L : ℝ) + 1)) * ∑ p ∈ P_idx,
      ∫ ω, ‖dynamicScore P D p.1.1 (t + p.2) ω - ξ p.1 (t + p.2) ω‖ ^ 2 *
        ‖gSeq p.1 p.2‖ ^ 2 ∂μ ≤ 1 / ((L : ℝ) + 1) := by
    have hstep1 : ((M : ℝ) * (2 * (L : ℝ) + 1)) * ∑ p ∈ P_idx,
        ∫ ω, ‖dynamicScore P D p.1.1 (t + p.2) ω - ξ p.1 (t + p.2) ω‖ ^ 2 *
          ‖gSeq p.1 p.2‖ ^ 2 ∂μ ≤
        ((M : ℝ) * (2 * (L : ℝ) + 1) * (∑ m' : Fin M, ∑ l ∈ I, ‖gSeq m' l‖ ^ 2)) /
          ((((M : ℝ) + 1) * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) *
            (∑ m' : Fin M, ∑ l ∈ I, ‖gSeq m' l‖ ^ 2 + 1) + 1) := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum htol) (by positivity)).trans_eq ?_
      rw [← Finset.mul_sum, hsum_g]; ring
    have hS_nn : 0 ≤ ∑ m' : Fin M, ∑ l ∈ I, ‖gSeq m' l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hstep1.trans
      (frac_mul_le_inv (Nat.cast_nonneg M) (by positivity) (by positivity) hS_nn)
  have h12 : ∫ ω, ‖finiteFilteredFPCProcess P D FPC gExt M L t ω - NX ω‖ ^ 2 ∂μ ≤
      1 / ((L : ℝ) + 1) := hmono.trans hle_inv
  have hlt : 1 / ((L : ℝ) + 1) < ε / 4 := by linarith only [hL_inv, hε]
  exact h12.trans_lt hlt

private theorem exists_infDim_neuralField_family
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q))
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) :
    ∃ N : ℕ → ℕ → NeuralFieldProcess kind σ Q Ω μ,
      (∀ M L, (N M L).M = M ∧ (N M L).L = L) ∧
      (IsRealValuedProcess P → ∀ M L,
        IsRealValuedProcess (N M L).toL2QProcess ∧
        (∀ m h, |h| ≤ (L : ℤ) → star ((N M L).g m h) = (N M L).g m h) ∧
        (∀ m t ω, star ((N M L).ξ m t ω) = (N M L).ξ m t ω)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ L₀ : ℕ, ∀ L ≥ L₀,
        ∀ t : ℤ, ∫ ω, ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2 ∂μ < ε) := by
  classical
  have hmean_star : star P.mean = P.mean := by have hm : P.mean = 0 := h0; rw [hm, star_zero]
  let D : SpectralDecomposition P :=
    if hreal : IsRealValuedProcess P then
      (exists_hermitian_spectralDecomposition hdim hP hreal hmean_star).choose
    else
      Classical.choice (exists_spectralDecomposition hdim hP)
  have hD_herm : IsRealValuedProcess P → ∀ m θ, D.eigfun m (-θ) = star (D.eigfun m θ) :=
    fun hreal ↦ by
      simp only [D, hreal, ↓reduceDIte]
      exact (exists_hermitian_spectralDecomposition hdim hP hreal hmean_star).choose_spec
  let FPC : DynamicFPCRepresentation P D := canonicalDynamicFPCRepresentation h0 hP D
  let B_sup : ℝ := (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖ + 1
  have hB_pos : 0 < B_sup := by positivity
  have hbuild (M L : ℕ) :=
    exists_infDim_filtered_data P h0 hP D hD_herm hUA B_sup hB_pos M L
  choose gSeq ξ covDiag hg_in hg_zero hg_err hξ_mem hξ_mean hξ_unc hξ_cov hξ_sum hξ_err
    hreal using hbuild
  let N (M L : ℕ) : NeuralFieldProcess kind σ Q Ω μ :=
    { M := M, L := L, g := gSeq M L, g_inNN := hg_in M L, g_zero := hg_zero M L,
      ξ := ξ M L, memLp_ξ := hξ_mem M L, mean_zero := hξ_mean M L,
      uncorrelated := hξ_unc M L, covDiag := covDiag M L, cov_eq := hξ_cov M L,
      summable_hsNorm := hξ_sum M L }
  refine ⟨N, fun _ _ ↦ ⟨rfl, rfl⟩, fun hr M L ↦ ⟨?_, (hreal M L hr).1, (hreal M L hr).2⟩,
    fun {ε} hε ↦ ?_⟩
  · exact (N M L).isRealValuedProcess_toL2QProcess (hreal M L hr).1 (hreal M L hr).2
  · have hsum_eig : HasSum (fun m : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ)
        (∫ ω, ‖P.X 0 ω‖ ^ 2 ∂μ) := hasSum_integral_eigval D h0 hP
    have htail : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi,
        D.eigval (k + M) θ) atTop (nhds 0) := by
      have hsub :=
        (tendsto_const_nhds (x := ∫ ω, ‖P.X 0 ω‖ ^ 2 ∂μ)).sub hsum_eig.tendsto_sum_nat
      rw [sub_self] at hsub
      exact hsub.congr fun M ↦ by
        have hsp := hsum_eig.summable.sum_add_tsum_nat_add M
        rw [hsum_eig.tsum_eq] at hsp; linarith
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (htail.eventually_lt_const (by positivity : 0 < ε / 8))
    refine ⟨M₀, fun M hM ↦ ?_⟩
    have hL_ex (m : ℕ) : ∃ L₁ : ℕ, ∀ L ≥ L₁,
        ∫ θ in (-Real.pi)..Real.pi,
          ‖D.eigfun m θ - nnFourierTransform L (freqEigenCoeffs D m) θ‖ ^ 2 <
          ε / (32 * ((M : ℝ) + 1) * B_sup) := by
      have ht := (isFourierTransformable_freqEigenCoeffs D m).tendsto
      have h := eventually_atTop.mp (ht.eventually_lt_const
        (by positivity : 0 < ε / (32 * ((M : ℝ) + 1) * B_sup)))
      rcases h with ⟨L₁, hL₁⟩
      exact ⟨L₁, fun L hL ↦ by simpa only [nnFourierTransform_def, norm_sub_rev] using hL₁ L hL⟩
    choose L_fn hL_fn using hL_ex
    obtain ⟨L₂, hL₂⟩ := exists_nat_gt (16 / ε)
    refine ⟨max (Finset.sup (Finset.range M) L_fn) L₂, fun L hL t ↦ ?_⟩
    have hL₂_le : L₂ ≤ L + 1 :=
      (le_max_right (Finset.sup (Finset.range M) L_fn) L₂).trans (hL.trans (Nat.le_succ L))
    have hL_inv : 1 / ((L : ℝ) + 1) < ε / 16 := by
      have h16 : 16 < ((L : ℝ) + 1) * ε :=
        (div_lt_iff₀ hε).mp (hL₂.trans_le (by exact_mod_cast hL₂_le))
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)]; linarith
    have htail_M : ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, D.eigval (k + M) θ < ε / 8 := by
      obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le hM
      have hsp := ((summable_nat_add_iff M₀).mpr hsum_eig.summable).sum_add_tsum_nat_add k₀
      have hnn : 0 ≤ ∑ i ∈ Finset.range k₀, ∫ θ in (-Real.pi)..Real.pi,
          D.eigval (i + M₀) θ := Finset.sum_nonneg fun i _ ↦
        intervalIntegral.integral_nonneg neg_pi_le_pi_sf fun θ _ ↦ D.eigval_nonneg _ θ
      have hrew : (∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, D.eigval (k + (M₀ + k₀)) θ) ≤
          ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, D.eigval (k + M₀) θ := by
        have hs : (∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, D.eigval (k + (M₀ + k₀)) θ) =
            ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, D.eigval (k + k₀ + M₀) θ :=
          tsum_congr fun k ↦ by congr 1; ext θ; congr 1; ring_nf
        rw [hs]; linarith
      exact hrew.trans_lt (hM₀ M₀ le_rfl)
    let gExt : ℕ → ℤ → L2Q Q := fun m l ↦ if hm : m < M then gSeq M L ⟨m, hm⟩ l else 0
    let Y := finiteFilteredFPCProcess P D FPC gExt M L t
    have hP1 : ∫ ω, ‖P.X t ω - Y ω‖ ^ 2 ∂μ < ε / 4 :=
      prop2_infDim_fpc_err P h0 hP D FPC hB_pos hε (by dsimp [B_sup]; linarith) (hg_err M L)
        hL_fn (le_trans (le_max_left _ _) hL) hL_inv htail_M t
    have hP2 : ∫ ω, ‖Y ω - (N M L).toL2QProcess.X t ω‖ ^ 2 ∂μ < ε / 4 := by
      simpa only [Y, FPC, gExt, N, NeuralFieldProcess.toL2QProcess_X_apply] using
        prop2_infDim_score_err P h0 hP D (gSeq M L) (ξ M L) (hξ_mem M L) (hξ_err M L) hε
          hL_inv t
    have hlhs_int : Integrable (fun ω ↦ ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2) μ :=
      ((P.memLp_X t).sub ((N M L).toL2QProcess.memLp_X t)).integrable_norm_pow two_ne_zero
    have hY_mem : MemLp (fun ω ↦ Y ω) 2 μ := by
      simp only [Y, finiteFilteredFPCProcess_def]
      exact memLp_finsetSum _ fun m _ ↦ memLp_finsetSum _ fun l _ ↦
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (gExt m l)).comp_memLp' (FPC.memLp_score m (t + l))
    have h1_int : Integrable (fun ω ↦ 2 * ‖P.X t ω - Y ω‖ ^ 2) μ :=
      (((P.memLp_X t).sub hY_mem).integrable_norm_pow two_ne_zero).const_mul 2
    have h2_int : Integrable (fun ω ↦ 2 * ‖Y ω - (N M L).toL2QProcess.X t ω‖ ^ 2) μ :=
      ((hY_mem.sub ((N M L).toL2QProcess.memLp_X t)).integrable_norm_pow two_ne_zero).const_mul 2
    let f1 : Ω → ℝ := fun ω ↦ 2 * ‖P.X t ω - Y ω‖ ^ 2
    let f2 : Ω → ℝ := fun ω ↦ 2 * ‖Y ω - (N M L).toL2QProcess.X t ω‖ ^ 2
    have hpt_tri : ∀ ω : Ω, ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2 ≤ f1 ω + f2 ω := fun ω ↦ by
      dsimp only [f1, f2]
      have hsub := norm_sub_le_norm_sub_add_norm_sub (P.X t ω) (Y ω) ((N M L).toL2QProcess.X t ω)
      have ha : 0 ≤ ‖P.X t ω - Y ω‖ := norm_nonneg _
      have hb : 0 ≤ ‖Y ω - (N M L).toL2QProcess.X t ω‖ := norm_nonneg _
      have hc : 0 ≤ ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ := norm_nonneg _
      calc ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2
          ≤ (‖P.X t ω - Y ω‖ + ‖Y ω - (N M L).toL2QProcess.X t ω‖) ^ 2 :=
            pow_le_pow_left₀ hc hsub 2
        _ ≤ 2 * ‖P.X t ω - Y ω‖ ^ 2 + 2 * ‖Y ω - (N M L).toL2QProcess.X t ω‖ ^ 2 := by
            nlinarith [sq_nonneg (‖P.X t ω - Y ω‖ - ‖Y ω - (N M L).toL2QProcess.X t ω‖)]
    have hmono := (integral_mono hlhs_int (h1_int.add h2_int) hpt_tri).trans_eq
      (integral_add h1_int h2_int)
    rw [integral_const_mul, integral_const_mul] at hmono
    linarith only [hmono, hP1, hP2]

private noncomputable def zeroNeuralField (kind : ArchKind) (σ : ℝ → ℝ)
    (M L : ℕ) : NeuralFieldProcess kind σ Q Ω μ where
  M := M
  L := L
  g _ _ := 0
  g_inNN _ _ _ := InNNClass.zero kind σ
  g_zero _ _ _ := rfl
  ξ _ _ _ := 0
  memLp_ξ _ _ := MemLp.zero
  mean_zero _ _ := by simp
  uncorrelated _ _ _ := by simp
  covDiag _ _ := 0
  cov_eq _ _ _ := by simp
  summable_hsNorm := by simp

private noncomputable def padNeuralField {kind : ArchKind} {σ : ℝ → ℝ}
    (N : NeuralFieldProcess kind σ Q Ω μ) (M : ℕ) (hM : N.M ≤ M) :
    NeuralFieldProcess kind σ Q Ω μ where
  M := M
  L := N.L
  g m h := if hm : m.1 < N.M then N.g ⟨m.1, hm⟩ h else 0
  g_inNN m h hh := by
    by_cases hm : m.1 < N.M
    · simp only [hm, ↓reduceDIte]; exact N.g_inNN ⟨m.1, hm⟩ h hh
    · simp only [hm, ↓reduceDIte]; exact InNNClass.zero kind σ
  g_zero m h hh := by
    by_cases hm : m.1 < N.M
    · simp only [hm, ↓reduceDIte]; exact N.g_zero ⟨m.1, hm⟩ h hh
    · simp only [hm, ↓reduceDIte]
  ξ m t ω := if hm : m.1 < N.M then N.ξ ⟨m.1, hm⟩ t ω else 0
  memLp_ξ m t := by
    by_cases hm : m.1 < N.M
    · simp only [hm, ↓reduceDIte]; exact N.memLp_ξ ⟨m.1, hm⟩ t
    · simp only [hm, ↓reduceDIte]; exact MemLp.zero
  mean_zero m t := by
    by_cases hm : m.1 < N.M
    · simp only [hm, ↓reduceDIte]; exact N.mean_zero ⟨m.1, hm⟩ t
    · simp only [hm, ↓reduceDIte]; simp
  uncorrelated {m m'} hne t s := by
    by_cases hm : m.1 < N.M <;> by_cases hm' : m'.1 < N.M
    · simp only [hm, hm', ↓reduceDIte]
      have hne' : (⟨m.1, hm⟩ : Fin N.M) ≠ ⟨m'.1, hm'⟩ :=
        fun h ↦ hne (Fin.ext (Fin.mk.inj h))
      exact N.uncorrelated hne' t s
    · simp [hm, hm']
    · simp [hm, hm']
    · simp [hm, hm']
  covDiag m h := if hm : m.1 < N.M then N.covDiag ⟨m.1, hm⟩ h else 0
  cov_eq m t h := by
    by_cases hm : m.1 < N.M
    · simp only [hm, ↓reduceDIte]; exact N.cov_eq ⟨m.1, hm⟩ t h
    · simp [hm]
  summable_hsNorm := by
    have heq :
        (fun h : ℤ ↦
          √(∑ m : Fin M, ‖if hm : m.1 < N.M then N.covDiag ⟨m.1, hm⟩ h else 0‖ ^ 2)) =
        (fun h : ℤ ↦ √(∑ m : Fin N.M, ‖N.covDiag m h‖ ^ 2)) := by
      ext h
      congr 1
      have hsub : N.M + (M - N.M) = M := Nat.add_sub_of_le hM
      rw [← (finCongr hsub).sum_comp, Fin.sum_univ_add]
      have h1 : ∑ i : Fin N.M,
          ‖if hm : (finCongr hsub (Fin.castAdd (M - N.M) i)).1 < N.M then
            N.covDiag ⟨_, hm⟩ h else 0‖ ^ 2 =
          ∑ m : Fin N.M, ‖N.covDiag m h‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlt : (finCongr hsub (Fin.castAdd (M - N.M) i)).1 < N.M := by simp
        simp only [hlt, ↓reduceDIte]
        rfl
      have h2 : ∑ i : Fin (M - N.M),
          ‖if hm : (finCongr hsub (Fin.natAdd N.M i)).1 < N.M then
            N.covDiag ⟨_, hm⟩ h else 0‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : ¬ (finCongr hsub (Fin.natAdd N.M i)).1 < N.M := by simp
        simp only [hnot, ↓reduceDIte, norm_zero, zero_pow two_ne_zero]
      rw [h1, h2, add_zero]
    rw [heq]
    exact N.summable_hsNorm

private theorem padNeuralField_X {kind : ArchKind} {σ : ℝ → ℝ}
    [IsFiniteMeasure μ] (N : NeuralFieldProcess kind σ Q Ω μ) (M : ℕ) (hM : N.M ≤ M)
    (t : ℤ) (ω : Ω) :
    (padNeuralField N M hM).toL2QProcess.X t ω = N.toL2QProcess.X t ω := by
  rw [NeuralFieldProcess.toL2QProcess_X_apply, NeuralFieldProcess.toL2QProcess_X_apply]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hsub : N.M + (M - N.M) = M := Nat.add_sub_of_le hM
  change ∑ m : Fin M,
      (if hm : m.1 < N.M then N.ξ ⟨m.1, hm⟩ (t + h) ω else 0) •
      (if hm : m.1 < N.M then N.g ⟨m.1, hm⟩ h else 0) =
    ∑ m : Fin N.M, N.ξ m (t + h) ω • N.g m h
  rw [← (finCongr hsub).sum_comp, Fin.sum_univ_add]
  have h1 : ∑ i : Fin N.M,
      (if hm : (finCongr hsub (Fin.castAdd (M - N.M) i)).1 < N.M then
        N.ξ ⟨_, hm⟩ (t + h) ω else 0) •
      (if hm : (finCongr hsub (Fin.castAdd (M - N.M) i)).1 < N.M then
        N.g ⟨_, hm⟩ h else 0) =
      ∑ m : Fin N.M, N.ξ m (t + h) ω • N.g m h := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : (finCongr hsub (Fin.castAdd (M - N.M) i)).1 < N.M := by simp
    simp only [hlt, ↓reduceDIte]
    rfl
  have h2 : ∑ i : Fin (M - N.M),
      (if hm : (finCongr hsub (Fin.natAdd N.M i)).1 < N.M then
        N.ξ ⟨_, hm⟩ (t + h) ω else 0) •
      (if hm : (finCongr hsub (Fin.natAdd N.M i)).1 < N.M then
        N.g ⟨_, hm⟩ h else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ (finCongr hsub (Fin.natAdd N.M i)).1 < N.M := by simp
    simp only [hnot, ↓reduceDIte, zero_smul]
  rw [h1, h2, add_zero]

private theorem jointLimitNeuralFieldFamily [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ)
    {kind : ArchKind} {σ : ℝ → ℝ}
    (N₀ : ℕ → ℕ → NeuralFieldProcess kind σ Q Ω μ)
    (hML₀ : ∀ M L, (N₀ M L).M = M ∧ (N₀ M L).L = L)
    (hR₀ : IsRealValuedProcess P → ∀ M L,
      IsRealValuedProcess (N₀ M L).toL2QProcess ∧
      (∀ m h, |h| ≤ (L : ℤ) → star ((N₀ M L).g m h) = (N₀ M L).g m h) ∧
      (∀ m t ω, star ((N₀ M L).ξ m t ω) = (N₀ M L).ξ m t ω))
    (hiter : ∀ {ε : ℝ}, 0 < ε → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      ∀ t : ℤ, ∫ ω, ‖P.X t ω - (N₀ M L).toL2QProcess.X t ω‖ ^ 2 ∂μ < ε) :
    ∃ N : ℕ → ℕ → NeuralFieldProcess kind σ Q Ω μ,
      (∀ M L, (N M L).M = M ∧ (N M L).L = L) ∧
      (IsRealValuedProcess P → ∀ M L,
        IsRealValuedProcess (N M L).toL2QProcess ∧
        (∀ m h, |h| ≤ (L : ℤ) → star ((N M L).g m h) = (N M L).g m h) ∧
        (∀ m t ω, star ((N M L).ξ m t ω) = (N M L).ξ m t ω)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ M₀ L₀ : ℕ, ∀ M ≥ M₀, ∀ L ≥ L₀,
        ∀ t : ℤ, ∫ ω, ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2 ∂μ < ε) := by
  classical
  have hstep : ∀ r : ℕ, ∃ M_r L_r : ℕ, r ≤ M_r ∧ ∀ L ≥ L_r, ∀ t : ℤ,
      ∫ ω, ‖P.X t ω - (N₀ M_r L).toL2QProcess.X t ω‖ ^ 2 ∂μ < 1 / ((r : ℝ) + 1) := by
    intro r
    obtain ⟨M₀, hM₀⟩ := hiter (ε := 1 / ((r : ℝ) + 1)) (by positivity)
    obtain ⟨L₀, hL₀⟩ := hM₀ (max M₀ r) (le_max_left _ _)
    exact ⟨max M₀ r, L₀, le_max_right _ _, hL₀⟩
  choose Mseq Lseq hMge hbound using hstep
  let good : ℕ → ℕ → Finset ℕ := fun M L ↦
    (Finset.range (M + 1)).filter fun r ↦ Mseq r ≤ M ∧ Lseq r ≤ L
  let N : ℕ → ℕ → NeuralFieldProcess kind σ Q Ω μ := fun M L ↦
    if hne : (good M L).Nonempty then
      let r := (good M L).max' hne
      have hr : r ∈ good M L := Finset.max'_mem _ hne
      have hMle : (N₀ (Mseq r) L).M ≤ M := by
        rw [(hML₀ (Mseq r) L).1]
        exact (Finset.mem_filter.mp hr).2.1
      padNeuralField (N₀ (Mseq r) L) M hMle
    else
      zeroNeuralField kind σ M L
  refine ⟨N, ?_, ?_, ?_⟩
  · intro M L
    by_cases hne : (good M L).Nonempty
    · have hN : N M L = padNeuralField (N₀ (Mseq ((good M L).max' hne)) L) M
          (by rw [(hML₀ _ L).1]; exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2.1) :=
        dite_eq_left hne
      rw [hN]
      exact ⟨rfl, (hML₀ _ L).2⟩
    · have hN : N M L = zeroNeuralField kind σ M L := dite_eq_right hne
      rw [hN]
      exact ⟨rfl, rfl⟩
  · intro hreal M L
    have hRL := hR₀ hreal
    by_cases hne : (good M L).Nonempty
    · let r := (good M L).max' hne
      have hMle : (N₀ (Mseq r) L).M ≤ M := by
        rw [(hML₀ (Mseq r) L).1]
        exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2.1
      have hN : N M L = padNeuralField (N₀ (Mseq r) L) M hMle := dite_eq_left hne
      rw [hN]
      obtain ⟨_, hg_real, hξ_real⟩ := hRL (Mseq r) L
      have hg_pad : ∀ m : Fin (padNeuralField (N₀ (Mseq r) L) M hMle).M,
          ∀ h : ℤ, |h| ≤ (L : ℤ) →
            star ((padNeuralField (N₀ (Mseq r) L) M hMle).g m h) =
              (padNeuralField (N₀ (Mseq r) L) M hMle).g m h := by
        intro m h hh
        change star (if hm : m.1 < (N₀ (Mseq r) L).M then
          (N₀ (Mseq r) L).g ⟨m.1, hm⟩ h else 0) =
          if hm : m.1 < (N₀ (Mseq r) L).M then (N₀ (Mseq r) L).g ⟨m.1, hm⟩ h else 0
        split_ifs with hm
        · exact hg_real ⟨m.1, hm⟩ h hh
        · exact star_zero _
      have hξ_pad : ∀ (m : Fin (padNeuralField (N₀ (Mseq r) L) M hMle).M) (t : ℤ) (ω : Ω),
          star ((padNeuralField (N₀ (Mseq r) L) M hMle).ξ m t ω) =
            (padNeuralField (N₀ (Mseq r) L) M hMle).ξ m t ω := by
        intro m t ω
        change star (if hm : m.1 < (N₀ (Mseq r) L).M then
          (N₀ (Mseq r) L).ξ ⟨m.1, hm⟩ t ω else 0) =
          if hm : m.1 < (N₀ (Mseq r) L).M then (N₀ (Mseq r) L).ξ ⟨m.1, hm⟩ t ω else 0
        split_ifs with hm
        · exact hξ_real ⟨m.1, hm⟩ t ω
        · exact star_zero _
      exact ⟨(padNeuralField (N₀ (Mseq r) L) M hMle).isRealValuedProcess_toL2QProcess
          (fun m h hh ↦ hg_pad m h ((hML₀ (Mseq r) L).2 ▸ hh)) hξ_pad,
        hg_pad, hξ_pad⟩
    · have hN : N M L = zeroNeuralField kind σ M L := dite_eq_right hne
      rw [hN]
      exact ⟨(zeroNeuralField kind σ M L).isRealValuedProcess_toL2QProcess
          (fun _ _ _ ↦ star_zero _) (fun _ _ _ ↦ star_zero _),
        fun _ _ _ ↦ star_zero _, fun _ _ _ ↦ star_zero _⟩
  · intro ε hε
    obtain ⟨r₀, hr₀⟩ := exists_nat_one_div_lt hε
    refine ⟨Mseq r₀, Lseq r₀, fun M hM L hL t ↦ ?_⟩
    have hr₀_mem : r₀ ∈ good M L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hM, hL⟩
      exact Nat.lt_succ_of_le (le_trans (hMge r₀) hM)
    have hne : (good M L).Nonempty := ⟨r₀, hr₀_mem⟩
    let r := (good M L).max' hne
    have hr_mem : r ∈ good M L := Finset.max'_mem _ hne
    have hr_ge : r₀ ≤ r := Finset.le_max' _ _ hr₀_mem
    have hL_ge : Lseq r ≤ L := (Finset.mem_filter.mp hr_mem).2.2
    have hX_eq : ∀ ω, (N M L).toL2QProcess.X t ω = (N₀ (Mseq r) L).toL2QProcess.X t ω := by
      intro ω
      dsimp only [N]
      rw [dite_eq_left hne]
      exact padNeuralField_X _ _ _ t ω
    simp_rw [hX_eq]
    have h1 := hbound r L hL_ge t
    have h2 : (1 : ℝ) / ((r : ℝ) + 1) ≤ 1 / ((r₀ : ℝ) + 1) := by gcongr
    exact lt_trans (lt_of_lt_of_le h1 h2) hr₀

/-- **Proposition 2 (Proposition C.1, full $(M, L)$-indexed family)**: under Assumptions 2.1
(`SummableAutocovKernel P`) and 3.1 (`HasUniversalApprox kind σ Q`), on every measurable
finite-measure domain $\mathcal{Q} \subseteq \mathbb{R}^d$ and finite-measure probability space
$(\Omega, \mu)$, there exists an $(M, L)$-indexed family of `NeuralFieldProcess` models
$\widetilde{\mathfrak{X}}_t^{M, L}$ satisfying Assumption 3.2 with
`M` components and lag width `L` such that $\sup_{t \in \mathbb{Z}} \mathbb{E}\|X_t -
\widetilde{\mathfrak{X}}_t^{M, L}\|_{L^2(\mathcal{Q})}^2 \to 0$ jointly as $M, L \to \infty$. -/
theorem exists_neuralFieldProcess_seq_of_prop2
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) :
    ∃ N : ℕ → ℕ → NeuralFieldProcess kind σ Q Ω μ,
      (∀ M L, (N M L).M = M ∧ (N M L).L = L) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ M₀ L₀ : ℕ, ∀ M ≥ M₀, ∀ L ≥ L₀,
        ∀ t : ℤ, ∫ ω, ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2 ∂μ < ε) := by
  by_cases hQ_zero : qMeasure Q Set.univ = 0
  · have : Subsingleton (L2Q Q) := subsingleton_L2Q_of_measure_zero hQ_zero
    let N (M L : ℕ) : NeuralFieldProcess kind σ Q Ω μ := zeroNeuralField kind σ M L
    refine ⟨N, fun _ _ ↦ ⟨rfl, rfl⟩, fun {ε} hε ↦ ⟨0, 0, fun M _ L _ t ↦ ?_⟩⟩
    simpa only [show ∀ ω, P.X t ω - (N M L).toL2QProcess.X t ω = 0 from
      fun _ ↦ Subsingleton.elim _ _, norm_zero, zero_pow two_ne_zero, integral_zero] using hε
  · have hQ_pos : 0 < qMeasure Q Set.univ := pos_iff_ne_zero.mpr hQ_zero
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨N₀, hML₀, hR₀, hiter⟩ := exists_dimZero_neuralField_family hQ_pos hQ_fin P h0 hP hUA
      obtain ⟨N, hML, -, hlim⟩ := jointLimitNeuralFieldFamily P N₀ hML₀ hR₀ hiter
      exact ⟨N, hML, hlim⟩
    · have hdim := infiniteDimensional_L2Q_of_measure_pos hd hQ_meas hQ_pos hQ_fin
      obtain ⟨N₀, hML₀, hR₀, hiter⟩ := exists_infDim_neuralField_family hdim P h0 hP hUA
      obtain ⟨N, hML, -, hlim⟩ := jointLimitNeuralFieldFamily P N₀ hML₀ hR₀ hiter
      exact ⟨N, hML, hlim⟩

/-- **Proposition 2 + Remark 1 (Proposition C.1 + Remark 3.1)**: when $X_t$ is
real-valued, the approximating `NeuralFieldProcess` family additionally has real-valued
network layers (`star (g m h) = g m h`), real-valued scores (`star (ξ m t ω) = ξ m t ω`), and
real-valued trajectories (`IsRealValuedProcess (N M L).toL2QProcess`), with joint convergence as
$M, L \to \infty$. -/
theorem exists_real_neuralFieldProcess_seq_of_prop2
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (hreal : IsRealValuedProcess P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) :
    ∃ N : ℕ → ℕ → NeuralFieldProcess kind σ Q Ω μ,
      (∀ M L, (N M L).M = M ∧ (N M L).L = L) ∧
      (∀ M L, IsRealValuedProcess (N M L).toL2QProcess ∧
        (∀ m h, |h| ≤ (L : ℤ) → star ((N M L).g m h) = (N M L).g m h) ∧
        (∀ m t ω, star ((N M L).ξ m t ω) = (N M L).ξ m t ω)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ M₀ L₀ : ℕ, ∀ M ≥ M₀, ∀ L ≥ L₀,
        ∀ t : ℤ, ∫ ω, ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2 ∂μ < ε) := by
  by_cases hQ_zero : qMeasure Q Set.univ = 0
  · have : Subsingleton (L2Q Q) := subsingleton_L2Q_of_measure_zero hQ_zero
    let N (M L : ℕ) : NeuralFieldProcess kind σ Q Ω μ := zeroNeuralField kind σ M L
    refine ⟨N, fun _ _ ↦ ⟨rfl, rfl⟩, fun M L ↦ ⟨(N M L).isRealValuedProcess_toL2QProcess
      (fun _ _ _ ↦ star_zero _) (fun _ _ _ ↦ star_zero _), fun _ _ _ ↦ star_zero _,
      fun _ _ _ ↦ star_zero _⟩, fun {ε} hε ↦ ⟨0, 0, fun M _ L _ t ↦ ?_⟩⟩
    simpa only [show ∀ ω, P.X t ω - (N M L).toL2QProcess.X t ω = 0 from
      fun _ ↦ Subsingleton.elim _ _, norm_zero, zero_pow two_ne_zero, integral_zero] using hε
  · have hQ_pos : 0 < qMeasure Q Set.univ := pos_iff_ne_zero.mpr hQ_zero
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨N₀, hML₀, hR₀, hiter⟩ := exists_dimZero_neuralField_family hQ_pos hQ_fin P h0 hP hUA
      obtain ⟨N, hML, hR, hlim⟩ := jointLimitNeuralFieldFamily P N₀ hML₀ hR₀ hiter
      exact ⟨N, hML, hR hreal, hlim⟩
    · have hdim := infiniteDimensional_L2Q_of_measure_pos hd hQ_meas hQ_pos hQ_fin
      obtain ⟨N₀, hML₀, hR₀, hiter⟩ := exists_infDim_neuralField_family hdim P h0 hP hUA
      obtain ⟨N, hML, hR, hlim⟩ := jointLimitNeuralFieldFamily P N₀ hML₀ hR₀ hiter
      exact ⟨N, hML, hR hreal, hlim⟩

/-- **Proposition C.1 ($\varepsilon$-form)**: for any $\varepsilon > 0$,
there exists a `NeuralFieldProcess` approximating $P$ uniformly over all $t \in \mathbb{Z}$ with
mean-square error $< \varepsilon$. -/
theorem exists_neuralFieldProcess_l2_approx_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : NeuralFieldProcess kind σ Q Ω μ,
      ∀ t : ℤ, ∫ ω, ‖P.X t ω - N.toL2QProcess.X t ω‖ ^ 2 ∂μ < ε := by
  obtain ⟨N, -, hlim⟩ := exists_neuralFieldProcess_seq_of_prop2 hQ_meas hQ_fin P h0 hP hUA
  obtain ⟨M₀, L₀, hML₀⟩ := hlim hε
  exact ⟨N M₀ L₀, hML₀ M₀ le_rfl L₀ le_rfl⟩

/-- **Proposition C.1 + Remark 3.1 ($\varepsilon$-form)**:
real-valued `NeuralFieldProcess` approximation with real weights and scores when $X_t$ is
real-valued. -/
theorem exists_real_neuralFieldProcess_l2_approx_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (hreal : IsRealValuedProcess P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : NeuralFieldProcess kind σ Q Ω μ,
      IsRealValuedProcess N.toL2QProcess ∧
      (∀ m h, |h| ≤ (N.L : ℤ) → star (N.g m h) = N.g m h) ∧
      (∀ m t ω, star (N.ξ m t ω) = N.ξ m t ω) ∧
      ∀ t : ℤ, ∫ ω, ‖P.X t ω - N.toL2QProcess.X t ω‖ ^ 2 ∂μ < ε := by
  obtain ⟨N, hML, hR, hlim⟩ :=
    exists_real_neuralFieldProcess_seq_of_prop2 hQ_meas hQ_fin P h0 hP hreal hUA
  obtain ⟨M₀, L₀, hML₀⟩ := hlim hε
  obtain ⟨hR1, hR2, hR3⟩ := hR M₀ L₀
  refine ⟨N M₀ L₀, hR1, fun m h hh ↦ hR2 m h ?_, hR3, hML₀ M₀ le_rfl L₀ le_rfl⟩
  rwa [(hML M₀ L₀).2] at hh

end PropositionTwoSection

end Papers.arxiv_2601_00284
