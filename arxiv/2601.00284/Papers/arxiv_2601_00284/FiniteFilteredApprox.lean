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

public import Papers.arxiv_2601_00284.DynamicFPC
public import Papers.arxiv_2601_00284.SpectralClasses

import Papers.arxiv_2601_00284.IsometricSpectralFilter
import Papers.arxiv_2601_00284.UnconditionalAndRealNN

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Finite Filtered FPC Error Bounds and Zero-Dimensional Neural Field Family

This module proves zero expectation for the dynamic FPC scores $Y_{m, t}$, the integrated
Hilbert–Schmidt formula for the $L^2$-error of finite-lag filtered FPC approximations
(Lemma C.1 specialized to truncated neural filters), and the Proposition C.1 neural-field
approximation family on positive-measure zero-dimensional
domains ($d = 0$).

## Main declarations

* `integral_dynamicScore_eq_zero`: $\mathbb{E}[Y_{m, t}] = 0$ under mean-zero stationarity.
* `iNSDT_gammaFilter`: exact $L^2(\mu; L^2(\mathcal{Q}))$ error identity in terms of
  $\lambda_m(\theta)$ and $\|\varphi_m^\dagger(\theta) - \mathfrak{g}_m^\ddagger(\theta)\|^2$.
* `exists_dimZero_neuralField_family`: $(M, L)$-indexed `NeuralFieldProcess` family for $d = 0$,
  preserving real-valuedness under Remark 1.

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

private theorem neg_pi_le_pi_ffa : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private noncomputable abbrev fMuFFA : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private theorem fmFFA : IsFiniteMeasure fMuFFA :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
private theorem iIFFA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ θ in (-Real.pi)..Real.pi, f θ) = ∫ θ, f θ ∂fMuFFA :=
  intervalIntegral.integral_of_le neg_pi_le_pi_ffa

section FiniteFilteredSection

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Under mean-zero stationarity, every dynamic FPC score `dynamicScore P D m t` has mean zero. -/
theorem integral_dynamicScore_eq_zero {P : L2QProcess Q Ω μ} [IsFiniteMeasure μ]
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P)
    (D : SpectralDecomposition P) (m : ℕ) (t : ℤ) :
    ∫ ω, dynamicScore P D m t ω ∂μ = 0 := by
  have hm : P.mean = 0 := h0
  have hp_int (L : ℕ) : ∫ ω, partialFPCScore P D L m t ω ∂μ = 0 := by
    have hint (h : ℤ) : Integrable (fun ω ↦ l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h)) μ :=
      ((innerSL ℂ (freqEigenCoeffs D m h)).comp_memLp'
        (P.memLp_X (t - h))).integrable one_le_two
    simp_rw [partialFPCScore_def]
    rw [integral_finsetSum _ fun h _ ↦ hint h]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    have hcomm := (innerSL ℂ (freqEigenCoeffs D m h)).integral_comp_comm
      ((P.memLp_X (t - h)).integrable one_le_two)
    change ∫ ω, (innerSL ℂ (freqEigenCoeffs D m h)) (P.X (t - h) ω) ∂μ = 0
    rw [hcomm, P.integral_X (t - h), hm, map_zero]
  have hlim : Tendsto (fun L : ℕ ↦ ∫ ω, partialFPCScore P D L m t ω ∂μ) atTop
      (nhds (∫ ω, dynamicScore P D m t ω ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun L ↦ ?_) (by
      simpa using (tendsto_const_nhds (x := Real.sqrt (μ.real Set.univ))).mul
        (Real.continuous_sqrt.tendsto 0 |>.comp
          (tendsto_integral_norm_sq_partialFPCScore_sub_dynamicScore h0 hP D m t)))
    rw [← integral_sub ((memLp_partialFPCScore P D L m t).integrable one_le_two)
      ((memLp_dynamicScore P D m t).integrable one_le_two)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := μ)
      (memLp_const (1 : ℝ))
      ((memLp_partialFPCScore P D L m t).sub (memLp_dynamicScore P D m t)).norm
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at hcs
    rw [← Real.sqrt_mul MeasureTheory.measureReal_nonneg]
    exact Real.le_sqrt_of_sq_le hcs
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun L ↦ (hp_int L).symm)

/-- Mean-square error identity for a finitely filtered dynamic FPC approximation:
$\mathbb{E}\|X_t - Y_t^{M, L}\|^2 = \sum_{m < M} \int_{-\pi}^\pi \lambda_m(\theta)
\|\varphi_m^\dagger(\theta) - \mathfrak{g}_m^\ddagger(\theta)\|^2 d\theta +
\sum_{k \ge 0} \int_{-\pi}^\pi \lambda_{k+M}(\theta)\, d\theta$. -/
theorem iNSDT_gammaFilter {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P)
    {FPC : DynamicFPCRepresentation P D} (g : ℕ → ℤ → L2Q Q) (M L : ℕ) (t : ℤ) :
    ∫ ω, ‖P.X t ω - finiteFilteredFPCProcess P D FPC g M L t ω‖ ^ 2 ∂μ =
      (∑ m ∈ Finset.range M, ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ *
          ‖D.eigfun m θ - nnFourierTransform L (g m) θ‖ ^ 2) +
        ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, D.eigval (k + M) θ := by
  have := fmFFA
  let gTr : ℕ → ℤ → L2Q Q := fun m l ↦ if l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) then g m l else 0
  have hgTr_zero (m : ℕ) {l : ℤ} (hl : l ∉ Finset.Icc (-(L : ℤ)) (L : ℤ)) : gTr m l = 0 := by
    dsimp only [gTr]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hl
  let f (m : ℕ) (θ : ℝ) : ℝ :=
    if m < M then D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT gTr m θ‖ ^ 2 else D.eigval m θ
  have hf_nn (m : ℕ) (θ : ℝ) : 0 ≤ f m θ := by
    have := D.eigval_nonneg m θ; dsimp only [f]; split_ifs <;> positivity
  have hsum := integral_norm_sq_sub_finiteFilteredFPCProcess h0 hP FPC g M L t
  rw [hsum]
  have hf_int (m : ℕ) : Integrable (f m) fMuFFA := by
    by_cases hm : m < M
    · have hf_eq : f m = fun θ ↦ D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT gTr m θ‖ ^ 2 :=
        funext fun θ ↦ by simp [f, hm]
      rw [hf_eq]
      let B : ℝ := (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖
      have hB : 0 ≤ B := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _)
      have hγ : Summable fun l : ℤ ↦ ‖gTr m l‖ := summable_of_ne_finset_zero
        (s := Finset.Icc (-(L : ℤ)) (L : ℤ)) fun l hl ↦ by rw [hgTr_zero m hl, norm_zero]
      refine (integrable_const (B * (1 + ∑' l : ℤ, ‖gTr m l‖) ^ 2)).mono'
        ((continuous_eigval D hP m).aestronglyMeasurable.mul
          ((((D.aestronglyMeasurable_eigfun m).mono_set Set.Ioc_subset_Icc_self).sub
            (continuous_gammaFilterFT hγ).aestronglyMeasurable).norm.pow 2))
        (Eventually.of_forall fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (D.eigval_nonneg m θ) (sq_nonneg _))]
      have hg_le : ‖gammaFilterFT gTr m θ‖ ≤ ∑' l : ℤ, ‖gTr m l‖ := by
        rw [gammaFilterFT_of_finiteSupport (L := L) (fun _ hl ↦ hgTr_zero m hl),
          tsum_eq_sum (s := Finset.Icc (-(L : ℤ)) (L : ℤ)) fun l hl ↦ by
            rw [hgTr_zero m hl, norm_zero]]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ ?_)
        rw [norm_smul, Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      exact mul_le_mul (eigval_le_tsum_autocovKernel D hP m θ)
        (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (D.norm_eigfun m θ).le hg_le)) 2)
        (sq_nonneg _) hB
    · have hf_eq : f m = D.eigval m := funext fun θ ↦ by simp [f, hm]
      rw [hf_eq]
      exact (continuous_eigval D hP m).integrableOn_Ioc
  have hf_sum : Summable fun m ↦ ∫ θ, f m θ ∂fMuFFA :=
    (summable_nat_add_iff M).mp (((summable_nat_add_iff M).mpr
      (summable_integral_eigval D hP)).congr fun k ↦ by
        rw [iIFFA]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          simp [f, show ¬ k + M < M by omega]))
  rw [iIFFA, integral_congr_ae ((ae_sq_hilbertSchmidtNorm_spectralSqrtOp_sub_gammaFilterOp
      D hP gTr M).mono fun θ hθ ↦ hθ)]
  rw [integral_tsum (fun m ↦ (hf_int m).aestronglyMeasurable) (by
    have h_eq (m : ℕ) : (∫⁻ θ, ‖f m θ‖ₑ ∂fMuFFA) = ENNReal.ofReal (∫ θ, f m θ ∂fMuFFA) := by
      simp_rw [← ofReal_norm, fun θ ↦ Real.norm_of_nonneg (hf_nn m θ)]
      exact (ofReal_integral_eq_lintegral_ofReal (hf_int m) (Eventually.of_forall (hf_nn m))).symm
    simp_rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg (hf_nn m)) hf_sum]
    exact ENNReal.ofReal_ne_top)]
  rw [← hf_sum.sum_add_tsum_nat_add M]; congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [iIFFA]; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hmm := Finset.mem_range.mp hm
    have hgf : gammaFilterFT gTr m θ = nnFourierTransform L (g m) θ := by
      rw [gammaFilterFT_of_finiteSupport (L := L) (fun _ hl ↦ hgTr_zero m hl),
        nnFourierTransform_def]
      exact Finset.sum_congr rfl fun l hl ↦ by
        dsimp only [gTr]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
    simp only [f, hmm, ↓reduceIte, hgf]
  · refine tsum_congr fun k ↦ ?_
    rw [iIFFA]; refine integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp [f, show ¬ k + M < M by omega])

/-- Proposition 2 neural-field approximation family on positive
finite-measure $0$-dimensional spatial domains ($d = 0$). -/
theorem exists_dimZero_neuralField_family {Q : Set (EuclideanDomain 0)}
    (hQ_pos : 0 < qMeasure Q Set.univ) (hQ_fin : qMeasure Q Set.univ < ∞)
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
  have := fmFFA
  obtain ⟨e₀, he₀_norm, he₀_star, hL2_eq⟩ := exists_dimZero_unit_basis hQ_pos hQ_fin
  let lam₀ : ℝ → ℝ := fun θ ↦ (l2Inner (spectralDensityOp P θ e₀) e₀).re
  have hlam₀_cont : Continuous lam₀ := by
    have hin : Continuous fun θ : ℝ ↦ ⟪e₀, spectralDensityOp P θ e₀⟫_ℂ :=
      continuous_const.inner ((continuous_spectralDensityOp hP).clm_apply continuous_const)
    exact Complex.continuous_re.comp (hin.congr fun θ ↦ (l2Inner_def _ _).symm)
  have hlam₀_per : Function.Periodic lam₀ (2 * Real.pi) := fun θ ↦ by
    simp only [lam₀, spectralDensityOp_def, spectralDensityKernel_add_two_pi]
  have hlam₀_nn (θ : ℝ) : 0 ≤ lam₀ θ := (isNonnegDefiniteKernel_spectralDensityKernel hP θ).2 e₀
  let y₀ : ℤ → Lp ℂ 2 μ := fun t ↦ (innerSL ℂ e₀).compLp ((P.memLp_X t).toLp (P.X t))
  have hy₀_ae (t : ℤ) : y₀ t =ᵐ[μ] fun ω ↦ l2Inner (P.X t ω) e₀ := by
    filter_upwards [((innerSL ℂ e₀).coeFn_compLp ((P.memLp_X t).toLp (P.X t))),
      (P.memLp_X t).coeFn_toLp] with ω h1 h2
    rw [h1, h2, innerSL_apply_apply, l2Inner_def]
  have hy₀_mean (t : ℤ) : ∫ ω, y₀ t ω ∂μ = 0 := by
    rw [integral_congr_ae (hy₀_ae t)]
    have hcomm := (innerSL ℂ e₀).integral_comp_comm ((P.memLp_X t).integrable one_le_two)
    change ∫ ω, (innerSL ℂ e₀) (P.X t ω) ∂μ = 0
    have hm : P.mean = 0 := h0
    rw [hcomm, P.integral_X t, hm, map_zero]
  have hy₀_cov (t s : ℤ) : ⟪y₀ s, y₀ t⟫_ℂ =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam₀ θ : ℂ) := by
    have hy₀_in : ⟪y₀ s, y₀ t⟫_ℂ = ∫ ω, l2Inner (P.X t ω) e₀ * star (l2Inner (P.X s ω) e₀) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hy₀_ae t, hy₀_ae s] with ω ht hs
      rw [RCLike.inner_apply, ← RCLike.star_def, ht, hs]
    rw [hy₀_in]
    have hin : (∫ ω, l2Inner (P.X t ω) e₀ * star (l2Inner (P.X s ω) e₀) ∂μ) =
        l2Inner (autocovOp P (t - s) e₀) e₀ := by
      rw [l2Inner_autocovOp_eq_integral_of_mean_zero h0 s (t - s) e₀ e₀]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [add_sub_cancel, star_l2Inner])
    rw [hin, autocovOp_def, ← integral_exp_smul_spectralDensityKernel hP (t - s)]
    let Φ : L2QQ Q →L[ℂ] ℂ :=
      (innerSL ℂ e₀).comp ((ContinuousLinearMap.apply ℂ (L2Q Q) e₀).comp kernelCLMMap)
    have hexp_cont : Continuous fun θ : ℝ ↦
        Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by fun_prop
    have hcomm := Φ.intervalIntegral_comp_comm
      ((show Continuous fun θ : ℝ ↦
          Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
            spectralDensityKernel P θ from
          hexp_cont.smul (continuous_spectralDensityKernel hP)).intervalIntegrable
        (μ := volume) (-Real.pi) Real.pi)
    change Φ _ = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Φ, ContinuousLinearMap.comp_apply, map_smul, kernelCLMMap_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply, smul_eq_mul]
    rw [← l2Inner_def, ← spectralDensityOp_def]
    have him : (l2Inner (spectralDensityOp P θ e₀) e₀).im = 0 :=
      (isSelfAdjointKernel_spectralDensityKernel hP θ).l2Inner_self_im_eq_zero e₀
    rw [show l2Inner (spectralDensityOp P θ e₀) e₀ = (lam₀ θ : ℂ) from
      Complex.ext rfl (by rw [him, Complex.ofReal_im])]
  have hy₀_var_t (t : ℤ) : ∫ ω, ‖y₀ t ω‖ ^ 2 ∂μ = ∫ θ in (-Real.pi)..Real.pi, lam₀ θ :=
    Complex.ofReal_inj.mp <| by
      have h := hy₀_cov t t
      simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul] at h
      have hL2 : ⟪y₀ t, y₀ t⟫_ℂ = ((∫ ω, ‖y₀ t ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have h1 : (∫ ω, ⟪y₀ t ω, y₀ t ω⟫_ℂ ∂μ) = ∫ ω, ((‖y₀ t ω‖ ^ 2 : ℝ) : ℂ) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only; rw [inner_self_eq_norm_sq_to_K]; norm_cast)
        have h2 : (∫ ω, ((‖y₀ t ω‖ ^ 2 : ℝ) : ℂ) ∂μ) =
            ((∫ ω, ‖y₀ t ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
          simpa only [Complex.ofRealCLM_apply] using
            Complex.ofRealCLM.integral_comp_comm
              ((Lp.memLp (y₀ t)).integrable_norm_pow two_ne_zero)
        rw [h1, h2]
      rw [← hL2, h]
      simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.intervalIntegral_comp_comm
          (hlam₀_cont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
  let V : ℝ := (∫ θ in (-Real.pi)..Real.pi, lam₀ θ) + 1
  have hV_pos : 0 < V := by
    have : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, lam₀ θ :=
      intervalIntegral.integral_nonneg neg_pi_le_pi_ffa fun θ _ ↦ hlam₀_nn θ
    dsimp [V]; linarith
  have hstep (k : ℕ) :
      ∃ (g₀ : L2Q Q) (ξ₀ : ℤ → Ω → ℂ) (c₀ : ℤ → ℂ),
        InRealNNClass kind σ g₀ ∧
        ‖e₀ - g₀‖ < 1 / (((k : ℝ) + 1) * Real.sqrt V + 1) ∧
        (∀ t, MemLp (ξ₀ t) 2 μ) ∧
        (∀ t, ∫ ω, ξ₀ t ω ∂μ = 0) ∧
        (∀ t h, ∫ ω, ξ₀ (t + h) ω * star (ξ₀ t ω) ∂μ = c₀ h) ∧
        Summable (fun h : ℤ ↦ ‖c₀ h‖) ∧
        (∀ t : ℤ, ∫ ω, ‖y₀ t ω - ξ₀ t ω‖ ^ 2 ∂μ < 1 / ((k : ℝ) + 1)) ∧
        (IsRealValuedProcess P → ∀ t ω, star (ξ₀ t ω) = ξ₀ t ω) := by
    obtain ⟨g₀, hg₀_real, hg₀_err⟩ := exists_inRealNNClass_norm_sub_lt hUA he₀_star
      (by positivity : 0 < 1 / (((k : ℝ) + 1) * Real.sqrt V + 1))
    obtain ⟨ξs, cs, hmem, hmean, -, hcov, hsum, herr, hreal_s⟩ := exists_filtered_scores_system
      1 (lam := fun _ ↦ lam₀) (fun _ _ ↦ hlam₀_cont) (fun _ _ ↦ hlam₀_per)
      (fun _ _ ↦ hlam₀_nn) (fun _ _ t ↦ hy₀_mean t)
      (fun m hm m' hm' t s ↦ by
        obtain rfl : m = 0 := by omega
        obtain rfl : m' = 0 := by omega
        simpa using hy₀_cov t s) (by positivity : 0 < 1 / ((k : ℝ) + 1))
    refine ⟨g₀, ξs 0, cs 0, hg₀_real, hg₀_err, hmem 0, hmean 0, hcov 0,
      (NeuralFieldProcess.summable_hsNorm_iff_forall 1 cs).mp hsum 0, herr 0,
      fun hP_real t ω ↦ ?_⟩
    have hm : P.mean = 0 := h0
    have hlam₀_even (θ : ℝ) : lam₀ (-θ) = lam₀ θ := by
      have hid : spectralDensityOp P (-θ) e₀ = star (spectralDensityOp P θ e₀) := by
        refine ext_inner_left ℂ fun f ↦ ?_
        calc ⟪f, spectralDensityOp P (-θ) e₀⟫_ℂ
            = ⟪tensorKernel f e₀, star (spectralDensityKernel P θ)⟫_ℂ := by
              rw [spectralDensityOp_def, inner_kernelCLM, spectralDensityKernel_neg hP hP_real
                (by rw [hm, star_zero]) θ]
          _ = ⟪spectralDensityKernel P θ, tensorKernel (star f) (star e₀)⟫_ℂ := by
              simpa only [star_tensorKernel, star_star] using
                inner_star_star (star (tensorKernel f e₀)) (spectralDensityKernel P θ)
          _ = (starRingEnd ℂ) ⟪star f, spectralDensityOp P θ e₀⟫_ℂ := by
              rw [he₀_star, ← inner_conj_symm (spectralDensityKernel P θ), ← inner_kernelCLM,
                ← spectralDensityOp_def]
          _ = ⟪f, star (spectralDensityOp P θ e₀)⟫_ℂ := by
              rw [inner_conj_symm]
              simpa only [star_star] using
                (inner_star_star (star f) (spectralDensityOp P θ e₀)).symm
      dsimp only [lam₀]; rw [hid]
      conv_lhs => arg 1; arg 2; rw [← he₀_star]
      rw [l2Inner_star_star, ← star_l2Inner, Complex.star_def, Complex.conj_re]
    have hy_star (t' : ℤ) : ∀ᵐ ω' ∂μ, star (y₀ t' ω') = y₀ t' ω' :=
      (hy₀_ae t').mono fun ω' hω' ↦ by
        rw [hω', star_l2Inner]
        conv_lhs => rw [← he₀_star, ← hP_real t' ω']
        rw [l2Inner_star_star]
    exact hreal_s ⟨fun _ _ θ ↦ hlam₀_even θ, fun _ _ t' ↦ hy_star t'⟩ 0 t ω
  choose g₀ ξ₀ c₀ hg₀_real hg₀_err hξ₀_mem hξ₀_mean hξ₀_cov hξ₀_sum hξ₀_err hξ₀_real using hstep
  let N (M L : ℕ) : NeuralFieldProcess kind σ Q Ω μ :=
    { M := M, L := L,
      g := fun m h ↦ if m.1 = 0 ∧ h = 0 then g₀ (min M L) else 0,
      g_inNN := fun m h _ ↦ by
        split_ifs
        · exact (inRealNNClass_iff.mp (hg₀_real (min M L))).1
        · exact .zero kind σ,
      g_zero := fun m h hh ↦ by
        have hne : h ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hh; omega
        simp [hne],
      ξ := fun m t ω ↦ if m.1 = 0 then ξ₀ (min M L) t ω else 0,
      memLp_ξ := fun m t ↦ by split_ifs; exacts [hξ₀_mem (min M L) t, MemLp.zero],
      mean_zero := fun m t ↦ by split_ifs <;> [exact hξ₀_mean (min M L) t; simp],
      uncorrelated := fun {m m'} hmm' t s ↦ by
        split_ifs with h1 h2
        · exact (hmm' (Fin.ext (h1.trans h2.symm))).elim
        · simp
        · simp
        · simp,
      covDiag := fun m h ↦ if m.1 = 0 then c₀ (min M L) h else 0,
      cov_eq := fun m t h ↦ by split_ifs <;> [exact hξ₀_cov (min M L) t h; simp],
      summable_hsNorm := (NeuralFieldProcess.summable_hsNorm_iff_forall M _).mpr fun m ↦ by
        split_ifs
        · exact hξ₀_sum (min M L)
        · simp }
  refine ⟨N, fun _ _ ↦ ⟨rfl, rfl⟩, fun hP_real M L ↦ ⟨?_, ?_, ?_⟩, fun {ε} hε ↦ ?_⟩
  · refine (N M L).isRealValuedProcess_toL2QProcess (fun m h _ ↦ ?_) (fun m t ω ↦ ?_)
    · dsimp only [N]; split_ifs
      · exact (inRealNNClass_iff.mp (hg₀_real (min M L))).2
      · exact star_zero _
    · dsimp only [N]; split_ifs; exacts [hξ₀_real (min M L) hP_real t ω, star_zero _]
  · intro m h _; dsimp only [N]; split_ifs
    · exact (inRealNNClass_iff.mp (hg₀_real (min M L))).2
    · exact star_zero _
  · intro m t ω; dsimp only [N]; split_ifs
    · exact hξ₀_real (min M L) hP_real t ω
    · exact star_zero _
  · obtain ⟨K, hK⟩ := exists_nat_gt (12 / ε)
    refine ⟨max 1 K, fun M hM ↦ ⟨K, fun L hL t ↦ ?_⟩⟩
    have hk_le : K ≤ min M L := le_min (le_trans (le_max_right 1 K) hM) hL
    have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 K) hM)
    let k := min M L
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_gt : 12 / ε < (k : ℝ) + 1 :=
      hK.trans_le (by exact_mod_cast (Nat.le_succ K).trans (Nat.succ_le_succ hk_le))
    have hNX_eq (ω : Ω) : (N M L).toL2QProcess.X t ω = ξ₀ k t ω • g₀ k := by
      rw [NeuralFieldProcess.toL2QProcess_X_apply]
      have h0L : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (0 : ℤ) (fun h _ hh ↦ Finset.sum_eq_zero fun m _ ↦ by
        simp [N, hh]) (fun h ↦ absurd h0L h)]
      rw [Finset.sum_eq_single (⟨0, hM_pos⟩ : Fin M) (fun m _ hm ↦ by
        have h0 : m.1 ≠ 0 := fun hz ↦ hm (Fin.ext hz)
        simp [N, h0]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [N, k]
    have hae : ∀ᵐ ω ∂μ, ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2 ≤
        8 * ‖y₀ t ω - ξ₀ k t ω‖ ^ 2 +
        2 * (‖y₀ t ω‖ ^ 2 * ‖e₀ - g₀ k‖ ^ 2) := by
      filter_upwards [hy₀_ae t] with ω hyω
      rw [hNX_eq ω]
      have hsplit : P.X t ω - ξ₀ k t ω • g₀ k =
          (y₀ t ω - ξ₀ k t ω) • e₀ + y₀ t ω • (e₀ - g₀ k) +
          (ξ₀ k t ω - y₀ t ω) • (e₀ - g₀ k) := by
        conv_lhs => rw [hL2_eq (P.X t ω), ← hyω]
        module
      have hnorm : ‖P.X t ω - ξ₀ k t ω • g₀ k‖ ≤
          ‖y₀ t ω - ξ₀ k t ω‖ * (1 + ‖e₀ - g₀ k‖) + ‖y₀ t ω‖ * ‖e₀ - g₀ k‖ := by
        calc ‖P.X t ω - ξ₀ k t ω • g₀ k‖
            ≤ ‖(y₀ t ω - ξ₀ k t ω) • e₀ + y₀ t ω • (e₀ - g₀ k)‖ +
                ‖(ξ₀ k t ω - y₀ t ω) • (e₀ - g₀ k)‖ := hsplit ▸ norm_add_le _ _
          _ ≤ (‖(y₀ t ω - ξ₀ k t ω) • e₀‖ + ‖y₀ t ω • (e₀ - g₀ k)‖) +
                ‖(ξ₀ k t ω - y₀ t ω) • (e₀ - g₀ k)‖ := by gcongr; exact norm_add_le _ _
          _ = ‖y₀ t ω - ξ₀ k t ω‖ * (1 + ‖e₀ - g₀ k‖) + ‖y₀ t ω‖ * ‖e₀ - g₀ k‖ := by
              rw [norm_smul, he₀_norm, mul_one, norm_smul, norm_smul, norm_sub_rev (ξ₀ k t ω)]
              ring
      have hlt1 : ‖e₀ - g₀ k‖ ≤ 1 := by
        have hbd := (hg₀_err k).le
        exact hbd.trans (div_le_one_of_le₀
          (by nlinarith [Real.sqrt_nonneg V, Nat.cast_nonneg (α := ℝ) k]) (by positivity))
      have hstep' : ‖y₀ t ω - ξ₀ k t ω‖ * (1 + ‖e₀ - g₀ k‖) ≤ 2 * ‖y₀ t ω - ξ₀ k t ω‖ := by
        nlinarith [norm_nonneg (y₀ t ω - ξ₀ k t ω)]
      have h2 := norm_nonneg (P.X t ω - ξ₀ k t ω • g₀ k)
      have h3 : ‖P.X t ω - ξ₀ k t ω • g₀ k‖ ^ 2 ≤
          (2 * ‖y₀ t ω - ξ₀ k t ω‖ + ‖y₀ t ω‖ * ‖e₀ - g₀ k‖) ^ 2 :=
        pow_le_pow_left₀ h2 (hnorm.trans (by linarith)) 2
      have h4 : (2 * ‖y₀ t ω - ξ₀ k t ω‖ + ‖y₀ t ω‖ * ‖e₀ - g₀ k‖) ^ 2 ≤
          2 * (2 * ‖y₀ t ω - ξ₀ k t ω‖) ^ 2 + 2 * (‖y₀ t ω‖ * ‖e₀ - g₀ k‖) ^ 2 := by
        nlinarith [sq_nonneg (2 * ‖y₀ t ω - ξ₀ k t ω‖ - ‖y₀ t ω‖ * ‖e₀ - g₀ k‖)]
      nlinarith [h3, h4]
    have h1_int : Integrable (fun ω ↦ 8 * ‖y₀ t ω - ξ₀ k t ω‖ ^ 2) μ :=
      (((Lp.memLp (y₀ t)).sub (hξ₀_mem k t)).integrable_norm_pow two_ne_zero).const_mul 8
    have h2_int : Integrable (fun ω ↦ 2 * (‖y₀ t ω‖ ^ 2 * ‖e₀ - g₀ k‖ ^ 2)) μ :=
      (((Lp.memLp (y₀ t)).integrable_norm_pow two_ne_zero).mul_const _).const_mul 2
    have hlhs_int : Integrable (fun ω ↦ ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2) μ :=
      ((P.memLp_X t).sub ((N M L).toL2QProcess.memLp_X t)).integrable_norm_pow two_ne_zero
    have hmono := (integral_mono_ae hlhs_int (h1_int.add h2_int) hae).trans_eq
      (integral_add h1_int h2_int)
    rw [integral_const_mul, integral_const_mul, integral_mul_const, hy₀_var_t t] at hmono
    have h_err1 : ‖e₀ - g₀ k‖ ^ 2 * (∫ θ in (-Real.pi)..Real.pi, lam₀ θ) ≤ 1 / ((k : ℝ) + 1) := by
      have hge1 : ((k : ℝ) + 1) * Real.sqrt V + 1 ≥ Real.sqrt ((k : ℝ) + 1) * Real.sqrt V := by
        have hk1 : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 :=
          Real.sqrt_le_iff.mpr ⟨hk_pos.le, by nlinarith⟩
        nlinarith [Real.sqrt_nonneg V]
      have hg_sq : ‖e₀ - g₀ k‖ ≤ 1 / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt V) := by
        refine (hg₀_err k).le.trans (one_div_le_one_div_of_le ?_ hge1)
        exact mul_pos (Real.sqrt_pos.mpr hk_pos) (Real.sqrt_pos.mpr hV_pos)
      have hsq : ‖e₀ - g₀ k‖ ^ 2 ≤ 1 / (((k : ℝ) + 1) * V) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hg_sq 2).trans_eq ?_
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hV_pos.le]
      have hI_nn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, lam₀ θ :=
        intervalIntegral.integral_nonneg neg_pi_le_pi_ffa fun θ _ ↦ hlam₀_nn θ
      calc ‖e₀ - g₀ k‖ ^ 2 * (∫ θ in (-Real.pi)..Real.pi, lam₀ θ)
          ≤ (1 / (((k : ℝ) + 1) * V)) * V :=
            mul_le_mul hsq (by dsimp [V]; linarith) hI_nn (by positivity)
        _ = 1 / ((k : ℝ) + 1) := by field_simp [hk_pos.ne', hV_pos.ne']
    have h_err1' : (∫ θ in (-Real.pi)..Real.pi, lam₀ θ) * ‖e₀ - g₀ k‖ ^ 2 ≤
        1 / ((k : ℝ) + 1) := by
      rwa [mul_comm]
    have hbound : 8 * (1 / ((k : ℝ) + 1)) + 2 * (1 / ((k : ℝ) + 1)) < ε := by
      rw [show 8 * (1 / ((k : ℝ) + 1)) + 2 * (1 / ((k : ℝ) + 1)) = 10 / ((k : ℝ) + 1) by ring,
        div_lt_iff₀ hk_pos]
      have := (div_lt_iff₀ hε).mp hk_gt; linarith
    have hmono' : ∫ ω, ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2 ∂μ <
        8 * (1 / ((k : ℝ) + 1)) + 2 * (1 / ((k : ℝ) + 1)) := by
      have hh1 := mul_lt_mul_of_pos_left (hξ₀_err k t) (by norm_num : (0 : ℝ) < 8)
      have hh2 := mul_le_mul_of_nonneg_left h_err1' (by norm_num : (0 : ℝ) ≤ 2)
      linarith [hmono, hh1, hh2]
    exact hmono'.trans hbound

end FiniteFilteredSection

end Papers.arxiv_2601_00284
