module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Djordjević, "Solving the Sylvester
   equation in Banach modules", arXiv:2605.13419, https://arxiv.org/abs/2605.13419v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_13419.MatrixAlgebra

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Convolution and Multiplication Operators on $L^2(\mathbb{R})$ (`Example 3.1`)

This module formalizes `Example 3.1` of Bogdan D. Djordjević,
*Solving the Sylvester equation in Banach modules* (`arXiv:2605.13419`), constructing the concrete
convolution operator $C_h(f) := f * h$ and concrete Fourier multiplication operator
$\mu_{\widehat{h}}(f) := \widehat{h} f$ in $\mathcal{B}(L^2(\mathbb{R}))$ for $h \in L^1(\mathbb{R})
\cap L^2(\mathbb{R})$, proving the unitary intertwining $\mu_{\widehat{h}} \mathcal{F} =
\mathcal{F} C_h$ and the even / sine-orthogonal relation $\mathcal{F}^{-1} C_h =
\mu_{\widehat{h}} \mathcal{F}^{-1}$, constructing the resulting nonprimary square roots
$N_{\mathcal{F}}$ and $N_{\mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h}$ of
$N_0^2 = \mathrm{diag}(\mu_{\widehat{h}}^2, C_h^2)$ similar to $N_0^- =
\mathrm{diag}(\mu_{\widehat{h}}, -C_h)$, proving that $0 \in \sigma(\mu_{\widehat{h}})$ for
every $h \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, and exhibiting a concrete non-degenerate
realization on $L^2(\mathbb{R})$ using a Gaussian kernel (and its shifted right-half-plane
counterpart satisfying all hypotheses of `Theorem 3.2`).

## Main declarations

- `Papers.arxiv_2605_13419.L2Real`: the complex Hilbert space $L^2(\mathbb{R})$.
- `Papers.arxiv_2605_13419.l2FourierCLM` and `Papers.arxiv_2605_13419.l2FourierInvCLM`:
  the unitary Fourier transform $\mathcal{F}$ and inverse Fourier transform $\mathcal{F}^{-1}$
  in $\mathcal{B}(L^2(\mathbb{R}))$.
- `Papers.arxiv_2605_13419.l2FourierMulCLM` and `Papers.arxiv_2605_13419.l2ConvCLM`:
  the concrete multiplication operator $\mu_{\widehat{h}}$ and convolution operator $C_h$ on
  $L^2(\mathbb{R})$, with intertwining `l2FourierMulCLM_mul_l2FourierCLM` and
  `l2FourierInvCLM_mul_l2ConvCLM_of_even`.
- `Papers.arxiv_2605_13419.zero_mem_spectrum_l2FourierMulCLM`: proof that $0 \in
  \sigma_{\mathbb{C}}(\mu_{\widehat{h}})$ for any $h \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$.
- `Papers.arxiv_2605_13419.fourierMatrixSqrt`,
  `Papers.arxiv_2605_13419.fourierMatrixSqrt_nonprimary`, and
  `Papers.arxiv_2605_13419.fourierMatrixSqrt_mem_similarSquareRoots`: the nonprimary square
  root $N_{\mathcal{F}} = \begin{bmatrix} \mu_{\widehat{h}} & \mathcal{F} \\ 0 & -C_h \end{bmatrix}$
  and its similarity to $N_0^-$ via $U_\pm = \begin{bmatrix} I & \pm\overline{\mathcal{F}} \\
  0 & I \end{bmatrix}$.
- `Papers.arxiv_2605_13419.evenFourierInvMatrixSqrt` and
  `Papers.arxiv_2605_13419.evenFourierInvMatrixSqrt_mem_similarSquareRoots`: the second
  nonprimary square root $N_{\mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h}$ in the
  even / sine-orthogonal case ($\mathcal{F}^{-1} C_h = \mu_{\widehat{h}} \mathcal{F}^{-1}$).
- `Papers.arxiv_2605_13419.gaussianKernel_fourier_example`,
  `Papers.arxiv_2605_13419.shiftedGaussian_fourier_example`, and
  `Papers.arxiv_2605_13419.exists_concrete_l2_fourier_example`: concrete unshifted and shifted
  Gaussian realizations on $L^2(\mathbb{R})$ verifying `Example 3.1` and `Theorem 3.2`.

## Source correspondence

- `Sylvester_equation_in_Banach_bimodules.tex:331-369` (`Example 3.1`):
  `l2FourierMulCLM`, `l2ConvCLM`, `l2FourierMulCLM_mul_l2FourierCLM`,
  `l2FourierInvCLM_mul_l2ConvCLM_of_sineOrthogonal`, `l2FourierInvCLM_mul_l2ConvCLM_of_even`,
  `zero_mem_spectrum_l2FourierMulCLM`, `fourierMatrixSqrt`, `fourierMatrixSqrt_nonprimary`,
  `fourierMatrixSqrt_mem_similarSquareRoots`, `evenFourierInvMatrixSqrt`,
  `evenFourierInvMatrixSqrt_mem_similarSquareRoots`, `gaussianKernel_fourier_example`,
  `shiftedGaussian_fourier_example`, `exists_concrete_l2_fourier_example`.

## Formalization Notes

- In `Example 3.1`, for $h \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ we have $\widehat{h} \in
  L^2(\mathbb{R}) \cap L^\infty(\mathbb{R})$, which forces $0 \in \sigma(\mu_{\widehat{h}})$
  (`zero_mem_spectrum_l2FourierMulCLM`); hence $\sigma(\mu_{\widehat{h}}) \not\subset \mathbb{H}_r$
  for the unshifted operators, while shifting by any $\lambda > \|h\|_{L^1}$ places both
  $\sigma(\mu_{\widehat{h}} + \lambda I)$ and $\sigma(C_h + \lambda I)$ inside $\mathbb{H}_r$
  and preserves all intertwining and square-root identities (`shiftedGaussian_fourier_example`).
-/

public section

namespace Papers.arxiv_2605_13419

open MeasureTheory SchwartzMap
open scoped Convolution ContDiff FourierTransform NNReal RealInnerProductSpace RightActions

/-- The complex Hilbert space $L^2(\mathbb{R})$ with respect to Lebesgue measure. -/
@[nolint defsWithUnderscore]
abbrev L2Real : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : Measure ℝ)

private instance instIsScalarTowerOppositeCLM :
    IsScalarTower ℂ (L2Real →L[ℂ] L2Real)ᵐᵒᵖ (L2Real →L[ℂ] L2Real) where
  smul_assoc c b x :=
    ContinuousLinearMap.ext fun f ↦ by simp [ContinuousLinearMap.mul_def]

/-- The unitary Fourier transform $\mathcal{F} \in \mathcal{B}(L^2(\mathbb{R}))$. -/
@[nolint defsWithUnderscore]
noncomputable def l2FourierCLM : L2Real →L[ℂ] L2Real :=
  (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- The inverse unitary Fourier transform $\mathcal{F}^{-1} \in \mathcal{B}(L^2(\mathbb{R}))$. -/
@[nolint defsWithUnderscore]
noncomputable def l2FourierInvCLM : L2Real →L[ℂ] L2Real :=
  (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem l2FourierCLM_mul_inv : l2FourierCLM * l2FourierInvCLM = 1 :=
  ContinuousLinearMap.ext fun f ↦ (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply f

@[simp]
theorem l2FourierInvCLM_mul_self : l2FourierInvCLM * l2FourierCLM = 1 :=
  ContinuousLinearMap.ext fun f ↦ (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply f

/-- The Fourier transform as a unit in the Banach algebra $\mathcal{B}(L^2(\mathbb{R}))$. -/
@[nolint defsWithUnderscore]
noncomputable def l2FourierUnit : (L2Real →L[ℂ] L2Real)ˣ where
  val := l2FourierCLM
  inv := l2FourierInvCLM
  val_inv := l2FourierCLM_mul_inv
  inv_val := l2FourierInvCLM_mul_self

theorem l2FourierCLM_ne_zero : l2FourierCLM ≠ 0 := by
  intro h0
  have h1 : (1 : L2Real →L[ℂ] L2Real) = 0 := by
    rw [← l2FourierCLM_mul_inv, h0, zero_mul]
  have hmem : MemLp (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ)) 2 (volume : Measure ℝ) := by
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_neg.comp (continuous_pow 2)))).aestronglyMeasurable).mpr ?_
    have hint := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    convert hint using 1
    ext x
    dsimp only [Function.comp_apply]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    ring_nf
  have hnot : Nontrivial (L2Real →L[ℂ] L2Real) := by
    have hL2 : Nontrivial L2Real := by
      refine ⟨⟨0, MemLp.toLp (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ)) hmem, ?_⟩⟩
      intro hzero
      have hae := MemLp.coeFn_toLp hmem
      have hzero_ae : ∀ᵐ x : ℝ, (Real.exp (-x ^ 2) : ℂ) = 0 := by
        filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx1 hx2
        rw [← hx1, ← hzero, hx2]
        rfl
      have hemp : {x : ℝ | ¬((Real.exp (-x ^ 2) : ℂ) = 0)} = Set.univ := by
        ext x
        simp
      have hvol : (volume : Measure ℝ) Set.univ = 0 := by
        rw [← hemp]
        exact ae_iff.mp hzero_ae
      exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _) hvol
    exact inferInstance
  exact one_ne_zero h1

section ConcreteOperators

private lemma continuous_fourier_of_integrable {h : ℝ → ℂ} (hi : Integrable h) :
    Continuous (𝓕 h) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hi

private lemma memLp_fourierMul {h : ℝ → ℂ} (hi : Integrable h) (f : L2Real) :
    MemLp (fun ξ : ℝ ↦ 𝓕 h ξ * f ξ) 2 (volume : Measure ℝ) := by
  have hcont := continuous_fourier_of_integrable hi
  have haes : AEStronglyMeasurable (fun ξ : ℝ ↦ 𝓕 h ξ * f ξ) (volume : Measure ℝ) :=
    hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have hbound : ∀ ξ : ℝ, ‖𝓕 h ξ * f ξ‖ ≤ ‖((∫ x : ℝ, ‖h x‖ : ℝ) : ℂ) * f ξ‖ := fun ξ ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm h ξ) (norm_nonneg _)
  exact ((Lp.memLp f).const_mul ((∫ x : ℝ, ‖h x‖ : ℝ) : ℂ)).mono haes
    (Filter.Eventually.of_forall hbound)

private lemma norm_toLp_fourierMul_le {h : ℝ → ℂ} (hi : Integrable h) (f : L2Real) :
    ‖(memLp_fourierMul hi f).toLp (fun ξ : ℝ ↦ 𝓕 h ξ * f ξ)‖ ≤ (∫ x : ℝ, ‖h x‖) * ‖f‖ := by
  have hC : 0 ≤ ∫ x : ℝ, ‖h x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Lp.norm_toLp, Lp.norm_def f]
  have haes : AEStronglyMeasurable (fun ξ : ℝ ↦ 𝓕 h ξ * f ξ) (volume : Measure ℝ) :=
    (continuous_fourier_of_integrable hi).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have hle : eLpNorm (fun ξ : ℝ ↦ 𝓕 h ξ * f ξ) 2 (volume : Measure ℝ) ≤
      eLpNorm ((∫ x : ℝ, ‖h x‖) • (f : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
    refine eLpNorm_mono_eNorm haes fun ξ ↦ ?_
    change ‖𝓕 h ξ * f ξ‖ₑ ≤ ‖(∫ x : ℝ, ‖h x‖) • f ξ‖ₑ
    rw [eNorm_mul, eNorm_smul, Real.eNorm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right
      ((ENNReal.ofReal_le_ofReal (Real.norm_fourier_le_integral_norm h ξ)).trans_eq'
        (by rw [← ofReal_norm]))
      zero_le
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hC] at hle
  calc
    (eLpNorm (fun ξ : ℝ ↦ 𝓕 h ξ * f ξ) 2 (volume : Measure ℝ)).toReal ≤
        (ENNReal.ofReal (∫ x : ℝ, ‖h x‖) * eLpNorm f 2 (volume : Measure ℝ)).toReal := by
      refine ENNReal.toReal_mono ?_ hle
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top
    _ = (∫ x : ℝ, ‖h x‖) * (eLpNorm f 2 (volume : Measure ℝ)).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- The concrete Fourier multiplication operator $\mu_{\widehat{h}}(f) := \widehat{h} \cdot f$
on $L^2(\mathbb{R})$ for $h \in L^1(\mathbb{R})$. -/
@[nolint defsWithUnderscore]
noncomputable def l2FourierMulCLM {h : ℝ → ℂ} (hi : Integrable h) : L2Real →L[ℂ] L2Real :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_fourierMul hi f).toLp (fun ξ : ℝ ↦ 𝓕 h ξ * f ξ)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_fourierMul hi (f + g)).coeFn_toLp,
          (memLp_fourierMul hi f).coeFn_toLp, (memLp_fourierMul hi g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((memLp_fourierMul hi f).toLp _)
            ((memLp_fourierMul hi g).toLp _)] with ξ hfg hf hg hadd1 hadd2
        simp only [Pi.add_apply] at hadd1 hadd2 ⊢
        rw [hfg, hadd1, hadd2, hf, hg, mul_add]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_fourierMul hi (c • f)).coeFn_toLp,
          (memLp_fourierMul hi f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_fourierMul hi f).toLp _)] with ξ hcf hf hsm1 hsm2
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hsm1 hsm2 ⊢
        rw [hcf, hsm1, hsm2, hf]
        ring }
    (∫ x : ℝ, ‖h x‖)
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_toLp_fourierMul_le hi f)

theorem l2FourierMulCLM_apply_ae {h : ℝ → ℂ} (hi : Integrable h) (f : L2Real) :
    ((l2FourierMulCLM hi f : L2Real) : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦ 𝓕 h ξ * f ξ :=
  (memLp_fourierMul hi f).coeFn_toLp

theorem norm_l2FourierMulCLM_le {h : ℝ → ℂ} (hi : Integrable h) :
    ‖l2FourierMulCLM hi‖ ≤ ∫ x : ℝ, ‖h x‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

private lemma lintegral_enorm_sub_left {h : ℝ → ℂ} (x : ℝ) :
    ∫⁻ t : ℝ, ‖h (x - t)‖ₑ = ∫⁻ u : ℝ, ‖h u‖ₑ := by
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left x
  simpa only [Function.comp_def] using
    hmp.lintegral_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding (fun u : ℝ ↦ ‖h u‖ₑ)

private lemma lintegral_enorm_sub_right {h : ℝ → ℂ} (t : ℝ) :
    ∫⁻ x : ℝ, ‖h (x - t)‖ₑ = ∫⁻ u : ℝ, ‖h u‖ₑ := by
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) t
  simpa only [Function.comp_def] using
    hmp.lintegral_comp_emb (MeasurableEquiv.subRight t).measurableEmbedding (fun u : ℝ ↦ ‖h u‖ₑ)

private lemma lintegral_conv_integrand_sq_le {h : ℝ → ℂ} (hi : Integrable h) (f : L2Real) :
    ∫⁻ x : ℝ, (∫⁻ t : ℝ, ‖f t‖ₑ * ‖h (x - t)‖ₑ) ^ (2 : ℝ) ≤
      (∫⁻ u : ℝ, ‖h u‖ₑ) ^ (2 : ℝ) * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) := by
  have hmeas_f : AEMeasurable (fun t : ℝ ↦ ‖f t‖ₑ) volume :=
    (Lp.aestronglyMeasurable f).eNorm
  have hmeas_h : AEStronglyMeasurable h volume := hi.aestronglyMeasurable
  have hprod_meas :
      AEMeasurable (fun p : ℝ × ℝ ↦ ‖f p.2‖ₑ ^ (2 : ℝ) * ‖h (p.1 - p.2)‖ₑ)
        (volume.prod volume) := by
    have hf2 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖f p.2‖ₑ ^ (2 : ℝ)) (volume.prod volume) :=
      (hmeas_f.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).pow_const 2
    have hh2 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖h (p.1 - p.2)‖ₑ) (volume.prod volume) :=
      (hmeas_h.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)).eNorm
    exact hf2.mul hh2
  have hcs : ∀ x : ℝ, (∫⁻ t : ℝ, ‖f t‖ₑ * ‖h (x - t)‖ₑ) ^ (2 : ℝ) ≤
      (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) * ‖h (x - t)‖ₑ) * (∫⁻ u : ℝ, ‖h u‖ₑ) := by
    intro x
    have hhx : AEMeasurable (fun t : ℝ ↦ ‖h (x - t)‖ₑ) volume :=
      (hmeas_h.comp_quasiMeasurePreserving
        ((volume : Measure ℝ).measurePreserving_sub_left x).quasiMeasurePreserving).eNorm
    have hf_sq_h : AEMeasurable (fun t : ℝ ↦ ‖f t‖ₑ ^ (2 : ℝ) * ‖h (x - t)‖ₑ) volume :=
      (hmeas_f.pow_const 2).mul hhx
    have hholder := ENNReal.lintegral_mul_norm_pow_le hf_sq_h hhx
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hrew : (fun t : ℝ ↦ (‖f t‖ₑ ^ (2 : ℝ) * ‖h (x - t)‖ₑ) ^ (1 / 2 : ℝ) *
        ‖h (x - t)‖ₑ ^ (1 / 2 : ℝ)) = fun t : ℝ ↦ ‖f t‖ₑ * ‖h (x - t)‖ₑ := by
      ext t
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
        mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    rw [hrew] at hholder
    have hsq := ENNReal.rpow_le_rpow hholder (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
      lintegral_enorm_sub_left x] at hsq
    exact hsq
  calc
    ∫⁻ x : ℝ, (∫⁻ t : ℝ, ‖f t‖ₑ * ‖h (x - t)‖ₑ) ^ (2 : ℝ) ≤
        ∫⁻ x : ℝ, (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) * ‖h (x - t)‖ₑ) * (∫⁻ u : ℝ, ‖h u‖ₑ) :=
      lintegral_mono hcs
    _ = (∫⁻ x : ℝ, ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) * ‖h (x - t)‖ₑ) * (∫⁻ u : ℝ, ‖h u‖ₑ) :=
      lintegral_mul_const'' _ (AEMeasurable.lintegral_prod_right' hprod_meas)
    _ = (∫⁻ t : ℝ, ∫⁻ x : ℝ, ‖f t‖ₑ ^ (2 : ℝ) * ‖h (x - t)‖ₑ) * (∫⁻ u : ℝ, ‖h u‖ₑ) := by
      rw [lintegral_lintegral_swap hprod_meas]
    _ = (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) * ∫⁻ x : ℝ, ‖h (x - t)‖ₑ) * (∫⁻ u : ℝ, ‖h u‖ₑ) := by
      congr 1
      refine lintegral_congr fun t ↦ ?_
      exact lintegral_const_mul'' _ (hmeas_h.comp_quasiMeasurePreserving
        (measurePreserving_sub_right (volume : Measure ℝ) t).quasiMeasurePreserving).eNorm
    _ = (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) * ∫⁻ u : ℝ, ‖h u‖ₑ) * (∫⁻ u : ℝ, ‖h u‖ₑ) := by
      congr 1
      refine lintegral_congr fun t ↦ ?_
      rw [lintegral_enorm_sub_right t]
    _ = ((∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ)) * ∫⁻ u : ℝ, ‖h u‖ₑ) * ∫⁻ u : ℝ, ‖h u‖ₑ := by
      rw [lintegral_mul_const'' _ (hmeas_f.pow_const 2)]
    _ = (∫⁻ u : ℝ, ‖h u‖ₑ) ^ (2 : ℝ) * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) := by
      rw [mul_assoc, ← sq, ← ENNReal.rpow_two, mul_comm]

private lemma ae_integrable_conv_integrand {h : ℝ → ℂ} (hi : Integrable h) (f : L2Real) :
    ∀ᵐ x : ℝ ∂volume, Integrable (fun t : ℝ ↦ f t * h (x - t)) volume := by
  have hfin : (∫⁻ x : ℝ, (∫⁻ t : ℝ, ‖f t‖ₑ * ‖h (x - t)‖ₑ) ^ (2 : ℝ)) < ⊤ := by
    refine (lintegral_conv_integrand_sq_le hi f).trans_lt ?_
    have hh1 : ∫⁻ u : ℝ, ‖h u‖ₑ < ⊤ := hi.hasFiniteIntegral
    have hf2 : ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) < ⊤ := by
      have hmem := Lp.memLp f
      have hel := hmem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hmem.aestronglyMeasurable] at hel
      simpa using (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hel
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hh1.ne) hf2
  have hmeas_int : AEMeasurable (fun x : ℝ ↦ (∫⁻ t : ℝ, ‖f t‖ₑ * ‖h (x - t)‖ₑ) ^ (2 : ℝ))
      volume := by
    have hprod : AEMeasurable (fun p : ℝ × ℝ ↦ ‖f p.2‖ₑ * ‖h (p.1 - p.2)‖ₑ)
        (volume.prod volume) :=
      ((Lp.aestronglyMeasurable f).eNorm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((hi.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume)).eNorm)
    exact hprod.lintegral_prod_right'.pow_const 2
  have hae := ae_lt_top' hmeas_int hfin.ne
  filter_upwards [hae] with x hx
  have hx1 : ∫⁻ t : ℝ, ‖f t‖ₑ * ‖h (x - t)‖ₑ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hx
    simp at hx
  refine ⟨?_, ?_⟩
  · exact (Lp.aestronglyMeasurable f).mul
      (hi.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((volume : Measure ℝ).measurePreserving_sub_left x).quasiMeasurePreserving)
  · simpa only [HasFiniteIntegral, eNorm_mul] using hx1

private lemma memLp_conv {h : ℝ → ℂ} (hi : Integrable h) (f : L2Real) :
    MemLp ((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) 2 (volume : Measure ℝ) := by
  have haes :
      AEStronglyMeasurable ((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h)
        (volume : Measure ℝ) :=
    (Lp.aestronglyMeasurable f).convolution (ContinuousLinearMap.mul ℂ ℂ) hi.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haes,
    ENNReal.toReal_ofNat]
  have hle :
      ∫⁻ x : ℝ, ‖((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ u : ℝ, ‖h u‖ₑ) ^ (2 : ℝ) * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) := by
    refine (lintegral_mono fun x ↦ ?_).trans (lintegral_conv_integrand_sq_le hi f)
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    refine lintegral_congr fun t ↦ ?_
    simp
  refine (ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_lt ?_
  have hh1 : ∫⁻ u : ℝ, ‖h u‖ₑ < ⊤ := hi.hasFiniteIntegral
  have hf2 : ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) < ⊤ := by
    have hel := (Lp.memLp f).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)] at hel
    simpa using (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hel
  have hmul_ne : (∫⁻ u : ℝ, ‖h u‖ₑ) ^ (2 : ℝ) * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hh1.ne) hf2).ne
  simpa using ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hmul_ne

private lemma norm_toLp_conv_le {h : ℝ → ℂ} (hi : Integrable h) (f : L2Real) :
    ‖(memLp_conv hi f).toLp ((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h)‖ ≤
      (∫ x : ℝ, ‖h x‖) * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def f]
  have haes_conv :
      AEStronglyMeasurable ((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h)
        (volume : Measure ℝ) :=
    (Lp.aestronglyMeasurable f).convolution (ContinuousLinearMap.mul ℂ ℂ) hi.aestronglyMeasurable
  have hle :
      eLpNorm ((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) 2 (volume : Measure ℝ) ≤
        (∫⁻ u : ℝ, ‖h u‖ₑ) * eLpNorm f 2 (volume : Measure ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haes_conv,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable f)]
    have h1 :
        ∫⁻ x : ℝ, ‖((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x‖ₑ ^ (2 : ℝ) ≤
          (∫⁻ u : ℝ, ‖h u‖ₑ) ^ (2 : ℝ) * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) := by
      refine (lintegral_mono fun x ↦ ?_).trans (lintegral_conv_integrand_sq_le hi f)
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      refine lintegral_congr fun t ↦ ?_
      simp
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2
    simpa only [ENNReal.toReal_ofNat, Nat.cast_ofNat] using h2
  have hh_eq : (∫⁻ u : ℝ, ‖h u‖ₑ).toReal = ∫ x : ℝ, ‖h x‖ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hi.norm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun u ↦ ?_
    exact (ofReal_norm (h u)).symm
  calc
    (eLpNorm ((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) 2 (volume : Measure ℝ)).toReal ≤
        ((∫⁻ u : ℝ, ‖h u‖ₑ) * eLpNorm f 2 (volume : Measure ℝ)).toReal := by
      refine ENNReal.toReal_mono ?_ hle
      exact ENNReal.mul_ne_top hi.hasFiniteIntegral.ne (Lp.memLp f).eLpNorm_ne_top
    _ = (∫ x : ℝ, ‖h x‖) * (eLpNorm f 2 (volume : Measure ℝ)).toReal := by
      rw [ENNReal.toReal_mul, hh_eq]

/-- The concrete convolution operator $C_h(f) := f * h$ on $L^2(\mathbb{R})$ for
$h \in L^1(\mathbb{R})$. -/
@[nolint defsWithUnderscore]
noncomputable def l2ConvCLM {h : ℝ → ℂ} (hi : Integrable h) : L2Real →L[ℂ] L2Real :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_conv hi f).toLp ((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_conv hi (f + g)).coeFn_toLp,
          (memLp_conv hi f).coeFn_toLp, (memLp_conv hi g).coeFn_toLp,
          Lp.coeFn_add ((memLp_conv hi f).toLp _) ((memLp_conv hi g).toLp _),
          ae_integrable_conv_integrand hi f, ae_integrable_conv_integrand hi g] with
            x hfg hf hg hadd hif hig
        simp only [Pi.add_apply] at hadd ⊢
        rw [hfg, hadd, hf, hg]
        have heq_int :
            (fun t : ℝ ↦ ((f + g : L2Real) : ℝ → ℂ) t * h (x - t)) =ᵐ[volume]
              fun t : ℝ ↦ f t * h (x - t) + g t * h (x - t) := by
          filter_upwards [Lp.coeFn_add f g] with t ht
          simp only [Pi.add_apply] at ht
          rw [ht, add_mul]
        change ∫ t : ℝ, ((f + g : L2Real) : ℝ → ℂ) t * h (x - t) =
          (∫ t : ℝ, f t * h (x - t)) + ∫ t : ℝ, g t * h (x - t)
        rw [integral_congr_ae heq_int, integral_add hif hig]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_conv hi (c • f)).coeFn_toLp,
          (memLp_conv hi f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_conv hi f).toLp _)] with x hcf hf hsm
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hsm ⊢
        rw [hcf, hsm, hf]
        have heq_int :
            (fun t : ℝ ↦ ((c • f : L2Real) : ℝ → ℂ) t * h (x - t)) =ᵐ[volume]
              fun t : ℝ ↦ c * (f t * h (x - t)) := by
          filter_upwards [Lp.coeFn_smul c f] with t ht
          simp only [Pi.smul_apply, smul_eq_mul] at ht
          rw [ht, mul_assoc]
        change ∫ t : ℝ, ((c • f : L2Real) : ℝ → ℂ) t * h (x - t) = c * ∫ t : ℝ, f t * h (x - t)
        rw [integral_congr_ae heq_int, integral_const_mul] }
    (∫ x : ℝ, ‖h x‖)
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_toLp_conv_le hi f)

theorem l2ConvCLM_apply_ae {h : ℝ → ℂ} (hi : Integrable h) (f : L2Real) :
    ((l2ConvCLM hi f : L2Real) : ℝ → ℂ) =ᵐ[volume]
      ((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) :=
  (memLp_conv hi f).coeFn_toLp

theorem norm_l2ConvCLM_le {h : ℝ → ℂ} (hi : Integrable h) :
    ‖l2ConvCLM hi‖ ≤ ∫ x : ℝ, ‖h x‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

private lemma l2Fourier_toLp_eq_of_integrable {u : ℝ → ℂ} (hui : Integrable u)
    (hu2 : MemLp u 2 (volume : Measure ℝ)) (hfu2 : MemLp (𝓕 u) 2 (volume : Measure ℝ)) :
    l2FourierCLM (hu2.toLp u) = hfu2.toLp (𝓕 u) := by
  have htd :
      ((l2FourierCLM (hu2.toLp u) : L2Real) : 𝓢'(ℝ, ℂ)) =
        ((hfu2.toLp (𝓕 u) : L2Real) : 𝓢'(ℝ, ℂ)) := by
    ext φ
    change ((𝓕 (hu2.toLp u : L2Real) : L2Real) : 𝓢'(ℝ, ℂ)) φ =
      ((hfu2.toLp (𝓕 u) : L2Real) : 𝓢'(ℝ, ℂ)) φ
    rw [← MeasureTheory.Lp.fourier_toTemperedDistribution_eq (hu2.toLp u),
      TemperedDistribution.fourier_apply, MeasureTheory.Lp.toTemperedDistribution_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    have h1 : ∫ x : ℝ, (𝓕 φ) x • (hu2.toLp u : L2Real) x =
        ∫ x : ℝ, (𝓕 φ) x * u x := by
      refine integral_congr_ae ?_
      filter_upwards [hu2.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]
    have h2 : ∫ ξ : ℝ, φ ξ • (hfu2.toLp (𝓕 u) : L2Real) ξ =
        ∫ ξ : ℝ, φ ξ * 𝓕 u ξ := by
      refine integral_congr_ae ?_
      filter_upwards [hfu2.coeFn_toLp] with ξ hξ
      rw [hξ, smul_eq_mul]
    rw [h1, h2]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (𝐞 (-⟪p.1, p.2⟫) • φ p.2) * u p.1)
        (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖u p.1‖ * ‖φ p.2‖) (volume.prod volume) :=
        hui.norm.mul_prod φ.integrable.norm
      refine hdom.mono ?_ ?_
      · have h_e : Continuous (fun p : ℝ × ℝ ↦ (𝐞 (-⟪p.1, p.2⟫) : ℂ)) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_neg.comp (continuous_fst.inner continuous_snd)))
        simp_rw [Circle.smul_def, smul_eq_mul]
        exact ((h_e.aestronglyMeasurable.mul
          (φ.continuous.aestronglyMeasurable.comp_snd)).mul
          hui.aestronglyMeasurable.comp_fst)
      · filter_upwards with ⟨x, ξ⟩
        simp only [norm_mul, Circle.norm_smul, norm_norm, mul_comm ‖φ ξ‖ ‖u x‖, le_rfl]
    calc
      ∫ x : ℝ, (𝓕 φ) x * u x =
          ∫ x : ℝ, (∫ ξ : ℝ, 𝐞 (-⟪ξ, x⟫) • φ ξ) * u x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      _ = ∫ x : ℝ, ∫ ξ : ℝ, (𝐞 (-⟪x, ξ⟫) • φ ξ) * u x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [real_inner_comm]
      _ = ∫ ξ : ℝ, ∫ x : ℝ, (𝐞 (-⟪x, ξ⟫) • φ ξ) * u x :=
        integral_integral_swap hprod_int
      _ = ∫ ξ : ℝ, φ ξ * 𝓕 u ξ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [Real.fourier_eq, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        simp only [Circle.smul_def, smul_eq_mul]
        ring
  have hker :
      MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2
        (l2FourierCLM (hu2.toLp u) - hfu2.toLp (𝓕 u)) = 0 := by
    rw [map_sub, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
      MeasureTheory.Lp.toTemperedDistributionCLM_apply, htd, sub_self]
  have hmem_ker :
      l2FourierCLM (hu2.toLp u) - hfu2.toLp (𝓕 u) ∈
        (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2).ker :=
    hker
  rw [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot] at hmem_ker
  exact sub_eq_zero.mp hmem_ker

/-- **Unitary intertwining in `Example 3.1`**: $\mu_{\widehat{h}} \mathcal{F} = \mathcal{F} C_h$
in $\mathcal{B}(L^2(\mathbb{R}))$ for any $h \in L^1(\mathbb{R})$. -/
theorem l2FourierMulCLM_mul_l2FourierCLM {h : ℝ → ℂ} (hi : Integrable h) :
    l2FourierMulCLM hi * l2FourierCLM = l2FourierCLM * l2ConvCLM hi := by
  refine ContinuousLinearMap.ext fun f ↦
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).induction_on f
      (isClosed_eq (l2FourierMulCLM hi * l2FourierCLM).continuous
        (l2FourierCLM * l2ConvCLM hi).continuous) fun g ↦ ?_
  let gL2 : L2Real := g.toLp 2 volume
  change l2FourierMulCLM hi (l2FourierCLM gL2) = l2FourierCLM (l2ConvCLM hi gL2)
  have hF_sch : l2FourierCLM gL2 = (𝓕 g).toLp 2 volume := by
    change 𝓕 gL2 = (𝓕 g).toLp 2 volume
    exact SchwartzMap.toLp_fourier_eq g
  let u : ℝ → ℂ := (g : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h
  have hui : Integrable u := g.integrable.integrable_convolution _ hi
  have hu2 : MemLp u 2 (volume : Measure ℝ) := by
    have hae : (gL2 : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h = u := by
      ext x
      refine integral_congr_ae ?_
      filter_upwards [g.coeFn_toLp 2 volume] with t ht
      rw [ht]
    rw [← hae]
    exact memLp_conv hi gL2
  have hconv_eq : l2ConvCLM hi gL2 = hu2.toLp u := by
    rw [Lp.ext_iff]
    filter_upwards [l2ConvCLM_apply_ae hi gL2, hu2.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp 2 volume] with t ht
    rw [ht]
  have hfu_eq : 𝓕 u = fun ξ : ℝ ↦ 𝓕 h ξ * 𝓕 g ξ := by
    ext ξ
    have hconv := Real.fourier_mul_convolution_eq g.integrable hi ξ
    simpa [u, mul_comm, SchwartzMap.fourier_coe] using hconv
  have hfu2 : MemLp (𝓕 u) 2 (volume : Measure ℝ) := by
    rw [hfu_eq]
    have hcont := continuous_fourier_of_integrable hi
    have haes : AEStronglyMeasurable (fun ξ : ℝ ↦ 𝓕 h ξ * ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ)
        (volume : Measure ℝ) :=
      hcont.aestronglyMeasurable.mul (𝓕 g).continuous.aestronglyMeasurable
    have hbound : ∀ ξ : ℝ, ‖𝓕 h ξ * ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ‖ ≤
        ‖((∫ x : ℝ, ‖h x‖ : ℝ) : ℂ) * ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ‖ := fun ξ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm h ξ) (norm_nonneg _)
    exact (((𝓕 g).memLp 2).const_mul ((∫ x : ℝ, ‖h x‖ : ℝ) : ℂ)).mono haes
      (Filter.Eventually.of_forall hbound)
  rw [hF_sch, hconv_eq, l2Fourier_toLp_eq_of_integrable hui hu2 hfu2, Lp.ext_iff]
  filter_upwards [l2FourierMulCLM_apply_ae hi ((𝓕 g).toLp 2 volume), hfu2.coeFn_toLp,
    (𝓕 g).coeFn_toLp 2 volume] with ξ hx1 hx2 hfg
  rw [hx1, hx2, hfu_eq, hfg]

private lemma l2FourierInv_toLp_eq_of_integrable {u : ℝ → ℂ} (hui : Integrable u)
    (hu2 : MemLp u 2 (volume : Measure ℝ)) (hfiu2 : MemLp (𝓕⁻ u) 2 (volume : Measure ℝ)) :
    l2FourierInvCLM (hu2.toLp u) = hfiu2.toLp (𝓕⁻ u) := by
  have htd :
      ((l2FourierInvCLM (hu2.toLp u) : L2Real) : 𝓢'(ℝ, ℂ)) =
        ((hfiu2.toLp (𝓕⁻ u) : L2Real) : 𝓢'(ℝ, ℂ)) := by
    ext φ
    change ((𝓕⁻ (hu2.toLp u : L2Real) : L2Real) : 𝓢'(ℝ, ℂ)) φ =
      ((hfiu2.toLp (𝓕⁻ u) : L2Real) : 𝓢'(ℝ, ℂ)) φ
    rw [← MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq (hu2.toLp u),
      TemperedDistribution.fourierInv_apply, MeasureTheory.Lp.toTemperedDistribution_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    have h1 : ∫ x : ℝ, (𝓕⁻ φ) x • (hu2.toLp u : L2Real) x =
        ∫ x : ℝ, (𝓕⁻ φ) x * u x := by
      refine integral_congr_ae ?_
      filter_upwards [hu2.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]
    have h2 : ∫ ξ : ℝ, φ ξ • (hfiu2.toLp (𝓕⁻ u) : L2Real) ξ =
        ∫ ξ : ℝ, φ ξ * 𝓕⁻ u ξ := by
      refine integral_congr_ae ?_
      filter_upwards [hfiu2.coeFn_toLp] with ξ hξ
      rw [hξ, smul_eq_mul]
    rw [h1, h2]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (𝐞 (⟪p.1, p.2⟫) • φ p.2) * u p.1)
        (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖u p.1‖ * ‖φ p.2‖) (volume.prod volume) :=
        hui.norm.mul_prod φ.integrable.norm
      refine hdom.mono ?_ ?_
      · have h_e : Continuous (fun p : ℝ × ℝ ↦ (𝐞 (⟪p.1, p.2⟫) : ℂ)) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_fst.inner continuous_snd))
        simp_rw [Circle.smul_def, smul_eq_mul]
        exact ((h_e.aestronglyMeasurable.mul
          (φ.continuous.aestronglyMeasurable.comp_snd)).mul
          hui.aestronglyMeasurable.comp_fst)
      · filter_upwards with ⟨x, ξ⟩
        simp only [norm_mul, Circle.norm_smul, norm_norm, mul_comm ‖φ ξ‖ ‖u x‖, le_rfl]
    calc
      ∫ x : ℝ, (𝓕⁻ φ) x * u x =
          ∫ x : ℝ, (∫ ξ : ℝ, 𝐞 (⟪ξ, x⟫) • φ ξ) * u x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      _ = ∫ x : ℝ, ∫ ξ : ℝ, (𝐞 (⟪x, ξ⟫) • φ ξ) * u x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [real_inner_comm]
      _ = ∫ ξ : ℝ, ∫ x : ℝ, (𝐞 (⟪x, ξ⟫) • φ ξ) * u x :=
        integral_integral_swap hprod_int
      _ = ∫ ξ : ℝ, φ ξ * 𝓕⁻ u ξ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [Real.fourierInv_eq, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        simp only [Circle.smul_def, smul_eq_mul]
        ring
  have hker :
      MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2
        (l2FourierInvCLM (hu2.toLp u) - hfiu2.toLp (𝓕⁻ u)) = 0 := by
    rw [map_sub, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
      MeasureTheory.Lp.toTemperedDistributionCLM_apply, htd, sub_self]
  have hmem_ker :
      l2FourierInvCLM (hu2.toLp u) - hfiu2.toLp (𝓕⁻ u) ∈
        (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2).ker :=
    hker
  rw [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot] at hmem_ker
  exact sub_eq_zero.mp hmem_ker

/-- **Sine-orthogonal / even kernel intertwining in `Example 3.1`**: whenever
$\mathcal{F}^{-1}(h) = \mathcal{F}(h)$ (e.g. when
$\int_{-\infty}^\infty \sin(2\pi \xi t) h(\xi)\,d\xi = 0$ for all $t$, or when $h$ is even),
we have $\mathcal{F}^{-1} C_h = \mu_{\widehat{h}} \mathcal{F}^{-1}$ in
$\mathcal{B}(L^2(\mathbb{R}))$. -/
theorem l2FourierInvCLM_mul_l2ConvCLM_of_fourierInv_eq {h : ℝ → ℂ} (hi : Integrable h)
    (heq : 𝓕⁻ h = 𝓕 h) :
    l2FourierInvCLM * l2ConvCLM hi = l2FourierMulCLM hi * l2FourierInvCLM := by
  refine ContinuousLinearMap.ext fun f ↦
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).induction_on f
      (isClosed_eq (l2FourierInvCLM * l2ConvCLM hi).continuous
        (l2FourierMulCLM hi * l2FourierInvCLM).continuous) fun g ↦ ?_
  let gL2 : L2Real := g.toLp 2 volume
  change l2FourierInvCLM (l2ConvCLM hi gL2) = l2FourierMulCLM hi (l2FourierInvCLM gL2)
  have hFi_sch : l2FourierInvCLM gL2 = (𝓕⁻ g).toLp 2 volume := by
    change 𝓕⁻ gL2 = (𝓕⁻ g).toLp 2 volume
    exact SchwartzMap.toLp_fourierInv_eq g
  let u : ℝ → ℂ := (g : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h
  have hui : Integrable u := g.integrable.integrable_convolution _ hi
  have hu2 : MemLp u 2 (volume : Measure ℝ) := by
    have hae : (gL2 : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h = u := by
      ext x
      refine integral_congr_ae ?_
      filter_upwards [g.coeFn_toLp 2 volume] with t ht
      rw [ht]
    rw [← hae]
    exact memLp_conv hi gL2
  have hconv_eq : l2ConvCLM hi gL2 = hu2.toLp u := by
    rw [Lp.ext_iff]
    filter_upwards [l2ConvCLM_apply_ae hi gL2, hu2.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp 2 volume] with t ht
    rw [ht]
  have hfiu_eq : 𝓕⁻ u = fun ξ : ℝ ↦ 𝓕 h ξ * 𝓕⁻ g ξ := by
    ext ξ
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_mul_convolution_eq g.integrable hi (-ξ),
      ← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg,
      congrFun heq ξ, SchwartzMap.fourierInv_coe, mul_comm]
  have hfiu2 : MemLp (𝓕⁻ u) 2 (volume : Measure ℝ) := by
    rw [hfiu_eq]
    have hcont := continuous_fourier_of_integrable hi
    have haes : AEStronglyMeasurable (fun ξ : ℝ ↦ 𝓕 h ξ * ((𝓕⁻ g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ)
        (volume : Measure ℝ) :=
      hcont.aestronglyMeasurable.mul (𝓕⁻ g).continuous.aestronglyMeasurable
    have hbound : ∀ ξ : ℝ, ‖𝓕 h ξ * ((𝓕⁻ g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ‖ ≤
        ‖((∫ x : ℝ, ‖h x‖ : ℝ) : ℂ) * ((𝓕⁻ g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ‖ := fun ξ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm h ξ) (norm_nonneg _)
    exact (((𝓕⁻ g).memLp 2).const_mul ((∫ x : ℝ, ‖h x‖ : ℝ) : ℂ)).mono haes
      (Filter.Eventually.of_forall hbound)
  rw [hFi_sch, hconv_eq, l2FourierInv_toLp_eq_of_integrable hui hu2 hfiu2, Lp.ext_iff]
  filter_upwards [l2FourierMulCLM_apply_ae hi ((𝓕⁻ g).toLp 2 volume), hfiu2.coeFn_toLp,
    (𝓕⁻ g).coeFn_toLp 2 volume] with ξ hx1 hx2 hfg
  rw [hx2, hx1, hfiu_eq, hfg]

/-- Sine-orthogonality criterion in `Example 3.1`: if
$\int_{-\infty}^\infty \sin(2\pi \xi t) h(\xi)\,d\xi = 0$ for all $t \in \mathbb{R}$, then
$\mathcal{F}^{-1} C_h = \mu_{\widehat{h}} \mathcal{F}^{-1}$. -/
theorem l2FourierInvCLM_mul_l2ConvCLM_of_sineOrthogonal {h : ℝ → ℂ} (hi : Integrable h)
    (hsin : ∀ t : ℝ, ∫ ξ : ℝ, (Real.sin (2 * Real.pi * ξ * t) : ℂ) * h ξ = 0) :
    l2FourierInvCLM * l2ConvCLM hi = l2FourierMulCLM hi * l2FourierInvCLM := by
  refine l2FourierInvCLM_mul_l2ConvCLM_of_fourierInv_eq hi ?_
  ext t
  rw [Real.fourierInv_eq', Real.fourier_eq']
  simp_rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm t]
  have hint_pos : Integrable (fun ξ : ℝ ↦
      Complex.exp ((↑(2 * Real.pi * (ξ * t)) : ℂ) * Complex.I) * h ξ) := by
    refine hi.mono ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint_neg : Integrable (fun ξ : ℝ ↦
      Complex.exp ((↑(-2 * Real.pi * (ξ * t)) : ℂ) * Complex.I) * h ξ) := by
    refine hi.mono ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hdiff : (∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * (ξ * t)) : ℂ) * Complex.I) * h ξ) -
      (∫ ξ : ℝ, Complex.exp ((↑(-2 * Real.pi * (ξ * t)) : ℂ) * Complex.I) * h ξ) = 0 := by
    rw [← integral_sub hint_pos hint_neg]
    have heq_fn : (fun ξ : ℝ ↦
        Complex.exp ((↑(2 * Real.pi * (ξ * t)) : ℂ) * Complex.I) * h ξ -
          Complex.exp ((↑(-2 * Real.pi * (ξ * t)) : ℂ) * Complex.I) * h ξ) =
        fun ξ : ℝ ↦ (2 * Complex.I) * ((Real.sin (2 * Real.pi * ξ * t) : ℂ) * h ξ) := by
      ext ξ
      have hexp : Complex.exp ((↑(2 * Real.pi * (ξ * t)) : ℂ) * Complex.I) -
          Complex.exp ((↑(-2 * Real.pi * (ξ * t)) : ℂ) * Complex.I) =
          2 * Complex.I * (Real.sin (2 * Real.pi * ξ * t) : ℂ) := by
        rw [show (↑(2 * Real.pi * (ξ * t)) : ℂ) * Complex.I =
            (↑(2 * Real.pi * ξ * t) : ℂ) * Complex.I by push_cast; ring,
          show (↑(-2 * Real.pi * (ξ * t)) : ℂ) * Complex.I =
            -(↑(2 * Real.pi * ξ * t) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, show -(↑(2 * Real.pi * ξ * t) : ℂ) * Complex.I =
            (-(↑(2 * Real.pi * ξ * t) : ℂ)) * Complex.I by ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
        ring
      rw [← sub_mul, hexp, mul_assoc]
    rw [heq_fn, integral_const_mul, hsin t, mul_zero]
  exact sub_eq_zero.mp hdiff

/-- Even-kernel corollary in `Example 3.1`: if $h(-x) = h(x)$ a.e., then
$\mathcal{F}^{-1} C_h = \mu_{\widehat{h}} \mathcal{F}^{-1}$. -/
theorem l2FourierInvCLM_mul_l2ConvCLM_of_even {h : ℝ → ℂ} (hi : Integrable h)
    (heven : ∀ᵐ x : ℝ ∂volume, h (-x) = h x) :
    l2FourierInvCLM * l2ConvCLM hi = l2FourierMulCLM hi * l2FourierInvCLM := by
  refine l2FourierInvCLM_mul_l2ConvCLM_of_fourierInv_eq hi ?_
  ext t
  rw [Real.fourierInv_eq_fourier_comp_neg]
  refine Real.fourier_congr_ae ?_ t
  exact heven

/-- **Spectral obstruction for unshifted $L^1 \cap L^2$ kernels**: whenever
$h \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, we have $\widehat{h} \in L^2(\mathbb{R})$, so
$0 \in \sigma_{\mathbb{C}}(\mu_{\widehat{h}})$ and consequently
$\sigma_{\mathbb{C}}(\mu_{\widehat{h}}) \not\subseteq \mathbb{H}_r$. -/
theorem zero_mem_spectrum_l2FourierMulCLM {h : ℝ → ℂ} (hi : Integrable h)
    (hm : MemLp h 2 (volume : Measure ℝ)) :
    (0 : ℂ) ∈ spectrum ℂ (l2FourierMulCLM hi) := by
  rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]
  rintro ⟨U, hU⟩
  let S : L2Real →L[ℂ] L2Real := (↑U⁻¹ : (L2Real →L[ℂ] L2Real)ˣ)
  have hST : S * l2FourierMulCLM hi = 1 := by
    rw [← hU]
    exact Units.inv_mul U
  have hbound_below : ∀ f : L2Real, ‖f‖ ≤ ‖S‖ * ‖l2FourierMulCLM hi f‖ := fun f ↦ by
    calc
      ‖f‖ = ‖(S * l2FourierMulCLM hi) f‖ := by rw [hST, one_apply_eq_self]
      _ = ‖S (l2FourierMulCLM hi f)‖ := rfl
      _ ≤ ‖S‖ * ‖l2FourierMulCLM hi f‖ := S.le_opNorm _
  have hf_l2 : MemLp (𝓕 h) 2 (volume : Measure ℝ) := by
    have hcont := continuous_fourier_of_integrable hi
    set F : L2Real := l2FourierCLM (hm.toLp h)
    have hf_ae : (𝓕 h) =ᵐ[volume] (F : ℝ → ℂ) := by
      refine ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
        ((Lp.memLp F).locallyIntegrable (by norm_num)) fun g hg_diff hg_cpt ↦ ?_
      have hg_cpt' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
      have hg_diff' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
      let φ : 𝓢(ℝ, ℂ) := hg_cpt'.toSchwartzMap hg_diff'
      have hφ_eq : ∀ x : ℝ, (φ x : ℂ) = (g x : ℂ) := fun _ ↦ rfl
      have hl : ∫ x : ℝ, g x • 𝓕 h x = ∫ x : ℝ, φ x * 𝓕 h x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hφ_eq, Complex.real_smul]
      have hr : ∫ x : ℝ, g x • (F : ℝ → ℂ) x = (F : 𝓢'(ℝ, ℂ)) φ := by
        rw [MeasureTheory.Lp.toTemperedDistribution_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hφ_eq, smul_eq_mul, Complex.real_smul]
      have hF_td : (F : 𝓢'(ℝ, ℂ)) φ = ∫ ξ : ℝ, φ ξ * 𝓕 h ξ := by
        change ((𝓕 (hm.toLp h : L2Real) : L2Real) : 𝓢'(ℝ, ℂ)) φ = _
        rw [← MeasureTheory.Lp.fourier_toTemperedDistribution_eq (hm.toLp h),
          TemperedDistribution.fourier_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
        have h1 : ∫ x : ℝ, (𝓕 φ) x • (hm.toLp h : L2Real) x =
            ∫ x : ℝ, (𝓕 φ) x * h x := by
          refine integral_congr_ae ?_
          filter_upwards [hm.coeFn_toLp] with x hx
          rw [hx, smul_eq_mul]
        rw [h1]
        have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (𝐞 (-⟪p.1, p.2⟫) • φ p.2) * h p.1)
            (volume.prod volume) := by
          have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖h p.1‖ * ‖φ p.2‖)
              (volume.prod volume) :=
            hi.norm.mul_prod φ.integrable.norm
          refine hdom.mono ?_ ?_
          · have h_e : Continuous (fun p : ℝ × ℝ ↦ (𝐞 (-⟪p.1, p.2⟫) : ℂ)) :=
              continuous_subtype_val.comp (Real.continuous_fourierChar.comp
                (continuous_neg.comp (continuous_fst.inner continuous_snd)))
            simp_rw [Circle.smul_def, smul_eq_mul]
            exact ((h_e.aestronglyMeasurable.mul
              (φ.continuous.aestronglyMeasurable.comp_snd)).mul
              hi.aestronglyMeasurable.comp_fst)
          · filter_upwards with ⟨x, ξ⟩
            simp only [norm_mul, Circle.norm_smul, norm_norm, mul_comm ‖φ ξ‖ ‖h x‖, le_rfl]
        calc
          ∫ x : ℝ, (𝓕 φ) x * h x =
              ∫ x : ℝ, (∫ ξ : ℝ, 𝐞 (-⟪ξ, x⟫) • φ ξ) * h x := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [SchwartzMap.fourier_coe, Real.fourier_eq]
          _ = ∫ x : ℝ, ∫ ξ : ℝ, (𝐞 (-⟪x, ξ⟫) • φ ξ) * h x := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [← integral_mul_const]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
            dsimp only
            rw [real_inner_comm]
          _ = ∫ ξ : ℝ, ∫ x : ℝ, (𝐞 (-⟪x, ξ⟫) • φ ξ) * h x :=
            integral_integral_swap hprod_int
          _ = ∫ ξ : ℝ, φ ξ * 𝓕 h ξ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
            dsimp only
            rw [Real.fourier_eq, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            simp only [Circle.smul_def, smul_eq_mul]
            ring
      rw [hl, hr, hF_td]
    exact (Lp.memLp F).ae_eq hf_ae.symm
  let δ : ℝ := 1 / (2 * (‖S‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  have hSδ_lt : ‖S‖ * δ < 1 := by
    have hS_nn : 0 ≤ ‖S‖ := norm_nonneg _
    have hdenom : 0 < ‖S‖ + 1 := by positivity
    calc
      ‖S‖ * δ = ‖S‖ / (2 * (‖S‖ + 1)) := by dsimp [δ]; ring
      _ < (‖S‖ + 1) / (2 * (‖S‖ + 1)) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  let δnn : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  have hδnn_ne : δnn ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj]
    exact hδ_pos.ne'
  let A : Set ℝ := {ξ : ℝ | ‖𝓕 h ξ‖ < δ}
  have hcont := continuous_fourier_of_integrable hi
  have hA_meas : MeasurableSet A :=
    (isOpen_lt hcont.norm continuous_const).measurableSet
  have hAc_lt_top : (volume : Measure ℝ) Aᶜ < ⊤ := by
    have hsub : Aᶜ ⊆ {ξ : ℝ | δnn ≤ ‖𝓕 h ξ‖₊} := by
      intro ξ hξ
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, A] at hξ
      exact hξ
    exact (measure_mono hsub).trans_lt (hf_l2.meas_ge_lt_top (by norm_num) (by norm_num) hδnn_ne)
  have h_exists_n : ∃ n : ℕ, 0 < (volume : Measure ℝ) (A ∩ Set.Icc (-(n : ℝ)) n) := by
    by_contra hnone
    push Not at hnone
    have hzero_n : ∀ n : ℕ, (volume : Measure ℝ) (A ∩ Set.Icc (-(n : ℝ)) n) = 0 :=
      fun n ↦ le_antisymm (hnone n) zero_le
    have hA_eq : A = ⋃ n : ℕ, A ∩ Set.Icc (-(n : ℝ)) n := by
      ext ξ
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · intro hξ
        obtain ⟨n, hn⟩ := exists_nat_ge |ξ|
        refine ⟨n, hξ, ?_, ?_⟩
        · linarith [neg_abs_le ξ]
        · exact (le_abs_self ξ).trans hn
      · rintro ⟨_, hξ, _⟩
        exact hξ
    have hA_zero : (volume : Measure ℝ) A = 0 := by
      rw [hA_eq]
      exact measure_iUnion_null hzero_n
    have huniv_lt : (volume : Measure ℝ) Set.univ < ⊤ := by
      calc
        (volume : Measure ℝ) Set.univ = (volume : Measure ℝ) (A ∪ Aᶜ) := by
          rw [Set.union_compl_self]
        _ ≤ (volume : Measure ℝ) A + (volume : Measure ℝ) Aᶜ := measure_union_le _ _
        _ = (volume : Measure ℝ) Aᶜ := by rw [hA_zero, zero_add]
        _ < ⊤ := hAc_lt_top
    simp at huniv_lt
  obtain ⟨n, hn_pos⟩ := h_exists_n
  let E : Set ℝ := A ∩ Set.Icc (-(n : ℝ)) n
  have hE_meas : MeasurableSet E := hA_meas.inter measurableSet_Icc
  have hE_lt_top : (volume : Measure ℝ) E < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt isCompact_Icc.measure_lt_top
  let f : L2Real := indicatorConstLp 2 hE_meas hE_lt_top.ne (1 : ℂ)
  have hf_norm_pos : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    have hE_real_pos : 0 < (volume : Measure ℝ).real E := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos hn_pos.ne' hE_lt_top.ne
    exact Real.rpow_pos_of_pos hE_real_pos _
  have hTf_le : ‖l2FourierMulCLM hi f‖ ≤ δ * ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have h_eLp : eLpNorm (l2FourierMulCLM hi f) 2 (volume : Measure ℝ) ≤
        eLpNorm (δ • (f : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
      refine eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [l2FourierMulCLM_apply_ae hi f,
        indicatorConstLp_coeFn (p := 2) (hs := hE_meas) (hμs := hE_lt_top.ne) (c := (1 : ℂ))] with
          ξ hmul hind
      change ‖((l2FourierMulCLM hi f : L2Real) : ℝ → ℂ) ξ‖ₑ ≤ ‖δ • (f : ℝ → ℂ) ξ‖ₑ
      rw [hmul, eNorm_mul, eNorm_smul, Real.eNorm_of_nonneg hδ_pos.le]
      change ‖𝓕 h ξ‖ₑ * ‖(f : ℝ → ℂ) ξ‖ₑ ≤ ENNReal.ofReal δ * ‖(f : ℝ → ℂ) ξ‖ₑ
      by_cases hξE : ξ ∈ E
      · have hξA : ‖𝓕 h ξ‖ < δ := hξE.1
        exact mul_le_mul_of_nonneg_right
          ((ENNReal.ofReal_le_ofReal hξA.le).trans_eq' (by rw [← ofReal_norm]))
          zero_le
      · have hf0 : (f : ℝ → ℂ) ξ = 0 := by
          rw [hind, Set.indicator_of_notMem hξE]
        simp [hf0]
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hδ_pos.le] at h_eLp
    calc
      (eLpNorm (l2FourierMulCLM hi f) 2 (volume : Measure ℝ)).toReal ≤
          (ENNReal.ofReal δ * eLpNorm f 2 (volume : Measure ℝ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top)
          h_eLp
      _ = δ * (eLpNorm f 2 (volume : Measure ℝ)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le]
  have hcontra : ‖f‖ ≤ (‖S‖ * δ) * ‖f‖ := by
    calc
      ‖f‖ ≤ ‖S‖ * ‖l2FourierMulCLM hi f‖ := hbound_below f
      _ ≤ ‖S‖ * (δ * ‖f‖) := mul_le_mul_of_nonneg_left hTf_le (norm_nonneg _)
      _ = (‖S‖ * δ) * ‖f‖ := (mul_assoc _ _ _).symm
  have hcontra2 : (‖S‖ * δ) * ‖f‖ < 1 * ‖f‖ :=
    mul_lt_mul_of_pos_right hSδ_lt hf_norm_pos
  linarith

end ConcreteOperators

/-- The matrix $N_{\mathcal{F}} = \begin{bmatrix} \mu_{\widehat{h}} & \mathcal{F} \\
0 & -C_h \end{bmatrix}$ from `Example 3.1`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierMatrixSqrt (mulOp convOp : L2Real →L[ℂ] L2Real) :
    BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1} (L2Real →L[ℂ] L2Real) :=
  ⟨mulOp, l2FourierCLM, PUnit.unit, -convOp⟩

/-- **Example 3.1 — Part 1**: Whenever $\mu_{\widehat{h}} \mathcal{F} = \mathcal{F} C_h$,
$N_{\mathcal{F}}$ is a nonprimary square root of $N_0^2 = \mathrm{diag}(\mu_{\widehat{h}}^2,
C_h^2)$. -/
theorem fourierMatrixSqrt_nonprimary {mulOp convOp : L2Real →L[ℂ] L2Real}
    (hintertwine : mulOp * l2FourierCLM = l2FourierCLM * convOp) :
    fourierMatrixSqrt mulOp convOp ∈ matrixSquareRoots mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (fourierMatrixSqrt mulOp convOp) := by
  refine ⟨?_, ?_⟩
  · refine BimoduleMatrix.ext ?_ ?_ rfl ?_
    · simp [fourierMatrixSqrt, sq]
    · simp only [fourierMatrixSqrt, sqDiagMatrix_a12, sq, BimoduleMatrix.mul_a12, smul_eq_mul,
        op_smul_eq_mul, MulOpposite.op_neg, neg_smul, hintertwine, add_neg_cancel]
    · simp only [fourierMatrixSqrt, sqDiagMatrix_a22, sq]
      exact neg_mul_neg convOp convOp
  · rintro ⟨_, _, _, _, hdiag⟩
    exact l2FourierCLM_ne_zero (congrArg BimoduleMatrix.a12 hdiag)

/-- **Example 3.1 — Part 2**: When $\sigma(\mu_{\widehat{h}}) \cup \sigma(C_h) \subset \mathbb{H}_r$
and $\mu_{\widehat{h}} \mathcal{F} = \mathcal{F} C_h$, the similarity matrices
$U_\pm = \begin{bmatrix} \mathrm{id} & \pm\overline{\mathcal{F}} \\ 0 & \mathrm{id} \end{bmatrix}$
with $\overline{\mathcal{F}} = \int_0^\infty e^{-t\mu_{\widehat{h}}} \mathcal{F} e^{-t C_h}\,dt$
conjugate $N_0^-$ to $N_{\mathcal{F}}$, placing $N_{\mathcal{F}} \in (\sqrt{N_0^2})^\sim_-$. -/
theorem fourierMatrixSqrt_mem_similarSquareRoots {mulOp convOp : L2Real →L[ℂ] L2Real}
    (hmul_spec : spectrum ℂ mulOp ⊆ openRightHalfPlane)
    (hconv_spec : spectrum ℂ convOp ⊆ openRightHalfPlane)
    (hintertwine : mulOp * l2FourierCLM = l2FourierCLM * convOp) :
    fourierMatrixSqrt mulOp convOp ∈
      similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp := by
  set fbar := regularSylvesterIntegral mulOp convOp l2FourierCLM
  have hfbar : mulOp • fbar + fbar <• convOp = l2FourierCLM :=
    regularSylvesterIntegral_spec hmul_spec hconv_spec l2FourierCLM
  let U : (BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
      (L2Real →L[ℂ] L2Real))ˣ :=
    BimoduleMatrix.unitOfDiagUnits 1 fbar PUnit.unit 1
  have hconj :
      (↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
        (L2Real →L[ℂ] L2Real)) * negDiagMatrix mulOp convOp *
        (U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) = fourierMatrixSqrt mulOp convOp := by
    refine BimoduleMatrix.ext ?_ ?_ rfl ?_
    · simp [U, fourierMatrixSqrt]
    · simp only [U, BimoduleMatrix.unitOfDiagUnits_val_a12,
        BimoduleMatrix.unitOfDiagUnits_val_a22, BimoduleMatrix.unitOfDiagUnits_inv_val_a11,
        BimoduleMatrix.unitOfDiagUnits_inv_val_a12, negDiagMatrix_a11, negDiagMatrix_a12,
        negDiagMatrix_a22, fourierMatrixSqrt, BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12,
        inv_one, Units.val_one, one_mul, one_smul,
        MulOpposite.op_one, MulOpposite.op_neg, neg_smul, smul_neg, neg_neg, zero_add]
      exact hfbar
    · simp [U, fourierMatrixSqrt]
  refine ⟨(fourierMatrixSqrt_nonprimary hintertwine).1, U⁻¹, ?_⟩
  simp [hconj]

/-- The second matrix
$N_{\mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h} =
\begin{bmatrix} \mu_{\widehat{h}} & \mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h \\
0 & -C_h \end{bmatrix}$ from `Example 3.1` in the even / sine-orthogonal case. -/
@[nolint defsWithUnderscore]
noncomputable def evenFourierInvMatrixSqrt (mulOp convOp : L2Real →L[ℂ] L2Real) :
    BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1} (L2Real →L[ℂ] L2Real) :=
  ⟨mulOp, mulOp * l2FourierInvCLM + l2FourierInvCLM * convOp, PUnit.unit, -convOp⟩

/-- **Example 3.1 — Part 3 (even / sine-orthogonal kernel)**: When
$\mathcal{F}^{-1} C_h = \mu_{\widehat{h}} \mathcal{F}^{-1}$ and $C_h \neq 0$, the matrix
$N_{\mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h}$ is a nonprimary square root of
$N_0^2$, is conjugated from $N_0^-$ by $\begin{bmatrix} \mathrm{id} & \mathcal{F}^{-1} \\
0 & \mathrm{id} \end{bmatrix}$, and $\begin{bmatrix} \mathrm{id} & \mathcal{F} \\
0 & \mathrm{id} \end{bmatrix} \in \mathcal{M}_0$ commutes with $N_0^+$. -/
theorem evenFourierInvMatrixSqrt_mem_similarSquareRoots {mulOp convOp : L2Real →L[ℂ] L2Real}
    (hconv_ne : convOp ≠ 0)
    (hintertwine : mulOp * l2FourierCLM = l2FourierCLM * convOp)
    (heven : l2FourierInvCLM * convOp = mulOp * l2FourierInvCLM) :
    evenFourierInvMatrixSqrt mulOp convOp ∈
        similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (evenFourierInvMatrixSqrt mulOp convOp) ∧
      Commute (⟨1, l2FourierCLM, PUnit.unit, 1⟩ :
        BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1} (L2Real →L[ℂ] L2Real))
        (posDiagMatrix mulOp convOp) := by
  let U : (BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
      (L2Real →L[ℂ] L2Real))ˣ :=
    BimoduleMatrix.unitOfDiagUnits 1 l2FourierInvCLM PUnit.unit 1
  have hconj :
      (↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
        (L2Real →L[ℂ] L2Real)) * negDiagMatrix mulOp convOp *
        (U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) = evenFourierInvMatrixSqrt mulOp convOp := by
    refine BimoduleMatrix.ext ?_ ?_ rfl ?_
    · simp [U, evenFourierInvMatrixSqrt]
    · simp only [U, BimoduleMatrix.unitOfDiagUnits_val_a12,
        BimoduleMatrix.unitOfDiagUnits_val_a22, BimoduleMatrix.unitOfDiagUnits_inv_val_a11,
        BimoduleMatrix.unitOfDiagUnits_inv_val_a12, negDiagMatrix_a11, negDiagMatrix_a12,
        negDiagMatrix_a22, evenFourierInvMatrixSqrt, BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12,
        inv_one, Units.val_one, one_mul, one_smul,
        MulOpposite.op_one, MulOpposite.op_neg, neg_smul, smul_neg, neg_neg, zero_add,
        smul_eq_mul, op_smul_eq_mul]
    · simp [U, evenFourierInvMatrixSqrt]
  have hsq : (evenFourierInvMatrixSqrt mulOp convOp) ^ 2 = sqDiagMatrix mulOp convOp := by
    rw [← hconj]
    calc
      ((↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) * negDiagMatrix mulOp convOp *
          (U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
            (L2Real →L[ℂ] L2Real))) ^ 2 =
        (↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) *
        (negDiagMatrix mulOp convOp *
          ((U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
              (L2Real →L[ℂ] L2Real)) *
            (↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
              (L2Real →L[ℂ] L2Real))) *
          negDiagMatrix mulOp convOp) *
        (U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) := by
        simp only [sq, mul_assoc]
      _ = (↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) *
        (negDiagMatrix mulOp convOp * negDiagMatrix mulOp convOp) *
        (U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) := by
        rw [Units.mul_inv, mul_one]
      _ = sqDiagMatrix mulOp convOp := by
        have hnsq : negDiagMatrix (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp *
            negDiagMatrix mulOp convOp = sqDiagMatrix mulOp convOp := by
          simpa [sq] using
            negDiagMatrix_sq (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp
        rw [hnsq]
        refine BimoduleMatrix.ext ?_ ?_ rfl ?_
        · simp [U]
        · simp only [U, BimoduleMatrix.unitOfDiagUnits_val_a12,
            BimoduleMatrix.unitOfDiagUnits_val_a22,
            BimoduleMatrix.unitOfDiagUnits_inv_val_a11,
            BimoduleMatrix.unitOfDiagUnits_inv_val_a12, sqDiagMatrix_a11, sqDiagMatrix_a12,
            sqDiagMatrix_a22, BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12,
            inv_one, Units.val_one, one_mul, one_smul, MulOpposite.op_one,
            zero_add, smul_eq_mul, op_smul_eq_mul]
          have hsq_inter : mulOp ^ 2 * l2FourierInvCLM = l2FourierInvCLM * convOp ^ 2 := by
            calc
              mulOp ^ 2 * l2FourierInvCLM = mulOp * (mulOp * l2FourierInvCLM) := by
                rw [sq, mul_assoc]
              _ = mulOp * (l2FourierInvCLM * convOp) := by rw [← heven]
              _ = (mulOp * l2FourierInvCLM) * convOp := (mul_assoc _ _ _).symm
              _ = (l2FourierInvCLM * convOp) * convOp := by rw [← heven]
              _ = l2FourierInvCLM * convOp ^ 2 := by rw [sq, mul_assoc]
          rw [hsq_inter]
          exact add_neg_cancel _
        · simp [U]
  refine ⟨⟨hsq, U⁻¹, by simp [hconj]⟩, ?_, ?_⟩
  · rintro ⟨_, _, _, _, hdiag⟩
    have hoff : mulOp * l2FourierInvCLM + l2FourierInvCLM * convOp = 0 :=
      congrArg BimoduleMatrix.a12 hdiag
    rw [← heven, ← two_smul ℂ] at hoff
    have hprod0 : l2FourierInvCLM * convOp = 0 :=
      (smul_eq_zero.mp hoff).resolve_left (by norm_num)
    have hconv0 : convOp = 0 := by
      calc
        convOp = (l2FourierCLM * l2FourierInvCLM) * convOp := by
          rw [l2FourierCLM_mul_inv, one_mul]
        _ = l2FourierCLM * (l2FourierInvCLM * convOp) := mul_assoc _ _ _
        _ = 0 := by rw [hprod0, mul_zero]
    exact hconv_ne hconv0
  · refine BimoduleMatrix.ext ?_ ?_ rfl ?_
    · simp
    · simp only [posDiagMatrix_a11, posDiagMatrix_a12, posDiagMatrix_a22,
        BimoduleMatrix.mul_a12, one_smul, MulOpposite.op_one,
        smul_eq_mul, op_smul_eq_mul, mul_zero, zero_add, add_zero]
      exact hintertwine.symm
    · simp

section GaussianRealization

/-- The even $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ Gaussian kernel
$h(x) = e^{-\pi x^2}$, satisfying $\widehat{h} = h$ and $\|h\|_{L^1} = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianKernel (x : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)

theorem gaussianKernel_integrable : Integrable gaussianKernel := by
  have hb : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  change Integrable (fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) volume
  exact integrable_cexp_neg_mul_sq hb

theorem gaussianKernel_memLp : MemLp gaussianKernel 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm
    gaussianKernel_integrable.aestronglyMeasurable).mpr ?_
  have hint := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 2 * Real.pi)
  convert hint using 1
  ext x
  have hre : (-(Real.pi : ℂ) * (x : ℂ) ^ 2).re = -Real.pi * x ^ 2 := by
    norm_cast
  rw [gaussianKernel, Complex.norm_exp, hre, ← Real.exp_nat_mul]
  ring_nf

theorem gaussianKernel_integral_norm : ∫ x : ℝ, ‖gaussianKernel x‖ = 1 := by
  have heq : (fun x : ℝ ↦ ‖gaussianKernel x‖) = fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) := by
    ext x
    have hre : (-(Real.pi : ℂ) * (x : ℂ) ^ 2).re = -Real.pi * x ^ 2 := by
      norm_cast
    rw [gaussianKernel, Complex.norm_exp, hre]
  rw [heq, integral_gaussian Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one]

theorem gaussianKernel_even : ∀ x : ℝ, gaussianKernel (-x) = gaussianKernel x := by
  intro x
  simp [gaussianKernel]

theorem fourier_gaussianKernel : 𝓕 gaussianKernel = gaussianKernel := by
  have hb : (0 : ℝ) < (1 : ℂ).re := by norm_num
  have h := fourier_gaussian_pi hb
  ext t
  change (𝓕 (fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) t) = gaussianKernel t
  simpa [gaussianKernel] using congrFun h t

theorem l2ConvCLM_gaussianKernel_ne_zero :
    l2ConvCLM gaussianKernel_integrable ≠ 0 := by
  intro h0
  have hinter :
      l2FourierMulCLM gaussianKernel_integrable * l2FourierCLM =
        l2FourierCLM * l2ConvCLM gaussianKernel_integrable :=
    l2FourierMulCLM_mul_l2FourierCLM gaussianKernel_integrable
  rw [h0, mul_zero] at hinter
  have hmul0 : l2FourierMulCLM gaussianKernel_integrable = 0 := by
    calc
      l2FourierMulCLM gaussianKernel_integrable =
          (l2FourierMulCLM gaussianKernel_integrable * l2FourierCLM) * l2FourierInvCLM := by
        rw [mul_assoc, l2FourierCLM_mul_inv, mul_one]
      _ = 0 := by rw [hinter, zero_mul]
  let f : L2Real := gaussianKernel_memLp.toLp gaussianKernel
  have hf_zero : l2FourierMulCLM gaussianKernel_integrable f = 0 := by
    rw [hmul0, zero_apply]
  have hae_zero : ∀ᵐ x : ℝ ∂volume, gaussianKernel x * gaussianKernel x = 0 := by
    filter_upwards [l2FourierMulCLM_apply_ae gaussianKernel_integrable f,
      gaussianKernel_memLp.coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx1 hx2 hx3
    have hfx0 : ((l2FourierMulCLM gaussianKernel_integrable f : L2Real) : ℝ → ℂ) x = 0 := by
      rw [hf_zero, hx3]
      rfl
    rw [hx1, fourier_gaussianKernel, hx2] at hfx0
    exact hfx0
  have hemp : {x : ℝ | ¬(gaussianKernel x * gaussianKernel x = 0)} = Set.univ := by
    ext x
    simp [gaussianKernel, Complex.exp_ne_zero]
  have hvol : (volume : Measure ℝ) Set.univ = 0 := by
    rw [← hemp]
    exact ae_iff.mp hae_zero
  exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _) hvol

/-- **Concrete unshifted Gaussian realization of `Example 3.1`**: for $h(x) = e^{-\pi x^2}$,
the concrete operators $\mu_{\widehat{h}}$ and $C_h$ on $L^2(\mathbb{R})$ satisfy the
unitary intertwining $\mu_{\widehat{h}} \mathcal{F} = \mathcal{F} C_h$ and even-kernel
intertwining $\mathcal{F}^{-1} C_h = \mu_{\widehat{h}} \mathcal{F}^{-1}$, produce both
nonprimary square roots $N_{\mathcal{F}}$ and
$N_{\mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h}$, while $0 \in
\sigma(\mu_{\widehat{h}})$ (so $\sigma(\mu_{\widehat{h}}) \not\subseteq \mathbb{H}_r$). -/
theorem gaussianKernel_fourier_example :
    let hi := gaussianKernel_integrable
    let mulOp := l2FourierMulCLM hi
    let convOp := l2ConvCLM hi
    mulOp * l2FourierCLM = l2FourierCLM * convOp ∧
      l2FourierInvCLM * convOp = mulOp * l2FourierInvCLM ∧
      fourierMatrixSqrt mulOp convOp ∈ matrixSquareRoots mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (fourierMatrixSqrt mulOp convOp) ∧
      evenFourierInvMatrixSqrt mulOp convOp ∈
        similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (evenFourierInvMatrixSqrt mulOp convOp) ∧
      (0 : ℂ) ∈ spectrum ℂ mulOp ∧
      ¬(spectrum ℂ mulOp ⊆ openRightHalfPlane) := by
  intro hi mulOp convOp
  have hinter := l2FourierMulCLM_mul_l2FourierCLM hi
  have heven := l2FourierInvCLM_mul_l2ConvCLM_of_even hi
    (Filter.Eventually.of_forall gaussianKernel_even)
  have hpart1 := fourierMatrixSqrt_nonprimary hinter
  obtain ⟨hmem2, hnp2, _⟩ :=
    evenFourierInvMatrixSqrt_mem_similarSquareRoots l2ConvCLM_gaussianKernel_ne_zero hinter heven
  have h0 : (0 : ℂ) ∈ spectrum ℂ mulOp :=
    zero_mem_spectrum_l2FourierMulCLM hi gaussianKernel_memLp
  refine ⟨hinter, heven, hpart1.1, hpart1.2, hmem2, hnp2, h0, ?_⟩
  intro hsub
  have hr := hsub h0
  rw [mem_openRightHalfPlane_iff, Complex.zero_re] at hr
  exact lt_irrefl _ hr

private lemma norm_l2Real_clm_one : ‖(1 : L2Real →L[ℂ] L2Real)‖ = 1 := by
  have hnt : Nontrivial L2Real := by
    refine ⟨⟨0, gaussianKernel_memLp.toLp gaussianKernel, ?_⟩⟩
    intro hzero
    have hae_zero : ∀ᵐ x : ℝ ∂volume, gaussianKernel x = 0 := by
      filter_upwards [gaussianKernel_memLp.coeFn_toLp,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx1 hx2
      rw [← hx1, ← hzero, hx2]
      rfl
    have hemp : {x : ℝ | ¬(gaussianKernel x = 0)} = Set.univ := by
      ext x
      simp [gaussianKernel, Complex.exp_ne_zero]
    have hvol : (volume : Measure ℝ) Set.univ = 0 := by
      rw [← hemp]
      exact ae_iff.mp hae_zero
    exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _) hvol
  exact ContinuousLinearMap.norm_id

private lemma spectrum_add_two_mem_iff (T : L2Real →L[ℂ] L2Real) (z : ℂ) :
    z ∈ spectrum ℂ (T + (2 : ℂ) • 1) ↔ (z - 2) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff, spectrum.mem_iff]
  have halg :
      algebraMap ℂ (L2Real →L[ℂ] L2Real) z - (T + (2 : ℂ) • 1) =
        algebraMap ℂ (L2Real →L[ℂ] L2Real) (z - 2) - T := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  rw [halg]

private lemma spectrum_add_two_subset_openRightHalfPlane {T : L2Real →L[ℂ] L2Real}
    (hT : ‖T‖ ≤ 1) :
    spectrum ℂ (T + (2 : ℂ) • 1) ⊆ openRightHalfPlane := by
  intro z hz
  rw [spectrum_add_two_mem_iff] at hz
  have hnorm : ‖z - 2‖ ≤ 1 := by
    have hle := (spectrum.norm_le_norm_mul_of_mem hz).trans_eq
      (by rw [norm_l2Real_clm_one, mul_one])
    exact hle.trans hT
  have hre_ge : -1 ≤ (z - 2).re := by
    calc
      (-1 : ℝ) ≤ -‖z - 2‖ := by linarith
      _ ≤ -|(z - 2).re| := by linarith [Complex.abs_re_le_norm (z - 2)]
      _ ≤ (z - 2).re := neg_abs_le _
  rw [mem_openRightHalfPlane_iff]
  have hsub_re : (z - 2).re = z.re - 2 := by simp
  linarith

/-- **Shifted concrete Gaussian realization of `Example 3.1` and `Theorem 3.2`**: shifting the
concrete Gaussian operators by $2I$ yields $\mu_{\widehat{h}} + 2I$ and $C_h + 2I$ on
$L^2(\mathbb{R})$ with $2 \in \sigma(\mu_{\widehat{h}} + 2I) \cap \sigma(C_h + 2I)$,
$\sigma(\mu_{\widehat{h}} + 2I) \cup \sigma(C_h + 2I) \subset \mathbb{H}_r$, and both
nonprimary square roots $N_{\mathcal{F}}$ and
$N_{\mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h}$ in $(\sqrt{N_0^2})^\sim_-$. -/
theorem shiftedGaussian_fourier_example :
    let hi := gaussianKernel_integrable
    let mulOp := l2FourierMulCLM hi + (2 : ℂ) • (1 : L2Real →L[ℂ] L2Real)
    let convOp := l2ConvCLM hi + (2 : ℂ) • (1 : L2Real →L[ℂ] L2Real)
    (2 : ℂ) ∈ spectrum ℂ mulOp ∩ spectrum ℂ convOp ∧
      spectrum ℂ mulOp ⊆ openRightHalfPlane ∧
      spectrum ℂ convOp ⊆ openRightHalfPlane ∧
      mulOp * l2FourierCLM = l2FourierCLM * convOp ∧
      l2FourierInvCLM * convOp = mulOp * l2FourierInvCLM ∧
      convOp ≠ 0 ∧
      fourierMatrixSqrt mulOp convOp ∈
        similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (fourierMatrixSqrt mulOp convOp) ∧
      evenFourierInvMatrixSqrt mulOp convOp ∈
        similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (evenFourierInvMatrixSqrt mulOp convOp) := by
  intro hi mulOp convOp
  have hmul_norm : ‖l2FourierMulCLM hi‖ ≤ 1 :=
    (norm_l2FourierMulCLM_le hi).trans_eq gaussianKernel_integral_norm
  have hconv_norm : ‖l2ConvCLM hi‖ ≤ 1 :=
    (norm_l2ConvCLM_le hi).trans_eq gaussianKernel_integral_norm
  have hmul_rhp : spectrum ℂ mulOp ⊆ openRightHalfPlane :=
    spectrum_add_two_subset_openRightHalfPlane hmul_norm
  have hconv_rhp : spectrum ℂ convOp ⊆ openRightHalfPlane :=
    spectrum_add_two_subset_openRightHalfPlane hconv_norm
  have h0_mul : (0 : ℂ) ∈ spectrum ℂ (l2FourierMulCLM hi) :=
    zero_mem_spectrum_l2FourierMulCLM hi gaussianKernel_memLp
  have h2_mul : (2 : ℂ) ∈ spectrum ℂ mulOp := by
    rw [spectrum_add_two_mem_iff]
    simpa using h0_mul
  have h0_conv : (0 : ℂ) ∈ spectrum ℂ (l2ConvCLM hi) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff]
    intro hu
    apply (spectrum.mem_iff.mp h0_mul)
    rw [Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff]
    have hconj : l2FourierMulCLM hi = l2FourierCLM * l2ConvCLM hi * l2FourierInvCLM := by
      calc
        l2FourierMulCLM hi = (l2FourierMulCLM hi * l2FourierCLM) * l2FourierInvCLM := by
          rw [mul_assoc, l2FourierCLM_mul_inv, mul_one]
        _ = l2FourierCLM * l2ConvCLM hi * l2FourierInvCLM := by
          rw [l2FourierMulCLM_mul_l2FourierCLM hi]
    rw [hconj]
    exact (l2FourierUnit.isUnit.mul hu).mul l2FourierUnit⁻¹.isUnit
  have h2_conv : (2 : ℂ) ∈ spectrum ℂ convOp := by
    rw [spectrum_add_two_mem_iff]
    simpa using h0_conv
  have hinter : mulOp * l2FourierCLM = l2FourierCLM * convOp := by
    dsimp [mulOp, convOp]
    rw [add_mul, mul_add, l2FourierMulCLM_mul_l2FourierCLM hi,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have heven : l2FourierInvCLM * convOp = mulOp * l2FourierInvCLM := by
    dsimp [mulOp, convOp]
    rw [mul_add, add_mul,
      l2FourierInvCLM_mul_l2ConvCLM_of_even hi (Filter.Eventually.of_forall gaussianKernel_even),
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hconv_ne : convOp ≠ 0 := by
    intro h0
    have h2 : (2 : ℂ) ∈ spectrum ℂ (0 : L2Real →L[ℂ] L2Real) := h0 ▸ h2_conv
    rw [spectrum.mem_iff, sub_zero] at h2
    have hunit2 : IsUnit (algebraMap ℂ (L2Real →L[ℂ] L2Real) 2) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map _
    exact h2 hunit2
  have hmem1 := fourierMatrixSqrt_mem_similarSquareRoots hmul_rhp hconv_rhp hinter
  have hnp1 := (fourierMatrixSqrt_nonprimary hinter).2
  obtain ⟨hmem2, hnp2, _⟩ := evenFourierInvMatrixSqrt_mem_similarSquareRoots hconv_ne hinter heven
  exact ⟨⟨h2_mul, h2_conv⟩, hmul_rhp, hconv_rhp, hinter, heven, hconv_ne, hmem1, hnp1, hmem2, hnp2⟩

end GaussianRealization

/-- Concrete non-degenerate realization of `Example 3.1` and `Theorem 3.2` on
$\mathcal{B}(L^2(\mathbb{R}))$: taking `mulOp = μ_{F(h)} + 2 I` and `convOp = C_h + 2 I` for
the Gaussian kernel $h(x) = e^{-\pi x^2}$, all spectral and intertwining hypotheses hold
simultaneously and produce explicit nonprimary square roots. -/
theorem exists_concrete_l2_fourier_example :
    ∃ (mulOp convOp : L2Real →L[ℂ] L2Real),
      (spectrum ℂ mulOp ∩ spectrum ℂ convOp).Nonempty ∧
      spectrum ℂ mulOp ⊆ openRightHalfPlane ∧
      spectrum ℂ convOp ⊆ openRightHalfPlane ∧
      fourierMatrixSqrt mulOp convOp ∈
        similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (fourierMatrixSqrt mulOp convOp) ∧
      evenFourierInvMatrixSqrt mulOp convOp ∈
        similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (evenFourierInvMatrixSqrt mulOp convOp) := by
  obtain ⟨hinter, hmul_rhp, hconv_rhp, _, _, _, hmem1, hnp1, hmem2, hnp2⟩ :=
    shiftedGaussian_fourier_example
  exact ⟨_, _, ⟨(2 : ℂ), hinter⟩, hmul_rhp, hconv_rhp, hmem1, hnp1, hmem2, hnp2⟩

end Papers.arxiv_2605_13419
