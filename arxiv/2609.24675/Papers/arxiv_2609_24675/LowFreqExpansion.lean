module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_24675.FourierKernel
public import Papers.arxiv_2609_24675.MidpointAndMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Low-Frequency Characteristic-Function Expansion and Proposition 1

This module formalizes the law of the midpoint block log-likelihood ratio sum $L_{m,\ell}$, the
smoothed Fourier error density $\mathcal{E}_{m,\ell}(t)$, the complex block moment generating
function $M_m(s)$, the uniform expansion of $M_m(s)$ and $\log M_m(s)$ on the vertical strip
$1/4 \le \mathrm{Re}(s) \le 3/4$, and the low-frequency $O(m^{-1})$ integral bound
(Proposition 1) from Zhang, Zhou, and Li (`arXiv:2609.24675v2`).

## Main declarations

* `llrSumLaw`, `integral_laplaceKernel_llrSumLaw`: the distribution of $L_{m,\ell}$ under
  $H_m^{\otimes \ell}$ and its Laplace-kernel expectation identity.
* `fourierErrDensity`, `integrable_fourierErrDensity`, `integrableOn_fourierErrDensity_band`,
  `abs_integral_laplaceKernel_llrSumLaw_conv_sub_le_charFun`: the smoothed Fourier error density
  $\mathcal{E}_{m,\ell}(t)$ and smoothed Fourier comparison bound.
* `momentGenBlock`, `momentGenBlock_half`, `charFun_llrSumLaw`: the complex moment generating
  function $M_m(s) = \mathbb{E}_{Q_0^{\otimes m}}[(1 + B_m)^s]$, its specialization to the
  Bhattacharyya coefficient $\rho_m$ at $s = 1/2$, and the characteristic function formula
  $\varphi_{L_{m,\ell}}(t) = (M_m(1/2 + it) / M_m(1/2))^\ell$.
* `momentGenBlock_expansion`, `log_momentGenBlock_expansion`: uniform $O((1 + \|s\|)^4 / m^2)$
  expansions of $M_m(s)$ and $\log M_m(s)$ via `taylor_integral_remainder` and
  `Complex.norm_log_one_add_sub_self_le`.
* `proposition1_lowFreq_bound`: the low-frequency bound
  $\int_{|t| \le d\sqrt{\log m}} \mathcal{E}_{m,\ell}(t)\,dt \le C_1 / m$.

## Source correspondence

`latex_0920.tex` (`arXiv:2609.24675v2`):
* Section III.D: `fourierErrDensity`.
* Appendix B: `momentGenBlock`,
  `log_momentGenBlock_expansion` (Lemma 2), and `proposition1_lowFreq_bound` (Proposition 1).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2609_24675

/-! ### Law of $L_{m,\ell}$ and smoothed Fourier error density -/

section LawAndFourierDensity

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

private lemma measurable_llrBlock [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) :
    Measurable (llrBlock C m hm) :=
  measurable_of_countable (llrBlock C m hm)

private lemma measurable_llrSum [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) :
    Measurable (llrSum C m l hm) := by
  change Measurable fun z : Fin l → Fin m → Z ↦ ∑ i : Fin l, llrBlock C m hm (z i)
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_llrBlock C m hm).comp (measurable_pi_apply i)

/-- Probability distribution of $L_{m,\ell}$ on $\mathbb{R}$ induced by pushing forward
$H_m^{\otimes \ell}$ along `llrSum C m l hm`. -/
noncomputable def llrSumLaw [MeasurableSpace Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) : Measure ℝ :=
  (constProdPMF (midpointBlockPMF C m hm) l).toMeasure.map (llrSum C m l hm)

/-- Definitional unfolding of `llrSumLaw`. -/
theorem llrSumLaw_def [MeasurableSpace Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) :
    llrSumLaw C m l hm =
      (constProdPMF (midpointBlockPMF C m hm) l).toMeasure.map (llrSum C m l hm) :=
  rfl

/-- `llrSumLaw C m l hm` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureLLRSumLaw [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) :
    IsProbabilityMeasure (llrSumLaw C m l hm) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_llrSum C m l hm).aemeasurable).mpr
    inferInstance

/-- Expectation of the Laplace smoothing kernel under `llrSumLaw C m l hm`. -/
theorem integral_laplaceKernel_llrSumLaw [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) :
    ∫ x : ℝ, laplaceKernel x ∂(llrSumLaw C m l hm) =
      ∑ z : Fin l → Fin m → Z,
        (constProdPMF (midpointBlockPMF C m hm) l z).toReal *
          Real.exp (-|llrSum C m l hm z| / 2) := by
  rw [llrSumLaw_def, integral_map (measurable_llrSum C m l hm).aemeasurable
    continuous_laplaceKernel.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_eq_mul, Measure.real,
    PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z), laplaceKernel_def]

/-- Smoothed Fourier error density
$\mathcal{E}_{m,\ell}(t) = \frac{e^{-t^2/(2m)}}{t^2 + 1/4}
\|\varphi_{L_{m,\ell}}(t) - e^{-\ell \chi_2(Q_1 \Vert Q_0) t^2 / (2m)}\|$. -/
noncomputable def fourierErrDensity [MeasurableSpace Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) (t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4) *
    ‖MeasureTheory.charFun (llrSumLaw C m l hm) t -
      Complex.exp (-((l : ℝ) * C.chiSqWarden * t ^ 2 / (2 * (m : ℝ))))‖

/-- Definitional unfolding of `fourierErrDensity`. -/
theorem fourierErrDensity_def [MeasurableSpace Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) (t : ℝ) :
    fourierErrDensity C m l hm t =
      Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4) *
        ‖MeasureTheory.charFun (llrSumLaw C m l hm) t -
          Complex.exp (-((l : ℝ) * C.chiSqWarden * t ^ 2 / (2 * (m : ℝ))))‖ :=
  rfl

/-- `fourierErrDensity C m l hm t` is nonnegative everywhere. -/
theorem fourierErrDensity_nonneg [MeasurableSpace Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) (t : ℝ) :
    0 ≤ fourierErrDensity C m l hm t := by
  rw [fourierErrDensity_def]
  positivity

/-- `fourierErrDensity C m l hm` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_fourierErrDensity [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) :
    Continuous (fourierErrDensity C m l hm) := by
  have hcf_cont : Continuous (MeasureTheory.charFun (llrSumLaw C m l hm)) := by
    have heq : MeasureTheory.charFun (llrSumLaw C m l hm) = fun t : ℝ ↦
        ∑ z : Fin l → Fin m → Z,
          (constProdPMF (midpointBlockPMF C m hm) l).toMeasure.real {z} •
            Complex.exp ((t : ℂ) * (llrSum C m l hm z : ℂ) * Complex.I) := by
      ext t
      rw [charFun_apply_real, llrSumLaw_def,
        integral_map (measurable_llrSum C m l hm).aemeasurable (by fun_prop),
        integral_fintype Integrable.of_finite]
    rw [heq]
    fun_prop
  change Continuous fun t : ℝ ↦
    Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4) *
      ‖MeasureTheory.charFun (llrSumLaw C m l hm) t -
        Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖
  refine Continuous.mul ?_ (Continuous.norm (hcf_cont.sub ?_))
  · refine Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by positivity
  · exact Complex.continuous_exp.comp (by fun_prop)

/-- `fourierErrDensity C m l hm` is measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_fourierErrDensity [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) :
    Measurable (fourierErrDensity C m l hm) :=
  (continuous_fourierErrDensity C m l hm).measurable

/-- `fourierErrDensity C m l hm` is integrable on $\mathbb{R}$. -/
theorem integrable_fourierErrDensity [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) :
    Integrable (fourierErrDensity C m l hm) := by
  refine (integrable_inv_sq_add_quarter.const_mul 2).mono'
    (measurable_fourierErrDensity C m l hm).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (fourierErrDensity_nonneg C m l hm t), fourierErrDensity_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexp_le : Real.exp (-t ^ 2 / (2 * (m : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hden_pos : 0 < t ^ 2 + 1 / 4 := by positivity
  have hcf1 : ‖MeasureTheory.charFun (llrSumLaw C m l hm) t‖ ≤ 1 := norm_charFun_le_one t
  have hcf2 : ‖Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ ≤ 1 := by
    have hrew : -(((l : ℝ) : ℂ) * (C.chiSqWarden : ℂ) * (t : ℂ) ^ 2 / (2 * ((m : ℝ) : ℂ))) =
        ((-((l : ℝ) * C.chiSqWarden * t ^ 2 / (2 * (m : ℝ))) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hrew, Complex.norm_exp_ofReal, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg l)
      C.chiSqWarden_pos.le) (sq_nonneg t)) (by positivity))
  have hdiff :
      ‖MeasureTheory.charFun (llrSumLaw C m l hm) t -
          Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith)
  calc
    Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4) *
        ‖MeasureTheory.charFun (llrSumLaw C m l hm) t -
          Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖
        ≤ (1 / (t ^ 2 + 1 / 4)) * 2 := by
          gcongr
    _ = 2 * (1 / (t ^ 2 + 1 / 4)) := by ring

/-- `fourierErrDensity C m l hm` is integrable on any measurable or arbitrary set `S : Set ℝ`. -/
theorem integrableOn_fourierErrDensity_band [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) (S : Set ℝ) :
    IntegrableOn (fourierErrDensity C m l hm) S :=
  (integrable_fourierErrDensity C m l hm).integrableOn

/-- Smoothed Fourier comparison bound for `llrSumLaw C m l hm` against any centered Gaussian
with variance `(v : ℝ) = l * χ₂(Q₁ ‖ Q₀) / m` and smoothing variance `(u : ℝ) = 1 / m`. -/
theorem abs_integral_laplaceKernel_llrSumLaw_conv_sub_le_charFun_of_eq
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (C : BinaryCovertDMC Y Z)
    (m l : ℕ) (hm : 0 < m) {v u : ℝ≥0}
    (hv : (v : ℝ) = (l : ℝ) * C.chiSqWarden / (m : ℝ)) (hu : (u : ℝ) = 1 / (m : ℝ)) :
    |∫ x : ℝ, laplaceKernel x ∂((llrSumLaw C m l hm) ∗ ProbabilityTheory.gaussianReal 0 u) -
        ∫ x : ℝ, laplaceKernel x
          ∂((ProbabilityTheory.gaussianReal 0 v) ∗ ProbabilityTheory.gaussianReal 0 u)| ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ, fourierErrDensity C m l hm t := by
  have h := abs_integral_laplaceKernel_conv_gaussianReal_sub_le_charFun
    (llrSumLaw C m l hm) (ProbabilityTheory.gaussianReal 0 v) u
  refine h.trans_eq ?_
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [charFun_gaussianReal_zero, fourierErrDensity_def]
  have hexp_real : -((u : ℝ) * t ^ 2 / 2) = -t ^ 2 / (2 * (m : ℝ)) := by
    rw [hu]
    ring
  have hexp_cplx : -((v : ℝ) * (t : ℂ) ^ 2 / 2) =
      -(((l : ℝ) : ℂ) * (C.chiSqWarden : ℂ) * (t : ℂ) ^ 2 / (2 * ((m : ℝ) : ℂ))) := by
    have hv' : ((v : ℝ) : ℂ) = ((l : ℝ) : ℂ) * (C.chiSqWarden : ℂ) / ((m : ℝ) : ℂ) := by
      rw [hv]
      push_cast
      rfl
    rw [hv']
    ring
  rw [hexp_real, hexp_cplx]

/-- Specialized smoothed Fourier comparison bound for `llrSumLaw C m l hm` against
$\mathcal{N}(0, \ell \chi_2(Q_1 \Vert Q_0) / m)$ with $\mathcal{N}(0, 1/m)$ smoothing. -/
theorem abs_integral_laplaceKernel_llrSumLaw_conv_sub_le_charFun
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (C : BinaryCovertDMC Y Z)
    (m l : ℕ) (hm : 0 < m) :
    |∫ x : ℝ, laplaceKernel x
          ∂((llrSumLaw C m l hm) ∗ ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0))) -
        ∫ x : ℝ, laplaceKernel x
          ∂((ProbabilityTheory.gaussianReal 0
              ⟨(l : ℝ) * C.chiSqWarden / (m : ℝ), by have := C.chiSqWarden_pos; positivity⟩) ∗
            ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0)))| ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ, fourierErrDensity C m l hm t :=
  abs_integral_laplaceKernel_llrSumLaw_conv_sub_le_charFun_of_eq C m l hm rfl (by
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast])

end LawAndFourierDensity

/-! ### Complex moment generating function $M_m(s)$ and characteristic function formula -/

section MomentGenBlock

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- Complex one-block moment generating function
$M_m(s) = \mathbb{E}_{Q_0^{\otimes m}}[(1 + B_m)^s]$ (with $0^s = 0$ when $s \ne 0$). -/
noncomputable def momentGenBlock (C : BinaryCovertDMC Y Z) (m : ℕ) (s : ℂ) : ℂ :=
  ∑ z : Fin m → Z,
    ((constProdPMF C.Q₀ m z).toReal : ℂ) * (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s)

/-- Definitional unfolding of `momentGenBlock`. -/
theorem momentGenBlock_def (C : BinaryCovertDMC Y Z) (m : ℕ) (s : ℂ) :
    momentGenBlock C m s =
      ∑ z : Fin m → Z,
        ((constProdPMF C.Q₀ m z).toReal : ℂ) * (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s) :=
  rfl

/-- At $s = 1/2$, `momentGenBlock C m (1 / 2)` equals the Bhattacharyya coefficient $\rho_m$. -/
theorem momentGenBlock_half (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) :
    momentGenBlock C m (1 / 2) = (bhattacharyyaBlock C m hm : ℂ) := by
  rw [momentGenBlock_def, bhattacharyyaBlock_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : constProdPMF C.Q₀ m z = 0
  · simp [hz]
  · have hQ_pos : 0 < (constProdPMF C.Q₀ m z).toReal :=
      ENNReal.toReal_pos hz ((constProdPMF C.Q₀ m).apply_ne_top z)
    have hnonneg : 0 ≤ 1 + blockRatioMean C m z := one_add_blockRatioMean_nonneg C m z
    have hsqrt_cpow : (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
        (Real.sqrt (1 + blockRatioMean C m z) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hnonneg]
      push_cast
      rfl
    rw [hsqrt_cpow, ← Complex.ofReal_mul]
    congr 1
    rw [toReal_ppmBlockPMF_eq_mul_one_add C hm hz,
      show (constProdPMF C.Q₀ m z).toReal * (1 + blockRatioMean C m z) *
          (constProdPMF C.Q₀ m z).toReal =
        (constProdPMF C.Q₀ m z).toReal ^ 2 * (1 + blockRatioMean C m z) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ_pos.le]

/-- Product-moment formula for the characteristic function of $L_{m,\ell}$:
$\varphi_{L_{m,\ell}}(t) = (M_m(1/2 + it) / M_m(1/2))^\ell$. -/
theorem charFun_llrSumLaw [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) (t : ℝ) :
    MeasureTheory.charFun (llrSumLaw C m l hm) t =
      (momentGenBlock C m (1 / 2 + Complex.I * t) / momentGenBlock C m (1 / 2)) ^ l := by
  have hρ_pos : 0 < bhattacharyyaBlock C m hm := bhattacharyyaBlock_pos C m hm
  have hs_ne : (1 / 2 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  rw [charFun_apply_real, llrSumLaw_def, integral_map (measurable_llrSum C m l hm).aemeasurable
    (by fun_prop), integral_fintype Integrable.of_finite]
  have hsum_eq :
      (∑ z : Fin l → Fin m → Z,
          (constProdPMF (midpointBlockPMF C m hm) l).toMeasure.real {z} •
            Complex.exp ((t : ℂ) * (llrSum C m l hm z : ℂ) * Complex.I)) =
        ∑ z : Fin l → Fin m → Z, ∏ i : Fin l,
          ((midpointBlockPMF C m hm (z i)).toReal : ℂ) *
            Complex.exp ((t : ℂ) * (llrBlock C m hm (z i) : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z),
      constProdPMF_def, toReal_prodPMF_apply, Complex.real_smul, Complex.ofReal_prod, llrSum_def]
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
  rw [hsum_eq, ← Fintype.prod_sum fun (_ : Fin l) (w : Fin m → Z) ↦
    ((midpointBlockPMF C m hm w).toReal : ℂ) *
      Complex.exp ((t : ℂ) * (llrBlock C m hm w : ℂ) * Complex.I),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [momentGenBlock_half C m hm, eq_div_iff (Complex.ofReal_ne_zero.mpr hρ_pos.ne'),
    Finset.sum_mul, momentGenBlock_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hQ : constProdPMF C.Q₀ m w = 0
  · have hH : midpointBlockPMF C m hm w = 0 :=
      (midpointBlockPMF_eq_zero_iff C m hm w).mpr (Or.inr hQ)
    simp [hQ, hH]
  · have hnonneg : 0 ≤ 1 + blockRatioMean C m w := one_add_blockRatioMean_nonneg C m w
    rcases eq_or_lt_of_le hnonneg with hu0 | hu_pos
    · have hP_real : (ppmBlockPMF C.Q₀ C.Q₁ m hm w).toReal = 0 := by
        rw [toReal_ppmBlockPMF_eq_mul_one_add C hm hQ, ← hu0, mul_zero]
      have hP : ppmBlockPMF C.Q₀ C.Q₁ m hm w = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hP_real).resolve_right
          ((ppmBlockPMF C.Q₀ C.Q₁ m hm).apply_ne_top w)
      have hH : midpointBlockPMF C m hm w = 0 :=
        (midpointBlockPMF_eq_zero_iff C m hm w).mpr (Or.inl hP)
      rw [hH, ← hu0, Complex.ofReal_zero, Complex.zero_cpow hs_ne]
      simp
    · set u : ℝ := 1 + blockRatioMean C m w
      have hu_ne : ((u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hH_real : (midpointBlockPMF C m hm w).toReal * bhattacharyyaBlock C m hm =
          (constProdPMF C.Q₀ m w).toReal * Real.sqrt u := by
        rw [toReal_midpointBlockPMF_eq C m hm w, toReal_ppmBlockPMF_div_constProdPMF C hm hQ,
          mul_right_comm, div_mul_cancel₀ _ hρ_pos.ne', mul_comm]
      have hllr : llrBlock C m hm w = Real.log u := by
        rw [llrBlock_def, toReal_ppmBlockPMF_div_constProdPMF C hm hQ]
      have hcpow : ((u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
          (Real.sqrt u : ℂ) * Complex.exp ((t : ℂ) * (Real.log u : ℂ) * Complex.I) := by
        rw [Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log hu_pos.le, mul_add,
          Complex.exp_add]
        congr 1
        · have h12 : ((Real.log u : ℂ) * (1 / 2 : ℂ)) = ((Real.log u / 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [h12, ← Complex.ofReal_exp, ← Real.log_sqrt hu_pos.le,
            Real.exp_log (Real.sqrt_pos.mpr hu_pos)]
        · congr 1
          ring
      rw [hllr, hcpow, ← mul_assoc, mul_assoc (((midpointBlockPMF C m hm w).toReal : ℂ)),
        mul_comm (Complex.exp _), ← mul_assoc, ← Complex.ofReal_mul, hH_real]
      push_cast
      ring

end MomentGenBlock

/-! ### Taylor expansion of $M_m(s)$ and complex Lemma 2 -/

section ComplexLemma2

private noncomputable def powOneAdd (a : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (a * (Real.log (1 + t) : ℂ))

private lemma powOneAdd_zero (a : ℂ) : powOneAdd a 0 = 1 := by
  simp [powOneAdd]

private lemma powOneAdd_eq_cpow {t : ℝ} (ht : 0 < 1 + t) (a : ℂ) :
    powOneAdd a t = ((1 + t : ℝ) : ℂ) ^ a := by
  have hne : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [powOneAdd, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log ht.le, mul_comm]

private lemma contDiffOn_powOneAdd (a : ℂ) :
    ContDiffOn ℝ ⊤ (powOneAdd a) (Ioi (-1 : ℝ)) := by
  have h1 : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ Real.log (1 + t)) (Ioi (-1 : ℝ)) :=
    (by fun_prop : ContDiff ℝ ⊤ (fun t : ℝ ↦ 1 + t)).contDiffOn.log fun t ht ↦ by
      linarith [mem_Ioi.mp ht]
  have h2 : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ (Real.log (1 + t) : ℂ)) (Ioi (-1 : ℝ)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn h1
  have h3 : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ a * (Real.log (1 + t) : ℂ)) (Ioi (-1 : ℝ)) :=
    contDiffOn_const.mul h2
  exact Complex.contDiff_exp.comp_contDiffOn h3

private lemma hasDerivAt_powOneAdd (a : ℂ) {t : ℝ} (ht : t ∈ Ioi (-1 : ℝ)) :
    HasDerivAt (powOneAdd a) (a * powOneAdd (a - 1) t) t := by
  have ht_pos : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t :=
    (((hasDerivAt_id' t).const_add 1).log ht_pos.ne').congr_deriv (by ring)
  have hmul : HasDerivAt (fun u : ℝ ↦ a * (Real.log (1 + u) : ℂ))
      (a * ((1 / (1 + t) : ℝ) : ℂ)) t :=
    hlog.ofReal_comp.const_mul a
  refine hmul.cexp.congr_deriv ?_
  have hexp_inv : ((1 / (1 + t) : ℝ) : ℂ) = Complex.exp (-(Real.log (1 + t) : ℂ)) := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log ht_pos]
    push_cast
    ring
  rw [powOneAdd, hexp_inv]
  calc
    Complex.exp (a * (Real.log (1 + t) : ℂ)) * (a * Complex.exp (-(Real.log (1 + t) : ℂ)))
        = a * (Complex.exp (a * (Real.log (1 + t) : ℂ)) *
            Complex.exp (-(Real.log (1 + t) : ℂ))) := by ring
    _ = a * Complex.exp (a * (Real.log (1 + t) : ℂ) + -(Real.log (1 + t) : ℂ)) := by
          rw [← Complex.exp_add]
    _ = a * Complex.exp ((a - 1) * (Real.log (1 + t) : ℂ)) := by
          congr 2; ring

private lemma iteratedDeriv_powOneAdd :
    ∀ (k : ℕ) (a : ℂ) {t : ℝ}, t ∈ Ioi (-1 : ℝ) →
      iteratedDeriv k (powOneAdd a) t =
        (∏ j ∈ Finset.range k, (a - (j : ℂ))) * powOneAdd (a - (k : ℂ)) t
  | 0, a, t, _ => by simp
  | k + 1, a, t, ht => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (powOneAdd a) =ᶠ[𝓝 t]
        fun u ↦ (∏ j ∈ Finset.range k, (a - (j : ℂ))) * powOneAdd (a - (k : ℂ)) u := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      exact iteratedDeriv_powOneAdd k a hu
    have hderiv := ((hasDerivAt_powOneAdd (a - (k : ℂ)) ht).const_mul
      (∏ j ∈ Finset.range k, (a - (j : ℂ)))).congr_of_eventuallyEq hev
    rw [hderiv.deriv, Finset.prod_range_succ]
    push_cast
    ring

private lemma uIcc_zero_subset_Icc {x : ℝ} (hx : |x| ≤ 1 / 2) :
    uIcc 0 x ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
  have hx_le := abs_le.mp hx
  intro t ht
  rw [mem_uIcc] at ht
  rcases ht with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> constructor <;> linarith

private lemma uIcc_zero_subset_Ioi {x : ℝ} (hx : |x| ≤ 1 / 2) :
    uIcc 0 x ⊆ Ioi (-1 : ℝ) := fun t ht ↦ by
  have ht_mem := uIcc_zero_subset_Icc hx ht
  exact mem_Ioi.mpr (by linarith [ht_mem.1])

private lemma norm_iteratedDeriv_four_powOneAdd_le {s : ℂ} (hs1 : 1 / 4 ≤ s.re)
    (hs2 : s.re ≤ 3 / 4) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖iteratedDeriv 4 (powOneAdd s) t‖ ≤ 96 * (1 + ‖s‖) ^ 4 := by
  have ht_mem : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith [(abs_le.mp ht).1])
  have ht_pos : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
  have ht_ge : (1 / 2 : ℝ) ≤ 1 + t := by linarith [(abs_le.mp ht).1]
  rw [iteratedDeriv_powOneAdd 4 s ht_mem]
  have hprod : ∏ j ∈ Finset.range 4, (s - (j : ℂ)) = s * (s - 1) * (s - 2) * (s - 3) := by
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl]
    repeat rw [Finset.prod_range_succ]
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, Nat.cast_one]
    ring
  have hpoly_norm : ‖∏ j ∈ Finset.range 4, (s - (j : ℂ))‖ ≤ 6 * (1 + ‖s‖) ^ 4 := by
    rw [hprod, norm_mul, norm_mul, norm_mul]
    have h0 : ‖s‖ ≤ 1 + ‖s‖ := by linarith
    have h1 : ‖s - 1‖ ≤ 1 + ‖s‖ := (norm_sub_le s 1).trans (by simp; linarith)
    have h2 : ‖s - 2‖ ≤ 2 * (1 + ‖s‖) := (norm_sub_le s 2).trans (by
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith [norm_nonneg s])
    have h3 : ‖s - 3‖ ≤ 3 * (1 + ‖s‖) := (norm_sub_le s 3).trans (by
      have : ‖(3 : ℂ)‖ = 3 := by norm_num
      linarith [norm_nonneg s])
    calc
      ‖s‖ * ‖s - 1‖ * ‖s - 2‖ * ‖s - 3‖
          ≤ (1 + ‖s‖) * (1 + ‖s‖) * (2 * (1 + ‖s‖)) * (3 * (1 + ‖s‖)) := by gcongr
      _ = 6 * (1 + ‖s‖) ^ 4 := by ring
  have hpow_norm : ‖powOneAdd (s - (4 : ℕ)) t‖ ≤ 16 := by
    rw [powOneAdd, Complex.norm_exp]
    have hre : ((s - ((4 : ℕ) : ℂ)) * (Real.log (1 + t) : ℂ)).re =
        (s.re - 4) * Real.log (1 + t) := by
      simp [Complex.mul_re]
    rw [hre, mul_comm, ← Real.rpow_def_of_pos ht_pos]
    calc
      (1 + t) ^ (s.re - 4)
          ≤ (1 / 2 : ℝ) ^ (s.re - 4) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) ht_ge (by linarith)
      _ ≤ (1 / 2 : ℝ) ^ (-4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = 16 := by norm_num
  rw [norm_mul]
  calc
    ‖∏ j ∈ Finset.range 4, (s - (j : ℂ))‖ * ‖powOneAdd (s - (4 : ℕ)) t‖
        ≤ (6 * (1 + ‖s‖) ^ 4) * 16 := by gcongr
    _ = 96 * (1 + ‖s‖) ^ 4 := by ring

private lemma taylor_powOneAdd_cubic_bound {s : ℂ} (hs1 : 1 / 4 ≤ s.re) (hs2 : s.re ≤ 3 / 4)
    {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ‖((1 + x : ℝ) : ℂ) ^ s -
        (1 + s * (x : ℂ) + s * (s - 1) / 2 * (x : ℂ) ^ 2 +
          s * (s - 1) * (s - 2) / 6 * (x : ℂ) ^ 3)‖ ≤
      16 * (1 + ‖s‖) ^ 4 * x ^ 4 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hx_pos : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hsub : uIcc 0 x ⊆ Ioi (-1 : ℝ) := uIcc_zero_subset_Ioi hx
  have hu : UniqueDiffOn ℝ (uIcc 0 x) := uniqueDiffOn_uIcc hx0.symm
  have hcd : ContDiffOn ℝ (3 + 1 : ℕ) (powOneAdd s) (uIcc 0 x) :=
    ((contDiffOn_powOneAdd s).of_le le_top).mono hsub
  have hrem := taylor_integral_remainder hcd
  have hderiv_at_zero : ∀ k : ℕ,
      iteratedDerivWithin k (powOneAdd s) (uIcc 0 x) 0 =
        ∏ j ∈ Finset.range k, (s - (j : ℂ)) := fun k ↦ by
    have h0_mem : (0 : ℝ) ∈ uIcc 0 x := left_mem_uIcc
    have hca : ContDiffAt ℝ k (powOneAdd s) 0 :=
      ((contDiffOn_powOneAdd s).of_le le_top).contDiffAt (isOpen_Ioi.mem_nhds (hsub h0_mem))
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hca h0_mem,
      iteratedDeriv_powOneAdd k s (hsub h0_mem), powOneAdd_zero, mul_one]
  have htay : taylorWithinEval (powOneAdd s) 3 (uIcc 0 x) 0 x =
      1 + s * (x : ℂ) + s * (s - 1) / 2 * (x : ℂ) ^ 2 +
        s * (s - 1) * (s - 2) / 6 * (x : ℂ) ^ 3 := by
    rw [taylor_within_apply, show (3 + 1 : ℕ) = 1 + 1 + 1 + 1 from rfl]
    repeat rw [Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_zero, hderiv_at_zero,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
    have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h3f]
    simp only [Complex.real_smul, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
    push_cast
    ring
  rw [← powOneAdd_eq_cpow hx_pos s, ← htay, hrem]
  have hbound : ∀ t ∈ uIoc 0 x,
      ‖((x - t) ^ 3 / (Nat.factorial 3 : ℝ)) •
          iteratedDerivWithin 4 (powOneAdd s) (uIcc 0 x) t‖ ≤
        16 * (1 + ‖s‖) ^ 4 * |x| ^ 3 := by
    intro t ht
    have ht_icc : t ∈ uIcc 0 x := uIoc_subset_uIcc ht
    have ht_mem := uIcc_zero_subset_Icc hx ht_icc
    have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
    have hxt_abs : |x - t| ≤ |x| := by
      rw [mem_uIcc] at ht_icc
      rcases ht_icc with ⟨h0t, htx⟩ | ⟨hxt, ht0⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr htx), abs_of_nonneg (h0t.trans htx)]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hxt), abs_of_nonpos (hxt.trans ht0)]
        linarith
    have hca : ContDiffAt ℝ 4 (powOneAdd s) t :=
      ((contDiffOn_powOneAdd s).of_le le_top).contDiffAt (isOpen_Ioi.mem_nhds (hsub ht_icc))
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hca ht_icc, norm_smul, Real.norm_eq_abs,
      abs_div, abs_pow, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial],
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h4 := norm_iteratedDeriv_four_powOneAdd_le hs1 hs2 ht_abs
    calc
      (|x - t| ^ 3 / 6) * ‖iteratedDeriv 4 (powOneAdd s) t‖
          ≤ (|x| ^ 3 / 6) * (96 * (1 + ‖s‖) ^ 4) := by gcongr
      _ = 16 * (1 + ‖s‖) ^ 4 * |x| ^ 3 := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  refine hint.trans_eq ?_
  have hx4 : |x| ^ 4 = x ^ 4 := by
    calc
      |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  rw [sub_zero]
  calc
    16 * (1 + ‖s‖) ^ 4 * |x| ^ 3 * |x|
        = 16 * (1 + ‖s‖) ^ 4 * |x| ^ 4 := by ring
    _ = 16 * (1 + ‖s‖) ^ 4 * x ^ 4 := by rw [hx4]

private lemma sum_out_constProdPMF_le_hoeffding {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {m : ℕ} (hm : 0 < m) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin m → Z ↦ 1 / 2 < |blockRatioMean C m z|),
        (constProdPMF C.Q₀ m z).toReal ≤
      2 * Real.exp (-(m : ℝ) / (2 * (aMax C - aMin C) ^ 2)) := by
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  let S_out : Finset (Fin m → Z) := Finset.univ.filter fun z ↦ 1 / 2 < |blockRatioMean C m z|
  have hmeas :
      (constProdPMF C.Q₀ m).toMeasure.real {z : Fin m → Z | 1 / 2 < |blockRatioMean C m z|} =
        ∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun z _ ↦
      ne_top_of_le_ne_top ((constProdPMF C.Q₀ m).apply_ne_top z) (Set.indicator_le_self _ _ z)]
    simp_rw [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    rw [← Finset.sum_filter]
    rfl
  rw [← hmeas]
  exact blockRatioMean_abs_gt_half_le C hm

private lemma exp_neg_div_le_inv_sq {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : 0 < m) :
    Real.exp (-(m : ℝ) / σ) ≤ 2 * σ ^ 2 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set u : ℝ := (m : ℝ) / σ
  have hu_nn : 0 ≤ u := div_nonneg hm_pos.le hσ.le
  have hu2_le_exp : u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hexp_neg : Real.exp (-u) ≤ 2 / u ^ 2 := by
    rw [Real.exp_neg, ← one_div]
    have hu_pos : 0 < u := div_pos hm_pos hσ
    simpa only [one_div, inv_div] using inv_anti₀ (by positivity) hu2_le_exp
  calc
    Real.exp (-(m : ℝ) / σ) = Real.exp (-u) := by congr 1; ring
    _ ≤ 2 / u ^ 2 := hexp_neg
    _ = 2 * σ ^ 2 / (m : ℝ) ^ 2 := by dsimp only [u]; field_simp [hm_pos.ne', hσ.ne']

/-- Uniform $O((1 + \|s\|)^4 / m^2)$ expansion of $M_m(s)$ on the strip
$1/4 \le \mathrm{Re}(s) \le 3/4$, valid for all $m \ge 1$. -/
theorem momentGenBlock_expansion {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) :
    ∃ K₆ : ℝ, 0 < K₆ ∧
      ∀ (m : ℕ) (_hm : 0 < m) (s : ℂ), 1 / 4 ≤ s.re → s.re ≤ 3 / 4 →
        ‖momentGenBlock C m s - (1 + (C.chiSqWarden / (2 * m) : ℂ) * s * (s - 1))‖ ≤
          K₆ * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by
  classical
  let μ₃ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 3
  let μ₄ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4
  let σ : ℝ := 2 * (aMax C - aMin C) ^ 2
  have hσ_pos : 0 < σ := by
    have hwidth : 0 < aMax C - aMin C := sub_pos.mpr (aMin_lt_aMax C)
    positivity
  let a : ℝ := aBound C
  have ha_nn : 0 ≤ a := le_trans (abs_nonneg _) (le_max_left _ _)
  let Bout : ℝ := 2 + 2 * a + a ^ 2 + a ^ 3
  have hBout_pos : 0 < Bout := by positivity
  let K₆ : ℝ := |μ₃| / 3 + 16 * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) +
    4 * Bout * σ ^ 2
  have hK₆_pos : 0 < K₆ := by positivity
  refine ⟨K₆, hK₆_pos, fun m hm s hs1 hs2 ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs1
    norm_num at hs1
  let T₃ : ℝ → ℂ := fun x ↦
    1 + s * (x : ℂ) + s * (s - 1) / 2 * (x : ℂ) ^ 2 +
      s * (s - 1) * (s - 2) / 6 * (x : ℂ) ^ 3
  have hT₃_sum :
      ∑ z : Fin m → Z, ((constProdPMF C.Q₀ m z).toReal : ℂ) * T₃ (blockRatioMean C m z) =
        1 + (C.chiSqWarden / (2 * m) : ℂ) * s * (s - 1) +
          s * (s - 1) * (s - 2) / 6 * ((μ₃ / (m : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hpt : ∀ z : Fin m → Z,
        ((constProdPMF C.Q₀ m z).toReal : ℂ) * T₃ (blockRatioMean C m z) =
          ((constProdPMF C.Q₀ m z).toReal : ℂ) +
            s * (((constProdPMF C.Q₀ m z).toReal * blockRatioMean C m z : ℝ) : ℂ) +
            (s * (s - 1) / 2) *
              (((constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 2 : ℝ) : ℂ) +
            (s * (s - 1) * (s - 2) / 6) *
              (((constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 3 : ℝ) : ℂ) := by
      intro z
      dsimp only [T₃]
      push_cast
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
      (constProdPMF C.Q₀ m).sum_toReal_eq_one, sum_constProdPMF_blockRatioMean C m,
      sum_constProdPMF_blockRatioMean_sq C hm, sum_constProdPMF_blockRatioMean_cube C hm]
    push_cast
    dsimp only [μ₃]
    push_cast
    ring
  let S_in : Finset (Fin m → Z) := Finset.univ.filter fun z ↦ |blockRatioMean C m z| ≤ 1 / 2
  let S_out : Finset (Fin m → Z) := Finset.univ.filter fun z ↦ 1 / 2 < |blockRatioMean C m z|
  have hsplit :
      momentGenBlock C m s - (1 + (C.chiSqWarden / (2 * m) : ℂ) * s * (s - 1)) =
        (∑ z ∈ S_in, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
            (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z))) +
        (∑ z ∈ S_out, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
            (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z))) +
        s * (s - 1) * (s - 2) / 6 * ((μ₃ / (m : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hdiff : momentGenBlock C m s -
          (∑ z : Fin m → Z, ((constProdPMF C.Q₀ m z).toReal : ℂ) * T₃ (blockRatioMean C m z)) =
        ∑ z : Fin m → Z, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
          (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z)) := by
      rw [momentGenBlock_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    have hpart : (∑ z : Fin m → Z, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
            (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z))) =
          (∑ z ∈ S_in, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
              (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z))) +
          (∑ z ∈ S_out, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
              (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z ↦ |blockRatioMean C m z| ≤ 1 / 2)]
      congr 2; ext z; simp [S_out]
    rw [← hpart, ← hdiff, hT₃_sum]
    ring
  have hpoly3 : ‖s * (s - 1) * (s - 2) / 6‖ ≤ (1 / 3 : ℝ) * (1 + ‖s‖) ^ 4 := by
    have h0 : ‖s‖ ≤ 1 + ‖s‖ := by linarith
    have h1 : ‖s - 1‖ ≤ 1 + ‖s‖ := (norm_sub_le s 1).trans (by simp; linarith)
    have h2 : ‖s - 2‖ ≤ 2 * (1 + ‖s‖) := (norm_sub_le s 2).trans (by
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith [norm_nonneg s])
    have h1le : 1 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
    have hcube_le : (1 + ‖s‖) ^ 3 ≤ (1 + ‖s‖) ^ 4 :=
      pow_le_pow_right₀ h1le (by norm_num)
    rw [norm_div, norm_mul, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
    calc
      ‖s‖ * ‖s - 1‖ * ‖s - 2‖ / 6
          ≤ (1 + ‖s‖) * (1 + ‖s‖) * (2 * (1 + ‖s‖)) / 6 := by gcongr
      _ = (1 / 3 : ℝ) * (1 + ‖s‖) ^ 3 := by ring
      _ ≤ (1 / 3 : ℝ) * (1 + ‖s‖) ^ 4 := by gcongr
  have hterm3 : ‖s * (s - 1) * (s - 2) / 6 * ((μ₃ / (m : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤
      (|μ₃| / 3) * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < (m : ℝ) ^ 2)]
    calc
      ‖s * (s - 1) * (s - 2) / 6‖ * (|μ₃| / (m : ℝ) ^ 2)
          ≤ ((1 / 3 : ℝ) * (1 + ‖s‖) ^ 4) * (|μ₃| / (m : ℝ) ^ 2) := by gcongr
      _ = (|μ₃| / 3) * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by ring
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h4_le : ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 4 ≤
      (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) / (m : ℝ) ^ 2 := by
    rw [sum_constProdPMF_blockRatioMean_pow_four C hm]
    have hm3 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
      calc (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (m : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hm_ge1
        _ = (m : ℝ) ^ 3 := by ring
    have hK4 : (μ₄ - 3 * C.chiSqWarden ^ 2) / (m : ℝ) ^ 3 ≤
        |μ₄ - 3 * C.chiSqWarden ^ 2| / (m : ℝ) ^ 2 := by
      calc
        (μ₄ - 3 * C.chiSqWarden ^ 2) / (m : ℝ) ^ 3
            ≤ |μ₄ - 3 * C.chiSqWarden ^ 2| / (m : ℝ) ^ 3 :=
              div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |μ₄ - 3 * C.chiSqWarden ^ 2| / (m : ℝ) ^ 2 := by
              rcases eq_or_lt_of_le (abs_nonneg (μ₄ - 3 * C.chiSqWarden ^ 2)) with h0 | hpos
              · simp [← h0]
              · exact div_le_div_of_nonneg_left hpos.le (by positivity) hm3
    dsimp only [μ₄] at hK4 ⊢
    linarith [show 3 * C.chiSqWarden ^ 2 / (m : ℝ) ^ 2 +
        |μ₄ - 3 * C.chiSqWarden ^ 2| / (m : ℝ) ^ 2 =
      (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) / (m : ℝ) ^ 2 by ring]
  have hterm_in :
      ‖∑ z ∈ S_in, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
          (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z))‖ ≤
        16 * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) *
          (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by
    calc
      ‖∑ z ∈ S_in, _‖ ≤ ∑ z ∈ S_in, ‖((constProdPMF C.Q₀ m z).toReal : ℂ) *
            (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ z ∈ S_in, (constProdPMF C.Q₀ m z).toReal *
            (16 * (1 + ‖s‖) ^ 4 * (blockRatioMean C m z) ^ 4) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left
            (taylor_powOneAdd_cubic_bound hs1 hs2 (Finset.mem_filter.mp hz).2)
            ENNReal.toReal_nonneg
      _ ≤ ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal *
            (16 * (1 + ‖s‖) ^ 4 * (blockRatioMean C m z) ^ 4) :=
          Finset.sum_le_univ_sum_of_nonneg fun z ↦ by positivity
      _ = 16 * (1 + ‖s‖) ^ 4 *
            ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 4 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ by ring
      _ ≤ 16 * (1 + ‖s‖) ^ 4 *
            ((3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h4_le (by positivity)
      _ = 16 * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) *
            (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by ring
  have h_out_pt : ∀ z : Fin m → Z, constProdPMF C.Q₀ m z ≠ 0 →
      ‖((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z)‖ ≤
        Bout * (1 + ‖s‖) ^ 4 := by
    intro z hz
    set x : ℝ := blockRatioMean C m z
    have hx_nonneg : 0 ≤ 1 + x := one_add_blockRatioMean_nonneg C m z
    have hx_abs : |x| ≤ a := abs_blockRatioMean_le_aBound C hm hz
    have hx_le : 1 + x ≤ 1 + a := by linarith [(abs_le.mp hx_abs).2]
    have hcpow_norm : ‖((1 + x : ℝ) : ℂ) ^ s‖ ≤ 1 + a := by
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hx_nonneg (by linarith)]
      rcases le_or_gt (1 + x) 1 with hle1 | hgt1
      · exact (Real.rpow_le_one hx_nonneg hle1 (by linarith)).trans (by linarith)
      · calc
          (1 + x) ^ s.re ≤ (1 + x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
          _ = 1 + x := Real.rpow_one _
          _ ≤ 1 + a := hx_le
    have h1le : 1 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
    have hcpow_le : ‖((1 + x : ℝ) : ℂ) ^ s‖ ≤ (1 + a) * (1 + ‖s‖) ^ 4 := by
      calc
        ‖((1 + x : ℝ) : ℂ) ^ s‖ ≤ (1 + a) * 1 := by linarith
        _ ≤ (1 + a) * (1 + ‖s‖) ^ 4 := by
              gcongr; exact one_le_pow₀ h1le
    have hT₃_norm : ‖T₃ x‖ ≤ (1 + a + a ^ 2 + a ^ 3) * (1 + ‖s‖) ^ 4 := by
      have h0 : ‖s‖ ≤ 1 + ‖s‖ := by linarith
      have h1 : ‖s - 1‖ ≤ 1 + ‖s‖ := (norm_sub_le s 1).trans (by simp; linarith)
      have h2 : ‖s - 2‖ ≤ 2 * (1 + ‖s‖) := (norm_sub_le s 2).trans (by
        have : ‖(2 : ℂ)‖ = 2 := by norm_num
        linarith [norm_nonneg s])
      have hx2 : |x| ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
      have hx3 : |x| ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx_abs 3
      have hpow1 : 1 ≤ (1 + ‖s‖) ^ 4 := one_le_pow₀ h1le
      have hpow2 : (1 + ‖s‖) ^ 1 ≤ (1 + ‖s‖) ^ 4 := pow_le_pow_right₀ h1le (by norm_num)
      have hpow3 : (1 + ‖s‖) ^ 2 ≤ (1 + ‖s‖) ^ 4 := pow_le_pow_right₀ h1le (by norm_num)
      have hpow4 : (1 + ‖s‖) ^ 3 ≤ (1 + ‖s‖) ^ 4 := pow_le_pow_right₀ h1le (by norm_num)
      have hb0 : ‖(1 : ℂ)‖ ≤ 1 * (1 + ‖s‖) ^ 4 := by simpa using hpow1
      have hb1 : ‖s * (x : ℂ)‖ ≤ a * (1 + ‖s‖) ^ 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖s‖ * |x| ≤ (1 + ‖s‖) * a := by gcongr
          _ = a * (1 + ‖s‖) ^ 1 := by ring
          _ ≤ a * (1 + ‖s‖) ^ 4 := by gcongr
      have hb2 : ‖s * (s - 1) / 2 * (x : ℂ) ^ 2‖ ≤ a ^ 2 * (1 + ‖s‖) ^ 4 := by
        rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
        calc
          ‖s‖ * ‖s - 1‖ / 2 * |x| ^ 2
              ≤ (1 + ‖s‖) * (1 + ‖s‖) / 2 * a ^ 2 := by gcongr
          _ ≤ (1 + ‖s‖) ^ 2 * a ^ 2 := by
                gcongr; linarith [sq_nonneg (1 + ‖s‖)]
          _ = a ^ 2 * (1 + ‖s‖) ^ 2 := by ring
          _ ≤ a ^ 2 * (1 + ‖s‖) ^ 4 := by gcongr
      have hb3 : ‖s * (s - 1) * (s - 2) / 6 * (x : ℂ) ^ 3‖ ≤ a ^ 3 * (1 + ‖s‖) ^ 4 := by
        rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          show ‖(6 : ℂ)‖ = 6 by norm_num]
        calc
          ‖s‖ * ‖s - 1‖ * ‖s - 2‖ / 6 * |x| ^ 3
              ≤ (1 + ‖s‖) * (1 + ‖s‖) * (2 * (1 + ‖s‖)) / 6 * a ^ 3 := by gcongr
          _ ≤ (1 + ‖s‖) ^ 3 * a ^ 3 := by
                have h3nn : 0 ≤ (1 + ‖s‖) ^ 3 := by positivity
                nlinarith [pow_nonneg ha_nn 3]
          _ = a ^ 3 * (1 + ‖s‖) ^ 3 := by ring
          _ ≤ a ^ 3 * (1 + ‖s‖) ^ 4 := by gcongr
      dsimp only [T₃]
      calc
        ‖1 + s * (x : ℂ) + s * (s - 1) / 2 * (x : ℂ) ^ 2 +
            s * (s - 1) * (s - 2) / 6 * (x : ℂ) ^ 3‖
            ≤ ‖1 + s * (x : ℂ) + s * (s - 1) / 2 * (x : ℂ) ^ 2‖ +
                ‖s * (s - 1) * (s - 2) / 6 * (x : ℂ) ^ 3‖ := norm_add_le _ _
        _ ≤ ‖(1 : ℂ) + s * (x : ℂ)‖ + ‖s * (s - 1) / 2 * (x : ℂ) ^ 2‖ +
              ‖s * (s - 1) * (s - 2) / 6 * (x : ℂ) ^ 3‖ := by
              linarith [norm_add_le ((1 : ℂ) + s * (x : ℂ)) (s * (s - 1) / 2 * (x : ℂ) ^ 2)]
        _ ≤ ‖(1 : ℂ)‖ + ‖s * (x : ℂ)‖ + ‖s * (s - 1) / 2 * (x : ℂ) ^ 2‖ +
              ‖s * (s - 1) * (s - 2) / 6 * (x : ℂ) ^ 3‖ := by
              linarith [norm_add_le (1 : ℂ) (s * (x : ℂ))]
        _ ≤ 1 * (1 + ‖s‖) ^ 4 + a * (1 + ‖s‖) ^ 4 + a ^ 2 * (1 + ‖s‖) ^ 4 +
              a ^ 3 * (1 + ‖s‖) ^ 4 := by linarith
        _ = (1 + a + a ^ 2 + a ^ 3) * (1 + ‖s‖) ^ 4 := by ring
    exact (norm_sub_le _ _).trans (by
      calc
        ‖((1 + x : ℝ) : ℂ) ^ s‖ + ‖T₃ x‖
            ≤ (1 + a) * (1 + ‖s‖) ^ 4 + (1 + a + a ^ 2 + a ^ 3) * (1 + ‖s‖) ^ 4 :=
              add_le_add hcpow_le hT₃_norm
        _ = Bout * (1 + ‖s‖) ^ 4 := by dsimp only [Bout]; ring)
  have hterm_out :
      ‖∑ z ∈ S_out, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
          (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z))‖ ≤
        (4 * Bout * σ ^ 2) * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by
    calc
      ‖∑ z ∈ S_out, _‖ ≤ ∑ z ∈ S_out, ‖((constProdPMF C.Q₀ m z).toReal : ℂ) *
            (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal * (Bout * (1 + ‖s‖) ^ 4) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          by_cases hz : constProdPMF C.Q₀ m z = 0
          · simp [hz]
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (h_out_pt z hz) ENNReal.toReal_nonneg
      _ = (∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal) * (Bout * (1 + ‖s‖) ^ 4) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * Real.exp (-(m : ℝ) / σ)) * (Bout * (1 + ‖s‖) ^ 4) :=
          mul_le_mul_of_nonneg_right (sum_out_constProdPMF_le_hoeffding C hm) (by positivity)
      _ ≤ (2 * (2 * σ ^ 2 / (m : ℝ) ^ 2)) * (Bout * (1 + ‖s‖) ^ 4) := by
          gcongr; exact exp_neg_div_le_inv_sq hσ_pos hm
      _ = (4 * Bout * σ ^ 2) * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by ring
  rw [hsplit]
  calc
    ‖(∑ z ∈ S_in, _) + (∑ z ∈ S_out, _) +
        s * (s - 1) * (s - 2) / 6 * ((μ₃ / (m : ℝ) ^ 2 : ℝ) : ℂ)‖
        ≤ ‖(∑ z ∈ S_in, _) + (∑ z ∈ S_out, _)‖ +
            ‖s * (s - 1) * (s - 2) / 6 * ((μ₃ / (m : ℝ) ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖∑ z ∈ S_in, _‖ + ‖∑ z ∈ S_out, _‖ +
          ‖s * (s - 1) * (s - 2) / 6 * ((μ₃ / (m : ℝ) ^ 2 : ℝ) : ℂ)‖ := by
          linarith [norm_add_le
            (∑ z ∈ S_in, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
              (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z)))
            (∑ z ∈ S_out, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
              (((1 + blockRatioMean C m z : ℝ) : ℂ) ^ s - T₃ (blockRatioMean C m z)))]
    _ ≤ 16 * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) *
            (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 +
          (4 * Bout * σ ^ 2) * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 +
          (|μ₃| / 3) * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 :=
          add_le_add (add_le_add hterm_in hterm_out) hterm3
    _ = K₆ * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by
          dsimp only [K₆, μ₃, μ₄, σ]
          ring

private lemma log_nat_le_two_sqrt {m : ℕ} (hm : 0 < m) :
    Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have h1 : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
    conv_lhs => rw [← Real.sq_sqrt hm_pos.le]
    rw [Real.log_pow]
    norm_num
  have h2 : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) :=
    Real.log_le_self hsqrt_pos.le
  linarith

/-- **Complex Lemma 2**: uniform expansion of $\log M_m(s)$ on the vertical box
$1/4 \le \mathrm{Re}(s) \le 3/4$, $|\mathrm{Im}(s)| \le d\sqrt{\log m}$. -/
theorem log_momentGenBlock_expansion {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {d : ℝ} (hd : 0 < d) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ cB1 : ℝ, 0 < cB1 ∧
      ∀ m : ℕ, m₀ ≤ m → ∀ s : ℂ,
        1 / 4 ≤ s.re → s.re ≤ 3 / 4 → |s.im| ≤ d * Real.sqrt (Real.log (m : ℝ)) →
          ‖momentGenBlock C m s - 1‖ ≤ 1 / 2 ∧
          momentGenBlock C m s ∈ Complex.slitPlane ∧
          ‖Complex.log (momentGenBlock C m s) - (C.chiSqWarden / (2 * m) : ℂ) * s * (s - 1)‖ ≤
            cB1 * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by
  obtain ⟨K₆, hK₆_pos, hK₆⟩ := momentGenBlock_expansion C
  let A : ℝ := d + 7 / 4
  have hA_pos : 0 < A := by positivity
  let Mreq : ℝ := 4 * (C.chiSqWarden * A ^ 2) + 16 * K₆ * A ^ 4 + 3
  have hMreq_ge3 : 3 ≤ Mreq := by
    have h1 : 0 ≤ 4 * (C.chiSqWarden * A ^ 2) :=
      mul_nonneg (by norm_num) (mul_nonneg C.chiSqWarden_pos.le (sq_nonneg A))
    have h2 : 0 ≤ 16 * K₆ * A ^ 4 := by positivity
    dsimp only [Mreq]
    linarith
  have hMreq_le_sq : Mreq ≤ Mreq ^ 2 := by
    calc
      Mreq = Mreq * 1 := (mul_one _).symm
      _ ≤ Mreq * Mreq := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = Mreq ^ 2 := (sq _).symm
  let m₀ : ℕ := Nat.ceil (Mreq ^ 2)
  have hm₀_ge3 : 3 ≤ m₀ := by
    have h3 : (3 : ℝ) ≤ (m₀ : ℝ) := (hMreq_ge3.trans hMreq_le_sq).trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hm₀_ge2 : 2 ≤ m₀ := le_trans (by norm_num) hm₀_ge3
  let Klin : ℝ := C.chiSqWarden / 2 + 2 * K₆ * A ^ 2
  have hKlin_pos : 0 < Klin := by
    have hchi := C.chiSqWarden_pos
    positivity
  let cB1 : ℝ := Klin ^ 2 + K₆
  refine ⟨m₀, hm₀_ge2, cB1, by positivity, fun m hm s hs1 hs2 him ↦ ?_⟩
  have hm_ge3 : 3 ≤ m := le_trans hm₀_ge3 hm
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hchi_pos : 0 < C.chiSqWarden := C.chiSqWarden_pos
  have hm_ge_sq : Mreq ^ 2 ≤ (m : ℝ) :=
    (Nat.le_ceil (Mreq ^ 2)).trans (Nat.cast_le.mpr hm)
  have hsqrt_ge : Mreq ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hm_ge_sq
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := by linarith
  have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlogm : 1 < Real.log (m : ℝ) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hm_ge3))
  have hsqrt_logm : 1 ≤ Real.sqrt (Real.log (m : ℝ)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hnorm_s_le : 1 + ‖s‖ ≤ A * Real.sqrt (Real.log (m : ℝ)) := by
    have hsre : |s.re| ≤ 3 / 4 := abs_le.mpr ⟨by linarith, hs2⟩
    have hns := Complex.norm_le_abs_re_add_abs_im s
    have h74 : (7 / 4 : ℝ) ≤ (7 / 4 : ℝ) * Real.sqrt (Real.log (m : ℝ)) := by linarith
    dsimp only [A]
    linarith
  have hlog_div_m : Real.log (m : ℝ) / (m : ℝ) ≤ 2 / Real.sqrt (m : ℝ) := by
    have hle := log_nat_le_two_sqrt hm_pos_nat
    rw [div_le_div_iff₀ hm_pos hsqrt_pos]
    calc
      Real.log (m : ℝ) * Real.sqrt (m : ℝ)
          ≤ (2 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) := by gcongr
      _ = 2 * (m : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hm_pos.le]
  have h1s_div_m : (1 + ‖s‖) ^ 2 / (m : ℝ) ≤ 2 * A ^ 2 / Real.sqrt (m : ℝ) := by
    have hsq : (1 + ‖s‖) ^ 2 ≤ A ^ 2 * Real.log (m : ℝ) := by
      calc
        (1 + ‖s‖) ^ 2 ≤ (A * Real.sqrt (Real.log (m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hnorm_s_le 2
        _ = A ^ 2 * (Real.sqrt (Real.log (m : ℝ))) ^ 2 := by ring
        _ = A ^ 2 * Real.log (m : ℝ) := by rw [Real.sq_sqrt (zero_lt_one.trans hlogm).le]
    calc
      (1 + ‖s‖) ^ 2 / (m : ℝ) ≤ (A ^ 2 * Real.log (m : ℝ)) / (m : ℝ) := by gcongr
      _ = A ^ 2 * (Real.log (m : ℝ) / (m : ℝ)) := by ring
      _ ≤ A ^ 2 * (2 / Real.sqrt (m : ℝ)) := by gcongr
      _ = 2 * A ^ 2 / Real.sqrt (m : ℝ) := by ring
  let W : ℂ := momentGenBlock C m s - 1
  let Q : ℂ := (C.chiSqWarden / (2 * m) : ℂ) * s * (s - 1)
  let R : ℂ := momentGenBlock C m s - (1 + Q)
  have hR : ‖R‖ ≤ K₆ * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := hK₆ m hm_pos_nat s hs1 hs2
  have hQ : ‖Q‖ ≤ C.chiSqWarden / 2 * (1 + ‖s‖) ^ 2 / (m : ℝ) := by
    have hs1_norm : ‖s - 1‖ ≤ 1 + ‖s‖ := (norm_sub_le s 1).trans (by simp; linarith)
    have hss1 : ‖s * (s - 1)‖ ≤ (1 + ‖s‖) ^ 2 := by
      rw [norm_mul]
      calc ‖s‖ * ‖s - 1‖ ≤ (1 + ‖s‖) * (1 + ‖s‖) := by gcongr; linarith
        _ = (1 + ‖s‖) ^ 2 := by ring
    have hcoef : ‖(C.chiSqWarden / (2 * m) : ℂ)‖ = C.chiSqWarden / (2 * (m : ℝ)) := by
      have hrew : (C.chiSqWarden / (2 * m) : ℂ) = ((C.chiSqWarden / (2 * (m : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    dsimp only [Q]
    rw [mul_assoc, norm_mul, hcoef]
    calc
      C.chiSqWarden / (2 * (m : ℝ)) * ‖s * (s - 1)‖
          ≤ C.chiSqWarden / (2 * (m : ℝ)) * (1 + ‖s‖) ^ 2 := by gcongr
      _ = C.chiSqWarden / 2 * (1 + ‖s‖) ^ 2 / (m : ℝ) := by ring
  have hW_eq : W = Q + R := by dsimp only [W, R]; ring
  have hW_le : ‖W‖ ≤ C.chiSqWarden / 2 * (1 + ‖s‖) ^ 2 / (m : ℝ) +
      K₆ * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by
    rw [hW_eq]
    exact (norm_add_le Q R).trans (add_le_add hQ hR)
  have hW_half : ‖W‖ ≤ 1 / 2 := by
    have hterm1 : C.chiSqWarden / 2 * (1 + ‖s‖) ^ 2 / (m : ℝ) ≤ 1 / 4 := by
      have hM_bound : 4 * (C.chiSqWarden * A ^ 2) ≤ Mreq := by
        have h2 : 0 ≤ 16 * K₆ * A ^ 4 := by positivity
        dsimp only [Mreq]
        linarith
      calc
        C.chiSqWarden / 2 * (1 + ‖s‖) ^ 2 / (m : ℝ)
            = (C.chiSqWarden / 2) * ((1 + ‖s‖) ^ 2 / (m : ℝ)) := by ring
        _ ≤ (C.chiSqWarden / 2) * (2 * A ^ 2 / Real.sqrt (m : ℝ)) := by gcongr
        _ = (C.chiSqWarden * A ^ 2) / Real.sqrt (m : ℝ) := by ring
        _ ≤ (C.chiSqWarden * A ^ 2) / Mreq := by gcongr
        _ ≤ 1 / 4 := by
              rw [div_le_iff₀ (by linarith)]
              linarith
    have hterm2 : K₆ * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 ≤ 1 / 4 := by
      have hsq2 : ((1 + ‖s‖) ^ 2 / (m : ℝ)) ^ 2 ≤ (2 * A ^ 2 / Real.sqrt (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1s_div_m 2
      have hsq_eq : ((1 + ‖s‖) ^ 2 / (m : ℝ)) ^ 2 = (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by ring
      have hsq_rhs : (2 * A ^ 2 / Real.sqrt (m : ℝ)) ^ 2 = 4 * A ^ 4 / (m : ℝ) := by
        rw [div_pow, Real.sq_sqrt hm_pos.le]; ring
      rw [hsq_eq, hsq_rhs] at hsq2
      have hM_bound : 4 * (4 * K₆ * A ^ 4) ≤ Mreq := by
        have h1 : 0 ≤ 4 * (C.chiSqWarden * A ^ 2) :=
          mul_nonneg (by norm_num) (mul_nonneg C.chiSqWarden_pos.le (sq_nonneg A))
        dsimp only [Mreq]
        linarith
      calc
        K₆ * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2
            = K₆ * ((1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2) := by ring
        _ ≤ K₆ * (4 * A ^ 4 / (m : ℝ)) := by gcongr
        _ = (4 * K₆ * A ^ 4) / (m : ℝ) := by ring
        _ ≤ (4 * K₆ * A ^ 4) / Mreq := by
              have hMreq_le_m : Mreq ≤ (m : ℝ) := hMreq_le_sq.trans hm_ge_sq
              gcongr
        _ ≤ 1 / 4 := by
              rw [div_le_iff₀ (by linarith)]
              linarith
    linarith
  have hm_eq_1W : momentGenBlock C m s = 1 + W := by dsimp only [W]; ring
  have hslit : momentGenBlock C m s ∈ Complex.slitPlane := by
    rw [hm_eq_1W]
    exact Complex.mem_slitPlane_of_norm_lt_one (by linarith)
  have hW_lin : ‖W‖ ≤ Klin * (1 + ‖s‖) ^ 2 / (m : ℝ) := by
    have hfactor : (1 + ‖s‖) ^ 2 / (m : ℝ) ≤ 2 * A ^ 2 := by
      have h1_le_sqrt : 1 ≤ Real.sqrt (m : ℝ) := by linarith
      calc
        (1 + ‖s‖) ^ 2 / (m : ℝ) ≤ 2 * A ^ 2 / Real.sqrt (m : ℝ) := h1s_div_m
        _ ≤ 2 * A ^ 2 / 1 := by gcongr
        _ = 2 * A ^ 2 := by ring
    calc
      ‖W‖ ≤ C.chiSqWarden / 2 * (1 + ‖s‖) ^ 2 / (m : ℝ) + K₆ * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := hW_le
      _ = C.chiSqWarden / 2 * ((1 + ‖s‖) ^ 2 / (m : ℝ)) +
            K₆ * ((1 + ‖s‖) ^ 2 / (m : ℝ)) * ((1 + ‖s‖) ^ 2 / (m : ℝ)) := by ring
      _ ≤ C.chiSqWarden / 2 * ((1 + ‖s‖) ^ 2 / (m : ℝ)) +
            K₆ * (2 * A ^ 2) * ((1 + ‖s‖) ^ 2 / (m : ℝ)) := by gcongr
      _ = Klin * (1 + ‖s‖) ^ 2 / (m : ℝ) := by dsimp only [Klin]; ring
  have hlog_err : ‖Complex.log (momentGenBlock C m s) - Q‖ ≤
      cB1 * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by
    have hlb := Complex.norm_log_one_add_sub_self_le (z := W) (by linarith)
    have hinv_le : (1 - ‖W‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hlog_W : ‖Complex.log (1 + W) - W‖ ≤ ‖W‖ ^ 2 := by
      calc
        ‖Complex.log (1 + W) - W‖ ≤ ‖W‖ ^ 2 * (1 - ‖W‖)⁻¹ / 2 := hlb
        _ ≤ ‖W‖ ^ 2 * 2 / 2 := by gcongr
        _ = ‖W‖ ^ 2 := by ring
    have hW_sq : ‖W‖ ^ 2 ≤ Klin ^ 2 * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by
      calc
        ‖W‖ ^ 2 ≤ (Klin * (1 + ‖s‖) ^ 2 / (m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg W) hW_lin 2
        _ = Klin ^ 2 * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by ring
    rw [hm_eq_1W]
    calc
      ‖Complex.log (1 + W) - Q‖
          = ‖(Complex.log (1 + W) - W) + R‖ := by congr 1; dsimp only [W, R]; ring
      _ ≤ ‖Complex.log (1 + W) - W‖ + ‖R‖ := norm_add_le _ _
      _ ≤ Klin ^ 2 * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 + K₆ * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 :=
            add_le_add (hlog_W.trans hW_sq) hR
      _ = cB1 * (1 + ‖s‖) ^ 4 / (m : ℝ) ^ 2 := by dsimp only [cB1]; ring
  exact ⟨hW_half, hslit, hlog_err⟩

end ComplexLemma2

/-! ### Proposition 1: low-frequency smoothed Fourier error bound -/

section Proposition1

private lemma log_sq_div_nat_le {m : ℕ} (hm : 0 < m) :
    (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ≤ 16 / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  set u : ℝ := Real.sqrt (Real.sqrt (m : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm_pos)
  have hu2 : u ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (m : ℝ) := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (m : ℝ)) ^ 2 := by rw [hu2]
      _ = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hlog_le : Real.log (m : ℝ) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    have hlu : Real.log u ≤ u := Real.log_le_self hu_pos.le
    push_cast
    linarith
  have hlog_sq : (Real.log (m : ℝ)) ^ 2 ≤ 16 * u ^ 2 := by
    calc
      (Real.log (m : ℝ)) ^ 2 ≤ (4 * u) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 16 * u ^ 2 := by ring
  have hdiv_eq : (Real.log (m : ℝ)) ^ 2 / (m : ℝ) = (Real.log (m : ℝ)) ^ 2 / u ^ 4 := by
    rw [hu4]
  calc
    (Real.log (m : ℝ)) ^ 2 / (m : ℝ)
        = (Real.log (m : ℝ)) ^ 2 / u ^ 4 := hdiv_eq
    _ ≤ (16 * u ^ 2) / u ^ 4 := by gcongr
    _ = 16 / u ^ 2 := by field_simp [hu_pos.ne']
    _ = 16 / Real.sqrt (m : ℝ) := by rw [hu2]

private lemma integrable_one_add_pow_four_mul_exp_div {c : ℝ} (hc : 0 < c) :
    Integrable fun t : ℝ ↦ (1 + t ^ 4) * Real.exp (-c * t ^ 2) / (t ^ 2 + 1 / 4) := by
  have h0 : Integrable fun t : ℝ ↦ Real.exp (-c * t ^ 2) := integrable_exp_neg_mul_sq hc
  have h4 : Integrable fun t : ℝ ↦ t ^ 4 * Real.exp (-c * t ^ 2) := by
    have hr := integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 4)
    refine hr.congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [← Real.rpow_natCast t 4]
    norm_cast
  have hsum : Integrable fun t : ℝ ↦ 4 * (Real.exp (-c * t ^ 2) + t ^ 4 * Real.exp (-c * t ^ 2)) :=
    (h0.add h4).const_mul 4
  refine hsum.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun t ↦ ?_)
  have hden : (1 / 4 : ℝ) ≤ t ^ 2 + 1 / 4 := by linarith [sq_nonneg t]
  have hnum_nn : 0 ≤ (1 + t ^ 4) * Real.exp (-c * t ^ 2) := by positivity
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn (by linarith))]
  calc
    (1 + t ^ 4) * Real.exp (-c * t ^ 2) / (t ^ 2 + 1 / 4)
        ≤ (1 + t ^ 4) * Real.exp (-c * t ^ 2) / (1 / 4) :=
          div_le_div_of_nonneg_left hnum_nn (by norm_num) hden
    _ = 4 * (Real.exp (-c * t ^ 2) + t ^ 4 * Real.exp (-c * t ^ 2)) := by ring

/-- **Proposition 1**: for every fixed $0 < c_0 \le c_1$ and $d > 0$, there exist $C_1 \ge 0$
and $m_0 \ge 2$ depending only on the channel and $(c_0, c_1, d)$ such that for all $m \ge m_0$
and $c_0 \le \ell / m \le c_1$,
$\int_{|t| \le d\sqrt{\log m}} \mathcal{E}_{m,\ell}(t)\,dt \le C_1 / m$. -/
theorem proposition1_lowFreq_bound
    {Y Z : Type*} [Fintype Y] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) {c₀ c₁ d : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) (hd : 0 < d) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ m₀ : ℕ, 2 ≤ m₀ ∧
      ∀ (m l : ℕ) (hm : 0 < m), m₀ ≤ m → c₀ ≤ (l : ℝ) / (m : ℝ) → (l : ℝ) / (m : ℝ) ≤ c₁ →
        ∫ t in {t : ℝ | |t| ≤ d * Real.sqrt (Real.log (m : ℝ))},
          fourierErrDensity C m l hm t ≤ C₁ / (m : ℝ) := by
  obtain ⟨m₀_log, hm₀_log_ge2, cB1, hcB1_pos, hlog_exp⟩ := log_momentGenBlock_expansion C hd
  have hc₁_pos : 0 < c₁ := hc₀.trans_le hc₀₁
  let B : ℝ := 64 * c₁ * cB1 * (1 + 16 * d ^ 4)
  have hB_pos : 0 < B := by positivity
  let m₀ : ℕ := max m₀_log (Nat.ceil (B ^ 2) + 2)
  have hm₀_ge2 : 2 ≤ m₀ := le_trans (by omega) (le_max_right m₀_log _)
  let cB7 : ℝ := c₀ * C.chiSqWarden / 2
  have hcB7_pos : 0 < cB7 := div_pos (mul_pos hc₀ C.chiSqWarden_pos) two_pos
  let g : ℝ → ℝ := fun t ↦ (1 + t ^ 4) * Real.exp (-cB7 * t ^ 2) / (t ^ 2 + 1 / 4)
  have hg_int : Integrable g := integrable_one_add_pow_four_mul_exp_div hcB7_pos
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by dsimp only [g]; positivity
  let C₁ : ℝ := 128 * c₁ * cB1 * ∫ t : ℝ, g t
  have hg_int_nn : 0 ≤ ∫ t : ℝ, g t := integral_nonneg hg_nn
  refine ⟨C₁, by positivity, m₀, hm₀_ge2, fun m l hm hm_ge hlow hhigh ↦ ?_⟩
  have hm_log_ge : m₀_log ≤ m := (le_max_left m₀_log _).trans hm_ge
  have hm_B_ge : Nat.ceil (B ^ 2) + 2 ≤ m := (le_max_right m₀_log _).trans hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ge_B2 : B ^ 2 ≤ (m : ℝ) :=
    (Nat.le_ceil (B ^ 2)).trans (Nat.cast_le.mpr (by omega))
  have hsqrt_ge_B : B ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hm_ge_B2
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := hB_pos.trans_le hsqrt_ge_B
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  let band : Set ℝ := {t : ℝ | |t| ≤ d * Real.sqrt (Real.log (m : ℝ))}
  have hpt : ∀ t ∈ band, fourierErrDensity C m l hm t ≤ (128 * c₁ * cB1 / (m : ℝ)) * g t := by
    intro t ht
    rw [mem_ofPred_eq] at ht
    let s₁ : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ)
    let s₀ : ℂ := (1 / 2 : ℂ)
    have hs₁_re : s₁.re = 1 / 2 := by simp [s₁]
    have hs₁_im : |s₁.im| ≤ d * Real.sqrt (Real.log (m : ℝ)) := by simpa [s₁] using ht
    have hs₀_re : s₀.re = 1 / 2 := by simp [s₀]
    have hs₀_im : |s₀.im| ≤ d * Real.sqrt (Real.log (m : ℝ)) := by
      simp only [s₀, Complex.div_ofNat_im, Complex.one_im, zero_div, abs_zero]
      exact mul_nonneg hd.le (Real.sqrt_nonneg _)
    obtain ⟨_, h1_slit, h1_err⟩ := hlog_exp m hm_log_ge s₁ (by linarith) (by linarith) hs₁_im
    obtain ⟨_, h0_slit, h0_err⟩ := hlog_exp m hm_log_ge s₀ (by linarith) (by linarith) hs₀_im
    have hM1 : Complex.exp (Complex.log (momentGenBlock C m s₁)) = momentGenBlock C m s₁ :=
      Complex.exp_log (Complex.slitPlane_ne_zero h1_slit)
    have hM0 : Complex.exp (Complex.log (momentGenBlock C m s₀)) = momentGenBlock C m s₀ :=
      Complex.exp_log (Complex.slitPlane_ne_zero h0_slit)
    let r : ℂ → ℂ := fun s ↦ Complex.log (momentGenBlock C m s) -
      (C.chiSqWarden / (2 * m) : ℂ) * s * (s - 1)
    let w : ℂ := (l : ℂ) * (r s₁ - r s₀)
    have hcf_eq :
        MeasureTheory.charFun (llrSumLaw C m l hm) t -
            Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ)))) =
          Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ)))) *
            (Complex.exp w - 1) := by
      rw [charFun_llrSumLaw C m l hm t]
      have hs₁_eq : (1 / 2 : ℂ) + Complex.I * (t : ℂ) = s₁ := rfl
      have hs₀_eq : (1 / 2 : ℂ) = s₀ := rfl
      rw [hs₁_eq, hs₀_eq, ← hM1, ← hM0, ← Complex.exp_sub, ← Complex.exp_nat_mul]
      have harg_eq : (l : ℂ) * (Complex.log (momentGenBlock C m s₁) -
            Complex.log (momentGenBlock C m s₀)) =
          -((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))) + w := by
        have hs_quad : s₁ * (s₁ - 1) - s₀ * (s₀ - 1) = -((t : ℂ) ^ 2) := by
          dsimp only [s₁, s₀]
          ring_nf
          rw [Complex.I_sq]
          ring
        dsimp only [w, r]
        calc
          (l : ℂ) * (Complex.log (momentGenBlock C m s₁) - Complex.log (momentGenBlock C m s₀))
              = (l : ℂ) * ((C.chiSqWarden / (2 * m) : ℂ) * (s₁ * (s₁ - 1) - s₀ * (s₀ - 1)) +
                  ((Complex.log (momentGenBlock C m s₁) -
                      (C.chiSqWarden / (2 * m) : ℂ) * s₁ * (s₁ - 1)) -
                    (Complex.log (momentGenBlock C m s₀) -
                      (C.chiSqWarden / (2 * m) : ℂ) * s₀ * (s₀ - 1)))) := by ring
          _ = (l : ℂ) * ((C.chiSqWarden / (2 * m) : ℂ) * (-((t : ℂ) ^ 2))) +
                (l : ℂ) * ((Complex.log (momentGenBlock C m s₁) -
                      (C.chiSqWarden / (2 * m) : ℂ) * s₁ * (s₁ - 1)) -
                    (Complex.log (momentGenBlock C m s₀) -
                      (C.chiSqWarden / (2 * m) : ℂ) * s₀ * (s₀ - 1))) := by
                rw [hs_quad, mul_add]
          _ = -((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))) +
                (l : ℂ) * ((Complex.log (momentGenBlock C m s₁) -
                      (C.chiSqWarden / (2 * m) : ℂ) * s₁ * (s₁ - 1)) -
                    (Complex.log (momentGenBlock C m s₀) -
                      (C.chiSqWarden / (2 * m) : ℂ) * s₀ * (s₀ - 1))) := by
                push_cast; ring
      rw [harg_eq, Complex.exp_add]
      ring
    have hs₁_pow4 : (1 + ‖s₁‖) ^ 4 ≤ 48 * (1 + t ^ 4) := by
      have hn1 : ‖s₁‖ ≤ 1 / 2 + |t| := by
        have := Complex.norm_le_abs_re_add_abs_im s₁
        simpa [s₁, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using this
      have ha4 : (3 / 2 + |t|) ^ 4 ≤ 48 * (1 + t ^ 4) := by
        have h_ab : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b ↦ by
          nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2)]
        have h1 := h_ab (3 / 2) |t|
        have ht4_eq : |t| ^ 4 = t ^ 4 := by
          calc
            |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
            _ = (t ^ 2) ^ 2 := by rw [sq_abs]
            _ = t ^ 4 := by ring
        rw [ht4_eq] at h1
        linarith [pow_nonneg (sq_nonneg t) 2]
      calc
        (1 + ‖s₁‖) ^ 4 ≤ (3 / 2 + |t|) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ ≤ 48 * (1 + t ^ 4) := ha4
    have hs₀_pow4 : (1 + ‖s₀‖) ^ 4 ≤ 16 * (1 + t ^ 4) := by
      have hn0 : ‖s₀‖ = 1 / 2 := by
        dsimp only [s₀]
        norm_num
      rw [hn0]
      nlinarith [pow_nonneg (sq_nonneg t) 2]
    have hl_le : (l : ℝ) ≤ c₁ * (m : ℝ) := (div_le_iff₀ hm_pos).mp hhigh
    have hw_norm : ‖w‖ ≤ 64 * c₁ * cB1 * (1 + t ^ 4) / (m : ℝ) := by
      have hr_diff : ‖r s₁ - r s₀‖ ≤ 64 * cB1 * (1 + t ^ 4) / (m : ℝ) ^ 2 := by
        calc
          ‖r s₁ - r s₀‖ ≤ ‖r s₁‖ + ‖r s₀‖ := norm_sub_le _ _
          _ ≤ cB1 * (1 + ‖s₁‖) ^ 4 / (m : ℝ) ^ 2 + cB1 * (1 + ‖s₀‖) ^ 4 / (m : ℝ) ^ 2 :=
                add_le_add h1_err h0_err
          _ ≤ cB1 * (48 * (1 + t ^ 4)) / (m : ℝ) ^ 2 +
                cB1 * (16 * (1 + t ^ 4)) / (m : ℝ) ^ 2 := by gcongr
          _ = 64 * cB1 * (1 + t ^ 4) / (m : ℝ) ^ 2 := by ring
      dsimp only [w]
      rw [norm_mul, Complex.norm_natCast]
      calc
        (l : ℝ) * ‖r s₁ - r s₀‖
            ≤ (c₁ * (m : ℝ)) * (64 * cB1 * (1 + t ^ 4) / (m : ℝ) ^ 2) := by gcongr
        _ = 64 * c₁ * cB1 * (1 + t ^ 4) / (m : ℝ) := by field_simp [hm_pos.ne']
    have hw_le_one : ‖w‖ ≤ 1 := by
      have ht2 : t ^ 2 ≤ d ^ 2 * Real.log (m : ℝ) := by
        have h1 : |t| ^ 2 ≤ (d * Real.sqrt (Real.log (m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg t) ht 2
        rw [sq_abs, mul_pow, Real.sq_sqrt hlogm_nn] at h1
        exact h1
      have ht4 : t ^ 4 ≤ d ^ 4 * (Real.log (m : ℝ)) ^ 2 := by
        have h2 := pow_le_pow_left₀ (sq_nonneg t) ht2 2
        calc
          t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ ≤ (d ^ 2 * Real.log (m : ℝ)) ^ 2 := h2
          _ = d ^ 4 * (Real.log (m : ℝ)) ^ 2 := by ring
      have hdiv_m : (1 + t ^ 4) / (m : ℝ) ≤ (1 + 16 * d ^ 4) / Real.sqrt (m : ℝ) := by
        have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
          Real.sqrt_le_iff.mpr ⟨hm_pos.le, by
            calc
              (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
              _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge1 hm_pos.le
              _ = (m : ℝ) ^ 2 := (sq _).symm⟩
        have h1m : 1 / (m : ℝ) ≤ 1 / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one hsqrt_pos hsqrt_le_m
        have hlog2_m := log_sq_div_nat_le hm
        calc
          (1 + t ^ 4) / (m : ℝ)
              ≤ (1 + d ^ 4 * (Real.log (m : ℝ)) ^ 2) / (m : ℝ) := by gcongr
          _ = 1 / (m : ℝ) + d ^ 4 * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ)) := by ring
          _ ≤ 1 / Real.sqrt (m : ℝ) + d ^ 4 * (16 / Real.sqrt (m : ℝ)) := by gcongr
          _ = (1 + 16 * d ^ 4) / Real.sqrt (m : ℝ) := by ring
      calc
        ‖w‖ ≤ 64 * c₁ * cB1 * ((1 + t ^ 4) / (m : ℝ)) := by
              rw [← mul_div_assoc]; exact hw_norm
        _ ≤ 64 * c₁ * cB1 * ((1 + 16 * d ^ 4) / Real.sqrt (m : ℝ)) := by gcongr
        _ = B / Real.sqrt (m : ℝ) := by dsimp only [B]; ring
        _ ≤ B / B := by gcongr
        _ = 1 := div_self hB_pos.ne'
    have hexp_w : ‖Complex.exp w - 1‖ ≤ 128 * c₁ * cB1 * (1 + t ^ 4) / (m : ℝ) := by
      calc
        ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw_le_one
        _ ≤ 2 * (64 * c₁ * cB1 * (1 + t ^ 4) / (m : ℝ)) := by gcongr
        _ = 128 * c₁ * cB1 * (1 + t ^ 4) / (m : ℝ) := by ring
    have hexp_gauss :
        ‖Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ ≤
          Real.exp (-cB7 * t ^ 2) := by
      have hexp_eq : Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ)))) =
          ((Real.exp (-((l : ℝ) * C.chiSqWarden * t ^ 2 / (2 * (m : ℝ)))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hexp_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have hl_ge : c₀ * (m : ℝ) ≤ (l : ℝ) := (le_div_iff₀ hm_pos).mp hlow
      have harg_le : cB7 * t ^ 2 ≤ (l : ℝ) * C.chiSqWarden * t ^ 2 / (2 * (m : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp only [cB7]
        calc
          c₀ * C.chiSqWarden / 2 * t ^ 2 * (2 * (m : ℝ))
              = (c₀ * (m : ℝ)) * (C.chiSqWarden * t ^ 2) := by ring
          _ ≤ (l : ℝ) * (C.chiSqWarden * t ^ 2) :=
                mul_le_mul_of_nonneg_right hl_ge
                  (mul_nonneg C.chiSqWarden_pos.le (sq_nonneg t))
          _ = (l : ℝ) * C.chiSqWarden * t ^ 2 := by ring
      linarith
    have hexp_smooth : Real.exp (-t ^ 2 / (2 * (m : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hden_pos : 0 < t ^ 2 + 1 / 4 := by positivity
    rw [fourierErrDensity_def, hcf_eq, norm_mul]
    calc
      Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4) *
          (‖Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ *
            ‖Complex.exp w - 1‖)
          ≤ (1 / (t ^ 2 + 1 / 4)) *
              (Real.exp (-cB7 * t ^ 2) * (128 * c₁ * cB1 * (1 + t ^ 4) / (m : ℝ))) := by
            gcongr
      _ = (128 * c₁ * cB1 / (m : ℝ)) * g t := by
            dsimp only [g]; ring
  calc
    ∫ t in band, fourierErrDensity C m l hm t
        ≤ ∫ t in band, (128 * c₁ * cB1 / (m : ℝ)) * g t :=
          setIntegral_mono_on (integrableOn_fourierErrDensity_band C m l hm band)
            (hg_int.const_mul _).integrableOn
            (measurableSet_le (by fun_prop) measurable_const) hpt
    _ ≤ ∫ t : ℝ, (128 * c₁ * cB1 / (m : ℝ)) * g t :=
          setIntegral_le_integral (hg_int.const_mul _)
            (.of_forall fun t ↦ mul_nonneg (by positivity) (hg_nn t))
    _ = (128 * c₁ * cB1 / (m : ℝ)) * ∫ t : ℝ, g t := integral_const_mul _ _
    _ = C₁ / (m : ℝ) := by dsimp only [C₁]; ring

end Proposition1

end Papers.arxiv_2609_24675

end
