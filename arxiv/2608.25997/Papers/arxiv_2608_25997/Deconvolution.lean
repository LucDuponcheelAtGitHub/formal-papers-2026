module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Xiong, Nianqiao Phyllis Ju, Vinayak
   Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise", arXiv:2608.25997,
   https://arxiv.org/abs/2608.25997. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25997.FourierDeconvBounds
public import Papers.arxiv_2608_25997.FourierDeconvSplit
public import Papers.arxiv_2608_25997.FourierDeconv
public import Papers.arxiv_2608_25997.Model

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Laplace Tail Control, Basic Inversion, and Deconvolution Inequalities

Formalizes Section 4 and Appendix B of Yifei Xiong,
Nianqiao Phyllis Ju, and Vinayak Rao, "Statistical Properties of Nonparametric MLE under Laplace
Noise" (`arXiv:2608.25997`), establishing explicit constants independent of `(a, b, g, g₀)`:

1. **Laplace tails under bounded support (Appendix B, Lemma B.2)**:
   `one_sub_mixtureCdf_le`, `mixtureCdf_le`, `integrableOn_one_sub_mixtureCdf_Ioi`,
   `setIntegral_one_sub_mixtureCdf_Ioi_le`, `integrableOn_mixtureCdf_Iic`,
   `setIntegral_mixtureCdf_Iic_le`.
2. **Density $L^1$ to released CDF $L^1$ (Lemma 4.6)**:
   `l1DensityDist`, `abs_mixtureCdf_sub_le_half_l1`, `integrable_mixtureCdf_sub`,
   `integrable_abs_mixtureCdf_sub`, `l1_cdf_released_le_trunc`, `l1_cdf_released_le`,
   `l1_cdf_released_eq_zero_of_l1DensityDist_eq_zero`.
3. **Young's $L^1$ convolution & basic inversion (Lemma 4.2)**:
   `integrable_convolution_of_integrable`, `integral_abs_convolution_le`, `basic_inversion_ineq`.
4. **Main & optimized deconvolution bounds (Theorem 4.7, Corollary 4.8)**:
   `deconv_main_cdf`, `deconv_main`, `wassersteinDist_eq_zero_of_l1DensityDist_eq_zero`,
   `deconv_optimized`.

## Source correspondence

* `main.tex` (`arXiv:2608.25997`, `CC BY 4.0`):
  - Appendix B, Lemma B.2, Eq. (28), Eq. (29), Eq. (30) (L1243–1256).
  - Lemma 4.6, Eq. (12), Eq. (13) (L467–481, L1260–1282).
  - Lemma 4.2 (L428–437).
  - Theorem 4.7, Eq. (14) (L484–500).
  - Corollary 4.8, Eq. (15) (L505–523).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2608_25997

/-! ### 1. Laplace tails under bounded support (Appendix B, Lemma B.2) -/

section LaplaceTails

private lemma nonneg_of_wassersteinIcc {a : ℝ} (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    0 ≤ a := by
  by_contra hlt
  have hempty : Set.Icc (-a) a = ∅ := Set.Icc_eq_empty (by linarith)
  have h1 : g.toMeasure (Set.Icc (-a) a)ᶜ = 0 := ae_iff.mp g.ae_mem_Icc
  rw [hempty, Set.compl_empty, measure_univ] at h1
  exact one_ne_zero h1

private lemma integrable_laplaceCdf_sub {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    Integrable (fun θ : ℝ ↦ ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 b)
      (x - θ)) g.toMeasure := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hcdf := ProbabilityTheory.isCdf_cdf (TauCeti.Probability.laplaceMeasure 0 b)
  refine Integrable.of_bound
    (hcdf.monotone.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (hcdf.nonneg _)]
  exact hcdf.le_one _

/-- Right Laplace mixture tail (Appendix B, Lemma B.2, Eq. (28)):
for `x ≥ a`, `1 - M_g(x) ≤ 2⁻¹ * exp (-(x - a) / b)`. -/
theorem one_sub_mixtureCdf_le {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) {x : ℝ} (hx : a ≤ x) :
    1 - mixtureCdf b g x ≤ 2⁻¹ * Real.exp (-(x - a) / b) := by
  have hint := integrable_laplaceCdf_sub hb g x
  have h1 : 1 - mixtureCdf b g x =
      ∫ θ : ℝ, (1 - ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 b) (x - θ))
        ∂g.toMeasure := by
    rw [mixtureCdf_eq_integral_cdf_laplace hb g x, integral_sub (integrable_const 1) hint]
    simp
  rw [h1]
  have hae : ∀ᵐ θ ∂g.toMeasure,
      1 - ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 b) (x - θ) ≤
        2⁻¹ * Real.exp (-(x - a) / b) := by
    filter_upwards [g.ae_mem_Icc] with θ hθ
    have hnn : 0 ≤ x - θ := by linarith [hθ.2]
    rw [TauCeti.Probability.cdf_laplaceMeasure_eq hb 0 (x - θ), ite_eq_right (not_lt.mpr hnn),
      sub_zero, sub_sub_cancel, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact div_le_div_of_nonneg_right (by linarith [hθ.2]) hb.le
  simpa using integral_mono_ae ((integrable_const 1).sub hint) (integrable_const _) hae

/-- Left Laplace mixture tail (Appendix B, Lemma B.2, Eq. (29)):
for `x ≤ -a`, `M_g(x) ≤ 2⁻¹ * exp (-(|x| - a) / b)`. -/
theorem mixtureCdf_le {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) {x : ℝ} (hx : x ≤ -a) :
    mixtureCdf b g x ≤ 2⁻¹ * Real.exp (-(|x| - a) / b) := by
  have ha : 0 ≤ a := nonneg_of_wassersteinIcc g
  have hx0 : x ≤ 0 := by linarith
  have habs : |x| = -x := abs_of_nonpos hx0
  rw [mixtureCdf_eq_integral_cdf_laplace hb g x]
  have hae : ∀ᵐ θ ∂g.toMeasure,
      ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 b) (x - θ) ≤
        2⁻¹ * Real.exp (-(|x| - a) / b) := by
    filter_upwards [g.ae_mem_Icc] with θ hθ
    rw [TauCeti.Probability.cdf_laplaceMeasure_eq hb 0 (x - θ), habs]
    split_ifs with hlt
    · rw [sub_zero, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact div_le_div_of_nonneg_right (by linarith [hθ.1]) hb.le
    · have hxeq : x = -a := by linarith [hθ.1]
      have hθeq : θ = -a := by linarith [hθ.1]
      subst hxeq; subst hθeq; norm_num
  simpa using integral_mono_ae (integrable_laplaceCdf_sub hb g x) (integrable_const _) hae

private lemma integrableOn_exp_tail_Ioi {b : ℝ} (hb : 0 < b) (a R : ℝ) :
    IntegrableOn (fun x : ℝ ↦ 2⁻¹ * Real.exp (-(x - a) / b)) (Set.Ioi R) ∧
      ∫ x in Set.Ioi R, (2⁻¹ * Real.exp (-(x - a) / b)) = (b / 2) * Real.exp (-(R - a) / b) := by
  have heq : (fun x : ℝ ↦ 2⁻¹ * Real.exp (-(x - a) / b)) =
      fun x : ℝ ↦ (2⁻¹ * Real.exp (a / b)) * Real.exp ((-b⁻¹) * x) := funext fun x ↦ by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq]
  have hi := (integrableOn_exp_mul_Ioi (a := -b⁻¹) (neg_lt_zero.mpr (inv_pos.mpr hb)) R).const_mul
    (2⁻¹ * Real.exp (a / b))
  refine ⟨hi, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hb)) R]
  have hval : (2⁻¹ * Real.exp (a / b)) * (-Real.exp (-b⁻¹ * R) / -b⁻¹) =
      (b / 2) * (Real.exp (a / b) * Real.exp (-b⁻¹ * R)) := by
    field_simp [hb.ne']
  rw [hval, ← Real.exp_add]
  congr 2; ring

/-- Integrability of `x ↦ 1 - M_g(x)` on `(R, ∞)` for `R ≥ a` (Appendix B, Lemma B.2). -/
theorem integrableOn_one_sub_mixtureCdf_Ioi {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) {R : ℝ} (hR : a ≤ R) :
    IntegrableOn (fun x : ℝ ↦ 1 - mixtureCdf b g x) (Set.Ioi R) := by
  refine (integrableOn_exp_tail_Ioi hb a R).1.mono'
    ((continuous_const.sub (continuous_mixtureCdf hb g)).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hnn : 0 ≤ 1 - mixtureCdf b g x := sub_nonneg.mpr ((isCdf_mixtureCdf b g).le_one x)
  rw [Real.norm_of_nonneg hnn]
  exact one_sub_mixtureCdf_le hb g (hR.trans (Set.mem_Ioi.mp hx).le)

/-- Right-tail integral bound (Appendix B, Lemma B.2, Eq. (30)):
for `R ≥ a`, `∫ x in Ioi R, (1 - M_g(x)) ≤ (b / 2) * exp (-(R - a) / b)`. -/
theorem setIntegral_one_sub_mixtureCdf_Ioi_le {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) {R : ℝ} (hR : a ≤ R) :
    ∫ x in Set.Ioi R, (1 - mixtureCdf b g x) ≤ (b / 2) * Real.exp (-(R - a) / b) := by
  refine (setIntegral_mono_on (integrableOn_one_sub_mixtureCdf_Ioi hb g hR)
    (integrableOn_exp_tail_Ioi hb a R).1 measurableSet_Ioi fun x hx ↦ ?_).trans_eq
    (integrableOn_exp_tail_Ioi hb a R).2
  exact one_sub_mixtureCdf_le hb g (hR.trans (Set.mem_Ioi.mp hx).le)

private lemma integrableOn_exp_tail_Iic {b : ℝ} (hb : 0 < b) (a R : ℝ) :
    IntegrableOn (fun x : ℝ ↦ 2⁻¹ * Real.exp (-(-x - a) / b)) (Set.Iic (-R)) ∧
      ∫ x in Set.Iic (-R), (2⁻¹ * Real.exp (-(-x - a) / b)) =
        (b / 2) * Real.exp (-(R - a) / b) := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-R) = Set.Ici R := by ext x; simp
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hIci_eq : Set.Ici R = {R} ∪ Set.Ioi R := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
  have hsing : IntegrableOn (fun x : ℝ ↦ 2⁻¹ * Real.exp (-(x - a) / b)) {R} :=
    integrableOn_singleton (x := R) (hx := by simp)
  have hIci_int : IntegrableOn (fun x : ℝ ↦ 2⁻¹ * Real.exp (-(x - a) / b)) (Set.Ici R) := by
    rw [hIci_eq]; exact hsing.union (integrableOn_exp_tail_Ioi hb a R).1
  have hIci_val : ∫ x in Set.Ici R, (2⁻¹ * Real.exp (-(x - a) / b)) =
      (b / 2) * Real.exp (-(R - a) / b) := by
    have hzero : ∫ x in ({R} : Set ℝ), (2⁻¹ * Real.exp (-(x - a) / b)) = 0 := by
      rw [Measure.restrict_singleton, integral_smul_measure, Real.volume_singleton,
        ENNReal.toReal_zero, zero_smul]
    rw [hIci_eq, setIntegral_union (Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr le_rfl))
      measurableSet_Ioi hsing (integrableOn_exp_tail_Ioi hb a R).1, hzero, zero_add]
    exact (integrableOn_exp_tail_Ioi hb a R).2
  have hcomp : (fun x : ℝ ↦ 2⁻¹ * Real.exp (-(-(-x) - a) / b)) =
      fun x : ℝ ↦ 2⁻¹ * Real.exp (-(x - a) / b) := funext fun x ↦ by rw [neg_neg]
  refine ⟨?_, ?_⟩
  · refine (hneg.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp ?_
    rw [hpre]; change IntegrableOn (fun x : ℝ ↦ 2⁻¹ * Real.exp (-(-(-x) - a) / b)) (Set.Ici R)
    rw [hcomp]; exact hIci_int
  · rw [← hneg.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ 2⁻¹ * Real.exp (-(-x - a) / b)) (Set.Iic (-R)), hpre]
    rw [hcomp]; exact hIci_val

/-- Integrability of `M_g` on `(-∞, -R]` for `R ≥ a` (Appendix B, Lemma B.2). -/
theorem integrableOn_mixtureCdf_Iic {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) {R : ℝ} (hR : a ≤ R) :
    IntegrableOn (mixtureCdf b g) (Set.Iic (-R)) := by
  have ha : 0 ≤ a := nonneg_of_wassersteinIcc g
  refine (integrableOn_exp_tail_Iic hb a R).1.mono'
    ((continuous_mixtureCdf hb g).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hx_le : x ≤ -a := (Set.mem_Iic.mp hx).trans (neg_le_neg hR)
  have hx0 : x ≤ 0 := hx_le.trans (neg_nonpos.mpr ha)
  rw [Real.norm_of_nonneg ((isCdf_mixtureCdf b g).nonneg x)]
  simpa [abs_of_nonpos hx0] using mixtureCdf_le hb g hx_le

/-- Left-tail integral bound (Appendix B, Lemma B.2, Eq. (30)):
for `R ≥ a`, `∫ x in Iic (-R), M_g(x) ≤ (b / 2) * exp (-(R - a) / b)`. -/
theorem setIntegral_mixtureCdf_Iic_le {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) {R : ℝ} (hR : a ≤ R) :
    ∫ x in Set.Iic (-R), mixtureCdf b g x ≤ (b / 2) * Real.exp (-(R - a) / b) := by
  have ha : 0 ≤ a := nonneg_of_wassersteinIcc g
  refine (setIntegral_mono_on (integrableOn_mixtureCdf_Iic hb g hR)
    (integrableOn_exp_tail_Iic hb a R).1 measurableSet_Iic fun x hx ↦ ?_).trans_eq
    (integrableOn_exp_tail_Iic hb a R).2
  have hx_le : x ≤ -a := (Set.mem_Iic.mp hx).trans (neg_le_neg hR)
  have hx0 : x ≤ 0 := hx_le.trans (neg_nonpos.mpr ha)
  simpa [abs_of_nonpos hx0] using mixtureCdf_le hb g hx_le

end LaplaceTails

/-! ### 2. Density $L^1$ error to released CDF $L^1$ error (Lemma 4.6) -/

section L1ToReleasedCdf

/-- Total variation / $L^1$ density distance `‖m_{g₁} - m_{g₂}‖₁` between privatized mixture
densities at scale `b`. -/
def l1DensityDist {a : ℝ} (b : ℝ) (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) : ℝ :=
  ∫ x : ℝ, |mixtureDensity b g₁ x - mixtureDensity b g₂ x|

/-- Definitional unfolding of `l1DensityDist`. -/
theorem l1DensityDist_def {a : ℝ} (b : ℝ) (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    l1DensityDist b g₁ g₂ = ∫ x : ℝ, |mixtureDensity b g₁ x - mixtureDensity b g₂ x| := by rfl

/-- Integrability of `x ↦ m_{g₁}(x) - m_{g₂}(x)`. -/
theorem integrable_mixtureDensity_sub {a : ℝ} (b : ℝ)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Integrable (fun x : ℝ ↦ mixtureDensity b g₁ x - mixtureDensity b g₂ x) :=
  (integrable_mixtureDensity b g₁).sub (integrable_mixtureDensity b g₂)

/-- Integrability of `x ↦ |m_{g₁}(x) - m_{g₂}(x)|`. -/
theorem integrable_abs_mixtureDensity_sub {a : ℝ} (b : ℝ)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Integrable (fun x : ℝ ↦ |mixtureDensity b g₁ x - mixtureDensity b g₂ x|) :=
  (integrable_mixtureDensity_sub b g₁ g₂).abs

/-- Nonnegativity of `l1DensityDist`. -/
theorem l1DensityDist_nonneg {a : ℝ} (b : ℝ) (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    0 ≤ l1DensityDist b g₁ g₂ :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Symmetry of `l1DensityDist`. -/
theorem l1DensityDist_comm {a : ℝ} (b : ℝ) (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    l1DensityDist b g₁ g₂ = l1DensityDist b g₂ g₁ :=
  integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _ _)

/-- Upper bound `l1DensityDist b g₁ g₂ ≤ 2` for `b > 0`. -/
theorem l1DensityDist_le_two {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    l1DensityDist b g₁ g₂ ≤ 2 := by
  have hm : ∀ x : ℝ, |mixtureDensity b g₁ x - mixtureDensity b g₂ x| ≤
      mixtureDensity b g₁ x + mixtureDensity b g₂ x := fun x ↦ by
    rw [abs_le]
    exact ⟨by linarith [mixtureDensity_nonneg b g₁ x, mixtureDensity_nonneg b g₂ x],
      by linarith [mixtureDensity_nonneg b g₁ x, mixtureDensity_nonneg b g₂ x]⟩
  calc l1DensityDist b g₁ g₂
      ≤ ∫ x : ℝ, (mixtureDensity b g₁ x + mixtureDensity b g₂ x) :=
        integral_mono (integrable_abs_mixtureDensity_sub b g₁ g₂)
          ((integrable_mixtureDensity b g₁).add (integrable_mixtureDensity b g₂)) hm
    _ = 1 + 1 := by
        rw [integral_add (integrable_mixtureDensity b g₁) (integrable_mixtureDensity b g₂),
          integral_mixtureDensity hb g₁, integral_mixtureDensity hb g₂]
    _ = 2 := by norm_num

/-- Total variation control of the CDF difference (`main.tex` L1265):
`|M_{g₁}(x) - M_{g₂}(x)| ≤ l1DensityDist b g₁ g₂ / 2` for every `x : ℝ`. -/
theorem abs_mixtureCdf_sub_le_half_l1 {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    |mixtureCdf b g₁ x - mixtureCdf b g₂ x| ≤ l1DensityDist b g₁ g₂ / 2 := by
  have hint := integrable_mixtureDensity_sub b g₁ g₂
  have hlhs : mixtureCdf b g₁ x - mixtureCdf b g₂ x =
      ∫ t in Set.Iic x, (mixtureDensity b g₁ t - mixtureDensity b g₂ t) := by
    rw [mixtureCdf_eq_setIntegral_Iic hb g₁ x, mixtureCdf_eq_setIntegral_Iic hb g₂ x,
      ← integral_sub (integrable_mixtureDensity b g₁).integrableOn
        (integrable_mixtureDensity b g₂).integrableOn]
  have hzero : ∫ t : ℝ, (mixtureDensity b g₁ t - mixtureDensity b g₂ t) = 0 := by
    rw [integral_sub (integrable_mixtureDensity b g₁) (integrable_mixtureDensity b g₂),
      integral_mixtureDensity hb g₁, integral_mixtureDensity hb g₂, sub_self]
  have hsplit := integral_add_compl (measurableSet_Iic (a := x)) hint
  rw [hzero] at hsplit
  have hrhs : mixtureCdf b g₁ x - mixtureCdf b g₂ x =
      -∫ t in (Set.Iic x)ᶜ, (mixtureDensity b g₁ t - mixtureDensity b g₂ t) := by
    linarith [hlhs, hsplit]
  have h1 : |mixtureCdf b g₁ x - mixtureCdf b g₂ x| ≤
      ∫ t in Set.Iic x, |mixtureDensity b g₁ t - mixtureDensity b g₂ t| := by
    rw [hlhs, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ Real.norm_eq_abs _
  have h2 : |mixtureCdf b g₁ x - mixtureCdf b g₂ x| ≤
      ∫ t in (Set.Iic x)ᶜ, |mixtureDensity b g₁ t - mixtureDensity b g₂ t| := by
    rw [hrhs, abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact setIntegral_congr_fun measurableSet_Iic.compl fun _ _ ↦ Real.norm_eq_abs _
  have hsum : (∫ t in Set.Iic x, |mixtureDensity b g₁ t - mixtureDensity b g₂ t|) +
      ∫ t in (Set.Iic x)ᶜ, |mixtureDensity b g₁ t - mixtureDensity b g₂ t| =
      l1DensityDist b g₁ g₂ :=
    integral_add_compl measurableSet_Iic (integrable_abs_mixtureDensity_sub b g₁ g₂)
  linarith

/-- Integrability of `x ↦ M_{g₁}(x) - M_{g₂}(x)` on `ℝ` when `b > 0`. -/
theorem integrable_mixtureCdf_sub {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Integrable (fun x : ℝ ↦ mixtureCdf b g₁ x - mixtureCdf b g₂ x) := by
  have ha : 0 ≤ a := nonneg_of_wassersteinIcc g₁
  have hIic : IntegrableOn (fun x : ℝ ↦ mixtureCdf b g₁ x - mixtureCdf b g₂ x)
      (Set.Iic (-a)) :=
    ((integrableOn_mixtureCdf_Iic hb g₁ le_rfl).add
      (integrableOn_mixtureCdf_Iic hb g₂ le_rfl)).mono'
      (((continuous_mixtureCdf hb g₁).sub
        (continuous_mixtureCdf hb g₂)).aestronglyMeasurable.restrict)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_sub_le_iff]
        simp only [Pi.add_apply]
        constructor <;>
          linarith [(isCdf_mixtureCdf b g₁).nonneg x, (isCdf_mixtureCdf b g₂).nonneg x])
  have hIoc : IntegrableOn (fun x : ℝ ↦ mixtureCdf b g₁ x - mixtureCdf b g₂ x)
      (Set.Ioc (-a) a) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioc])
      (((continuous_mixtureCdf hb g₁).sub
        (continuous_mixtureCdf hb g₂)).aestronglyMeasurable.restrict)
      1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_sub_le_iff]
        constructor <;> linarith [(isCdf_mixtureCdf b g₁).nonneg x,
          (isCdf_mixtureCdf b g₁).le_one x, (isCdf_mixtureCdf b g₂).nonneg x,
          (isCdf_mixtureCdf b g₂).le_one x])
  have hIoi : IntegrableOn (fun x : ℝ ↦ mixtureCdf b g₁ x - mixtureCdf b g₂ x) (Set.Ioi a) :=
    ((integrableOn_one_sub_mixtureCdf_Ioi hb g₁ le_rfl).add
      (integrableOn_one_sub_mixtureCdf_Ioi hb g₂ le_rfl)).mono'
      (((continuous_mixtureCdf hb g₁).sub
        (continuous_mixtureCdf hb g₂)).aestronglyMeasurable.restrict)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_sub_le_iff]
        simp only [Pi.add_apply]
        constructor <;>
          linarith [(isCdf_mixtureCdf b g₁).le_one x, (isCdf_mixtureCdf b g₂).le_one x])
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic (-a) ∪ (Set.Ioc (-a) a ∪ Set.Ioi a) by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi,
      true_iff]
    rcases le_or_gt x (-a) with h1 | h1
    · exact Or.inl h1
    · rcases le_or_gt x a with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr h2)]
  exact hIic.union (hIoc.union hIoi)

/-- Integrability of `x ↦ |M_{g₁}(x) - M_{g₂}(x)|` on `ℝ` when `b > 0`. -/
theorem integrable_abs_mixtureCdf_sub {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Integrable (fun x : ℝ ↦ |mixtureCdf b g₁ x - mixtureCdf b g₂ x|) :=
  (integrable_mixtureCdf_sub hb g₁ g₂).abs

/-- Truncated CDF $L^1$ bound (Lemma 4.6, Eq. (12)):
for `R ≥ a`, `∫ x, |M_{g₁}(x) - M_{g₂}(x)| ≤ R * d + 2 * b * exp (-(R - a) / b)`. -/
theorem l1_cdf_released_le_trunc {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) {R : ℝ} (hR : a ≤ R) :
    ∫ x : ℝ, |mixtureCdf b g₁ x - mixtureCdf b g₂ x| ≤
      R * l1DensityDist b g₁ g₂ + 2 * b * Real.exp (-(R - a) / b) := by
  have ha : 0 ≤ a := nonneg_of_wassersteinIcc g₁
  have hR0 : 0 ≤ R := ha.trans hR
  have hint := integrable_abs_mixtureCdf_sub hb g₁ g₂
  have hmid : ∫ x in Set.Ioc (-R) R, |mixtureCdf b g₁ x - mixtureCdf b g₂ x| ≤
      R * l1DensityDist b g₁ g₂ := by
    refine (setIntegral_mono_on hint.integrableOn
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun x _ ↦ abs_mixtureCdf_sub_le_half_l1 hb g₁ g₂ x).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hleft : ∫ x in Set.Iic (-R), |mixtureCdf b g₁ x - mixtureCdf b g₂ x| ≤
      b * Real.exp (-(R - a) / b) := by
    have hleft_int : IntegrableOn (fun x : ℝ ↦ mixtureCdf b g₁ x + mixtureCdf b g₂ x)
        (Set.Iic (-R)) :=
      (integrableOn_mixtureCdf_Iic hb g₁ hR).add (integrableOn_mixtureCdf_Iic hb g₂ hR)
    refine (setIntegral_mono_on hint.integrableOn hleft_int measurableSet_Iic
      fun x _ ↦ ?_).trans ?_
    · rw [abs_sub_le_iff]
      constructor <;> linarith [(isCdf_mixtureCdf b g₁).nonneg x, (isCdf_mixtureCdf b g₂).nonneg x]
    · rw [integral_add (integrableOn_mixtureCdf_Iic hb g₁ hR)
        (integrableOn_mixtureCdf_Iic hb g₂ hR)]
      linarith [setIntegral_mixtureCdf_Iic_le hb g₁ hR, setIntegral_mixtureCdf_Iic_le hb g₂ hR]
  have hright : ∫ x in Set.Ioi R, |mixtureCdf b g₁ x - mixtureCdf b g₂ x| ≤
      b * Real.exp (-(R - a) / b) := by
    have hright_int : IntegrableOn
        (fun x : ℝ ↦ (1 - mixtureCdf b g₁ x) + (1 - mixtureCdf b g₂ x)) (Set.Ioi R) :=
      (integrableOn_one_sub_mixtureCdf_Ioi hb g₁ hR).add
        (integrableOn_one_sub_mixtureCdf_Ioi hb g₂ hR)
    refine (setIntegral_mono_on hint.integrableOn hright_int measurableSet_Ioi
      fun x _ ↦ ?_).trans ?_
    · rw [abs_sub_le_iff]
      constructor <;> linarith [(isCdf_mixtureCdf b g₁).le_one x, (isCdf_mixtureCdf b g₂).le_one x]
    · rw [integral_add (integrableOn_one_sub_mixtureCdf_Ioi hb g₁ hR)
        (integrableOn_one_sub_mixtureCdf_Ioi hb g₂ hR)]
      linarith [setIntegral_one_sub_mixtureCdf_Ioi_le hb g₁ hR,
        setIntegral_one_sub_mixtureCdf_Ioi_le hb g₂ hR]
  have huniv : ∫ x : ℝ, |mixtureCdf b g₁ x - mixtureCdf b g₂ x| =
      (∫ x in Set.Iic (-R), |mixtureCdf b g₁ x - mixtureCdf b g₂ x|) +
        ((∫ x in Set.Ioc (-R) R, |mixtureCdf b g₁ x - mixtureCdf b g₂ x|) +
          (∫ x in Set.Ioi R, |mixtureCdf b g₁ x - mixtureCdf b g₂ x|)) := by
    rw [← setIntegral_univ, show (Set.univ : Set ℝ) = Set.Iic (-R) ∪ (Set.Ioc (-R) R ∪ Set.Ioi R)
      by ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi,
        true_iff]
         rcases le_or_gt x (-R) with h1 | h1
         · exact Or.inl h1
         · rcases le_or_gt x R with h2 | h2
           · exact Or.inr (Or.inl ⟨h1, h2⟩)
           · exact Or.inr (Or.inr h2)]
    rw [setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by
        rcases h2 with h2 | h2 <;> [linarith [Set.mem_Iic.mp h1, h2.1];
          linarith [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2]])
      (measurableSet_Ioc.union measurableSet_Ioi) hint.integrableOn hint.integrableOn]
    congr 1
    exact setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 ↦
        by linarith [h1.2, Set.mem_Ioi.mp h2])
      measurableSet_Ioi hint.integrableOn hint.integrableOn
  linarith

/-- Density $L^1$ to released CDF $L^1$ bound (Lemma 4.6, Eq. (13)):
for `0 < d < 1` with `d = l1DensityDist b g₁ g₂`,
`∫ x, |M_{g₁}(x) - M_{g₂}(x)| ≤ d * (a + b * log (1 / d) + 2 * b)`. -/
theorem l1_cdf_released_le {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (hd0 : 0 < l1DensityDist b g₁ g₂) (hd1 : l1DensityDist b g₁ g₂ < 1) :
    ∫ x : ℝ, |mixtureCdf b g₁ x - mixtureCdf b g₂ x| ≤
      l1DensityDist b g₁ g₂ * (a + b * Real.log (1 / l1DensityDist b g₁ g₂) + 2 * b) := by
  set d := l1DensityDist b g₁ g₂
  have hlog_pos : 0 < Real.log (1 / d) := Real.log_pos (one_lt_one_div hd0 hd1)
  have hR : a ≤ a + b * Real.log (1 / d) := by linarith [mul_pos hb hlog_pos]
  have hexp : Real.exp (-(a + b * Real.log (1 / d) - a) / b) = d := by
    rw [show -(a + b * Real.log (1 / d) - a) / b = -Real.log (1 / d) by field_simp [hb.ne']; ring,
      Real.exp_neg, Real.exp_log (div_pos one_pos hd0), one_div, inv_inv]
  exact (l1_cdf_released_le_trunc hb g₁ g₂ hR).trans_eq (by rw [hexp]; ring)

/-- Asymptotic multiplicative form of Eq. (13) for `0 < d ≤ exp (-1)` (`d = l1DensityDist b g₁ g₂`):
`∫ x, |M_{g₁}(x) - M_{g₂}(x)| ≤ 3 * (a + b * log (1 / d)) * d`. -/
theorem l1_cdf_released_le_mul {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (hd0 : 0 < l1DensityDist b g₁ g₂) (hd_exp : l1DensityDist b g₁ g₂ ≤ Real.exp (-1)) :
    ∫ x : ℝ, |mixtureCdf b g₁ x - mixtureCdf b g₂ x| ≤
      3 * (a + b * Real.log (1 / l1DensityDist b g₁ g₂)) * l1DensityDist b g₁ g₂ := by
  set d := l1DensityDist b g₁ g₂
  have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hd1 : d < 1 := lt_of_le_of_lt hd_exp hexp1
  have hlog1 : 1 ≤ Real.log (1 / d) := by
    have he1 : Real.exp 1 ≤ 1 / d := by
      rw [one_div, le_inv_comm₀ (Real.exp_pos 1) hd0, ← Real.exp_neg]
      exact hd_exp
    simpa using Real.log_le_log (Real.exp_pos 1) he1
  have ha : 0 ≤ a := nonneg_of_wassersteinIcc g₁
  have hbL : 2 * b ≤ 2 * b * Real.log (1 / d) := by nlinarith [hb.le, hlog1]
  have hinner : a + b * Real.log (1 / d) + 2 * b ≤ 3 * (a + b * Real.log (1 / d)) := by
    linarith
  have h2 : d * (a + b * Real.log (1 / d) + 2 * b) ≤ 3 * (a + b * Real.log (1 / d)) * d := by
    calc d * (a + b * Real.log (1 / d) + 2 * b)
        ≤ d * (3 * (a + b * Real.log (1 / d))) := mul_le_mul_of_nonneg_left hinner hd0.le
      _ = 3 * (a + b * Real.log (1 / d)) * d := by ring
  exact (l1_cdf_released_le hb g₁ g₂ hd0 hd1).trans h2

/-- If `l1DensityDist b g₁ g₂ = 0`, then `∫ x, |M_{g₁}(x) - M_{g₂}(x)| = 0`. -/
theorem l1_cdf_released_eq_zero_of_l1DensityDist_eq_zero {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (hd : l1DensityDist b g₁ g₂ = 0) :
    ∫ x : ℝ, |mixtureCdf b g₁ x - mixtureCdf b g₂ x| = 0 := by
  refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
  have hbound : ∀ k : ℕ, ∫ x : ℝ, |mixtureCdf b g₁ x - mixtureCdf b g₂ x| ≤
      (2 * b) * (Real.exp (-b⁻¹)) ^ k := fun k ↦ by
    have h1 := l1_cdf_released_le_trunc hb g₁ g₂
      (R := a + k) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rw [hd, mul_zero, zero_add] at h1
    refine h1.trans_eq ?_
    rw [show -((a + k : ℝ) - a) / b = (k : ℝ) * (-b⁻¹) by ring, Real.exp_nat_mul, mul_assoc]
  have htend : Tendsto (fun k : ℕ ↦ (2 * b) * (Real.exp (-b⁻¹)) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hb)))).const_mul (2 * b)
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

end L1ToReleasedCdf

/-! ### 3. Young's $L^1$ convolution & basic inversion (Lemma 4.2) -/

section BasicInversion

/-- Integrability of the convolution `x ↦ ∫ y, u (x - y) * v y` for `u, v ∈ L¹(ℝ)`. -/
theorem integrable_convolution_of_integrable {u v : ℝ → ℝ} (hu : Integrable u)
    (hv : Integrable v) : Integrable (fun x : ℝ ↦ ∫ y : ℝ, u (x - y) * v y) :=
  (hu.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hv).congr
    (ae_of_all _ fun _ ↦ MeasureTheory.convolution_mul_swap)

/-- Young's $L^1$ convolution inequality (Lemma 4.2 proof, L435):
`∫ x, |∫ y, u (x - y) * v y| ≤ (∫ x, |u x|) * (∫ y, |v y|)`. -/
theorem integral_abs_convolution_le {u v : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v) :
    ∫ x : ℝ, |∫ y : ℝ, u (x - y) * v y| ≤ (∫ x : ℝ, |u x|) * (∫ y : ℝ, |v y|) := by
  have hconv_abs : Integrable
      (MeasureTheory.convolution (fun z ↦ |u z|) (fun y ↦ |v y|)
        (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    hu.abs.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hv.abs
  have hae : ∀ᵐ x : ℝ, |∫ y : ℝ, u (x - y) * v y| ≤
      MeasureTheory.convolution (fun z ↦ |u z|) (fun y ↦ |v y|)
        (ContinuousLinearMap.mul ℝ ℝ) volume x := by
    filter_upwards [hu.abs.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) hv.abs]
      with x hx
    rw [MeasureTheory.convolution_mul_swap, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs, abs_mul])
  refine (integral_mono_ae (integrable_convolution_of_integrable hu hv).abs hconv_abs hae).trans_eq
    ?_
  simpa [ContinuousLinearMap.mul_apply'] using
    MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hu.abs hv.abs

/-- **Basic inversion inequality (Lemma 4.2)**:
for any `d : AdmissibleDeconvKernel`, `0 < b`, `0 < h`, and `g, g₀ ∈ 𝒫([-a, a])`,
`W₁(g, g₀) ≤ ‖B_{g,h}‖₁ + ‖B_{g₀,h}‖₁ + ‖M_g - M_{g₀}‖₁ ‖k₁‖₁ + ‖m_g - m_{g₀}‖₁ ‖K₂‖₁`. -/
theorem basic_inversion_ineq (d : AdmissibleDeconvKernel) {a b h : ℝ} (hb : 0 < b)
    (hh : 0 < h) (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    dist g g₀ ≤ (∫ x : ℝ, |biasFunc d h g x|) + (∫ x : ℝ, |biasFunc d h g₀ x|) +
      (∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x|) * (∫ x : ℝ, |k1 d h b x|) +
      l1DensityDist b g g₀ * (∫ x : ℝ, |K2 d h b x|) := by
  let uM : ℝ → ℝ := fun z ↦ mixtureCdf b g z - mixtureCdf b g₀ z
  let um : ℝ → ℝ := fun z ↦ mixtureDensity b g z - mixtureDensity b g₀ z
  let cM : ℝ → ℝ := fun x ↦ ∫ y : ℝ, uM (x - y) * k1 d h b y
  let cm : ℝ → ℝ := fun x ↦ ∫ y : ℝ, um (x - y) * K2 d h b y
  have huM_int : Integrable uM := integrable_mixtureCdf_sub hb g g₀
  have hum_int : Integrable um := integrable_mixtureDensity_sub b g g₀
  have hk1_int : Integrable (k1 d h b) := integrable_k1 d h hb
  have hK2_int : Integrable (K2 d h b) := integrable_K2 d hh hb
  have hcM_int : Integrable cM := integrable_convolution_of_integrable huM_int hk1_int
  have hcm_int : Integrable cm := integrable_convolution_of_integrable hum_int hK2_int
  have hb1_int : Integrable (biasFunc d h g) := integrable_biasFunc d hh g
  have hb2_int : Integrable (biasFunc d h g₀) := integrable_biasFunc d hh g₀
  have hpt : ∀ x : ℝ, |g.cdf x - g₀.cdf x| ≤
      |biasFunc d h g x| + |biasFunc d h g₀ x| + |cM x| + |cm x| := fun x ↦ by
    rw [freq_split_diff_decomp d hb hh g g₀ x]
    have h1 := abs_add_le (biasFunc d h g x - biasFunc d h g₀ x + cM x) (cm x)
    have h2 := abs_add_le (biasFunc d h g x - biasFunc d h g₀ x) (cM x)
    have h3 := abs_sub (biasFunc d h g x) (biasFunc d h g₀ x)
    linarith
  have hint12 : Integrable (fun x : ℝ ↦ |biasFunc d h g x| + |biasFunc d h g₀ x|) :=
    hb1_int.abs.add hb2_int.abs
  have hint123 : Integrable (fun x : ℝ ↦ |biasFunc d h g x| + |biasFunc d h g₀ x| + |cM x|) :=
    hint12.add hcM_int.abs
  have hsum_int : Integrable (fun x : ℝ ↦
      |biasFunc d h g x| + |biasFunc d h g₀ x| + |cM x| + |cm x|) :=
    hint123.add hcm_int.abs
  rw [wassersteinDist_eq_integral_abs_cdf_sub g g₀]
  refine (integral_mono (integrable_abs_cdf_sub g g₀) hsum_int hpt).trans ?_
  rw [integral_add hint123 hcm_int.abs, integral_add hint12 hcM_int.abs,
    integral_add hb1_int.abs hb2_int.abs]
  have hcM_le := integral_abs_convolution_le huM_int hk1_int
  have hcm_le := integral_abs_convolution_le hum_int hK2_int
  dsimp only [cM, cm, uM, um] at hcM_le hcm_le ⊢
  rw [← l1DensityDist_def b g g₀] at hcm_le
  linarith [hcM_le, hcm_le]

end BasicInversion

/-! ### 4. Main & optimized deconvolution (Theorem 4.7, Corollary 4.8) -/

section MainDeconvolutionBounds

/-- First deconvolution inequality (Theorem 4.7, first line) with an explicit
universal constant `C > 0` independent of `a, b, h, g, g₀`. -/
theorem deconv_main_cdf :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b h : ℝ}, 0 < b → 0 < h → h < b / 2 →
      ∀ g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a,
        dist g g₀ ≤ C * (h + (∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x|) +
          b ^ 2 * |Real.log (h / b)| * h⁻¹ * l1DensityDist b g g₀) := by
  let d := canonicalDeconvKernel
  obtain ⟨C1, hC1_nn, hC1⟩ := k1_l1_le d
  obtain ⟨C2, hC2_nn, hC2⟩ := K2_l1_le d
  let M1 : ℝ := ∫ x : ℝ, |x| * |d.k x|
  have hM1_nn : 0 ≤ M1 := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  let C : ℝ := max (max (2 * M1) C1) C2 + 1
  refine ⟨C, by positivity, fun {a b h} hb hh hlt g g₀ ↦ ?_⟩
  have hη : h / b < 1 / 2 := (div_lt_iff₀ hb).mpr (by linarith)
  have hinv := basic_inversion_ineq d hb hh g g₀
  have hB1 : ∫ x : ℝ, |biasFunc d h g x| ≤ M1 * h := biasFunc_l1_le d hh g
  have hB2 : ∫ x : ℝ, |biasFunc d h g₀ x| ≤ M1 * h := biasFunc_l1_le d hh g₀
  have hk1 : ∫ x : ℝ, |k1 d h b x| ≤ C1 := hC1 hb hh hη
  have hK2 : ∫ x : ℝ, |K2 d h b x| ≤ C2 * b ^ 2 * |Real.log (h / b)| * h⁻¹ := hC2 hb hh hη
  have hM_nn : 0 ≤ ∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hd_nn : 0 ≤ l1DensityDist b g g₀ := l1DensityDist_nonneg b g g₀
  have hC_M1 : 2 * M1 ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (by linarith))
  have hC_C1 : C1 ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (by linarith))
  have hC_C2 : C2 ≤ C := (le_max_right _ _).trans (by linarith)
  calc dist g g₀
      ≤ (∫ x : ℝ, |biasFunc d h g x|) + (∫ x : ℝ, |biasFunc d h g₀ x|) +
          (∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x|) * (∫ x : ℝ, |k1 d h b x|) +
          l1DensityDist b g g₀ * (∫ x : ℝ, |K2 d h b x|) := hinv
    _ ≤ M1 * h + M1 * h + (∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x|) * C1 +
          l1DensityDist b g g₀ * (C2 * b ^ 2 * |Real.log (h / b)| * h⁻¹) := by
        gcongr
    _ = (2 * M1) * h + C1 * (∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x|) +
          C2 * (b ^ 2 * |Real.log (h / b)| * h⁻¹ * l1DensityDist b g g₀) := by ring
    _ ≤ C * h + C * (∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x|) +
          C * (b ^ 2 * |Real.log (h / b)| * h⁻¹ * l1DensityDist b g g₀) := by
        gcongr
    _ = C * (h + (∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x|) +
          b ^ 2 * |Real.log (h / b)| * h⁻¹ * l1DensityDist b g g₀) := by ring

/-- Identifiability in `W₁` from mixture density equality: if `l1DensityDist b g g₀ = 0`, then
`dist g g₀ = 0`. -/
theorem wassersteinDist_eq_zero_of_l1DensityDist_eq_zero {a b : ℝ} (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (hd : l1DensityDist b g g₀ = 0) :
    dist g g₀ = 0 := by
  obtain ⟨C, _, hmain⟩ := deconv_main_cdf
  have hM0 : ∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x| = 0 :=
    l1_cdf_released_eq_zero_of_l1DensityDist_eq_zero hb g g₀ hd
  refine le_antisymm ?_ dist_nonneg
  have hstep : ∀ k : ℕ, dist g g₀ ≤ C * (b / (4 * ((k : ℝ) + 1))) := fun k ↦ by
    have hk_pos : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
    have hh : 0 < b / (4 * ((k : ℝ) + 1)) := div_pos hb hk_pos
    have hlt : b / (4 * ((k : ℝ) + 1)) < b / 2 := by
      rw [div_lt_div_iff₀ hk_pos two_pos]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hbound := hmain hb hh hlt g g₀
    rw [hM0, hd, mul_zero, add_zero, add_zero] at hbound
    exact hbound
  have htend : Tendsto (fun k : ℕ ↦ C * (b / (4 * ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h0.const_mul (C * (b / 4))
  exact ge_of_tendsto htend (Eventually.of_forall hstep)

/-- **Main deconvolution inequality (Theorem 4.7, Eq. (14))**:
there exists a universal constant `C > 0` independent of `(a, b, h, g, g₀)` such that for
`0 < b`, `0 < h < b / 2`, and `0 < d < 1` (`d = l1DensityDist b g g₀`),
`W₁(g, g₀) ≤ C * (h + (a + b * log (1 / d)) * d + b² * |log (h / b)| * h⁻¹ * d)`. -/
theorem deconv_main :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b h : ℝ}, 0 < b → 0 < h → h < b / 2 →
      ∀ g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a,
        let d := l1DensityDist b g g₀
        0 < d → d < 1 →
          dist g g₀ ≤ C * (h + (a + b * Real.log (1 / d)) * d +
            b ^ 2 * |Real.log (h / b)| * h⁻¹ * d) := by
  obtain ⟨C₀, hC₀, hcdf⟩ := deconv_main_cdf
  let K : ℝ := 1 + 2 * (Real.log 2)⁻¹
  refine ⟨C₀ * K, by positivity, ?_⟩
  intro a b h hb hh hlt g g₀ d hd0 hd1
  have h1 := hcdf hb hh hlt g g₀
  have h2 := l1_cdf_released_le hb g g₀ hd0 hd1
  have hη_pos : 0 < h / b := div_pos hh hb
  have hη_lt : h / b < 1 / 2 := (div_lt_iff₀ hb).mpr (by linarith)
  have hη_lt1 : h / b < 1 := lt_trans hη_lt (by norm_num)
  have hlog2 : Real.log 2 ≤ |Real.log (h / b)| := by
    rw [abs_of_neg (Real.log_neg hη_pos hη_lt1), ← Real.log_inv]
    exact Real.log_le_log (by norm_num)
      ((le_inv_comm₀ (by norm_num) hη_pos).mpr (by linarith [hη_lt]))
  have hb_absorb : 2 * b * d ≤ 2 * (Real.log 2)⁻¹ * (b ^ 2 * |Real.log (h / b)| * h⁻¹ * d) := by
    have hfrac : 1 ≤ b * |Real.log (h / b)| * h⁻¹ * (Real.log 2)⁻¹ := by
      have hdiv : 1 ≤ b * h⁻¹ := (one_le_div hh).mpr (by linarith)
      have hlog_ge : 1 ≤ |Real.log (h / b)| * (Real.log 2)⁻¹ :=
        (one_le_div (Real.log_pos one_lt_two)).mpr hlog2 |>.trans_eq (div_eq_mul_inv _ _)
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (b * h⁻¹) * (|Real.log (h / b)| * (Real.log 2)⁻¹) := by gcongr
        _ = b * |Real.log (h / b)| * h⁻¹ * (Real.log 2)⁻¹ := by ring
    calc 2 * b * d = (2 * b * d) * 1 := (mul_one _).symm
      _ ≤ (2 * b * d) * (b * |Real.log (h / b)| * h⁻¹ * (Real.log 2)⁻¹) := by gcongr
      _ = 2 * (Real.log 2)⁻¹ * (b ^ 2 * |Real.log (h / b)| * h⁻¹ * d) := by ring
  have ha : 0 ≤ a := nonneg_of_wassersteinIcc g
  have hlogd : 0 ≤ Real.log (1 / d) := (Real.log_pos (one_lt_one_div hd0 hd1)).le
  have hterm : d * (a + b * Real.log (1 / d) + 2 * b) ≤
      (a + b * Real.log (1 / d)) * d +
        2 * (Real.log 2)⁻¹ * (b ^ 2 * |Real.log (h / b)| * h⁻¹ * d) := by
    linarith [show d * (a + b * Real.log (1 / d) + 2 * b) =
      (a + b * Real.log (1 / d)) * d + 2 * b * d by ring]
  have hcomb : h + (∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x|) +
      b ^ 2 * |Real.log (h / b)| * h⁻¹ * d ≤
      K * (h + (a + b * Real.log (1 / d)) * d + b ^ 2 * |Real.log (h / b)| * h⁻¹ * d) := by
    have hK_ge1 : 1 ≤ K := by
      dsimp [K]
      linarith [inv_pos.mpr (Real.log_pos one_lt_two)]
    have hnonneg1 : 0 ≤ (a + b * Real.log (1 / d)) * d := by positivity
    have hnonneg2 : 0 ≤ b ^ 2 * |Real.log (h / b)| * h⁻¹ * d := by positivity
    have hbig : h + (∫ x : ℝ, |mixtureCdf b g x - mixtureCdf b g₀ x|) +
        b ^ 2 * |Real.log (h / b)| * h⁻¹ * d ≤
        h + d * (a + b * Real.log (1 / d) + 2 * b) +
          b ^ 2 * |Real.log (h / b)| * h⁻¹ * d := by
      dsimp [d]; linarith [h2]
    have hbound2 : h + d * (a + b * Real.log (1 / d) + 2 * b) +
        b ^ 2 * |Real.log (h / b)| * h⁻¹ * d ≤
        h + (a + b * Real.log (1 / d)) * d + K * (b ^ 2 * |Real.log (h / b)| * h⁻¹ * d) := by
      dsimp [K]; linarith
    have hK_bd : h + (a + b * Real.log (1 / d)) * d +
        K * (b ^ 2 * |Real.log (h / b)| * h⁻¹ * d) ≤
        K * (h + (a + b * Real.log (1 / d)) * d + b ^ 2 * |Real.log (h / b)| * h⁻¹ * d) := by
      nlinarith [hh.le, hnonneg1, hnonneg2, hK_ge1]
    exact hbig.trans (hbound2.trans hK_bd)
  exact h1.trans ((mul_le_mul_of_nonneg_left hcomb hC₀.le).trans_eq (by ring))

/-- **Optimized-bandwidth deconvolution inequality (Corollary 4.8, Eq. (15))**:
there exist universal constants `d₀ ∈ (0, 1)` and `C > 0` independent of `(a, b, g, g₀)` such that
whenever `0 ≤ d ≤ d₀` (`d = l1DensityDist b g g₀`),
`W₁(g, g₀) ≤ C * (a * d + b * √(d * log (1 / d)))`. -/
theorem deconv_optimized :
    ∃ d₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ {a b : ℝ}, 0 < b →
      ∀ g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a,
        let d := l1DensityDist b g g₀
        0 ≤ d → d ≤ d₀ →
          dist g g₀ ≤ C * (a * d + b * Real.sqrt (d * Real.log (1 / d))) := by
  obtain ⟨C₀, hC₀, hmain⟩ := deconv_main
  let d₀ : ℝ := Real.exp (-4)
  have hd₀_pos : 0 < d₀ := Real.exp_pos (-4)
  have hd₀_lt : d₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨d₀, ⟨hd₀_pos, hd₀_lt⟩, 3 * C₀, by positivity, ?_⟩
  intro a b hb g g₀ d _ hd_le
  rcases eq_or_lt_of_le (l1DensityDist_nonneg b g g₀) with hd0 | hd_pos
  · rw [wassersteinDist_eq_zero_of_l1DensityDist_eq_zero hb g g₀ hd0.symm]
    dsimp [d]
    rw [← hd0]
    simp
  · have hd_lt1 : d < 1 := lt_of_le_of_lt hd_le hd₀_lt
    let t : ℝ := Real.log (1 / d)
    have ht_ge4 : 4 ≤ t := by
      have hexp4 : Real.exp 4 ≤ 1 / d := by
        rw [one_div, le_inv_comm₀ (Real.exp_pos 4) hd_pos, ← Real.exp_neg]
        exact hd_le
      simpa [t] using Real.log_le_log (Real.exp_pos 4) hexp4
    have hexp_half : 1 + t ≤ Real.exp (t / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := t / 2) (by linarith) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      norm_num [Nat.factorial] at hsum
      nlinarith
    have hexp_t : 4 * t < 1 / d := by
      have hsq : (1 + t) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hexp_half 2
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (t / 2) = t by norm_num; ring,
        Real.exp_log (one_div_pos.mpr hd_pos)] at hsq
      nlinarith
    have hdt_pos : 0 < d * t := mul_pos hd_pos (by linarith)
    have hdt_lt : d * t < 1 / 4 := by
      have := mul_lt_mul_of_pos_left hexp_t hd_pos
      rw [mul_one_div_cancel hd_pos.ne'] at this
      linarith
    let s : ℝ := Real.sqrt (d * t)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdt_pos
    have hs_lt : s < 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt hdt_pos.le (by linarith)
    let h : ℝ := b * s
    have hh_pos : 0 < h := mul_pos hb hs_pos
    have hh_lt : h < b / 2 := by
      calc h = b * s := rfl
        _ < b * (1 / 2) := mul_lt_mul_of_pos_left hs_lt hb
        _ = b / 2 := by ring
    have hdt_le_s : d * t ≤ s := by
      have : s ^ 2 = d * t := Real.sq_sqrt hdt_pos.le
      nlinarith [hs_lt]
    have hlog_hb : |Real.log (h / b)| ≤ t := by
      have hhb_eq : h / b = s := by dsimp [h]; field_simp [hb.ne']
      rw [hhb_eq, abs_of_neg (Real.log_neg hs_pos (lt_trans hs_lt (by norm_num))), ← Real.log_inv]
      have hs_inv : s⁻¹ ^ 2 = 1 / (d * t) := by
        rw [inv_pow, Real.sq_sqrt hdt_pos.le, one_div]
      have hlog_sq : 2 * Real.log s⁻¹ = Real.log (1 / (d * t)) := by
        rw [show (2 : ℝ) * Real.log s⁻¹ = ((2 : ℕ) : ℝ) * Real.log s⁻¹ by norm_num,
          ← Real.log_pow, hs_inv]
      have hlog_split : Real.log (1 / (d * t)) = t - Real.log t := by
        rw [one_div, mul_inv, Real.log_mul (inv_ne_zero hd_pos.ne') (inv_ne_zero (by linarith)),
          Real.log_inv, Real.log_inv]
        dsimp [t, d]
        rw [one_div, Real.log_inv]
        ring
      have ht_log_pos : 0 < Real.log t := Real.log_pos (by linarith)
      linarith
    have h3 : b ^ 2 * |Real.log (h / b)| * h⁻¹ * d ≤ b * s := by
      have h3' : b ^ 2 * |Real.log (h / b)| * h⁻¹ * d ≤ b ^ 2 * t * h⁻¹ * d := by gcongr
      refine h3'.trans_eq ?_
      have hmul : b ^ 2 * t * h⁻¹ * d = b * ((d * t) * s⁻¹) := by
        dsimp [h]; field_simp [hb.ne', hs_pos.ne']
      rw [hmul, ← Real.sq_sqrt hdt_pos.le, show s = Real.sqrt (d * t) from rfl, sq, mul_assoc,
        mul_inv_cancel₀ hs_pos.ne', mul_one]
    have h1 := hmain hb hh_pos hh_lt g g₀ hd_pos hd_lt1
    have h2 : (a + b * t) * d ≤ a * d + b * s := by
      calc (a + b * t) * d = a * d + b * (d * t) := by ring
        _ ≤ a * d + b * s := by gcongr
    have ha : 0 ≤ a := nonneg_of_wassersteinIcc g
    have hsum : h + (a + b * t) * d + b ^ 2 * |Real.log (h / b)| * h⁻¹ * d ≤
        3 * (a * d + b * s) := by
      have : h = b * s := rfl
      linarith [mul_nonneg ha hd_pos.le]
    exact h1.trans ((mul_le_mul_of_nonneg_left hsum hC₀.le).trans_eq (by ring))

/-- Unconditional non-degenerate joint-hypothesis witness for `deconv_main`
(Theorem 4.7) and `deconv_optimized` (Corollary 4.8):
for every `d₀ > 0`, there exist `a > 0`, `b > 0`, `h ∈ (0, b / 2)`, and distinct
`g, g₀ : WassersteinIcc 1 (-a) a` with `0 < l1DensityDist b g g₀ ≤ min d₀ (1 / 2)`. -/
theorem exists_nontrivial_deconv_witness {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ (a b h : ℝ) (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a),
      0 < a ∧ 0 < b ∧ 0 < h ∧ h < b / 2 ∧ g ≠ g₀ ∧
        0 < l1DensityDist b g g₀ ∧ l1DensityDist b g g₀ ≤ min d₀ (1 / 2) := by
  let m : ℝ := min d₀ (1 / 2)
  have hm_pos : 0 < m := lt_min hd₀ (by norm_num)
  have hm_le : m ≤ 1 / 2 := min_le_right d₀ (1 / 2)
  let ε : ℝ := m / 2
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by dsimp [ε]; linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 : ℝ)) 1 := ⟨by norm_num, by norm_num⟩
  have hε_mem : ε ∈ Set.Icc (-(1 : ℝ)) 1 := ⟨by linarith, by linarith⟩
  let g₀ : MeasureTheory.WassersteinIcc 1 (-(1 : ℝ)) 1 :=
    MeasureTheory.WassersteinIcc.dirac 0 h0_mem
  let g : MeasureTheory.WassersteinIcc 1 (-(1 : ℝ)) 1 :=
    MeasureTheory.WassersteinIcc.dirac ε hε_mem
  have hne : g ≠ g₀ := by
    intro h_eq
    have hcdf : g.cdf 0 = g₀.cdf 0 :=
      congrFun (congrArg MeasureTheory.WassersteinIcc.cdf h_eq) 0
    rw [MeasureTheory.WassersteinIcc.cdf_dirac ε hε_mem 0,
      MeasureTheory.WassersteinIcc.cdf_dirac 0 h0_mem 0] at hcdf
    simp [not_le.mpr hε_pos] at hcdf
  refine ⟨1, 1, 1 / 4, g, g₀, zero_lt_one, zero_lt_one, by norm_num, by norm_num, hne, ?_, ?_⟩
  · refine lt_of_le_of_ne (l1DensityDist_nonneg 1 g g₀) (Ne.symm fun hd_eq ↦ ?_)
    have hdist0 : dist g g₀ = 0 :=
      wassersteinDist_eq_zero_of_l1DensityDist_eq_zero zero_lt_one g g₀ hd_eq
    exact hne (dist_eq_zero.mp hdist0)
  · have hdens_dirac : ∀ (c : ℝ) (hc : c ∈ Set.Icc (-(1 : ℝ)) 1) (x : ℝ),
        mixtureDensity 1 (MeasureTheory.WassersteinIcc.dirac c hc) x = laplaceKernel 1 (x - c) :=
      fun c hc x ↦ by
        rw [mixtureDensity_def, MeasureTheory.WassersteinIcc.toMeasure_dirac, integral_dirac]
    have hexp_pt : ∀ u v : ℝ,
        |Real.exp (-u) - Real.exp (-v)| ≤ (Real.exp (-u) + Real.exp (-v)) * |u - v| := by
      have haux : ∀ u v : ℝ, u ≤ v →
          |Real.exp (-u) - Real.exp (-v)| ≤ (Real.exp (-u) + Real.exp (-v)) * |u - v| := by
        intro u v huv
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))),
          abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
        have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by
          linarith [Real.add_one_le_exp (-(v - u))]
        have hdiff : Real.exp (-u) - Real.exp (-v) =
            Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
        rw [hdiff]
        have hle1 : Real.exp (-u) * (1 - Real.exp (-(v - u))) ≤ Real.exp (-u) * (v - u) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        have hle2 : Real.exp (-u) * (v - u) ≤ (Real.exp (-u) + Real.exp (-v)) * (v - u) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_nonneg _))
            (sub_nonneg.mpr huv)
        exact hle1.trans hle2
      intro u v
      rcases le_total u v with huv | huv
      · exact haux u v huv
      · rw [abs_sub_comm (Real.exp (-u)), abs_sub_comm u v, add_comm (Real.exp (-u))]
        exact haux v u huv
    have hpt : ∀ x : ℝ, |mixtureDensity 1 g x - mixtureDensity 1 g₀ x| ≤
        ε * (laplaceKernel 1 (x - ε) + laplaceKernel 1 x) := fun x ↦ by
      rw [hdens_dirac ε hε_mem x, hdens_dirac 0 h0_mem x, sub_zero,
        laplaceKernel_of_pos zero_lt_one (x - ε), laplaceKernel_of_pos zero_lt_one x]
      simp only [mul_one, div_one, ← mul_sub, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), ← mul_add]
      have habs_diff : abs (|x - ε| - |x|) ≤ ε := by
        simpa [sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos] using
          abs_abs_sub_abs_le_abs_sub (x - ε) x
      calc 2⁻¹ * |Real.exp (-|x - ε|) - Real.exp (-|x|)|
          ≤ 2⁻¹ * ((Real.exp (-|x - ε|) + Real.exp (-|x|)) * abs (|x - ε| - |x|)) :=
            mul_le_mul_of_nonneg_left (hexp_pt |x - ε| |x|) (by positivity)
        _ ≤ 2⁻¹ * ((Real.exp (-|x - ε|) + Real.exp (-|x|)) * ε) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left habs_diff (by positivity)) (by positivity)
        _ = ε * (2⁻¹ * (Real.exp (-|x - ε|) + Real.exp (-|x|))) := by ring
    have hint_shift : Integrable (fun x : ℝ ↦ laplaceKernel 1 (x - ε)) :=
      (integrable_laplaceKernel 1).comp_sub_right ε
    have hint_rhs : Integrable (fun x : ℝ ↦ ε * (laplaceKernel 1 (x - ε) + laplaceKernel 1 x)) :=
      (hint_shift.add (integrable_laplaceKernel 1)).const_mul ε
    calc l1DensityDist 1 g g₀
        ≤ ∫ x : ℝ, ε * (laplaceKernel 1 (x - ε) + laplaceKernel 1 x) :=
          integral_mono (integrable_abs_mixtureDensity_sub 1 g g₀) hint_rhs hpt
      _ = ε * ((∫ x : ℝ, laplaceKernel 1 (x - ε)) + ∫ x : ℝ, laplaceKernel 1 x) := by
          rw [integral_const_mul, integral_add hint_shift (integrable_laplaceKernel 1)]
      _ = ε * (1 + 1) := by
          rw [integral_sub_right_eq_self (laplaceKernel 1) ε, integral_laplaceKernel zero_lt_one]
      _ = min d₀ (1 / 2) := by dsimp [ε, m]; ring

end MainDeconvolutionBounds

end Papers.arxiv_2608_25997
