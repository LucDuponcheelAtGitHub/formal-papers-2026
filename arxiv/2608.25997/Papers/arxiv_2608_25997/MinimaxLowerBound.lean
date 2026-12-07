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

public import Papers.arxiv_2608_25997.Model
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
public import Mathlib.Order.LiminfLimsup

import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel

/-!
# Minimax Lower Bound under $\sqrt{n}$-Scale Laplace Noise

Formalizes Section 5 and Appendix C of Xiong, Ju, and Rao,
"Statistical Properties of Nonparametric MLE under Laplace Noise" (`arXiv:2608.25997`):
Bretagnolle–Huber (Appendix C, Lemma C.4, `bretagnolleHuber_inequality_set`, L1468–1478), two-point
separation and Laplace KL bounds (Eq. (35), Eq. (37), L1482–1507), and impossibility of
uniformly consistent $W_1$-estimation under $b_n \ge c \sqrt{n}$ (Theorem 5.4, Eq. (20),
L612–631, L1482–1546) and privacy budget $\epsilon_n \lesssim n^{-1/2}$ (L630).

## Formalization notes: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2608_25997

/-! ### 1. Bretagnolle–Huber inequality -/

section BretagnolleHuber

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Set form of the Bretagnolle–Huber inequality: `2⁻¹ * exp (-KL(P ‖ Q)) ≤ P(sᶜ) + Q(s)`. -/
theorem bretagnolleHuber_inequality_set (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hfin : InformationTheory.klDiv P Q ≠ ⊤)
    {s : Set Ω} (hs : MeasurableSet s) :
    2⁻¹ * Real.exp (-(InformationTheory.klDiv P Q).toReal) ≤ P.real sᶜ + Q.real s :=
  InformationTheory.half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add hfin hs

/-- Unconditional guarded set form of Bretagnolle–Huber (`klDiv P Q = ⊤` → `0`). -/
theorem bretagnolleHuber_inequality_set_guarded (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {s : Set Ω} (hs : MeasurableSet s) :
    (if InformationTheory.klDiv P Q = ⊤ then 0
      else 2⁻¹ * Real.exp (-(InformationTheory.klDiv P Q).toReal)) ≤ P.real sᶜ + Q.real s := by
  split_ifs with hfin
  exacts [add_nonneg measureReal_nonneg measureReal_nonneg,
    bretagnolleHuber_inequality_set P Q hfin hs]

/-- Boolean-test form of the Bretagnolle–Huber inequality for measurable `φ : Ω → Bool`. -/
theorem bretagnolleHuber_inequality_bool (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hfin : InformationTheory.klDiv P Q ≠ ⊤)
    {φ : Ω → Bool} (hφ : Measurable φ) :
    2⁻¹ * Real.exp (-(InformationTheory.klDiv P Q).toReal) ≤
      P.real {ω | φ ω = false} + Q.real {ω | φ ω = true} := by
  rw [show {ω | φ ω = false} = {ω | φ ω = true}ᶜ from by ext ω; cases φ ω <;> simp]
  exact bretagnolleHuber_inequality_set P Q hfin (hφ (MeasurableSet.singleton true))

/-- Real binary-test form of Bretagnolle–Huber (Appendix C, Lemma C.4) for `{0, 1}`-valued tests.
-/
theorem bretagnolleHuber_inequality (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hfin : InformationTheory.klDiv P Q ≠ ⊤)
    {φ : Ω → ℝ} (hφ : Measurable φ) (hbin : ∀ ω, φ ω = 0 ∨ φ ω = 1) :
    2⁻¹ * Real.exp (-(InformationTheory.klDiv P Q).toReal) ≤
      P.real {ω | φ ω = 0} + Q.real {ω | φ ω = 1} := by
  rw [show {ω | φ ω = 0} = {ω | φ ω = 1}ᶜ from by ext ω; rcases hbin ω with h | h <;> simp [h]]
  exact bretagnolleHuber_inequality_set P Q hfin (hφ (measurableSet_singleton 1))

/-- Natural-number binary-test form of Bretagnolle–Huber for `{0, 1}`-valued tests. -/
theorem bretagnolleHuber_inequality_nat (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hfin : InformationTheory.klDiv P Q ≠ ⊤)
    {φ : Ω → ℕ} (hφ : Measurable φ) (hbin : ∀ ω, φ ω = 0 ∨ φ ω = 1) :
    2⁻¹ * Real.exp (-(InformationTheory.klDiv P Q).toReal) ≤
      P.real {ω | φ ω = 0} + Q.real {ω | φ ω = 1} := by
  rw [show {ω | φ ω = 0} = {ω | φ ω = 1}ᶜ from by ext ω; rcases hbin ω with h | h <;> simp [h]]
  exact bretagnolleHuber_inequality_set P Q hfin (hφ (MeasurableSet.singleton 1))

/-- Unconditional guarded real binary-test form of the Bretagnolle–Huber inequality. -/
theorem bretagnolleHuber_inequality_guarded (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {φ : Ω → ℝ} (hφ : Measurable φ)
    (hbin : ∀ ω, φ ω = 0 ∨ φ ω = 1) :
    (if InformationTheory.klDiv P Q = ⊤ then 0
      else 2⁻¹ * Real.exp (-(InformationTheory.klDiv P Q).toReal)) ≤
      P.real {ω | φ ω = 0} + Q.real {ω | φ ω = 1} := by
  split_ifs with hfin
  exacts [add_nonneg measureReal_nonneg measureReal_nonneg,
    bretagnolleHuber_inequality P Q hfin hφ hbin]

end BretagnolleHuber

/-! ### 2. Two-point hypotheses, mixture laws, and Laplace KL calculation -/

section TwoPointLaplaceKL

/-- Upper boundary point mass `g_+ = δ_a` in `MeasureTheory.WassersteinIcc 1 (-a) a`. -/
def gPlus {a : ℝ} (ha : 0 ≤ a) : MeasureTheory.WassersteinIcc 1 (-a) a :=
  MeasureTheory.WassersteinIcc.dirac a ⟨by linarith, le_rfl⟩

/-- Definitional unfolding of `gPlus`. -/
theorem gPlus_def {a : ℝ} (ha : 0 ≤ a) :
    gPlus ha = MeasureTheory.WassersteinIcc.dirac a ⟨by linarith, le_rfl⟩ := by rfl

/-- Underlying Borel measure of `gPlus`. -/
@[simp]
theorem toMeasure_gPlus {a : ℝ} (ha : 0 ≤ a) : (gPlus ha).toMeasure = Measure.dirac a :=
  MeasureTheory.WassersteinIcc.toMeasure_dirac a ⟨by linarith, le_rfl⟩

/-- Lower boundary point mass `g_- = δ_{-a}` in `MeasureTheory.WassersteinIcc 1 (-a) a`. -/
def gMinus {a : ℝ} (ha : 0 ≤ a) : MeasureTheory.WassersteinIcc 1 (-a) a :=
  MeasureTheory.WassersteinIcc.dirac (-a) ⟨le_rfl, by linarith⟩

/-- Definitional unfolding of `gMinus`. -/
theorem gMinus_def {a : ℝ} (ha : 0 ≤ a) :
    gMinus ha = MeasureTheory.WassersteinIcc.dirac (-a) ⟨le_rfl, by linarith⟩ := by rfl

/-- Underlying Borel measure of `gMinus`. -/
@[simp]
theorem toMeasure_gMinus {a : ℝ} (ha : 0 ≤ a) : (gMinus ha).toMeasure = Measure.dirac (-a) :=
  MeasureTheory.WassersteinIcc.toMeasure_dirac (-a) ⟨le_rfl, by linarith⟩

/-- Exact 1-Wasserstein distance between Dirac masses in `WassersteinIcc 1 (-a) a`. -/
theorem wassersteinDist_dirac_dirac {a x y : ℝ} (hx : x ∈ Set.Icc (-a) a)
    (hy : y ∈ Set.Icc (-a) a) :
    dist (MeasureTheory.WassersteinIcc.dirac (p := 1) x hx)
      (MeasureTheory.WassersteinIcc.dirac (p := 1) y hy) = |x - y| := by
  wlog hxy : x ≤ y with H
  · rw [dist_comm, abs_sub_comm]; exact H hy hx (le_of_not_ge hxy)
  rw [wassersteinDist_eq_integral_abs_cdf_sub, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  have hind : (fun u : ℝ ↦ |(MeasureTheory.WassersteinIcc.dirac (p := 1) x hx).cdf u -
      (MeasureTheory.WassersteinIcc.dirac (p := 1) y hy).cdf u|) =
      (Set.Ico x y).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u; simp only [MeasureTheory.WassersteinIcc.cdf_dirac, Set.indicator_apply, Set.mem_Ico]
    by_cases hux : x ≤ u <;> by_cases huy : y ≤ u
    · simp [hux, huy, not_lt.mpr huy]
    · simp [hux, huy, not_le.mp huy]
    · exact False.elim (hux (hxy.trans huy))
    · simp [hux, huy]
  rw [hind, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hxy)]

/-- Exact two-point separation `W₁(g_+, g_-) = 2a` (Eq. (35)). -/
theorem wassersteinDist_dirac_neg_dirac {a : ℝ} (ha : 0 ≤ a) :
    dist (gPlus ha) (gMinus ha) = 2 * a := by
  rw [gPlus_def, gMinus_def]
  have h := wassersteinDist_dirac_dirac (a := a)
    (⟨by linarith, le_rfl⟩ : a ∈ Set.Icc (-a) a) (⟨le_rfl, by linarith⟩ : (-a) ∈ Set.Icc (-a) a)
  rw [h, sub_neg_eq_add, ← two_mul, abs_of_nonneg (mul_nonneg zero_le_two ha)]

/-- Convolving a Dirac mass `δ_x` with centered `Lap(0, b)` yields `Lap(x, b)`. -/
theorem mixtureMeasure_dirac {a : ℝ} (b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    mixtureMeasure b (MeasureTheory.WassersteinIcc.dirac x hx) =
      TauCeti.Probability.laplaceMeasure x b := by
  have hfin : IsFiniteMeasure (TauCeti.Probability.laplaceMeasure 0 b) := by
    by_cases hb : 0 < b <;> [have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0;
      rw [TauCeti.Probability.laplaceMeasure_of_nonpos (not_lt.mp hb)]] <;> infer_instance
  rw [mixtureMeasure_def, MeasureTheory.WassersteinIcc.toMeasure_dirac, Measure.dirac_conv,
    laplaceMeasure_map_add_left]

/-- Privatized observation law under `g_+ = δ_a` is `Lap(a, b)`. -/
@[simp]
theorem mixtureMeasure_gPlus {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    mixtureMeasure b (gPlus ha) = TauCeti.Probability.laplaceMeasure a b :=
  mixtureMeasure_dirac b ⟨by linarith, le_rfl⟩

/-- Privatized observation law under `g_- = δ_{-a}` is `Lap(-a, b)`. -/
@[simp]
theorem mixtureMeasure_gMinus {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    mixtureMeasure b (gMinus ha) = TauCeti.Probability.laplaceMeasure (-a) b :=
  mixtureMeasure_dirac b ⟨le_rfl, by linarith⟩

/-- Finiteness of the Kullback–Leibler divergence between same-scale Laplace laws. -/
theorem klDiv_laplaceMeasure_ne_top {b : ℝ} (hb : 0 < b) (μ₁ μ₂ : ℝ) :
    InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure μ₁ b)
      (TauCeti.Probability.laplaceMeasure μ₂ b) ≠ ⊤ := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ₁
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ₂
  exact (InformationTheory.isApproxIndistinguishable_laplaceMeasure hb μ₁ μ₂).klDiv_ne_top

private lemma map_sub_left_laplaceMeasure (c μ b : ℝ) :
    (TauCeti.Probability.laplaceMeasure μ b).map (fun x ↦ c - x) =
      TauCeti.Probability.laplaceMeasure (c - μ) b := by
  have hneg : (TauCeti.Probability.laplaceMeasure μ b).map Neg.neg =
      TauCeti.Probability.laplaceMeasure (-μ) b := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
      TauCeti.Probability.laplaceMeasure_eq_withDensity]
    have h := (MeasurableEquiv.neg ℝ).map_withDensity volume (TauCeti.Probability.laplacePDF μ b)
    change (volume.withDensity (TauCeti.Probability.laplacePDF μ b)).map Neg.neg =
      (volume.map Neg.neg).withDensity (fun y ↦ TauCeti.Probability.laplacePDF μ b (-y)) at h
    rw [h, (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]; congr 1; ext y
    by_cases hb : 0 < b
    · simp only [TauCeti.Probability.laplacePDF_of_pos hb]; congr 3; rw [← abs_neg]; ring_nf
    · simp [TauCeti.Probability.laplacePDF_of_nonpos (not_lt.mp hb)]
  rw [show (fun x : ℝ ↦ c - x) = (· + c) ∘ Neg.neg from by ext x; simp [sub_eq_add_neg, add_comm],
    ← Measure.map_map (measurable_add_const c) measurable_neg, hneg,
    TauCeti.Probability.laplaceMeasure_map_add_const]; ring_nf

/-- Symmetry of Kullback–Leibler divergence for same-scale Laplace laws. -/
theorem klDiv_laplaceMeasure_comm (b μ₁ μ₂ : ℝ) :
    InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure μ₁ b)
      (TauCeti.Probability.laplaceMeasure μ₂ b) =
      InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure μ₂ b)
        (TauCeti.Probability.laplaceMeasure μ₁ b) := by
  have hfin (μ : ℝ) : IsFiniteMeasure (TauCeti.Probability.laplaceMeasure μ b) := by
    by_cases hb : 0 < b <;>
      [have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ;
       rw [TauCeti.Probability.laplaceMeasure_of_nonpos (not_lt.mp hb)]] <;> infer_instance
  have := hfin μ₁; have := hfin μ₂
  have hle (x y : ℝ) : InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure x b)
      (TauCeti.Probability.laplaceMeasure y b) ≤
      InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure y b)
        (TauCeti.Probability.laplaceMeasure x b) := by
    let f : ℝ → ℝ := fun z ↦ (x + y) - z
    have hxy : (TauCeti.Probability.laplaceMeasure x b).map f =
        TauCeti.Probability.laplaceMeasure y b := by rw [map_sub_left_laplaceMeasure]; ring_nf
    have hyx : (TauCeti.Probability.laplaceMeasure y b).map f =
        TauCeti.Probability.laplaceMeasure x b := by rw [map_sub_left_laplaceMeasure]; ring_nf
    calc InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure x b)
            (TauCeti.Probability.laplaceMeasure y b)
        = InformationTheory.klDiv ((TauCeti.Probability.laplaceMeasure y b).map f)
            ((TauCeti.Probability.laplaceMeasure x b).map f) := by rw [hxy, hyx]
      _ ≤ _ := InformationTheory.klDiv_map_le _ _ (measurable_const.sub measurable_id)
  exact le_antisymm (hle μ₁ μ₂) (hle μ₂ μ₁)

private lemma llr_laplaceMeasure_ae {b : ℝ} (hb : 0 < b) (μ₁ μ₂ : ℝ) :
    llr (TauCeti.Probability.laplaceMeasure μ₁ b) (TauCeti.Probability.laplaceMeasure μ₂ b)
      =ᵐ[TauCeti.Probability.laplaceMeasure μ₁ b] fun x ↦ (|x - μ₂| - |x - μ₁|) / b := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ₁
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ₂
  have htop (μ : ℝ) : ∀ x, TauCeti.Probability.laplacePDF μ b x ≠ ⊤ := fun x ↦ by
    rw [TauCeti.Probability.laplacePDF_eq_ofReal]; exact ENNReal.ofReal_ne_top
  have hrn_left : (TauCeti.Probability.laplaceMeasure μ₁ b).rnDeriv
      (TauCeti.Probability.laplaceMeasure μ₂ b) =ᵐ[TauCeti.Probability.laplaceMeasure μ₂ b]
      fun x ↦ TauCeti.Probability.laplacePDF μ₁ b x *
        volume.rnDeriv (TauCeti.Probability.laplaceMeasure μ₂ b) x := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity μ₁ b]
    exact Measure.rnDeriv_withDensity_left
      (TauCeti.Probability.measurable_laplacePDF μ₁ b).aemeasurable (ae_of_all _ (htop μ₁))
  have hrn_right : volume.rnDeriv (TauCeti.Probability.laplaceMeasure μ₂ b) =ᵐ[volume] fun x ↦
      (TauCeti.Probability.laplacePDF μ₂ b x)⁻¹ := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity μ₂ b]
    filter_upwards [Measure.rnDeriv_withDensity_right volume volume
        (TauCeti.Probability.measurable_laplacePDF μ₂ b).aemeasurable
        (ae_of_all _ fun x ↦ by
          rw [TauCeti.Probability.laplacePDF_eq_ofReal, ne_eq, ENNReal.ofReal_eq_zero, not_le]
          exact TauCeti.Probability.laplacePDFReal_pos hb μ₂ x)
        (ae_of_all _ (htop μ₂)), volume.rnDeriv_self] with x hx hself
    simp [hx, hself]
  have hac_vol : TauCeti.Probability.laplaceMeasure μ₁ b ≪ volume := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hind := InformationTheory.isApproxIndistinguishable_laplaceMeasure hb μ₁ μ₂
  filter_upwards [hind.absolutelyContinuous.ae_le hrn_left, hac_vol.ae_le hrn_right]
    with x hL hR
  simp only [llr_def, hL, hR]
  rw [TauCeti.Probability.laplacePDF_eq_ofReal, TauCeti.Probability.laplacePDF_eq_ofReal,
    ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (TauCeti.Probability.laplacePDFReal_nonneg μ₁ b x),
    ENNReal.toReal_ofReal (TauCeti.Probability.laplacePDFReal_nonneg μ₂ b x),
    TauCeti.Probability.laplacePDFReal_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb,
    ← div_eq_mul_inv, mul_div_mul_left _ _ (inv_ne_zero (by positivity : (2 * b) ≠ 0)),
    ← Real.exp_sub, Real.log_exp]
  ring

private lemma integrable_abs_sub_laplaceMeasure {b : ℝ} (hb : 0 < b) (μ₁ μ₂ : ℝ) :
    Integrable (fun x ↦ |x - μ₂|) (TauCeti.Probability.laplaceMeasure μ₁ b) := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ₁
  have h1 := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) μ₁ 1
  simp only [pow_one] at h1
  exact (h1.add (integrable_const |μ₁ - μ₂|)).mono'
    (continuous_abs.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_sub_le x μ₁ μ₂)

private lemma integral_abs_sub_laplaceMeasure_of_le {b : ℝ} (hb : 0 < b) {μ₁ μ₂ : ℝ}
    (hμ : μ₂ ≤ μ₁) :
    ∫ x, |x - μ₂| ∂TauCeti.Probability.laplaceMeasure μ₁ b =
      (μ₁ - μ₂) + b * Real.exp (-(μ₁ - μ₂) / b) := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ₁
  have hsplit : (fun x : ℝ ↦ |x - μ₂|) =
      fun x ↦ (x - μ₂) + (Set.Iic μ₂).indicator (fun x ↦ 2 * (μ₂ - x)) x := by
    ext x; by_cases hx : x ≤ μ₂
    · rw [Set.indicator_of_mem hx, abs_of_nonpos (sub_nonpos.mpr hx)]; ring
    · rw [Set.indicator_of_notMem hx, abs_of_pos (sub_pos.mpr (not_le.mp hx))]; ring
  have hint_sub : Integrable (fun x : ℝ ↦ x - μ₂) (TauCeti.Probability.laplaceMeasure μ₁ b) :=
    (TauCeti.Probability.integrable_id_laplaceMeasure (b := b) μ₁).sub (integrable_const μ₂)
  have hint_ind : Integrable (fun x ↦ (Set.Iic μ₂).indicator (fun x ↦ 2 * (μ₂ - x)) x)
      (TauCeti.Probability.laplaceMeasure μ₁ b) :=
    ((integrable_abs_sub_laplaceMeasure hb μ₁ μ₂).sub hint_sub).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, congrFun hsplit x]; ring)
  have hI1 : ∫ x, (x - μ₂) ∂TauCeti.Probability.laplaceMeasure μ₁ b = μ₁ - μ₂ := by
    rw [show (fun x : ℝ ↦ x - μ₂) = fun x ↦ id x - μ₂ from rfl,
      integral_sub (TauCeti.Probability.integrable_id_laplaceMeasure μ₁) (integrable_const _)]
    dsimp only [id_eq]; rw [TauCeti.Probability.integral_id_laplaceMeasure hb,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hI2 : ∫ x, (Set.Iic μ₂).indicator (fun x ↦ 2 * (μ₂ - x)) x
      ∂TauCeti.Probability.laplaceMeasure μ₁ b = b * Real.exp (-(μ₁ - μ₂) / b) := by
    rw [TauCeti.Probability.integral_laplaceMeasure_eq]; simp_rw [smul_eq_mul]
    rw [show (fun x ↦ TauCeti.Probability.laplacePDFReal μ₁ b x *
          (Set.Iic μ₂).indicator (fun x ↦ 2 * (μ₂ - x)) x) =
        (Set.Iic μ₂).indicator (fun x ↦ TauCeti.Probability.laplacePDFReal μ₁ b x *
          (2 * (μ₂ - x))) from funext fun x ↦ by by_cases hx : x ∈ Set.Iic μ₂ <;> simp [hx],
      integral_indicator measurableSet_Iic]
    let g : ℝ → ℝ := fun u ↦ u * Real.exp (-(b⁻¹ * u))
    have hcongr : ∫ x in Set.Iic μ₂, TauCeti.Probability.laplacePDFReal μ₁ b x * (2 * (μ₂ - x)) =
        ∫ x in Set.Iic μ₂, b⁻¹ * Real.exp (-(μ₁ - μ₂) / b) * g (μ₂ - x) :=
      setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        rw [TauCeti.Probability.laplacePDFReal_of_pos hb,
          abs_of_nonpos (sub_nonpos.mpr (hx.trans hμ)),
          show -(-(x - μ₁)) / b = -(μ₁ - μ₂) / b + -(b⁻¹ * (μ₂ - x)) by field_simp [hb.ne']; ring,
          Real.exp_add]; dsimp only [g]; field_simp [hb.ne']
    rw [hcongr, integral_const_mul, ← integral_indicator measurableSet_Iic,
      show (fun x ↦ (Set.Iic μ₂).indicator (fun y ↦ g (μ₂ - y)) x) =
          fun x ↦ (Set.Ici (0 : ℝ)).indicator g (-(x - μ₂)) from funext fun x ↦ by
        simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici]
        by_cases hx : x ≤ μ₂ <;> [simp [hx, show -(x - μ₂) = μ₂ - x by ring]; simp [hx]],
      integral_sub_right_eq_self (fun u ↦ (Set.Ici (0 : ℝ)).indicator g (-u)) μ₂,
      integral_neg_eq_self, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      show ∫ u in Set.Ioi (0 : ℝ), g u = b ^ 2 by
        simpa [one_div] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (inv_pos.mpr hb)]
    field_simp [hb.ne']
  rw [hsplit, integral_add hint_sub hint_ind, hI1, hI2]

private lemma toReal_klDiv_laplaceMeasure_eq_of_le {b : ℝ} (hb : 0 < b) {μ₁ μ₂ : ℝ}
    (hμ : μ₂ ≤ μ₁) :
    (InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure μ₁ b)
      (TauCeti.Probability.laplaceMeasure μ₂ b)).toReal =
      (μ₁ - μ₂) / b + Real.exp (-(μ₁ - μ₂) / b) - 1 := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ₁
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ₂
  rw [InformationTheory.toReal_klDiv_of_measure_eq
      (InformationTheory.isApproxIndistinguishable_laplaceMeasure hb μ₁ μ₂).absolutelyContinuous
      (by simp),
    integral_congr_ae (llr_laplaceMeasure_ae hb μ₁ μ₂), integral_div,
    integral_sub (integrable_abs_sub_laplaceMeasure hb μ₁ μ₂)
      (by simpa only [pow_one] using
        TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) μ₁ 1),
    integral_abs_sub_laplaceMeasure_of_le hb hμ]
  have h3 := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb μ₁ 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h3
  rw [h3]; field_simp [hb.ne']

/-- Exact real KL divergence between two same-scale Laplace distributions. -/
theorem toReal_klDiv_laplaceMeasure_eq_general {b : ℝ} (hb : 0 < b) (μ₁ μ₂ : ℝ) :
    (InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure μ₁ b)
      (TauCeti.Probability.laplaceMeasure μ₂ b)).toReal =
      |μ₁ - μ₂| / b + Real.exp (-|μ₁ - μ₂| / b) - 1 := by
  rcases le_total μ₂ μ₁ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), toReal_klDiv_laplaceMeasure_eq_of_le hb hle]
  · rw [klDiv_laplaceMeasure_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
      toReal_klDiv_laplaceMeasure_eq_of_le hb hle]

/-- Exact KL divergence between `Lap(a, b)` and `Lap(-a, b)` for `0 ≤ a`, `0 < b`. -/
theorem toReal_klDiv_laplaceMeasure_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure a b)
      (TauCeti.Probability.laplaceMeasure (-a) b)).toReal =
      2 * a / b + Real.exp (-(2 * a / b)) - 1 := by
  have h := toReal_klDiv_laplaceMeasure_eq_general hb a (-a)
  have habs : |a - (-a)| = 2 * a := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (mul_nonneg zero_le_two ha)]
  rwa [habs, neg_div] at h

private lemma exp_neg_le_one_sub_add_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let h : ℝ → ℝ := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)
  have hderiv : ∀ s : ℝ, HasDerivAt h (0 - 1 + 2 * s ^ 1 / 2 - Real.exp (-s) * -1) s := fun s ↦
    (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).fun_add
      ((hasDerivAt_pow 2 s).div_const 2)).fun_sub ((hasDerivAt_id s).neg.exp)
  have h0 : h 0 ≤ h t := monotone_of_deriv_nonneg (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ by rw [(hderiv s).deriv]; linarith [Real.add_one_le_exp (-s)]) ht
  dsimp only [h] at h0; norm_num at h0; linarith

/-- Quadratic upper bound `KL(Lap(a, b) ‖ Lap(-a, b)) ≤ 2 * a ^ 2 / b ^ 2`. -/
theorem toReal_klDiv_laplaceMeasure_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure a b)
      (TauCeti.Probability.laplaceMeasure (-a) b)).toReal ≤ 2 * a ^ 2 / b ^ 2 := by
  rw [toReal_klDiv_laplaceMeasure_eq ha hb]
  have hexp := exp_neg_le_one_sub_add_sq_div_two (div_nonneg (mul_nonneg zero_le_two ha) hb.le)
  have hsq : (2 * a / b) ^ 2 / 2 = 2 * a ^ 2 / b ^ 2 := by ring
  linarith

/-- Extended-nonnegative quadratic upper bound `KL(Lap(a, b) ‖ Lap(-a, b)) ≤ ofReal (2a² / b²)`.
-/
theorem klDiv_laplaceMeasure_le_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure a b)
      (TauCeti.Probability.laplaceMeasure (-a) b) ≤ ENNReal.ofReal (2 * a ^ 2 / b ^ 2) :=
  (ENNReal.le_ofReal_iff_toReal_le (klDiv_laplaceMeasure_ne_top hb a (-a)) (by positivity)).mpr
    (toReal_klDiv_laplaceMeasure_le ha hb)

/-- Joint `n`-sample i.i.d. product distribution `ℙ_g^n = (f_b * g)^{⊗ n}` on `Fin n → ℝ`. -/
def jointLaw (n : ℕ) {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ mixtureMeasure b g

/-- Definitional unfolding of `jointLaw`. -/
theorem jointLaw_def (n : ℕ) {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    jointLaw n b g = Measure.pi fun _ : Fin n ↦ mixtureMeasure b g := by rfl

/-- When `0 < b`, `jointLaw n b g` is a probability measure on `Fin n → ℝ`. -/
theorem isProbabilityMeasure_jointLaw {n : ℕ} {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) : IsProbabilityMeasure (jointLaw n b g) := by
  have : IsProbabilityMeasure (mixtureMeasure b g) := isProbabilityMeasure_mixtureMeasure hb g
  rw [jointLaw_def]; infer_instance

/-- Finiteness of the product KL divergence between `ℙ_{+,n}` and `ℙ_{-,n}`. -/
theorem klDiv_jointLaw_gPlus_gMinus_ne_top {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    InformationTheory.klDiv (jointLaw n b (gPlus ha)) (jointLaw n b (gMinus ha)) ≠ ⊤ := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb a
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (-a)
  rw [jointLaw_def, jointLaw_def, mixtureMeasure_gPlus, mixtureMeasure_gMinus]
  exact InformationTheory.klDiv_pi_const_ne_top (klDiv_laplaceMeasure_ne_top hb a (-a))

/-- Exact product KL formula `KL(ℙ_{+,n} ‖ ℙ_{-,n}) = n * (2a / b + exp(-2a / b) - 1)`. -/
theorem toReal_klDiv_jointLaw_gPlus_gMinus_eq {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (InformationTheory.klDiv (jointLaw n b (gPlus ha)) (jointLaw n b (gMinus ha))).toReal =
      (n : ℝ) * (2 * a / b + Real.exp (-(2 * a / b)) - 1) := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb a
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (-a)
  rw [jointLaw_def, jointLaw_def, mixtureMeasure_gPlus, mixtureMeasure_gMinus,
    InformationTheory.toReal_klDiv_pi_fin_const, toReal_klDiv_laplaceMeasure_eq ha hb]

/-- Product KL bound `KL(ℙ_{+,n} ‖ ℙ_{-,n}) ≤ 2 * a ^ 2 * n / b ^ 2` (Eq. (37)).
-/
theorem toReal_klDiv_jointLaw_gPlus_gMinus_le {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (InformationTheory.klDiv (jointLaw n b (gPlus ha)) (jointLaw n b (gMinus ha))).toReal ≤
      2 * a ^ 2 * (n : ℝ) / b ^ 2 := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb a
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (-a)
  rw [jointLaw_def, jointLaw_def, mixtureMeasure_gPlus, mixtureMeasure_gMinus,
    InformationTheory.toReal_klDiv_pi_fin_const]
  exact (mul_le_mul_of_nonneg_left (toReal_klDiv_laplaceMeasure_le ha hb)
    (Nat.cast_nonneg n)).trans_eq (by ring)

/-- When `c * √n ≤ b` with `0 < c` and `0 < b`, `KL(ℙ_{+,n} ‖ ℙ_{-,n}) ≤ 2 * a ^ 2 / c ^ 2`
(Eq. (37)). -/
theorem toReal_klDiv_jointLaw_gPlus_gMinus_le_of_sqrt_le {n : ℕ} {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hc : 0 < c) (hbc : c * Real.sqrt n ≤ b) :
    (InformationTheory.klDiv (jointLaw n b (gPlus ha)) (jointLaw n b (gMinus ha))).toReal ≤
      2 * a ^ 2 / c ^ 2 := by
  have hsq : c ^ 2 * (n : ℝ) ≤ b ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hc.le (Real.sqrt_nonneg n)) hbc 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
  have hdiv : (n : ℝ) / b ^ 2 ≤ 1 / c ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hb) (sq_pos_of_pos hc), one_mul, mul_comm]; exact hsq
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * a ^ 2)
  linarith [toReal_klDiv_jointLaw_gPlus_gMinus_le (n := n) ha hb,
    show 2 * a ^ 2 * ((n : ℝ) / b ^ 2) = 2 * a ^ 2 * (n : ℝ) / b ^ 2 by ring,
    show 2 * a ^ 2 * (1 / c ^ 2) = 2 * a ^ 2 / c ^ 2 by ring]

end TwoPointLaplaceKL

/-! ### 3. Impossibility under $\sqrt{n}$-scale Laplace noise -/

section Impossibility

/-- Any Borel-measurable estimator `gHat` makes `X ↦ dist (gHat X) g` measurable. -/
theorem measurable_dist_of_borelMeasurable {n : ℕ} {a : ℝ}
    {gHat : (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a}
    (hgHat : @Measurable (Fin n → ℝ) (MeasureTheory.WassersteinIcc 1 (-a) a) _ (borel _) gHat)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Measurable fun X : Fin n → ℝ ↦ dist (gHat X) g := by
  let _ : MeasurableSpace (MeasureTheory.WassersteinIcc 1 (-a) a) := borel _
  have _ : BorelSpace (MeasureTheory.WassersteinIcc 1 (-a) a) := ⟨rfl⟩
  exact (continuous_id.dist continuous_const).measurable.comp hgHat

/-- Two-point sum lower bound (Theorem 5.4 proof step) when `c * √n ≤ b`. -/
theorem impossibility_two_point_sum_lower_bound {n : ℕ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hbc : c * Real.sqrt n ≤ b)
    (gHat : (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hmeas : MeasurableSet {X | a ≤ dist (gHat X) (gPlus ha.le)}) :
    2⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      (jointLaw n b (gPlus ha.le)).real {X | a ≤ dist (gHat X) (gPlus ha.le)} +
        (jointLaw n b (gMinus ha.le)).real {X | a ≤ dist (gHat X) (gMinus ha.le)} := by
  have := isProbabilityMeasure_jointLaw (n := n) hb (gPlus ha.le)
  have := isProbabilityMeasure_jointLaw (n := n) hb (gMinus ha.le)
  let s : Set (Fin n → ℝ) := {X | dist (gHat X) (gPlus ha.le) < a}
  have hs : MeasurableSet s := by convert hmeas.compl using 1; ext X; simp [s]
  have hsub : s ⊆ {X | a ≤ dist (gHat X) (gMinus ha.le)} := fun X hX ↦ by
    simp only [s, mem_ofPred_eq] at hX ⊢
    rw [dist_comm (gHat X) (gPlus ha.le)] at hX
    linarith [dist_triangle (gPlus ha.le) (gHat X) (gMinus ha.le),
      wassersteinDist_dirac_neg_dirac ha.le]
  have hbh := bretagnolleHuber_inequality_set (jointLaw n b (gPlus ha.le))
    (jointLaw n b (gMinus ha.le)) (klDiv_jointLaw_gPlus_gMinus_ne_top ha.le hb) hs
  rw [show sᶜ = {X | a ≤ dist (gHat X) (gPlus ha.le)} from by ext X; simp [s]] at hbh
  linarith [Real.exp_le_exp.mpr (neg_le_neg
      (toReal_klDiv_jointLaw_gPlus_gMinus_le_of_sqrt_le ha.le hb hc hbc)),
    measureReal_mono (μ := jointLaw n b (gMinus ha.le)) hsub]

/-- Two-point maximum lower bound for any estimator `gHat` when `c * √n ≤ b`. -/
theorem impossibility_two_point_max_lower_bound {n : ℕ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hbc : c * Real.sqrt n ≤ b)
    (gHat : (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hmeas : MeasurableSet {X | a ≤ dist (gHat X) (gPlus ha.le)}) :
    4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      max ((jointLaw n b (gPlus ha.le)).real {X | a ≤ dist (gHat X) (gPlus ha.le)})
        ((jointLaw n b (gMinus ha.le)).real {X | a ≤ dist (gHat X) (gMinus ha.le)}) := by
  linarith [impossibility_two_point_sum_lower_bound ha hb hc hbc gHat hmeas,
    le_max_left ((jointLaw n b (gPlus ha.le)).real {X | a ≤ dist (gHat X) (gPlus ha.le)})
      ((jointLaw n b (gMinus ha.le)).real {X | a ≤ dist (gHat X) (gMinus ha.le)}),
    le_max_right ((jointLaw n b (gPlus ha.le)).real {X | a ≤ dist (gHat X) (gPlus ha.le)})
      ((jointLaw n b (gMinus ha.le)).real {X | a ≤ dist (gHat X) (gMinus ha.le)})]

private lemma bddAbove_jointLaw_real {n : ℕ} {a b : ℝ} (hb : 0 < b)
    (S : MeasureTheory.WassersteinIcc 1 (-a) a → Set (Fin n → ℝ)) :
    BddAbove (Set.range fun g : MeasureTheory.WassersteinIcc 1 (-a) a ↦
      (jointLaw n b g).real (S g)) := by
  refine ⟨1, ?_⟩; rintro _ ⟨g, rfl⟩
  have := isProbabilityMeasure_jointLaw (n := n) hb g
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Non-asymptotic worst-case risk lower bound when `c * √n ≤ b`. -/
theorem impossibility_two_point_lower_bound {n : ℕ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hbc : c * Real.sqrt n ≤ b)
    (gHat : (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hmeas : MeasurableSet {X | a ≤ dist (gHat X) (gPlus ha.le)}) :
    4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
        (jointLaw n b g).real {X | a ≤ dist (gHat X) g} := by
  have hbdd := bddAbove_jointLaw_real (n := n) hb (fun g ↦ {X | a ≤ dist (gHat X) g})
  exact (impossibility_two_point_max_lower_bound ha hb hc hbc gHat hmeas).trans
    (max_le (le_ciSup hbdd (gPlus ha.le)) (le_ciSup hbdd (gMinus ha.le)))

/-- Minimax `iInf`/`iSup` lower bound over any nonempty measurable estimator class `Estim`. -/
theorem impossibility_minimax_lower_bound {n : ℕ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hbc : c * Real.sqrt n ≤ b)
    {Estim : Set ((Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)}
    (hEstim : Estim.Nonempty)
    (hmeas : ∀ gHat ∈ Estim, MeasurableSet {X | a ≤ dist (gHat X) (gPlus ha.le)}) :
    4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      ⨅ gHat : Estim, ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
        (jointLaw n b g).real {X | a ≤ dist (gHat.1 X) g} := by
  have : Nonempty Estim := hEstim.to_subtype
  exact le_ciInf fun gHat ↦ impossibility_two_point_lower_bound ha hb hc hbc gHat.1
    (hmeas gHat.1 gHat.2)

/-- Asymptotic minimax impossibility (Theorem 5.4, Eq. (20)): if `c * √n ≤ b_n` eventually
(`a, c > 0`, `b_n > 0`), then
`4⁻¹ * exp (-2a² / c²) ≤ liminf_{n → ∞} sup_{g ∈ P([-a, a])} ℙ_g^n(W₁(gHat_n, g) ≥ a)`. -/
theorem liminf_sup_minimax_risk_ge {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n)
    (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hmeas : ∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
      Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) g) :
    4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      Filter.liminf (fun n : ℕ ↦ ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
        (jointLaw n (b n) g).real {X | a ≤ dist (gHat n X) g}) Filter.atTop := by
  let _ : Nonempty (MeasureTheory.WassersteinIcc 1 (-a) a) := ⟨gPlus ha.le⟩
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ ⨆ g,
      (jointLaw n (b n) g).real {X | a ≤ dist (gHat n X) g}) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ ciSup_le fun g ↦ by
      have := isProbabilityMeasure_jointLaw (n := n) (hb n) g
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)⟩
  exact Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge (hbc.mono fun n hn ↦
    impossibility_two_point_lower_bound ha (hb n) hc hn (gHat n)
      (measurableSet_le measurable_const (hmeas n (gPlus ha.le))))

/-- Strict positivity of the asymptotic worst-case `liminf sup` risk (Eq. (20)). -/
theorem liminf_sup_minimax_risk_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n)
    (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hmeas : ∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
      Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) g) :
    0 < Filter.liminf (fun n : ℕ ↦ ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
      (jointLaw n (b n) g).real {X | a ≤ dist (gHat n X) g}) Filter.atTop :=
  lt_of_lt_of_le (by positivity) (liminf_sup_minimax_risk_ge ha hc hb hbc gHat hmeas)

/-- Borel-measurable formulation of `liminf_sup_minimax_risk_ge`. -/
theorem liminf_sup_minimax_risk_ge_of_borelMeasurable {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n)
    (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hmeas : ∀ n, @Measurable (Fin n → ℝ) (MeasureTheory.WassersteinIcc 1 (-a) a) _ (borel _)
      (gHat n)) :
    4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      Filter.liminf (fun n : ℕ ↦ ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
        (jointLaw n (b n) g).real {X | a ≤ dist (gHat n X) g}) Filter.atTop :=
  liminf_sup_minimax_risk_ge ha hc hb hbc gHat
    (fun n g ↦ measurable_dist_of_borelMeasurable (hmeas n) g)

/-- Two-point inconsistency: no estimator converges in `W₁`-probability at both `g_+` and `g_-`. -/
theorem not_tendsto_errorProb_two_point {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n)
    (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hmeas : ∀ n, MeasurableSet {X | a ≤ dist (gHat n X) (gPlus ha.le)}) :
    ¬ (Filter.Tendsto (fun n : ℕ ↦ (jointLaw n (b n) (gPlus ha.le)).real
          {X | a ≤ dist (gHat n X) (gPlus ha.le)}) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun n : ℕ ↦ (jointLaw n (b n) (gMinus ha.le)).real
          {X | a ≤ dist (gHat n X) (gMinus ha.le)}) Filter.atTop (𝓝 0)) := by
  rintro ⟨hP, hM⟩
  have hmax : Filter.Tendsto (fun n : ℕ ↦ max
      ((jointLaw n (b n) (gPlus ha.le)).real {X | a ≤ dist (gHat n X) (gPlus ha.le)})
      ((jointLaw n (b n) (gMinus ha.le)).real {X | a ≤ dist (gHat n X) (gMinus ha.le)}))
      Filter.atTop (𝓝 0) := by simpa only [max_self] using hP.max hM
  have hpos : (0 : ℝ) < 4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) := by positivity
  linarith [ge_of_tendsto hmax (hbc.mono fun n hn ↦
    impossibility_two_point_max_lower_bound ha (hb n) hc hn (gHat n) (hmeas n))]

/-- Nonexistence of any uniformly consistent estimator sequence when `c * √n ≤ b_n` eventually
(Theorem 5.4). -/
theorem nonexistence_uniformly_consistent_estimator_sqrtn {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n) :
    ¬ ∃ (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a),
      (∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
        Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) g) ∧
      ∀ (g : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ}, 0 < ε → Filter.Tendsto
        (fun n : ℕ ↦ (jointLaw n (b n) g).real {X | ε ≤ dist (gHat n X) g}) Filter.atTop (𝓝 0) := by
  rintro ⟨gHat, hmeas, hcons⟩; exact not_tendsto_errorProb_two_point ha hc hb hbc gHat
    (fun n ↦ measurableSet_le measurable_const (hmeas n (gPlus ha.le)))
    ⟨hcons (gPlus ha.le) ha, hcons (gMinus ha.le) ha⟩

/-- Borel-measurable formulation of `nonexistence_uniformly_consistent_estimator_sqrtn`. -/
theorem nonexistence_uniformly_consistent_borel_estimator_sqrtn {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n) :
    ¬ ∃ (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a),
      (∀ n, @Measurable (Fin n → ℝ) (MeasureTheory.WassersteinIcc 1 (-a) a) _ (borel _)
        (gHat n)) ∧
      ∀ (g : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ}, 0 < ε → Filter.Tendsto
        (fun n : ℕ ↦ (jointLaw n (b n) g).real {X | ε ≤ dist (gHat n X) g}) Filter.atTop (𝓝 0) := by
  rintro ⟨gHat, hmeas, hcons⟩; exact nonexistence_uniformly_consistent_estimator_sqrtn ha hc hb hbc
    ⟨gHat, fun n g ↦ measurable_dist_of_borelMeasurable (hmeas n) g, hcons⟩

/-- Privacy-budget interpretation (Proposition 2.2): `(2 * a / b n)`-LDP. -/
theorem privacyBudget_laplaceMechanism_satisfiesLDP {a : ℝ} {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (n : ℕ) : SatisfiesLDP (2 * a / b n)
      (fun θ : Set.Icc (-a) a ↦ TauCeti.Probability.laplaceMeasure (θ : ℝ) (b n)) :=
  laplaceMechanism_satisfiesLDP (hb n)

private lemma scale_ge_sqrt_of_privacyBudget_le {a C : ℝ} (hC : 0 < C) {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hε : ∀ᶠ n : ℕ in Filter.atTop, 2 * a / b n ≤ C * (Real.sqrt n)⁻¹) :
    ∀ᶠ n : ℕ in Filter.atTop, (2 * a / C) * Real.sqrt n ≤ b n := by
  filter_upwards [hε, Filter.eventually_ge_atTop 1] with n hn hn1
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have h1 := mul_le_mul_of_nonneg_right hn (mul_pos (hb n) hsqrt).le
  have hL : (2 * a / b n) * (b n * Real.sqrt n) = 2 * a * Real.sqrt n := by field_simp [(hb n).ne']
  have hR : (C * (Real.sqrt n)⁻¹) * (b n * Real.sqrt n) = C * b n := by field_simp [hsqrt.ne']
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]; linarith

/-- Privacy-budget impossibility corollary (L630): if `ε_n = 2a / b_n ≤ C * n^(-1/2)` (`0 < C`),
then `4⁻¹ * exp(-C² / 2) ≤ liminf sup risk` and no consistent estimator exists. -/
theorem impossibility_privacyBudget_sqrtn {a C : ℝ} (ha : 0 < a) (hC : 0 < C) {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hε : ∀ᶠ n : ℕ in Filter.atTop, 2 * a / b n ≤ C * (Real.sqrt n)⁻¹) :
    (∀ (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a),
      (∀ n g, Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) g) →
      4⁻¹ * Real.exp (-(C ^ 2 / 2)) ≤ Filter.liminf (fun n : ℕ ↦ ⨆ g,
        (jointLaw n (b n) g).real {X | a ≤ dist (gHat n X) g}) Filter.atTop) ∧
    (¬ ∃ (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a),
      (∀ n g, Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) g) ∧
      ∀ (g : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ}, 0 < ε → Filter.Tendsto
        (fun n : ℕ ↦ (jointLaw n (b n) g).real {X | ε ≤ dist (gHat n X) g})
        Filter.atTop (𝓝 0)) := by
  have hc : 0 < 2 * a / C := by positivity
  have hbc := scale_ge_sqrt_of_privacyBudget_le hC hb hε
  have hconst : 2 * a ^ 2 / (2 * a / C) ^ 2 = C ^ 2 / 2 := by field_simp [ha.ne', hC.ne']
  refine ⟨fun gHat hmeas ↦ ?_, nonexistence_uniformly_consistent_estimator_sqrtn ha hc hb hbc⟩
  simpa only [hconst] using liminf_sup_minimax_risk_ge ha hc hb hbc gHat hmeas

/-- Real-power `n ^ (-(1/2 : ℝ))` formulation of `impossibility_privacyBudget_sqrtn`. -/
theorem impossibility_privacyBudget_rpow {a C : ℝ} (ha : 0 < a) (hC : 0 < C) {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n)
    (hε : ∀ᶠ n : ℕ in Filter.atTop, 2 * a / b n ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    (∀ (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a),
      (∀ n g, Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) g) →
      4⁻¹ * Real.exp (-(C ^ 2 / 2)) ≤ Filter.liminf (fun n : ℕ ↦ ⨆ g,
        (jointLaw n (b n) g).real {X | a ≤ dist (gHat n X) g}) Filter.atTop) ∧
    (¬ ∃ (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a),
      (∀ n g, Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) g) ∧
      ∀ (g : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ}, 0 < ε → Filter.Tendsto
        (fun n : ℕ ↦ (jointLaw n (b n) g).real {X | ε ≤ dist (gHat n X) g})
        Filter.atTop (𝓝 0)) := by
  have hε' : ∀ᶠ n : ℕ in Filter.atTop, 2 * a / b n ≤ C * (Real.sqrt n)⁻¹ := by
    filter_upwards [hε, Filter.eventually_ge_atTop 1] with n hn hn1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n)]; exact hn
  exact impossibility_privacyBudget_sqrtn ha hC hb hε'

/-- Any Borel-measurable `TauCeti.WassersteinSpace 1 ℝ`-valued estimator `gHat` makes
`X ↦ dist (gHat X) g` measurable. -/
theorem measurable_dist_of_borelMeasurable_wassersteinSpace {n : ℕ}
    {gHat : (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ}
    (hgHat : @Measurable (Fin n → ℝ) (TauCeti.WassersteinSpace 1 ℝ) _ (borel _) gHat)
    (g : TauCeti.WassersteinSpace 1 ℝ) :
    Measurable fun X : Fin n → ℝ ↦ dist (gHat X) g := by
  let _ : MeasurableSpace (TauCeti.WassersteinSpace 1 ℝ) := borel _
  have _ : BorelSpace (TauCeti.WassersteinSpace 1 ℝ) := ⟨rfl⟩
  exact (continuous_id.dist continuous_const).measurable.comp hgHat

/-- Any Giry-measurable `TauCeti.WassersteinSpace 1 ℝ`-valued estimator `gHat` makes
`X ↦ dist (gHat X) g` measurable. -/
theorem measurable_dist_of_measurable_wassersteinSpace {n : ℕ}
    {gHat : (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ} (hgHat : Measurable gHat)
    (g : TauCeti.WassersteinSpace 1 ℝ) :
    Measurable fun X : Fin n → ℝ ↦ dist (gHat X) g := by
  have _ : BorelSpace (TauCeti.WassersteinSpace 1 ℝ) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.one_ne_top
  exact (continuous_id.dist continuous_const).measurable.comp hgHat

/-- Two-point sum lower bound (Theorem 5.4) extended to arbitrary
`TauCeti.WassersteinSpace 1 ℝ`-valued estimators (not restricted to support in `[-a, a]`). -/
theorem impossibility_two_point_sum_lower_bound_wassersteinSpace {n : ℕ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : c * Real.sqrt n ≤ b)
    (gHat : (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ)
    (hmeas : MeasurableSet {X | a ≤ dist (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)}) :
    2⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      (jointLaw n b (gPlus ha.le)).real
          {X | a ≤ dist (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)} +
        (jointLaw n b (gMinus ha.le)).real
          {X | a ≤ dist (gHat X) (gMinus ha.le : TauCeti.WassersteinSpace 1 ℝ)} := by
  have := isProbabilityMeasure_jointLaw (n := n) hb (gPlus ha.le)
  have := isProbabilityMeasure_jointLaw (n := n) hb (gMinus ha.le)
  let s : Set (Fin n → ℝ) :=
    {X | dist (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ) < a}
  have hs : MeasurableSet s := by convert hmeas.compl using 1; ext X; simp [s]
  have hdist : dist (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)
      (gMinus ha.le : TauCeti.WassersteinSpace 1 ℝ) = 2 * a :=
    (MeasureTheory.WassersteinIcc.isometry_toWassersteinSpace.dist_eq
      (gPlus ha.le) (gMinus ha.le)).trans (wassersteinDist_dirac_neg_dirac ha.le)
  have hsub : s ⊆ {X | a ≤ dist (gHat X) (gMinus ha.le : TauCeti.WassersteinSpace 1 ℝ)} :=
    fun X hX ↦ by
      simp only [s, mem_ofPred_eq] at hX ⊢
      rw [dist_comm (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)] at hX
      linarith [dist_triangle (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ) (gHat X)
        (gMinus ha.le : TauCeti.WassersteinSpace 1 ℝ), hdist]
  have hbh := bretagnolleHuber_inequality_set (jointLaw n b (gPlus ha.le))
    (jointLaw n b (gMinus ha.le)) (klDiv_jointLaw_gPlus_gMinus_ne_top ha.le hb) hs
  rw [show sᶜ = {X | a ≤ dist (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)} from by
    ext X; simp [s]] at hbh
  linarith [Real.exp_le_exp.mpr (neg_le_neg
      (toReal_klDiv_jointLaw_gPlus_gMinus_le_of_sqrt_le ha.le hb hc hbc)),
    measureReal_mono (μ := jointLaw n b (gMinus ha.le)) hsub]

/-- Two-point maximum lower bound for any `TauCeti.WassersteinSpace 1 ℝ`-valued estimator `gHat`
when `c * √n ≤ b`. -/
theorem impossibility_two_point_max_lower_bound_wassersteinSpace {n : ℕ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : c * Real.sqrt n ≤ b)
    (gHat : (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ)
    (hmeas : MeasurableSet {X | a ≤ dist (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)}) :
    4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      max ((jointLaw n b (gPlus ha.le)).real
            {X | a ≤ dist (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)})
        ((jointLaw n b (gMinus ha.le)).real
            {X | a ≤ dist (gHat X) (gMinus ha.le : TauCeti.WassersteinSpace 1 ℝ)}) := by
  linarith [impossibility_two_point_sum_lower_bound_wassersteinSpace ha hb hc hbc gHat hmeas,
    le_max_left ((jointLaw n b (gPlus ha.le)).real
      {X | a ≤ dist (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)})
      ((jointLaw n b (gMinus ha.le)).real
        {X | a ≤ dist (gHat X) (gMinus ha.le : TauCeti.WassersteinSpace 1 ℝ)}),
    le_max_right ((jointLaw n b (gPlus ha.le)).real
      {X | a ≤ dist (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)})
      ((jointLaw n b (gMinus ha.le)).real
        {X | a ≤ dist (gHat X) (gMinus ha.le : TauCeti.WassersteinSpace 1 ℝ)})]

/-- Non-asymptotic worst-case risk lower bound when `c * √n ≤ b` for arbitrary
`TauCeti.WassersteinSpace 1 ℝ`-valued estimators `gHat`. -/
theorem impossibility_two_point_lower_bound_wassersteinSpace {n : ℕ} {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hbc : c * Real.sqrt n ≤ b)
    (gHat : (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ)
    (hmeas : MeasurableSet {X | a ≤ dist (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)}) :
    4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
        (jointLaw n b g).real
          {X | a ≤ dist (gHat X) (g : TauCeti.WassersteinSpace 1 ℝ)} := by
  have hbdd := bddAbove_jointLaw_real (n := n) (a := a) hb
    (fun g ↦ {X | a ≤ dist (gHat X) (g : TauCeti.WassersteinSpace 1 ℝ)})
  exact (impossibility_two_point_max_lower_bound_wassersteinSpace ha hb hc hbc gHat hmeas).trans
    (max_le (le_ciSup hbdd (gPlus ha.le)) (le_ciSup hbdd (gMinus ha.le)))

/-- Minimax `iInf`/`iSup` lower bound over any nonempty measurable class `Estim` of arbitrary
`TauCeti.WassersteinSpace 1 ℝ`-valued estimators. -/
theorem impossibility_minimax_lower_bound_wassersteinSpace {n : ℕ} {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hbc : c * Real.sqrt n ≤ b)
    {Estim : Set ((Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ gHat ∈ Estim,
      MeasurableSet {X | a ≤ dist (gHat X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)}) :
    4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      ⨅ gHat : Estim, ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
        (jointLaw n b g).real
          {X | a ≤ dist (gHat.1 X) (g : TauCeti.WassersteinSpace 1 ℝ)} := by
  have : Nonempty Estim := hEstim.to_subtype
  exact le_ciInf fun gHat ↦ impossibility_two_point_lower_bound_wassersteinSpace ha hb hc hbc
    gHat.1 (hmeas gHat.1 gHat.2)

/-- Asymptotic minimax impossibility (Theorem 5.4, Eq. (20)) for arbitrary
`TauCeti.WassersteinSpace 1 ℝ`-valued estimator sequences `gHat`. -/
theorem liminf_sup_minimax_risk_ge_wassersteinSpace {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n)
    (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ)
    (hmeas : ∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
      Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)) :
    4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      Filter.liminf (fun n : ℕ ↦ ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
        (jointLaw n (b n) g).real
          {X | a ≤ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)}) Filter.atTop := by
  let _ : Nonempty (MeasureTheory.WassersteinIcc 1 (-a) a) := ⟨gPlus ha.le⟩
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
        (jointLaw n (b n) g).real
          {X | a ≤ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)}) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ ciSup_le fun g ↦ by
      have := isProbabilityMeasure_jointLaw (n := n) (hb n) g
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)⟩
  refine Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge (hbc.mono fun n hn ↦ ?_)
  exact impossibility_two_point_lower_bound_wassersteinSpace ha (hb n) hc hn (gHat n)
    (measurableSet_le measurable_const (hmeas n (gPlus ha.le)))

/-- Strict positivity of the asymptotic worst-case `liminf sup` risk for arbitrary
`TauCeti.WassersteinSpace 1 ℝ`-valued estimator sequences (Eq. (20)). -/
theorem liminf_sup_minimax_risk_pos_wassersteinSpace {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n)
    (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ)
    (hmeas : ∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
      Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)) :
    0 < Filter.liminf (fun n : ℕ ↦ ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
      (jointLaw n (b n) g).real
        {X | a ≤ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)}) Filter.atTop :=
  lt_of_lt_of_le (by positivity)
    (liminf_sup_minimax_risk_ge_wassersteinSpace ha hc hb hbc gHat hmeas)

/-- Borel-measurable formulation of `liminf_sup_minimax_risk_ge_wassersteinSpace`. -/
theorem liminf_sup_minimax_risk_ge_of_borelMeasurable_wassersteinSpace {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n)
    (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ)
    (hmeas : ∀ n, @Measurable (Fin n → ℝ) (TauCeti.WassersteinSpace 1 ℝ) _ (borel _)
      (gHat n)) :
    4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) ≤
      Filter.liminf (fun n : ℕ ↦ ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
        (jointLaw n (b n) g).real
          {X | a ≤ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)}) Filter.atTop :=
  liminf_sup_minimax_risk_ge_wassersteinSpace ha hc hb hbc gHat
    (fun n g ↦ measurable_dist_of_borelMeasurable_wassersteinSpace (hmeas n)
      (g : TauCeti.WassersteinSpace 1 ℝ))

/-- Two-point inconsistency for arbitrary `TauCeti.WassersteinSpace 1 ℝ`-valued estimators: no
estimator converges in `W₁`-probability at both `g_+` and `g_-`. -/
theorem not_tendsto_errorProb_two_point_wassersteinSpace {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n)
    (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ)
    (hmeas : ∀ n,
      MeasurableSet {X | a ≤ dist (gHat n X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)}) :
    ¬ (Filter.Tendsto (fun n : ℕ ↦ (jointLaw n (b n) (gPlus ha.le)).real
          {X | a ≤ dist (gHat n X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)})
          Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun n : ℕ ↦ (jointLaw n (b n) (gMinus ha.le)).real
          {X | a ≤ dist (gHat n X) (gMinus ha.le : TauCeti.WassersteinSpace 1 ℝ)})
          Filter.atTop (𝓝 0)) := by
  rintro ⟨hP, hM⟩
  have hmax : Filter.Tendsto (fun n : ℕ ↦ max
      ((jointLaw n (b n) (gPlus ha.le)).real
        {X | a ≤ dist (gHat n X) (gPlus ha.le : TauCeti.WassersteinSpace 1 ℝ)})
      ((jointLaw n (b n) (gMinus ha.le)).real
        {X | a ≤ dist (gHat n X) (gMinus ha.le : TauCeti.WassersteinSpace 1 ℝ)}))
      Filter.atTop (𝓝 0) := by simpa only [max_self] using hP.max hM
  have hpos : (0 : ℝ) < 4⁻¹ * Real.exp (-(2 * a ^ 2 / c ^ 2)) := by positivity
  linarith [ge_of_tendsto hmax (hbc.mono fun n hn ↦
    impossibility_two_point_max_lower_bound_wassersteinSpace ha (hb n) hc hn (gHat n) (hmeas n))]

/-- Nonexistence of any uniformly consistent `TauCeti.WassersteinSpace 1 ℝ`-valued estimator
sequence when `c * √n ≤ b_n` eventually (Theorem 5.4). -/
theorem nonexistence_uniformly_consistent_estimator_sqrtn_wassersteinSpace {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n) :
    ¬ ∃ (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ),
      (∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
        Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)) ∧
      ∀ (g : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ}, 0 < ε → Filter.Tendsto
        (fun n : ℕ ↦ (jointLaw n (b n) g).real
          {X | ε ≤ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)}) Filter.atTop (𝓝 0) := by
  rintro ⟨gHat, hmeas, hcons⟩
  exact not_tendsto_errorProb_two_point_wassersteinSpace ha hc hb hbc gHat
    (fun n ↦ measurableSet_le measurable_const (hmeas n (gPlus ha.le)))
    ⟨hcons (gPlus ha.le) ha, hcons (gMinus ha.le) ha⟩

/-- Borel-measurable formulation of
`nonexistence_uniformly_consistent_estimator_sqrtn_wassersteinSpace`. -/
theorem nonexistence_uniformly_consistent_borel_estimator_sqrtn_wassersteinSpace {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hbc : ∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n) :
    ¬ ∃ (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ),
      (∀ n, @Measurable (Fin n → ℝ) (TauCeti.WassersteinSpace 1 ℝ) _ (borel _) (gHat n)) ∧
      ∀ (g : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ}, 0 < ε → Filter.Tendsto
        (fun n : ℕ ↦ (jointLaw n (b n) g).real
          {X | ε ≤ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)}) Filter.atTop (𝓝 0) := by
  rintro ⟨gHat, hmeas, hcons⟩
  exact nonexistence_uniformly_consistent_estimator_sqrtn_wassersteinSpace ha hc hb hbc
    ⟨gHat, fun n g ↦ measurable_dist_of_borelMeasurable_wassersteinSpace (hmeas n)
      (g : TauCeti.WassersteinSpace 1 ℝ), hcons⟩

/-- Privacy-budget impossibility corollary (L630) for arbitrary
`TauCeti.WassersteinSpace 1 ℝ`-valued estimator sequences: if `ε_n = 2a / b_n ≤ C * n^(-1/2)`
(`0 < C`), then `4⁻¹ * exp(-C² / 2) ≤ liminf sup risk` and no consistent estimator exists. -/
theorem impossibility_privacyBudget_sqrtn_wassersteinSpace {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hε : ∀ᶠ n : ℕ in Filter.atTop, 2 * a / b n ≤ C * (Real.sqrt n)⁻¹) :
    (∀ (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ),
      (∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
        Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)) →
      4⁻¹ * Real.exp (-(C ^ 2 / 2)) ≤ Filter.liminf (fun n : ℕ ↦
        ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
          (jointLaw n (b n) g).real
            {X | a ≤ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)}) Filter.atTop) ∧
    (¬ ∃ (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ),
      (∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
        Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)) ∧
      ∀ (g : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ}, 0 < ε → Filter.Tendsto
        (fun n : ℕ ↦ (jointLaw n (b n) g).real
          {X | ε ≤ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)})
        Filter.atTop (𝓝 0)) := by
  have hc : 0 < 2 * a / C := by positivity
  have hbc := scale_ge_sqrt_of_privacyBudget_le hC hb hε
  have hconst : 2 * a ^ 2 / (2 * a / C) ^ 2 = C ^ 2 / 2 := by field_simp [ha.ne', hC.ne']
  refine ⟨fun gHat hmeas ↦ ?_,
    nonexistence_uniformly_consistent_estimator_sqrtn_wassersteinSpace ha hc hb hbc⟩
  simpa only [hconst] using liminf_sup_minimax_risk_ge_wassersteinSpace ha hc hb hbc gHat hmeas

/-- Real-power `n ^ (-(1/2 : ℝ))` formulation of
`impossibility_privacyBudget_sqrtn_wassersteinSpace`. -/
theorem impossibility_privacyBudget_rpow_wassersteinSpace {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hε : ∀ᶠ n : ℕ in Filter.atTop, 2 * a / b n ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    (∀ (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ),
      (∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
        Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)) →
      4⁻¹ * Real.exp (-(C ^ 2 / 2)) ≤ Filter.liminf (fun n : ℕ ↦
        ⨆ g : MeasureTheory.WassersteinIcc 1 (-a) a,
          (jointLaw n (b n) g).real
            {X | a ≤ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)}) Filter.atTop) ∧
    (¬ ∃ (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ),
      (∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
        Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)) ∧
      ∀ (g : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ}, 0 < ε → Filter.Tendsto
        (fun n : ℕ ↦ (jointLaw n (b n) g).real
          {X | ε ≤ dist (gHat n X) (g : TauCeti.WassersteinSpace 1 ℝ)})
        Filter.atTop (𝓝 0)) := by
  have hε' : ∀ᶠ n : ℕ in Filter.atTop, 2 * a / b n ≤ C * (Real.sqrt n)⁻¹ := by
    filter_upwards [hε, Filter.eventually_ge_atTop 1] with n hn hn1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n)]; exact hn
  exact impossibility_privacyBudget_sqrtn_wassersteinSpace ha hC hb hε'

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 5.4
(`liminf_sup_minimax_risk_ge` and `impossibility_privacyBudget_sqrtn`) on `a = 1`, `c = 1`,
`b n = Real.sqrt (n + 1)`, and `gHat n _ = gPlus zero_le_one`. -/
theorem exists_nontrivial_minimax_witness :
    ∃ (a c : ℝ) (b : ℕ → ℝ)
      (gHat : ∀ n, (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a),
      0 < a ∧ 0 < c ∧ (∀ n, 0 < b n) ∧
        (∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n) ∧
        (∀ n (g : MeasureTheory.WassersteinIcc 1 (-a) a),
          Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) g) :=
  ⟨1, 1, fun n ↦ Real.sqrt (n + 1), fun _ _ ↦ gPlus zero_le_one, zero_lt_one, zero_lt_one,
    fun n ↦ Real.sqrt_pos.mpr (by positivity),
    Filter.Eventually.of_forall fun n ↦ by
      rw [one_mul]; exact Real.sqrt_le_sqrt (by norm_cast; omega),
    fun _ _ ↦ measurable_const⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 5.4
over `TauCeti.WassersteinSpace 1 ℝ`: exhibits `Nontrivial (TauCeti.WassersteinSpace 1 ℝ)`,
`a = 1`, `c = 1`, `b n = Real.sqrt (n + 1)`, and a genuinely data-dependent, non-constant,
Borel-measurable estimator sequence `gHat`. -/
theorem exists_nontrivial_minimax_wassersteinSpace_witness :
    Nontrivial (TauCeti.WassersteinSpace 1 ℝ) ∧
    ∃ (a c : ℝ) (b : ℕ → ℝ) (gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ),
      0 < a ∧ 0 < c ∧ (∀ n, 0 < b n) ∧
        (∀ᶠ n : ℕ in Filter.atTop, c * Real.sqrt n ≤ b n) ∧
        (∀ n, @Measurable (Fin n → ℝ) (TauCeti.WassersteinSpace 1 ℝ) _ (borel _) (gHat n)) ∧
        (∀ n (g : TauCeti.WassersteinSpace 1 ℝ),
          Measurable fun X : Fin n → ℝ ↦ dist (gHat n X) g) ∧
        (∀ n, 0 < n → ∃ X₁ X₂ : Fin n → ℝ, gHat n X₁ ≠ gHat n X₂) := by
  have hne : (gPlus zero_le_one : TauCeti.WassersteinSpace 1 ℝ) ≠
      (gMinus zero_le_one : TauCeti.WassersteinSpace 1 ℝ) := by
    intro heq
    have hdist : dist (gPlus zero_le_one : TauCeti.WassersteinSpace 1 ℝ)
        (gMinus zero_le_one : TauCeti.WassersteinSpace 1 ℝ) = 2 := by
      simpa using (MeasureTheory.WassersteinIcc.isometry_toWassersteinSpace.dist_eq
        (gPlus zero_le_one) (gMinus zero_le_one)).trans
        (wassersteinDist_dirac_neg_dirac zero_le_one)
    rw [heq, dist_self] at hdist
    norm_num at hdist
  let coord : ∀ n, (Fin n → ℝ) → ℝ := fun n X ↦ if hn : 0 < n then X ⟨0, hn⟩ else 0
  let gHat : ∀ n, (Fin n → ℝ) → TauCeti.WassersteinSpace 1 ℝ := fun n X ↦
    if 0 ≤ coord n X then (gPlus zero_le_one : TauCeti.WassersteinSpace 1 ℝ)
    else (gMinus zero_le_one : TauCeti.WassersteinSpace 1 ℝ)
  have hcoord : ∀ n, Measurable (coord n) := fun n ↦ by
    by_cases hn : 0 < n
    · have heq : coord n = fun X ↦ X ⟨0, hn⟩ := funext fun X ↦ by
        simp only [coord]; split_ifs; rfl
      rw [heq]; exact measurable_pi_apply (⟨0, hn⟩ : Fin n)
    · have heq : coord n = fun _ ↦ (0 : ℝ) := funext fun X ↦ by
        simp only [coord]; split_ifs; rfl
      rw [heq]; exact measurable_const
  have hborel : ∀ n,
      @Measurable (Fin n → ℝ) (TauCeti.WassersteinSpace 1 ℝ) _ (borel _) (gHat n) := fun n ↦ by
    let _ : MeasurableSpace (TauCeti.WassersteinSpace 1 ℝ) := borel _
    exact Measurable.ite (measurableSet_le measurable_const (hcoord n))
      measurable_const measurable_const
  refine ⟨⟨⟨_, _, hne⟩⟩, 1, 1, fun n ↦ Real.sqrt (n + 1), gHat, zero_lt_one, zero_lt_one,
    fun n ↦ Real.sqrt_pos.mpr (by positivity),
    Filter.Eventually.of_forall fun n ↦ by
      rw [one_mul]; exact Real.sqrt_le_sqrt (by norm_cast; omega),
    hborel, fun n g ↦ measurable_dist_of_borelMeasurable_wassersteinSpace (hborel n) g,
    fun n hn ↦ ⟨fun _ ↦ 0, fun _ ↦ -1, ?_⟩⟩
  have h1 : coord n (fun _ ↦ 0) = 0 := by simp only [coord]; split_ifs; rfl
  have h2 : coord n (fun _ ↦ -1) = -1 := by simp only [coord]; split_ifs; rfl
  simp only [gHat, h1, h2]
  norm_num [hne]

end Impossibility

end Papers.arxiv_2608_25997
