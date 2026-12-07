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

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.EmpiricalProcess.Basic
public import Papers.arxiv_2608_25997.ConcavityEM
public import Papers.arxiv_2608_25997.ConvexEntropy
public import Papers.arxiv_2608_25997.Deconvolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2608_25997.SupportReduction

/-!
# Paper Hellinger Distance and Basic MLE Inequality

Formalizes the Hellinger metric, total-variation/$L^1$ comparison, clamped Hellinger transform
`clampedHellingerPhi`, and deterministic NPMLE basic inequality (Theorem 5.1 and
Appendix C, L1399–1445) of Yifei Xiong, Nianqiao Phyllis Ju, and Vinayak Rao,
"Statistical Properties of Nonparametric MLE under Laplace Noise" (`arXiv:2608.25997`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2608_25997

/-! ### 1. Paper Hellinger distance, triangle inequality, and $L^1$ bound -/

section HellingerDistance

/-- Paper squared Hellinger distance `H²(μ, ν) = (1 / 2) ∫ (√p - √q)²`
(scaled by `1 / 2` relative to `InformationTheory.hellingerSq`). -/
def hellingerSqPaper (μ ν : Measure ℝ) : ℝ :=
  2⁻¹ * InformationTheory.hellingerSq μ ν

/-- Definitional unfolding of `hellingerSqPaper`. -/
theorem hellingerSqPaper_def (μ ν : Measure ℝ) :
    hellingerSqPaper μ ν = 2⁻¹ * InformationTheory.hellingerSq μ ν := by rfl

/-- Nonnegativity of `hellingerSqPaper`. -/
theorem hellingerSqPaper_nonneg (μ ν : Measure ℝ) : 0 ≤ hellingerSqPaper μ ν :=
  mul_nonneg (by norm_num) (InformationTheory.hellingerSq_nonneg μ ν)

/-- Symmetry of `hellingerSqPaper`. -/
theorem hellingerSqPaper_comm (μ ν : Measure ℝ) :
    hellingerSqPaper μ ν = hellingerSqPaper ν μ := by
  rw [hellingerSqPaper_def, hellingerSqPaper_def, InformationTheory.hellingerSq_comm]

/-- Paper Hellinger distance `H(μ, ν) = √(H²(μ, ν))`. -/
def hellingerDist (μ ν : Measure ℝ) : ℝ :=
  Real.sqrt (hellingerSqPaper μ ν)

/-- Definitional unfolding of `hellingerDist`. -/
theorem hellingerDist_def (μ ν : Measure ℝ) :
    hellingerDist μ ν = Real.sqrt (hellingerSqPaper μ ν) := by rfl

/-- Nonnegativity of `hellingerDist`. -/
theorem hellingerDist_nonneg (μ ν : Measure ℝ) : 0 ≤ hellingerDist μ ν :=
  Real.sqrt_nonneg _

/-- Symmetry of `hellingerDist`. -/
theorem hellingerDist_comm (μ ν : Measure ℝ) :
    hellingerDist μ ν = hellingerDist ν μ := by
  rw [hellingerDist_def, hellingerDist_def, hellingerSqPaper_comm]

/-- Squared paper Hellinger distance between two Laplace mixtures in terms of `mixtureDensity`. -/
theorem hellingerSqPaper_eq {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    hellingerSqPaper (mixtureMeasure b g₁) (mixtureMeasure b g₂) =
      2⁻¹ * ∫ x : ℝ, (Real.sqrt (mixtureDensity b g₁ x) -
        Real.sqrt (mixtureDensity b g₂ x)) ^ 2 := by
  rw [hellingerSqPaper_def, hellingerSq_mixtureMeasure hb g₁ g₂]

/-- Continuity of `X ↦ hellingerDist (mixtureMeasure b (npmle(X))) (mixtureMeasure b g₀)`. -/
theorem continuous_hellingerDist_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Continuous (fun X : Fin n → ℝ ↦
      hellingerDist (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)) := by
  simp_rw [hellingerDist_def, hellingerSqPaper_def]
  exact (continuous_const.mul (continuous_hellingerSq_npmle hn ha hb g₀)).sqrt

/-- Measurability of `X ↦ hellingerDist (mixtureMeasure b (npmle(X))) (mixtureMeasure b g₀)`. -/
theorem measurable_hellingerDist_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Measurable (fun X : Fin n → ℝ ↦
      hellingerDist (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)) :=
  (continuous_hellingerDist_npmle hn ha hb g₀).measurable

/-- Integrability of `(√(m_{g₁}) - √(m_{g₂}))²` on `ℝ`. -/
theorem integrable_sq_sqrt_mixtureDensity_sub {a b : ℝ}
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Integrable (fun x : ℝ ↦
      (Real.sqrt (mixtureDensity b g₁ x) - Real.sqrt (mixtureDensity b g₂ x)) ^ 2) := by
  refine ((integrable_mixtureDensity b g₁).add (integrable_mixtureDensity b g₂)).mono' ?_ ?_
  · exact (((continuous_mixtureDensity b g₁).sqrt.sub
      (continuous_mixtureDensity b g₂).sqrt).pow 2).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [Real.sq_sqrt (mixtureDensity_nonneg b g₁ x),
      Real.sq_sqrt (mixtureDensity_nonneg b g₂ x),
      Real.sqrt_nonneg (mixtureDensity b g₁ x), Real.sqrt_nonneg (mixtureDensity b g₂ x)]

private lemma integrable_sq_sqrt_mixtureDensity_add {a : ℝ} (b : ℝ)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Integrable (fun x : ℝ ↦
      (Real.sqrt (mixtureDensity b g₁ x) + Real.sqrt (mixtureDensity b g₂ x)) ^ 2) := by
  refine (((integrable_mixtureDensity b g₁).add
      (integrable_mixtureDensity b g₂)).const_mul 2).mono' ?_ ?_
  · exact (((continuous_mixtureDensity b g₁).sqrt.add
      (continuous_mixtureDensity b g₂).sqrt).pow 2).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [Real.sq_sqrt (mixtureDensity_nonneg b g₁ x),
      Real.sq_sqrt (mixtureDensity_nonneg b g₂ x),
      sq_nonneg (Real.sqrt (mixtureDensity b g₁ x) - Real.sqrt (mixtureDensity b g₂ x))]

private lemma integral_mul_le_sqrt_mul_sqrt {u v : ℝ → ℝ}
    (hu : Integrable (fun x ↦ u x ^ 2)) (hv : Integrable (fun x ↦ v x ^ 2))
    (huv : Integrable (fun x ↦ |u x * v x|)) :
    ∫ x : ℝ, |u x * v x| ≤
      Real.sqrt (∫ x : ℝ, u x ^ 2) * Real.sqrt (∫ x : ℝ, v x ^ 2) := by
  have hu_nn : 0 ≤ ∫ x : ℝ, u x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hv_nn : 0 ≤ ∫ x : ℝ, v x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ t : ℝ, 0 < t →
      ∫ x : ℝ, |u x * v x| ≤
        (t ^ 2 / 2) * (∫ x : ℝ, u x ^ 2) + (2 * t ^ 2)⁻¹ * (∫ x : ℝ, v x ^ 2) := by
    intro t ht
    have hpt : ∀ x : ℝ,
        |u x * v x| ≤ (t ^ 2 / 2) * (u x ^ 2) + (2 * t ^ 2)⁻¹ * (v x ^ 2) := fun x ↦ by
      have hsq : 0 ≤ (t * |u x| - t⁻¹ * |v x|) ^ 2 := sq_nonneg _
      have hmid : (t * |u x|) * (t⁻¹ * |v x|) = |u x * v x| := by
        rw [abs_mul]; field_simp [ht.ne']
      have hpow :
          (t * |u x|) ^ 2 = t ^ 2 * (u x ^ 2) ∧ (t⁻¹ * |v x|) ^ 2 = (t ^ 2)⁻¹ * (v x ^ 2) :=
        ⟨by rw [mul_pow, sq_abs], by rw [mul_pow, inv_pow, sq_abs]⟩
      nlinarith [hsq, hmid, hpow.1, hpow.2, show (2 * t ^ 2)⁻¹ = 2⁻¹ * (t ^ 2)⁻¹ by ring]
    have hadd : ∫ x : ℝ, (t ^ 2 / 2 * u x ^ 2 + (2 * t ^ 2)⁻¹ * v x ^ 2) =
        (t ^ 2 / 2) * (∫ x : ℝ, u x ^ 2) + (2 * t ^ 2)⁻¹ * (∫ x : ℝ, v x ^ 2) := by
      rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul]
    have hsum : Integrable (fun x : ℝ ↦ (t ^ 2 / 2) * u x ^ 2 + (2 * t ^ 2)⁻¹ * v x ^ 2) :=
      (hu.const_mul _).add (hv.const_mul _)
    exact (integral_mono huv hsum hpt).trans_eq hadd
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · refine (le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)).trans_le
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hbd : ∀ k : ℕ, ∫ x : ℝ, |u x * v x| ≤
        (∫ x : ℝ, v x ^ 2) / (2 * ((k : ℝ) + 1) ^ 2) := fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      simpa [← hu0, div_eq_mul_inv, mul_comm] using hstep ((k : ℝ) + 1) hk
    have htend : Filter.Tendsto (fun k : ℕ ↦ (∫ x : ℝ, v x ^ 2) / (2 * ((k : ℝ) + 1) ^ 2))
        Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h0sq : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) Filter.atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, pow_two] using h0.mul h0
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        h0sq.const_mul ((∫ x : ℝ, v x ^ 2) / 2)
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hbd)
  · rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · refine (le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)).trans_le
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hbd : ∀ k : ℕ, ∫ x : ℝ, |u x * v x| ≤
          (∫ x : ℝ, u x ^ 2) / (2 * ((k : ℝ) + 1) ^ 2) := fun k ↦ by
        have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        have h1 := hstep (((k : ℝ) + 1)⁻¹) hk
        rw [← hv0, mul_zero, add_zero, inv_pow, div_eq_mul_inv] at h1
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
      have htend : Filter.Tendsto (fun k : ℕ ↦ (∫ x : ℝ, u x ^ 2) / (2 * ((k : ℝ) + 1) ^ 2))
          Filter.atTop (𝓝 0) := by
        have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h0sq : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) Filter.atTop (𝓝 0) := by
          simpa [div_eq_mul_inv, pow_two] using h0.mul h0
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          h0sq.const_mul ((∫ x : ℝ, u x ^ 2) / 2)
      exact ge_of_tendsto htend (Filter.Eventually.of_forall hbd)
    · let s : ℝ := Real.sqrt (∫ x : ℝ, v x ^ 2) / Real.sqrt (∫ x : ℝ, u x ^ 2)
      have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr hv_pos) (Real.sqrt_pos.mpr hu_pos)
      let t : ℝ := Real.sqrt s
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
      have ht2 : t ^ 2 = s := Real.sq_sqrt hs_pos.le
      refine (hstep t ht_pos).trans_eq ?_
      rw [ht2]
      dsimp only [s]
      have hru : Real.sqrt (∫ x : ℝ, u x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
      have hrv : Real.sqrt (∫ x : ℝ, v x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
      calc (Real.sqrt (∫ x : ℝ, v x ^ 2) / Real.sqrt (∫ x : ℝ, u x ^ 2) / 2) *
              (∫ x : ℝ, u x ^ 2) +
            (2 * (Real.sqrt (∫ x : ℝ, v x ^ 2) / Real.sqrt (∫ x : ℝ, u x ^ 2)))⁻¹ *
              (∫ x : ℝ, v x ^ 2)
          = (Real.sqrt (∫ x : ℝ, v x ^ 2) / Real.sqrt (∫ x : ℝ, u x ^ 2) / 2) *
              (Real.sqrt (∫ x : ℝ, u x ^ 2) ^ 2) +
            (2 * (Real.sqrt (∫ x : ℝ, v x ^ 2) / Real.sqrt (∫ x : ℝ, u x ^ 2)))⁻¹ *
              (Real.sqrt (∫ x : ℝ, v x ^ 2) ^ 2) := by
            rw [Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
        _ = Real.sqrt (∫ x : ℝ, u x ^ 2) * Real.sqrt (∫ x : ℝ, v x ^ 2) := by
            field_simp [hru, hrv]; ring

/-- Triangle inequality for `hellingerDist` on Laplace mixture measures. -/
theorem hellingerDist_triangle {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ g₃ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    hellingerDist (mixtureMeasure b g₁) (mixtureMeasure b g₃) ≤
      hellingerDist (mixtureMeasure b g₁) (mixtureMeasure b g₂) +
        hellingerDist (mixtureMeasure b g₂) (mixtureMeasure b g₃) := by
  let u : ℝ → ℝ := fun x ↦ Real.sqrt (mixtureDensity b g₁ x) - Real.sqrt (mixtureDensity b g₂ x)
  let v : ℝ → ℝ := fun x ↦ Real.sqrt (mixtureDensity b g₂ x) - Real.sqrt (mixtureDensity b g₃ x)
  have hu : Integrable (fun x ↦ u x ^ 2) := integrable_sq_sqrt_mixtureDensity_sub g₁ g₂
  have hv : Integrable (fun x ↦ v x ^ 2) := integrable_sq_sqrt_mixtureDensity_sub g₂ g₃
  have huv : Integrable (fun x ↦ |u x * v x|) := by
    refine (hu.add hv).mono' ?_ ?_
    · exact (((((continuous_mixtureDensity b g₁).sqrt.sub
        (continuous_mixtureDensity b g₂).sqrt).mul
        ((continuous_mixtureDensity b g₂).sqrt.sub
          (continuous_mixtureDensity b g₃).sqrt)).abs).aestronglyMeasurable)
    · filter_upwards with x
      rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (u x + v x)], by nlinarith [sq_nonneg (u x - v x)]⟩
  have hcs := integral_mul_le_sqrt_mul_sqrt hu hv huv
  have hsq_le : ∫ x : ℝ, (u x + v x) ^ 2 ≤
      (Real.sqrt (∫ x : ℝ, u x ^ 2) + Real.sqrt (∫ x : ℝ, v x ^ 2)) ^ 2 := by
    have hsub : ∀ x : ℝ, (u x + v x) ^ 2 ≤ u x ^ 2 + 2 * |u x * v x| + v x ^ 2 := fun x ↦ by
      have := le_abs_self (u x * v x)
      linarith [show (u x + v x) ^ 2 = u x ^ 2 + 2 * (u x * v x) + v x ^ 2 by ring]
    have hi : Integrable (fun x : ℝ ↦ (u x + v x) ^ 2) := by
      simpa [u, v, sub_add_sub_cancel] using integrable_sq_sqrt_mixtureDensity_sub (b := b) g₁ g₃
    have hsum : Integrable (fun x : ℝ ↦ u x ^ 2 + 2 * |u x * v x| + v x ^ 2) :=
      (hu.add (huv.const_mul 2)).add hv
    have hmono := integral_mono hi hsum hsub
    have h1 := integral_add (hu.add (huv.const_mul 2) :
      Integrable (fun x : ℝ ↦ u x ^ 2 + 2 * |u x * v x|)) hv
    have h2 := integral_add hu (huv.const_mul 2)
    rw [integral_const_mul] at h2
    have hsqrt : (Real.sqrt (∫ x : ℝ, u x ^ 2) + Real.sqrt (∫ x : ℝ, v x ^ 2)) ^ 2 =
        (∫ x : ℝ, u x ^ 2) + 2 * (Real.sqrt (∫ x : ℝ, u x ^ 2) * Real.sqrt (∫ x : ℝ, v x ^ 2)) +
          (∫ x : ℝ, v x ^ 2) := by
      rw [add_sq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      ring
    linarith
  have h13 : 2⁻¹ * ∫ x : ℝ, (u x + v x) ^ 2 =
      hellingerSqPaper (mixtureMeasure b g₁) (mixtureMeasure b g₃) := by
    rw [hellingerSqPaper_eq hb g₁ g₃]
    simp only [u, v, sub_add_sub_cancel]
  have h12 : 2⁻¹ * ∫ x : ℝ, u x ^ 2 =
      hellingerSqPaper (mixtureMeasure b g₁) (mixtureMeasure b g₂) := by
    rw [hellingerSqPaper_eq hb g₁ g₂]
  have h23 : 2⁻¹ * ∫ x : ℝ, v x ^ 2 =
      hellingerSqPaper (mixtureMeasure b g₂) (mixtureMeasure b g₃) := by
    rw [hellingerSqPaper_eq hb g₂ g₃]
  have hhalf : hellingerSqPaper (mixtureMeasure b g₁) (mixtureMeasure b g₃) ≤
      (hellingerDist (mixtureMeasure b g₁) (mixtureMeasure b g₂) +
        hellingerDist (mixtureMeasure b g₂) (mixtureMeasure b g₃)) ^ 2 := by
    rw [← h13, hellingerDist_def, hellingerDist_def, ← h12, ← h23, Real.sqrt_mul (by norm_num),
      Real.sqrt_mul (by norm_num), ← mul_add, mul_pow, Real.sq_sqrt (by norm_num)]
    exact mul_le_mul_of_nonneg_left hsq_le (by norm_num)
  rw [hellingerDist_def]
  exact (Real.sqrt_le_sqrt hhalf).trans_eq
    (Real.sqrt_sq (add_nonneg (hellingerDist_nonneg _ _) (hellingerDist_nonneg _ _)))

/-- Upper bound `‖m_g - m_{g₀}‖₁ ≤ 2 √2 · H(m_g, m_{g₀})` (Corollary 5.2 proof). -/
theorem l1DensityDist_le_two_sqrt_two_mul_hellingerDist {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    l1DensityDist b g₁ g₂ ≤
      2 * Real.sqrt 2 * hellingerDist (mixtureMeasure b g₁) (mixtureMeasure b g₂) := by
  let u : ℝ → ℝ := fun x ↦ Real.sqrt (mixtureDensity b g₁ x) - Real.sqrt (mixtureDensity b g₂ x)
  let v : ℝ → ℝ := fun x ↦ Real.sqrt (mixtureDensity b g₁ x) + Real.sqrt (mixtureDensity b g₂ x)
  have hu := integrable_sq_sqrt_mixtureDensity_sub (b := b) g₁ g₂
  have hv := integrable_sq_sqrt_mixtureDensity_add b g₁ g₂
  have huv_eq : (fun x : ℝ ↦ |u x * v x|) =
      fun x : ℝ ↦ |mixtureDensity b g₁ x - mixtureDensity b g₂ x| := by
    ext x
    dsimp only [u, v]
    have hmul : (Real.sqrt (mixtureDensity b g₁ x) - Real.sqrt (mixtureDensity b g₂ x)) *
        (Real.sqrt (mixtureDensity b g₁ x) + Real.sqrt (mixtureDensity b g₂ x)) =
        mixtureDensity b g₁ x - mixtureDensity b g₂ x := by
      have h1 := Real.sq_sqrt (mixtureDensity_nonneg b g₁ x)
      have h2 := Real.sq_sqrt (mixtureDensity_nonneg b g₂ x)
      nlinarith
    rw [hmul]
  have huv : Integrable (fun x : ℝ ↦ |u x * v x|) := by
    rw [huv_eq]; exact integrable_abs_mixtureDensity_sub b g₁ g₂
  have hcs := integral_mul_le_sqrt_mul_sqrt hu hv huv
  rw [huv_eq, ← l1DensityDist_def b g₁ g₂] at hcs
  have hu_eq : ∫ x : ℝ, u x ^ 2 =
      2 * hellingerSqPaper (mixtureMeasure b g₁) (mixtureMeasure b g₂) := by
    rw [hellingerSqPaper_eq hb g₁ g₂]; ring
  have hv_le : ∫ x : ℝ, v x ^ 2 ≤ 4 := by
    have hpt : ∀ x : ℝ, v x ^ 2 ≤ 2 * (mixtureDensity b g₁ x + mixtureDensity b g₂ x) := fun x ↦ by
      dsimp only [v]
      nlinarith [Real.sq_sqrt (mixtureDensity_nonneg b g₁ x),
        Real.sq_sqrt (mixtureDensity_nonneg b g₂ x),
        sq_nonneg (Real.sqrt (mixtureDensity b g₁ x) - Real.sqrt (mixtureDensity b g₂ x))]
    have hsum : Integrable (fun x : ℝ ↦ 2 * (mixtureDensity b g₁ x + mixtureDensity b g₂ x)) :=
      ((integrable_mixtureDensity b g₁).add (integrable_mixtureDensity b g₂)).const_mul 2
    have hmono := integral_mono hv hsum hpt
    have hadd := integral_add (integrable_mixtureDensity b g₁) (integrable_mixtureDensity b g₂)
    rw [integral_const_mul, hadd, integral_mixtureDensity hb g₁,
      integral_mixtureDensity hb g₂] at hmono
    linarith
  have hrv : Real.sqrt (∫ x : ℝ, v x ^ 2) ≤ 2 := by
    calc Real.sqrt (∫ x : ℝ, v x ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hv_le
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  calc l1DensityDist b g₁ g₂
      ≤ Real.sqrt (2 * hellingerSqPaper (mixtureMeasure b g₁) (mixtureMeasure b g₂)) *
          Real.sqrt (∫ x : ℝ, v x ^ 2) := hu_eq ▸ hcs
    _ ≤ (Real.sqrt 2 * hellingerDist (mixtureMeasure b g₁) (mixtureMeasure b g₂)) * 2 := by
        rw [Real.sqrt_mul zero_le_two, ← hellingerDist_def]
        exact mul_le_mul_of_nonneg_left hrv
          (mul_nonneg (Real.sqrt_nonneg _) (hellingerDist_nonneg _ _))
    _ = 2 * Real.sqrt 2 * hellingerDist (mixtureMeasure b g₁) (mixtureMeasure b g₂) := by ring

end HellingerDistance

/-! ### 2. Clamped Hellinger transform and deterministic MLE basic inequality -/

section DeterministicBasicInequality

private lemma abs_clamp_sub_clamp_le (M u v : ℝ) :
    |max (-M) (min u M) - max (-M) (min v M)| ≤ |u - v| := by
  have h1 : ∀ x y : ℝ, max (-M) (min x M) - max (-M) (min y M) ≤ |x - y| := fun x y ↦ by
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · linarith [le_max_left (-M) (min y M), abs_nonneg (x - y)]
    · by_cases hy : y ≤ M
      · have hmin : min x M ≤ |x - y| + y := by
          linarith [min_le_left x M, le_abs_self (x - y)]
        linarith [(le_max_of_le_right (le_min le_rfl hy) : y ≤ max (-M) (min y M))]
      · have hyM : M ≤ min y M := le_min (not_le.mp hy).le le_rfl
        have hmax : M ≤ max (-M) (min y M) := le_max_of_le_right hyM
        linarith [min_le_right x M, abs_nonneg (x - y)]
  exact abs_sub_le_iff.mpr ⟨h1 u v, by simpa only [abs_sub_comm] using h1 v u⟩

/-- Clamped quadratic Hellinger score `φ(u) = c - c² / 4` where `c = max (-1) (min u 1)`. -/
def clampedHellingerPhi (u : ℝ) : ℝ :=
  let c := max (-1) (min u 1)
  c - 4⁻¹ * c ^ 2

/-- `clampedHellingerPhi 0 = 0`. -/
@[simp] theorem clampedHellingerPhi_zero : clampedHellingerPhi 0 = 0 := by
  simp [clampedHellingerPhi]

/-- Continuity of `clampedHellingerPhi`. -/
theorem continuous_clampedHellingerPhi : Continuous clampedHellingerPhi := by
  have hc : Continuous (fun u : ℝ ↦ max (-1 : ℝ) (min u 1)) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact hc.sub (continuous_const.mul (hc.pow 2))

/-- On `[-1, 1]`, `clampedHellingerPhi u = u - u² / 4`. -/
theorem clampedHellingerPhi_eq_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    clampedHellingerPhi u = u - 4⁻¹ * u ^ 2 := by
  have h1 : -1 ≤ u := (abs_le.mp hu).1
  have h2 : u ≤ 1 := (abs_le.mp hu).2
  simp [clampedHellingerPhi, min_eq_left h2, max_eq_right h1]

/-- Global uniform bound `|clampedHellingerPhi u| ≤ 5 / 4`. -/
theorem abs_clampedHellingerPhi_le (u : ℝ) : |clampedHellingerPhi u| ≤ 5 / 4 := by
  let c := max (-1 : ℝ) (min u 1)
  have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have htri : |c - 4⁻¹ * c ^ 2| ≤ |c| + 4⁻¹ * |c| ^ 2 :=
    (abs_sub c (4⁻¹ * c ^ 2)).trans_eq
      (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹), abs_pow])
  have hc2 : |c| ^ 2 ≤ 1 := by nlinarith [abs_nonneg c]
  have hle : |c| + 4⁻¹ * |c| ^ 2 ≤ 1 + 4⁻¹ * 1 := by gcongr
  exact htri.trans (hle.trans_eq (by norm_num))

/-- Global `(3 / 2)`-Lipschitz property of `clampedHellingerPhi`. -/
theorem clampedHellingerPhi_lipschitz (u v : ℝ) :
    |clampedHellingerPhi u - clampedHellingerPhi v| ≤ (3 / 2) * |u - v| := by
  let cu := max (-1 : ℝ) (min u 1)
  let cv := max (-1 : ℝ) (min v 1)
  have hcu : |cu| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcv : |cv| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hdiff : clampedHellingerPhi u - clampedHellingerPhi v =
      (cu - cv) * (1 - 4⁻¹ * (cu + cv)) := by
    dsimp only [clampedHellingerPhi, cu, cv]; ring
  have hfac : |1 - 4⁻¹ * (cu + cv)| ≤ 3 / 2 := by
    rw [abs_le]
    exact ⟨by linarith [(abs_le.mp hcu).1, (abs_le.mp hcu).2, (abs_le.mp hcv).1, (abs_le.mp hcv).2],
      by linarith [(abs_le.mp hcu).1, (abs_le.mp hcu).2, (abs_le.mp hcv).1, (abs_le.mp hcv).2]⟩
  rw [hdiff, abs_mul]
  calc |cu - cv| * |1 - 4⁻¹ * (cu + cv)|
      ≤ |u - v| * (3 / 2) := mul_le_mul (abs_clamp_sub_clamp_le 1 u v) hfac
        (abs_nonneg _) (abs_nonneg _)
    _ = (3 / 2) * |u - v| := by ring

/-- Clamped square map `u ↦ (max (-2) (min u 2))²` for Ledoux–Talagrand contraction. -/
def clampedSq2 (u : ℝ) : ℝ :=
  (max (-2 : ℝ) (min u 2)) ^ 2

/-- `clampedSq2 0 = 0`. -/
@[simp] theorem clampedSq2_zero : clampedSq2 0 = 0 := by
  simp [clampedSq2]

/-- On `[-2, 2]`, `clampedSq2 u = u²`. -/
theorem clampedSq2_eq_of_abs_le_two {u : ℝ} (hu : |u| ≤ 2) : clampedSq2 u = u ^ 2 := by
  simp [clampedSq2, min_eq_left (abs_le.mp hu).2, max_eq_right (abs_le.mp hu).1]

/-- Global `4`-Lipschitz property of `clampedSq2`. -/
theorem clampedSq2_lipschitz (u v : ℝ) : |clampedSq2 u - clampedSq2 v| ≤ 4 * |u - v| := by
  let cu := max (-2 : ℝ) (min u 2)
  let cv := max (-2 : ℝ) (min v 2)
  have hcu : |cu| ≤ 2 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcv : |cv| ≤ 2 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hdiff : clampedSq2 u - clampedSq2 v = (cu - cv) * (cu + cv) := by
    dsimp only [clampedSq2, cu, cv]; ring
  have hsum : |cu + cv| ≤ 4 := by
    rw [abs_le]
    exact ⟨by linarith [(abs_le.mp hcu).1, (abs_le.mp hcv).1],
      by linarith [(abs_le.mp hcu).2, (abs_le.mp hcv).2]⟩
  rw [hdiff, abs_mul]
  calc |cu - cv| * |cu + cv|
      ≤ |u - v| * 4 := mul_le_mul (abs_clamp_sub_clamp_le 2 u v) hsum
        (abs_nonneg _) (abs_nonneg _)
    _ = 4 * |u - v| := by ring

private lemma log_one_add_le_sub_sq_div_four {u : ℝ} (hu1 : -1 < u) (hu2 : u ≤ 1) :
    Real.log (1 + u) ≤ u - 4⁻¹ * u ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ x - 4⁻¹ * x ^ 2 - Real.log (1 + x)
  have hderiv : ∀ x : ℝ, -1 < x → HasDerivAt f (x * (1 - x) / (2 * (1 + x))) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 4⁻¹ * t ^ 2) (1 - 2⁻¹ * x) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul (4⁻¹ : ℝ))
      have hd := (hasDerivAt_id' x).sub hp
      convert hd using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add (1 : ℝ)).log (by linarith)
    convert h1.sub h2 using 1
    field_simp [show 1 + x ≠ 0 by linarith]; ring
  have hf0 : f 0 = 0 := by simp [f]
  have hcont_on : ∀ s ⊆ Set.Ioi (-1 : ℝ), ContinuousOn f s := fun s hs ↦
    ((continuous_id.sub (continuous_const.mul (continuous_id.pow 2))).continuousOn).sub
      ((continuous_const.add continuous_id).continuousOn.log fun x hx ↦ by
        have hxgt : -1 < x := hs hx
        simp only [Pi.add_apply, id_eq]
        linarith)
  rcases le_or_gt u 0 with hu0 | hu0
  · have hcont : ContinuousOn f (Set.Ioc (-1) 0) :=
      hcont_on _ fun _ hx ↦ hx.1
    have hdiff : DifferentiableOn ℝ f (interior (Set.Ioc (-1) 0)) := fun x hx ↦ by
      rw [interior_Ioc] at hx
      exact (hderiv x hx.1).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn f (Set.Ioc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0) hcont hdiff fun x hx ↦ ?_
      rw [interior_Ioc] at hx
      rw [(hderiv x hx.1).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.2])) (by linarith [hx.1])
    have hle : f 0 ≤ f u := hanti ⟨hu1, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
    rw [hf0] at hle
    dsimp only [f] at hle; linarith
  · have hcont : ContinuousOn f (Set.Icc 0 1) :=
      hcont_on _ fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 1)) := fun x hx ↦ by
      rw [interior_Icc] at hx
      exact (hderiv x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn f (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont hdiff fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hderiv x (by linarith [hx.1])).deriv]
      exact div_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) (by linarith [hx.1])
    have hle : f 0 ≤ f u := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0.le, hu2⟩ hu0.le
    rw [hf0] at hle
    dsimp only [f] at hle; linarith

private lemma continuous_mixtureHellingerTransform {a b : ℝ} (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Continuous (mixtureHellingerTransform b g g₀) := by
  have heq : mixtureHellingerTransform b g g₀ = fun x ↦
      (mixtureDensity b g x - mixtureDensity b g₀ x) /
        (mixtureDensity b g x + mixtureDensity b g₀ x) :=
    funext fun x ↦ mixtureHellingerTransform_def b g g₀ x
  rw [heq]
  exact ((continuous_mixtureDensity b g).sub (continuous_mixtureDensity b g₀)).div
    ((continuous_mixtureDensity b g).add (continuous_mixtureDensity b g₀))
    fun x ↦ (add_pos (mixtureDensity_pos hb g x) (mixtureDensity_pos hb g₀ x)).ne'

private lemma integral_mixtureMeasure_eq {a b : ℝ} (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂mixtureMeasure b g₀ = ∫ x : ℝ, mixtureDensity b g₀ x * f x := by
  rw [mixtureMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (measurable_mixtureDensity b g₀).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mixtureDensity_nonneg b g₀ x)]

private lemma integral_mixtureHellingerTransform_le_neg_hellingerSqPaper {a b : ℝ} (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    ∫ x : ℝ, mixtureHellingerTransform b g g₀ x ∂mixtureMeasure b g₀ ≤
      -hellingerSqPaper (mixtureMeasure b g) (mixtureMeasure b g₀) := by
  have hint : Integrable (fun x : ℝ ↦
      mixtureDensity b g x - mixtureDensity b g₀ x) :=
    integrable_mixtureDensity_sub b g g₀
  have hzero : ∫ x : ℝ, (mixtureDensity b g x - mixtureDensity b g₀ x) = 0 := by
    rw [integral_sub (integrable_mixtureDensity b g) (integrable_mixtureDensity b g₀),
      integral_mixtureDensity hb g, integral_mixtureDensity hb g₀, sub_self]
  have hint_prod : Integrable (fun x : ℝ ↦
      mixtureDensity b g₀ x * mixtureHellingerTransform b g g₀ x) := by
    refine (integrable_mixtureDensity b g₀).mono' ?_ ?_
    · exact ((continuous_mixtureDensity b g₀).mul
        (continuous_mixtureHellingerTransform hb g g₀)).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mixtureDensity_nonneg b g₀ x)]
      exact mul_le_of_le_one_right (mixtureDensity_nonneg b g₀ x)
        (abs_mixtureHellingerTransform_le_one hb g g₀ x)
  have hint_frac : Integrable (fun x : ℝ ↦
      (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 /
        (mixtureDensity b g x + mixtureDensity b g₀ x)) := by
    refine ((integrable_mixtureDensity b g).add (integrable_mixtureDensity b g₀)).mono' ?_ ?_
    · exact ((((continuous_mixtureDensity b g).sub (continuous_mixtureDensity b g₀)).pow 2).div
        ((continuous_mixtureDensity b g).add (continuous_mixtureDensity b g₀))
        fun x ↦
          (add_pos (mixtureDensity_pos hb g x)
            (mixtureDensity_pos hb g₀ x)).ne').aestronglyMeasurable
    · filter_upwards with x
      have h1 := mixtureDensity_pos hb g x
      have h0 := mixtureDensity_pos hb g₀ x
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (add_pos h1 h0).le),
        div_le_iff₀ (add_pos h1 h0), Pi.add_apply]
      nlinarith [sq_nonneg (mixtureDensity b g x), sq_nonneg (mixtureDensity b g₀ x)]
  have hidentity : ∫ x : ℝ, mixtureDensity b g₀ x * mixtureHellingerTransform b g g₀ x =
      -2⁻¹ * ∫ x : ℝ, (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 /
        (mixtureDensity b g x + mixtureDensity b g₀ x) := by
    have hpt : ∀ x : ℝ,
        mixtureDensity b g₀ x * mixtureHellingerTransform b g g₀ x =
          2⁻¹ * (mixtureDensity b g x - mixtureDensity b g₀ x) -
            2⁻¹ * ((mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 /
              (mixtureDensity b g x + mixtureDensity b g₀ x)) := fun x ↦ by
      have hsum : 0 < mixtureDensity b g x + mixtureDensity b g₀ x :=
        add_pos (mixtureDensity_pos hb g x) (mixtureDensity_pos hb g₀ x)
      rw [mixtureHellingerTransform_def]
      field_simp [hsum.ne']; ring
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_sub (hint.const_mul _) (hint_frac.const_mul _),
      integral_const_mul, integral_const_mul, hzero, mul_zero, zero_sub]
    ring
  have hhell : ∫ x : ℝ, (Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b g₀ x)) ^ 2 ≤
      ∫ x : ℝ, (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 /
        (mixtureDensity b g x + mixtureDensity b g₀ x) := by
    refine integral_mono (integrable_sq_sqrt_mixtureDensity_sub (b := b) g g₀) hint_frac fun x ↦ ?_
    have h1 := mixtureDensity_pos hb g x
    have h0 := mixtureDensity_pos hb g₀ x
    have hsum : 0 < mixtureDensity b g x + mixtureDensity b g₀ x := add_pos h1 h0
    rw [le_div_iff₀ hsum]
    have hmul : mixtureDensity b g x - mixtureDensity b g₀ x =
        (Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b g₀ x)) *
          (Real.sqrt (mixtureDensity b g x) + Real.sqrt (mixtureDensity b g₀ x)) := by
      have s1 := Real.sq_sqrt h1.le
      have s0 := Real.sq_sqrt h0.le
      nlinarith
    rw [hmul, mul_pow]
    have hsq : mixtureDensity b g x + mixtureDensity b g₀ x ≤
        (Real.sqrt (mixtureDensity b g x) + Real.sqrt (mixtureDensity b g₀ x)) ^ 2 := by
      have s1 := Real.sq_sqrt h1.le
      have s0 := Real.sq_sqrt h0.le
      have sn1 := Real.sqrt_nonneg (mixtureDensity b g x)
      have sn0 := Real.sqrt_nonneg (mixtureDensity b g₀ x)
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  rw [integral_mixtureMeasure_eq, hidentity, hellingerSqPaper_eq hb g g₀]
  linarith

/-- Second-moment control `∫ (clampedHellingerPhi (ψ_g))² dm_{g₀} ≤ (25 / 4) H²(m_g, m_{g₀})`. -/
theorem integral_clampedHellingerPhi_sq_le {a b : ℝ} (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    ∫ x : ℝ, (clampedHellingerPhi (mixtureHellingerTransform b g g₀ x)) ^ 2 ∂mixtureMeasure b g₀ ≤
      (25 / 4) * hellingerSqPaper (mixtureMeasure b g) (mixtureMeasure b g₀) := by
  have him : IsProbabilityMeasure (mixtureMeasure b g₀) := isProbabilityMeasure_mixtureMeasure hb g₀
  have hmeas_psi : Measurable (mixtureHellingerTransform b g g₀) :=
    (continuous_mixtureHellingerTransform hb g g₀).measurable
  have hint_phi2 : Integrable (fun x : ℝ ↦
      (clampedHellingerPhi (mixtureHellingerTransform b g g₀ x)) ^ 2) (mixtureMeasure b g₀) :=
    Integrable.of_bound
      ((continuous_clampedHellingerPhi.measurable.comp hmeas_psi).pow_const 2).aestronglyMeasurable
      ((5 / 4 : ℝ) ^ 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampedHellingerPhi_le _) 2)
  have hint_psi2 : Integrable (fun x : ℝ ↦
      (mixtureHellingerTransform b g g₀ x) ^ 2) (mixtureMeasure b g₀) :=
    Integrable.of_bound (hmeas_psi.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _)
        (abs_mixtureHellingerTransform_le_one hb g g₀ x) 2)
  have hpt_phi : ∀ x : ℝ,
      (clampedHellingerPhi (mixtureHellingerTransform b g g₀ x)) ^ 2 ≤
        (25 / 16) * (mixtureHellingerTransform b g g₀ x) ^ 2 := fun x ↦ by
    have hψ := abs_mixtureHellingerTransform_le_one hb g g₀ x
    rw [clampedHellingerPhi_eq_of_abs_le_one hψ]
    have hfac : |1 - 4⁻¹ * mixtureHellingerTransform b g g₀ x| ≤ 5 / 4 := by
      rw [abs_le]
      exact ⟨by linarith [(abs_le.mp hψ).1, (abs_le.mp hψ).2],
        by linarith [(abs_le.mp hψ).1, (abs_le.mp hψ).2]⟩
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hfac 2
    rw [sq_abs] at hpow
    calc (mixtureHellingerTransform b g g₀ x - 4⁻¹ * mixtureHellingerTransform b g g₀ x ^ 2) ^ 2
        = (1 - 4⁻¹ * mixtureHellingerTransform b g g₀ x) ^ 2 *
            (mixtureHellingerTransform b g g₀ x) ^ 2 := by ring
      _ ≤ (5 / 4) ^ 2 * (mixtureHellingerTransform b g g₀ x) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (25 / 16) * (mixtureHellingerTransform b g g₀ x) ^ 2 := by norm_num
  have hmono1 := integral_mono hint_phi2 (hint_psi2.const_mul _) hpt_phi
  rw [integral_const_mul] at hmono1
  have hpsi2_le : ∫ x : ℝ, (mixtureHellingerTransform b g g₀ x) ^ 2 ∂mixtureMeasure b g₀ ≤
      4 * hellingerSqPaper (mixtureMeasure b g) (mixtureMeasure b g₀) := by
    rw [integral_mixtureMeasure_eq, hellingerSqPaper_eq hb g g₀]
    have hpt2 : ∀ x : ℝ,
        mixtureDensity b g₀ x * (mixtureHellingerTransform b g g₀ x) ^ 2 ≤
          2 * (Real.sqrt (mixtureDensity b g x) -
            Real.sqrt (mixtureDensity b g₀ x)) ^ 2 := fun x ↦ by
      have h1 := mixtureDensity_pos hb g x
      have h0 := mixtureDensity_pos hb g₀ x
      have hsum : 0 < mixtureDensity b g x + mixtureDensity b g₀ x := add_pos h1 h0
      rw [mixtureHellingerTransform_def, div_pow, ← mul_div_assoc]
      have hden_le : mixtureDensity b g₀ x * (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 ≤
          (mixtureDensity b g x + mixtureDensity b g₀ x) *
            (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h1_frac : mixtureDensity b g₀ x * (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 /
            (mixtureDensity b g x + mixtureDensity b g₀ x) ^ 2 ≤
          (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 /
            (mixtureDensity b g x + mixtureDensity b g₀ x) := by
        rw [div_le_div_iff₀ (pow_pos hsum 2) hsum]
        calc mixtureDensity b g₀ x * (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 *
              (mixtureDensity b g x + mixtureDensity b g₀ x)
            ≤ (mixtureDensity b g x + mixtureDensity b g₀ x) *
                (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 *
                (mixtureDensity b g x + mixtureDensity b g₀ x) :=
              mul_le_mul_of_nonneg_right hden_le hsum.le
          _ = (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 *
                (mixtureDensity b g x + mixtureDensity b g₀ x) ^ 2 := by ring
      have h2_frac : (mixtureDensity b g x - mixtureDensity b g₀ x) ^ 2 /
            (mixtureDensity b g x + mixtureDensity b g₀ x) ≤
          2 * (Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b g₀ x)) ^ 2 := by
        rw [div_le_iff₀ hsum]
        have hmul : mixtureDensity b g x - mixtureDensity b g₀ x =
            (Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b g₀ x)) *
              (Real.sqrt (mixtureDensity b g x) + Real.sqrt (mixtureDensity b g₀ x)) := by
          have s1 := Real.sq_sqrt h1.le
          have s0 := Real.sq_sqrt h0.le
          nlinarith
        rw [hmul, mul_pow]
        have hsq : (Real.sqrt (mixtureDensity b g x) + Real.sqrt (mixtureDensity b g₀ x)) ^ 2 ≤
            2 * (mixtureDensity b g x + mixtureDensity b g₀ x) := by
          have s1 := Real.sq_sqrt h1.le
          have s0 := Real.sq_sqrt h0.le
          nlinarith [sq_nonneg (Real.sqrt (mixtureDensity b g x) -
            Real.sqrt (mixtureDensity b g₀ x))]
        calc (Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b g₀ x)) ^ 2 *
              (Real.sqrt (mixtureDensity b g x) + Real.sqrt (mixtureDensity b g₀ x)) ^ 2
            ≤ (Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b g₀ x)) ^ 2 *
                (2 * (mixtureDensity b g x + mixtureDensity b g₀ x)) :=
              mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
          _ = 2 * (Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b g₀ x)) ^ 2 *
                (mixtureDensity b g x + mixtureDensity b g₀ x) := by ring
      exact h1_frac.trans h2_frac
    have hint_lhs : Integrable (fun x : ℝ ↦
        mixtureDensity b g₀ x * (mixtureHellingerTransform b g g₀ x) ^ 2) := by
      refine (integrable_mixtureDensity b g₀).mono' ?_ ?_
      · exact ((continuous_mixtureDensity b g₀).mul
          ((continuous_mixtureHellingerTransform hb g g₀).pow 2)).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_of_nonneg (mul_nonneg (mixtureDensity_nonneg b g₀ x) (sq_nonneg _))]
        have hsq1 : (mixtureHellingerTransform b g g₀ x) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          simpa using pow_le_pow_left₀ (abs_nonneg _)
            (abs_mixtureHellingerTransform_le_one hb g g₀ x) 2
        exact mul_le_of_le_one_right (mixtureDensity_nonneg b g₀ x) hsq1
    refine (integral_mono hint_lhs
        ((integrable_sq_sqrt_mixtureDensity_sub (b := b) g g₀).const_mul 2) hpt2).trans_eq ?_
    rw [integral_const_mul]; ring
  linarith

/-- Deterministic NPMLE Hellinger basic inequality:
`H²(m_{npmle(X)}, m_{g₀}) ≤ (P̂_X - P₀)(clampedHellingerPhi ∘ ψ_{npmle(X)})`. -/
theorem hellingerSqPaper_npmle_le_empirical_diff {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (X : Fin n → ℝ) :
    let gHat := npmle hn ha hb X
    let f : ℝ → ℝ := fun x ↦ clampedHellingerPhi (mixtureHellingerTransform b gHat g₀ x)
    hellingerSqPaper (mixtureMeasure b gHat) (mixtureMeasure b g₀) ≤
      empiricalExpectation X f - ∫ x : ℝ, f x ∂mixtureMeasure b g₀ := by
  intro gHat f
  let gMid := convexComb gHat g₀ (2⁻¹) ⟨by norm_num, by norm_num⟩
  have hmax : laplaceLogLik b X gMid ≤ laplaceLogLik b X gHat :=
    (isNPMLE_iff _ _ _).mp (isNPMLE_npmle hn ha hb X) gMid
  have hmid_dens : ∀ x : ℝ,
      mixtureDensity b gMid x = (mixtureDensity b gHat x + mixtureDensity b g₀ x) / 2 := fun x ↦ by
    rw [mixtureDensity_def]
    have hint1 : Integrable (fun θ ↦ laplaceKernel b (x - θ)) gHat.toMeasure :=
      Integrable.of_bound
        ((continuous_laplaceKernel b).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
        (2 * b)⁻¹ (ae_of_all _ fun θ ↦ by
          rw [Real.norm_of_nonneg (laplaceKernel_nonneg b _)]; exact laplaceKernel_le hb _)
    have hint2 : Integrable (fun θ ↦ laplaceKernel b (x - θ)) g₀.toMeasure :=
      Integrable.of_bound
        ((continuous_laplaceKernel b).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
        (2 * b)⁻¹ (ae_of_all _ fun θ ↦ by
          rw [Real.norm_of_nonneg (laplaceKernel_nonneg b _)]; exact laplaceKernel_le hb _)
    rw [integral_convexComb gHat g₀ (2⁻¹) ⟨by norm_num, by norm_num⟩ hint1 hint2,
      ← mixtureDensity_def, ← mixtureDensity_def]
    ring
  have hsum_nonneg : 0 ≤ ∑ i : Fin n,
      Real.log (1 + mixtureHellingerTransform b gHat g₀ (X i)) := by
    have hdiff : ∑ i : Fin n, Real.log (1 + mixtureHellingerTransform b gHat g₀ (X i)) =
        laplaceLogLik b X gHat - laplaceLogLik b X gMid := by
      rw [laplaceLogLik_def, laplaceLogLik_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := mixtureDensity_pos hb gHat (X i)
      have h0 := mixtureDensity_pos hb g₀ (X i)
      have hm := mixtureDensity_pos hb gMid (X i)
      rw [← Real.log_div h1.ne' hm.ne', hmid_dens (X i), mixtureHellingerTransform_def]
      congr 1
      have hsum : 0 < mixtureDensity b gHat (X i) + mixtureDensity b g₀ (X i) := add_pos h1 h0
      field_simp [hsum.ne']; ring
    linarith
  have hlog_le : ∑ i : Fin n, Real.log (1 + mixtureHellingerTransform b gHat g₀ (X i)) ≤
      ∑ i : Fin n, f (X i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := mixtureDensity_pos hb gHat (X i)
    have h0 := mixtureDensity_pos hb g₀ (X i)
    have hsum : 0 < mixtureDensity b gHat (X i) + mixtureDensity b g₀ (X i) := add_pos h1 h0
    have hgt : -1 < mixtureHellingerTransform b gHat g₀ (X i) := by
      rw [mixtureHellingerTransform_def, lt_div_iff₀ hsum]
      linarith
    have hle : mixtureHellingerTransform b gHat g₀ (X i) ≤ 1 :=
      (abs_le.mp (abs_mixtureHellingerTransform_le_one hb gHat g₀ (X i))).2
    have hbound := log_one_add_le_sub_sq_div_four hgt hle
    rwa [← clampedHellingerPhi_eq_of_abs_le_one
      (abs_mixtureHellingerTransform_le_one hb gHat g₀ (X i))] at hbound
  have hemp_nonneg : 0 ≤ empiricalExpectation X f := by
    rw [empiricalExpectation_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hsum_nonneg.trans hlog_le)
  have him : IsProbabilityMeasure (mixtureMeasure b g₀) := isProbabilityMeasure_mixtureMeasure hb g₀
  have hmeas_psi : Measurable (mixtureHellingerTransform b gHat g₀) :=
    (continuous_mixtureHellingerTransform hb gHat g₀).measurable
  have hint_psi : Integrable (mixtureHellingerTransform b gHat g₀) (mixtureMeasure b g₀) :=
    Integrable.of_bound hmeas_psi.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_mixtureHellingerTransform_le_one hb gHat g₀ x)
  have hint_psi2 : Integrable (fun x : ℝ ↦
      4⁻¹ * (mixtureHellingerTransform b gHat g₀ x) ^ 2) (mixtureMeasure b g₀) :=
    (Integrable.of_bound (hmeas_psi.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _)
        (abs_mixtureHellingerTransform_le_one hb gHat g₀ x) 2)).const_mul _
  have hf_eq : f = fun x : ℝ ↦ mixtureHellingerTransform b gHat g₀ x -
      4⁻¹ * (mixtureHellingerTransform b gHat g₀ x) ^ 2 :=
    funext fun x ↦ clampedHellingerPhi_eq_of_abs_le_one
      (abs_mixtureHellingerTransform_le_one hb gHat g₀ x)
  have hint_f : ∫ x : ℝ, f x ∂mixtureMeasure b g₀ ≤
      -hellingerSqPaper (mixtureMeasure b gHat) (mixtureMeasure b g₀) := by
    rw [hf_eq, integral_sub hint_psi hint_psi2]
    have hnn : 0 ≤
        ∫ x : ℝ, 4⁻¹ * (mixtureHellingerTransform b gHat g₀ x) ^ 2 ∂mixtureMeasure b g₀ :=
      integral_nonneg fun x ↦ mul_nonneg (by norm_num) (sq_nonneg _)
    linarith [integral_mixtureHellingerTransform_le_neg_hellingerSqPaper hb gHat g₀]
  linarith

end DeterministicBasicInequality

end Papers.arxiv_2608_25997
