module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03687.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2608_03687.LaplaceMethod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Phase-Coherence Lower Bounds for Complex Exponential Expectations on Biased Boolean Cubes

Quantitative lower bounds comparing $|\mathbb{E} e^f|$ to $\mathbb{E} |e^f|$ for complex-valued
Hamming-Lipschitz functions $f$ on $\{0, 1\}^\iota$ under homogeneous biased Bernoulli product
measures `ProbabilityTheory.bernoulliHomMeasure` with $0 < p \le q$ and $p + q = 1$, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03687.half_mul_integral_norm_cexp_le_norm_integral_cexp`,
  `Papers.arxiv_2608_03687.half_mul_integral_norm_cexp_le_norm_integral_cexp_of_le`,
  `Papers.arxiv_2608_03687.half_mul_integral_norm_cexp_le_norm_integral_cexp_fin`,
  `Papers.arxiv_2608_03687.half_mul_integral_norm_cexp_le_norm_integral_cexp_of_le_fin`,
  `Papers.arxiv_2608_03687.half_mul_integral_norm_cexp_le_norm_integral_cexp_of_card_le`:
  sub-Gaussian regime lower bound $|\mathbb{E} e^f| \ge \frac{1}{2} \mathbb{E} |e^f|$ when
  $p n \ge 12$ and $L \le \frac{1}{5\sqrt{pn}}$ (and when the domain embeds into $r$ coordinates
  with $p r \ge 12$).
* `Papers.arxiv_2608_03687.one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp`,
  `Papers.arxiv_2608_03687.one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_of_mul_le`,
  `Papers.arxiv_2608_03687.one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_fin`,
  `Papers.arxiv_2608_03687.one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_of_mul_le_fin`:
  sparse-field regime lower bound $|\mathbb{E} e^f| \ge \frac{1}{5} \mathbb{E} |e^f|$ when
  $p \le e^{-6L} / n$.

## Source correspondence

* `fields.tex` (`\proclaim{(3.1) Theorem}`,
  `\subhead (3.6) Proof of Theorem 3.1`), `arXiv:2608.03687v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03687

open MeasureTheory ProbabilityTheory

section NumericEstimates

/-- Degree-4 Taylor upper bound `cos x ≤ 1 - x^2 / 2 + x^4 / 24` for `0 ≤ x`. -/
private lemma cos_le_one_sub_sq_div_two_add_pow_four_div {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let φ : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ((t - t ^ 3 / 6) - Real.sin t) t := by
    intro t
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24)
        (0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)
    convert (Real.hasDerivAt_cos t).sub hpoly using 1
    norm_num
    ring
  have hcont : ContinuousOn φ (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Ici 0)) :=
    fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hderiv t).deriv]
    have hsin := Real.sin_ge_sub_cube ht.le
    linarith
  have hle : φ x ≤ φ 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [φ, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, add_zero, sub_self] at hle
  linarith

/-- Degree-5 Taylor upper bound `sin x ≤ x - x^3 / 6 + x^5 / 120` for `0 ≤ x`. -/
private lemma sin_le_sub_cube_add_pow_five_div {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let φ : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt φ (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
    intro t
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
        (1 - (3 : ℕ) * t ^ (3 - 1) / 6 + (5 : ℕ) * t ^ (5 - 1) / 120) t :=
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)
    convert hpoly.sub (Real.hasDerivAt_sin t) using 1
    norm_num
    ring
  have hcont : ContinuousOn φ (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Ici 0)) :=
    fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hderiv t).deriv]
    have hcos := cos_le_one_sub_sq_div_two_add_pow_four_div ht.le
    linarith
  have hle : φ 0 ≤ φ x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [φ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, Real.sin_zero, sub_self] at hle
  linarith

/-- Degree-6 Taylor lower bound `1 - x^2 / 2 + x^4 / 24 - x^6 / 720 ≤ cos x` for `0 ≤ x`. -/
private lemma one_sub_sq_div_two_add_pow_four_sub_pow_six_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let φ : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hderiv : ∀ t : ℝ,
      HasDerivAt φ ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
    intro t
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
        (0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 -
          (6 : ℕ) * t ^ (6 - 1) / 720) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
    convert (Real.hasDerivAt_cos t).sub hpoly using 1
    norm_num
    ring
  have hcont : ContinuousOn φ (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Ici 0)) :=
    fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hderiv t).deriv]
    have hsin := sin_le_sub_cube_add_pow_five_div ht.le
    linarith
  have hle : φ 0 ≤ φ x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [φ, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, add_zero, sub_self] at hle
  linarith

private lemma cos_one_ge : (389 / 720 : ℝ) ≤ Real.cos 1 := by
  have h := one_sub_sq_div_two_add_pow_four_sub_pow_six_le_cos (zero_le_one : (0 : ℝ) ≤ 1)
  norm_num at h
  exact h

private lemma sqrt_two_lt : Real.sqrt 2 < 1415 / 1000 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma exp_neg_308_div_75_lt : Real.exp (-308 / 75) < 1 / 60 := by
  have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have he4 : (545 / 10 : ℝ) < Real.exp ((4 : ℕ) : ℝ) := by
    have hpow : (2718 / 1000 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    have hexp4 : Real.exp ((4 : ℕ) : ℝ) = (Real.exp 1) ^ 4 := by
      simpa only [mul_one] using Real.exp_nat_mul 1 4
    rw [hexp4]
    linarith [show (545 / 10 : ℝ) < (2718 / 1000 : ℝ) ^ 4 by norm_num]
  have he8 : (83 / 75 : ℝ) ≤ Real.exp (8 / 75) := by
    have h := Real.add_one_le_exp (8 / 75 : ℝ)
    linarith
  have hexp_pos_gt : (60 : ℝ) < Real.exp (308 / 75) := by
    have hsplit : (308 / 75 : ℝ) = ((4 : ℕ) : ℝ) + 8 / 75 := by norm_num
    rw [hsplit, Real.exp_add]
    have hmul : (545 / 10 : ℝ) * (83 / 75 : ℝ) < Real.exp ((4 : ℕ) : ℝ) * Real.exp (8 / 75) := by
      calc (545 / 10 : ℝ) * (83 / 75 : ℝ)
          < Real.exp ((4 : ℕ) : ℝ) * (83 / 75 : ℝ) :=
            mul_lt_mul_of_pos_right he4 (by norm_num)
        _ ≤ Real.exp ((4 : ℕ) : ℝ) * Real.exp (8 / 75) :=
            mul_le_mul_of_nonneg_left he8 (Real.exp_pos _).le
    linarith [show (60 : ℝ) < (545 / 10 : ℝ) * (83 / 75 : ℝ) by norm_num]
  have hneg : (-308 / 75 : ℝ) = -(308 / 75) := by ring
  rw [hneg, Real.exp_neg]
  simpa only [one_div] using inv_strictAnti₀ (by norm_num) hexp_pos_gt

private lemma exp_neg_two_lt : Real.exp (-2) < 100 / 738 := by
  have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have he2 : (738 / 100 : ℝ) < Real.exp 2 := by
    have hpow : (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    have hexp2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 2
    rw [hexp2]
    linarith [show (738 / 100 : ℝ) < (2718 / 1000 : ℝ) ^ 2 by norm_num]
  rw [Real.exp_neg]
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 738 / 100) he2
  simpa only [inv_div] using hinv

end NumericEstimates

section PhaseDecomposition

/-- Centering `f` by subtracting a constant preserves the ratio `‖∫ exp f‖ / ∫ ‖exp f‖`. -/
private lemma integral_cexp_sub_const {ι : Type*} (p : unitInterval)
    (f : (ι → Bool) → ℂ) (c : ℂ) {r : ℝ}
    (h : r * ∫ x, ‖Complex.exp (f x - c)‖ ∂bernoulliHomMeasure ι p ≤
      ‖∫ x, Complex.exp (f x - c) ∂bernoulliHomMeasure ι p‖) :
    r * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι p ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure ι p‖ := by
  let μ := bernoulliHomMeasure ι p
  have hexp_eq : ∀ x : ι → Bool, Complex.exp (f x) = Complex.exp c * Complex.exp (f x - c) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    ring
  have hnum : ∫ x, Complex.exp (f x) ∂μ =
      Complex.exp c * ∫ x, Complex.exp (f x - c) ∂μ := by
    calc ∫ x, Complex.exp (f x) ∂μ
        = ∫ x, Complex.exp c * Complex.exp (f x - c) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall hexp_eq)
      _ = Complex.exp c * ∫ x, Complex.exp (f x - c) ∂μ := integral_const_mul _ _
  have hden : ∫ x, ‖Complex.exp (f x)‖ ∂μ =
      ‖Complex.exp c‖ * ∫ x, ‖Complex.exp (f x - c)‖ ∂μ := by
    calc ∫ x, ‖Complex.exp (f x)‖ ∂μ
        = ∫ x, ‖Complex.exp c‖ * ‖Complex.exp (f x - c)‖ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hexp_eq x, norm_mul]
      _ = ‖Complex.exp c‖ * ∫ x, ‖Complex.exp (f x - c)‖ ∂μ := integral_const_mul _ _
  rw [hnum, hden, norm_mul]
  calc r * (‖Complex.exp c‖ * ∫ x, ‖Complex.exp (f x - c)‖ ∂μ)
      = ‖Complex.exp c‖ * (r * ∫ x, ‖Complex.exp (f x - c)‖ ∂μ) := by ring
    _ ≤ ‖Complex.exp c‖ * ‖∫ x, Complex.exp (f x - c) ∂μ‖ :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- Mean-zero Jensen bound `1 ≤ ∫ exp g` for a mean-zero real function on a probability space. -/
private lemma one_le_integral_exp_of_mean_zero {ι : Type*} [Finite ι] (p : unitInterval)
    {g : (ι → Bool) → ℝ} (hg : ∫ x, g x ∂bernoulliHomMeasure ι p = 0) :
    1 ≤ ∫ x, Real.exp (g x) ∂bernoulliHomMeasure ι p := by
  let μ := bernoulliHomMeasure ι p
  have hmono : ∫ x, (g x + 1) ∂μ ≤ ∫ x, Real.exp (g x) ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ Real.add_one_le_exp (g x)
  have hlin : ∫ x, (g x + 1) ∂μ = 1 := by
    rw [integral_add Integrable.of_finite Integrable.of_finite, hg, integral_const, probReal_univ,
      one_smul, zero_add]
  linarith

/-- Splitting the Boolean cube along `X = {x | |(f x).im| ≤ 1}` yields the lower bound
`a * cos 1 - b ≤ ‖∫ exp f‖` and total norm `∫ ‖exp f‖ = a + b`. -/
private lemma phase_split_lower_bound {ι : Type*} [Finite ι] (p : unitInterval)
    (f : (ι → Bool) → ℂ) :
    let μ := bernoulliHomMeasure ι p
    let X : Set (ι → Bool) := {x | |(f x).im| ≤ 1}
    let a : ℝ := ∫ x in X, Real.exp (f x).re ∂μ
    let b : ℝ := ∫ x in Xᶜ, Real.exp (f x).re ∂μ
    0 ≤ a ∧ 0 ≤ b ∧ ∫ x, ‖Complex.exp (f x)‖ ∂μ = a + b ∧
      a * Real.cos 1 - b ≤ ‖∫ x, Complex.exp (f x) ∂μ‖ := by
  intro μ X a b
  have hX : MeasurableSet X := by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  have ha_nn : 0 ≤ a := setIntegral_nonneg hX fun x _ ↦ (Real.exp_pos _).le
  have hb_nn : 0 ≤ b := setIntegral_nonneg hX.compl fun x _ ↦ (Real.exp_pos _).le
  have hden : ∫ x, ‖Complex.exp (f x)‖ ∂μ = a + b := by
    calc ∫ x, ‖Complex.exp (f x)‖ ∂μ
        = ∫ x, Real.exp (f x).re ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Complex.norm_exp (f x))
      _ = a + b := (integral_add_compl hX Integrable.of_finite).symm
  let I₁ : ℂ := ∫ x in X, Complex.exp (f x) ∂μ
  let I₂ : ℂ := ∫ x in Xᶜ, Complex.exp (f x) ∂μ
  have hsplit : ∫ x, Complex.exp (f x) ∂μ = I₁ + I₂ :=
    (integral_add_compl hX Integrable.of_finite).symm
  have hI₁_re : a * Real.cos 1 ≤ I₁.re := by
    have hre_eq : I₁.re = ∫ x in X, Real.exp (f x).re * Real.cos (f x).im ∂μ := by
      have hint_re : Integrable (fun x ↦ Complex.exp (f x)) (μ.restrict X) := Integrable.of_finite
      change RCLike.re (∫ x in X, Complex.exp (f x) ∂μ) =
        ∫ x in X, Real.exp (f x).re * Real.cos (f x).im ∂μ
      rw [← integral_re hint_re]
      refine setIntegral_congr_fun hX fun x _ ↦ ?_
      exact Complex.exp_re (f x)
    have hconst_eq : a * Real.cos 1 = ∫ x in X, Real.exp (f x).re * Real.cos 1 ∂μ := by
      dsimp only [a]
      rw [← integral_mul_const]
    rw [hre_eq, hconst_eq]
    refine setIntegral_mono_on Integrable.of_finite.integrableOn
      Integrable.of_finite.integrableOn hX fun x hx ↦ ?_
    have him : |(f x).im| ≤ 1 := hx
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hcos : Real.cos 1 ≤ Real.cos (f x).im := by
      rw [← Real.cos_abs (f x).im]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi him
    exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  have hI₂_norm : ‖I₂‖ ≤ b := by
    calc ‖I₂‖
        ≤ ∫ x in Xᶜ, ‖Complex.exp (f x)‖ ∂μ := norm_integral_le_integral_norm _
      _ = b := by
          refine setIntegral_congr_fun hX.compl fun x _ ↦ Complex.norm_exp (f x)
  have htri : ‖I₁‖ - ‖I₂‖ ≤ ‖I₁ + I₂‖ := by
    have h := norm_le_add_norm_add I₁ I₂
    linarith
  have hlower : a * Real.cos 1 - b ≤ ‖∫ x, Complex.exp (f x) ∂μ‖ := by
    rw [hsplit]
    have hre_norm : I₁.re ≤ ‖I₁‖ := Complex.re_le_norm I₁
    linarith
  exact ⟨ha_nn, hb_nn, hden, hlower⟩

/-- Cauchy–Schwarz bound `b ≤ √(μ.real Xᶜ) * √(∫ exp (2 * g))` for the tail integral `b`. -/
private lemma tail_integral_le_sqrt_measure_mul_sqrt_exp_two {ι : Type*} [Finite ι]
    (p : unitInterval) (g h : (ι → Bool) → ℝ) :
    let μ := bernoulliHomMeasure ι p
    let Xc : Set (ι → Bool) := {x | 1 < |h x|}
    ∫ x in Xc, Real.exp (g x) ∂μ ≤
      Real.sqrt (μ.real Xc) * Real.sqrt (∫ x, Real.exp (2 * g x) ∂μ) := by
  intro μ Xc
  have hXc : MeasurableSet Xc := by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  let u : (ι → Bool) → ℝ := Xc.indicator (fun _ ↦ (1 : ℝ))
  let v : (ι → Bool) → ℝ := fun x ↦ Real.exp (g x)
  have hu_mem : MemLp u 2 μ := by
    refine MemLp.of_bound Integrable.of_finite.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [u]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hv_mem : MemLp v 2 μ := by
    let _ : Nonempty (ι → Bool) := ⟨fun _ ↦ false⟩
    let _ : Fintype (ι → Bool) := Fintype.ofFinite (ι → Bool)
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x : ι → Bool ↦ ‖v x‖)
    refine MemLp.of_bound Integrable.of_finite.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x ↦
        Finset.le_sup' (fun y : ι → Bool ↦ ‖v y‖) (Finset.mem_univ x))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_mem hv_mem
  have huv_eq : ∫ x, u x * v x ∂μ = ∫ x in Xc, Real.exp (g x) ∂μ := by
    calc ∫ x, u x * v x ∂μ
        = ∫ x, Xc.indicator v x ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only [u, v]
          by_cases hx : x ∈ Xc
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]
      _ = ∫ x in Xc, Real.exp (g x) ∂μ := integral_indicator hXc
  have hu2_eq : ∫ x, u x ^ 2 ∂μ = μ.real Xc := by
    calc ∫ x, u x ^ 2 ∂μ
        = ∫ x, Xc.indicator (1 : (ι → Bool) → ℝ) x ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only [u]
          by_cases hx : x ∈ Xc
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]
      _ = μ.real Xc := integral_indicator_one hXc
  have hv2_eq : ∫ x, v x ^ 2 ∂μ = ∫ x, Real.exp (2 * g x) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [v]
    rw [← Real.exp_nat_mul]
    congr 1
  rw [huv_eq, hu2_eq, hv2_eq] at hcs
  have hsqrt := Real.le_sqrt_of_sq_le hcs
  rwa [Real.sqrt_mul measureReal_nonneg] at hsqrt

/-- Splitting `{x | 1 < |h x|}` into two one-sided tails of `L⁻¹ * h` and `-(L⁻¹ * h)`. -/
private lemma measureReal_one_lt_abs_le {ι : Type*} (p : unitInterval)
    {h : (ι → Bool) → ℝ} {L : ℝ} (hL : 0 < L) :
    (bernoulliHomMeasure ι p).real {x | 1 < |h x|} ≤
      (bernoulliHomMeasure ι p).real {x | L⁻¹ < L⁻¹ * h x} +
        (bernoulliHomMeasure ι p).real {x | L⁻¹ < -(L⁻¹ * h x)} := by
  let μ := bernoulliHomMeasure ι p
  have hLinv : 0 < L⁻¹ := inv_pos.mpr hL
  have hsub : {x : ι → Bool | 1 < |h x|} ⊆
      {x : ι → Bool | L⁻¹ < L⁻¹ * h x} ∪ {x : ι → Bool | L⁻¹ < -(L⁻¹ * h x)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases lt_abs.mp hx with hpos | hneg
    · left
      simpa only [mul_one] using mul_lt_mul_of_pos_left hpos hLinv
    · right
      have hmul := mul_lt_mul_of_pos_left hneg hLinv
      simpa only [mul_one, mul_neg] using hmul
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- Reduction from tail and `exp (2 * g)` moment bounds to the phase-coherence inequality
`r * ∫ ‖exp f‖ ≤ ‖∫ exp f‖`. -/
private lemma phase_lower_bound_of_tail_mgf {ι : Type*} [Fintype ι] {L : ℝ}
    (p : unitInterval) {f : (ι → Bool) → ℂ} (hf : IsHammingLipschitz L f) {B r : ℝ}
    (hB : ∀ g h : (ι → Bool) → ℝ,
      IsHammingLipschitz L g → IsHammingLipschitz L h →
      ∫ x, g x ∂bernoulliHomMeasure ι p = 0 →
      ∫ x, h x ∂bernoulliHomMeasure ι p = 0 →
      Real.sqrt ((bernoulliHomMeasure ι p).real {x | 1 < |h x|}) *
          Real.sqrt (∫ x, Real.exp (2 * g x) ∂bernoulliHomMeasure ι p) ≤ B)
    (hr : r ≤ (1 - B) * Real.cos 1 - B) :
    r * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι p ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure ι p‖ := by
  let μ := bernoulliHomMeasure ι p
  let c : ℂ := ∫ x, f x ∂μ
  let f' : (ι → Bool) → ℂ := fun x ↦ f x - c
  refine integral_cexp_sub_const p f c ?_
  have hf'_lip : IsHammingLipschitz L f' :=
    isHammingLipschitz_iff.mpr ⟨hf.nonneg, fun x y ↦ by
      simpa only [f', sub_sub_sub_cancel_right] using hf.norm_sub_le x y⟩
  have hf'_mean : ∫ x, f' x ∂μ = 0 := by
    dsimp only [f']
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul, sub_self]
  let g : (ι → Bool) → ℝ := fun x ↦ (f' x).re
  let h : (ι → Bool) → ℝ := fun x ↦ (f' x).im
  have hg_lip : IsHammingLipschitz L g := hf'_lip.re
  have hh_lip : IsHammingLipschitz L h := hf'_lip.im
  have hg_mean : ∫ x, g x ∂μ = 0 := by
    change ∫ x, RCLike.re (f' x) ∂μ = 0
    rw [integral_re Integrable.of_finite, hf'_mean]
    rfl
  have hh_mean : ∫ x, h x ∂μ = 0 := by
    change ∫ x, RCLike.im (f' x) ∂μ = 0
    rw [integral_im Integrable.of_finite, hf'_mean]
    rfl
  let X : Set (ι → Bool) := {x | |h x| ≤ 1}
  let a : ℝ := ∫ x in X, Real.exp (g x) ∂μ
  let b : ℝ := ∫ x in Xᶜ, Real.exp (g x) ∂μ
  have hsplit := phase_split_lower_bound p f'
  have ha_nn : 0 ≤ a := hsplit.1
  have hb_nn : 0 ≤ b := hsplit.2.1
  have hden : ∫ x, ‖Complex.exp (f' x)‖ ∂μ = a + b := hsplit.2.2.1
  have hnum : a * Real.cos 1 - b ≤ ‖∫ x, Complex.exp (f' x) ∂μ‖ := hsplit.2.2.2
  have hX_compl : Xᶜ = {x : ι → Bool | 1 < |h x|} := by
    ext x
    simp [X, not_le]
  have hab_ge_one : 1 ≤ a + b := by
    have hjensen := one_le_integral_exp_of_mean_zero p hg_mean
    have hcexp_eq : ∫ x, ‖Complex.exp (f' x)‖ ∂μ = ∫ x, Real.exp (g x) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Complex.norm_exp (f' x))
    linarith
  have hb_le : b ≤ B := by
    have hcs := tail_integral_le_sqrt_measure_mul_sqrt_exp_two p g h
    rw [← hX_compl] at hcs
    have hB_gh := hB g h hg_lip hh_lip hg_mean hh_mean
    rw [← hX_compl] at hB_gh
    exact hcs.trans hB_gh
  have hcos_nn : 0 ≤ Real.cos 1 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := (1 : ℝ))
    linarith
  have hr_le_b : r ≤ (1 - b) * Real.cos 1 - b := by
    have hdiff : ((1 - b) * Real.cos 1 - b) - ((1 - B) * Real.cos 1 - B) =
        (B - b) * (1 + Real.cos 1) := by ring
    have hprod : 0 ≤ (B - b) * (1 + Real.cos 1) :=
      mul_nonneg (sub_nonneg.mpr hb_le) (by linarith)
    linarith
  have hquad : ((1 - b) * Real.cos 1 - b) * (a + b) ≤ a * Real.cos 1 - b := by
    have hdiff : (a * Real.cos 1 - b) - ((1 - b) * Real.cos 1 - b) * (a + b) =
        b * (1 + Real.cos 1) * (a + b - 1) := by ring
    have hprod : 0 ≤ b * (1 + Real.cos 1) * (a + b - 1) :=
      mul_nonneg (mul_nonneg hb_nn (by linarith)) (sub_nonneg.mpr hab_ge_one)
    linarith
  rw [hden]
  calc r * (a + b)
      ≤ ((1 - b) * Real.cos 1 - b) * (a + b) :=
        mul_le_mul_of_nonneg_right hr_le_b (add_nonneg ha_nn hb_nn)
    _ ≤ a * Real.cos 1 - b := hquad
    _ ≤ ‖∫ x, Complex.exp (f' x) ∂μ‖ := hnum

end PhaseDecomposition

section TheoremThreeOne

/-- Sub-Gaussian phase-coherence lower bound on `ι → Bool`: if `0 < p ≤ q`, `p + q = 1`,
`12 ≤ p * Fintype.card ι`, and `f` is `L`-Lipschitz with `L = 1 / (5 * √(p * Fintype.card ι))`,
then `(1 / 2) * ∫ ‖exp (f x)‖ ∂μ ≤ ‖∫ exp (f x) ∂μ‖`. -/
theorem half_mul_integral_norm_cexp_le_norm_integral_cexp {ι : Type*} [Fintype ι] {L p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hpn : 12 ≤ p * (Fintype.card ι : ℝ))
    (hL : L = 1 / (5 * Real.sqrt (p * (Fintype.card ι : ℝ))))
    {f : (ι → Bool) → ℂ} (hf : IsHammingLipschitz L f) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum)‖ := by
  let pI : unitInterval := probParam hp hpq hsum
  let μ := bernoulliHomMeasure ι pI
  have hpn_pos : 0 < p * (Fintype.card ι : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (p * (Fintype.card ι : ℝ)) := Real.sqrt_pos.mpr hpn_pos
  have hL_pos : 0 < L := by
    rw [hL]
    positivity
  have hLinv : L⁻¹ = 5 * Real.sqrt (p * (Fintype.card ι : ℝ)) := by
    rw [hL, one_div, inv_inv]
  have hq_pos : 0 < q := hp.trans_le hpq
  have hq_lt_one : q < 1 := by linarith
  refine phase_lower_bound_of_tail_mgf pI hf (B := 283 / 12000) ?_ ?_
  · intro g h hg_lip hh_lip hg_mean hh_mean
    let h₁ : (ι → Bool) → ℝ := fun x ↦ L⁻¹ * h x
    let h₂ : (ι → Bool) → ℝ := fun x ↦ -(L⁻¹ * h x)
    have hh₁_lip : IsHammingLipschitz 1 h₁ := by
      have hscaled := hh_lip.const_mul_real L⁻¹
      simpa only [abs_of_pos (inv_pos.mpr hL_pos), inv_mul_cancel₀ hL_pos.ne'] using hscaled
    have hh₂_lip : IsHammingLipschitz 1 h₂ := hh₁_lip.neg
    have hh₁_mean : ∫ x, h₁ x ∂μ = 0 := by
      dsimp only [h₁]
      rw [integral_const_mul, hh_mean, mul_zero]
    have hh₂_mean : ∫ x, h₂ x ∂μ = 0 := by
      dsimp only [h₂]
      rw [integral_neg, hh₁_mean, neg_zero]
    have htp : L⁻¹ ≤ 3 * p * (Fintype.card ι : ℝ) / 2 := by
      have h100 : (10 : ℝ) ≤ 3 * Real.sqrt (p * (Fintype.card ι : ℝ)) := by
        have hsq : (10 : ℝ) ^ 2 ≤ (3 * Real.sqrt (p * (Fintype.card ι : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hpn_pos.le]
          linarith
        exact le_of_sq_le_sq hsq (by positivity)
      have hmul := mul_le_mul_of_nonneg_right h100 hsqrt_pos.le
      rw [mul_assoc, Real.mul_self_sqrt hpn_pos.le] at hmul
      linarith
    have htail_exp :
        Real.exp (-(L⁻¹) ^ 2 / (3 * p * q * (Fintype.card ι : ℝ))) ≤ Real.exp (-25 / 3) := by
      have hexp_eq : -(L⁻¹) ^ 2 / (3 * p * q * (Fintype.card ι : ℝ)) = -(25 / (3 * q)) := by
        rw [hLinv, mul_pow, Real.sq_sqrt hpn_pos.le]
        have hpn_ne : p * (Fintype.card ι : ℝ) ≠ 0 := hpn_pos.ne'
        have hp_ne : p ≠ 0 := hp.ne'
        have hq_ne : q ≠ 0 := hq_pos.ne'
        have hc_ne : (Fintype.card ι : ℝ) ≠ 0 := right_ne_zero_of_mul hpn_ne
        field_simp
        ring
      rw [hexp_eq]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : 25 / (3 : ℝ) ≤ 25 / (3 * q) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        linarith
      linarith
    have htail₁ : μ.real {x | L⁻¹ < h₁ x} ≤ Real.exp (-25 / 3) :=
      (measureReal_gt_le_exp_neg_sq_div hp hpq hsum hh₁_lip hh₁_mean (inv_pos.mpr hL_pos)
        htp).trans htail_exp
    have htail₂ : μ.real {x | L⁻¹ < h₂ x} ≤ Real.exp (-25 / 3) :=
      (measureReal_gt_le_exp_neg_sq_div hp hpq hsum hh₂_lip hh₂_mean (inv_pos.mpr hL_pos)
        htp).trans htail_exp
    have hprob_tail : μ.real {x | 1 < |h x|} ≤ 2 * Real.exp (-25 / 3) := by
      have hsplit := measureReal_one_lt_abs_le pI (h := h) hL_pos
      have h1 : μ.real {x | L⁻¹ < L⁻¹ * h x} ≤ Real.exp (-25 / 3) := htail₁
      have h2 : μ.real {x | L⁻¹ < -(L⁻¹ * h x)} ≤ Real.exp (-25 / 3) := htail₂
      linarith
    have h2g_lip : IsHammingLipschitz (2 * L) (fun x ↦ 2 * g x) := by
      simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hg_lip.const_mul_real 2
    have h2g_mean : ∫ x, 2 * g x ∂μ = 0 := by
      rw [integral_const_mul, hg_mean, mul_zero]
    have h2L_le : 2 * L ≤ 1 / q := by
      have hL_le_one : 2 * L ≤ 1 := by
        rw [hL]
        have hden : 2 ≤ 5 * Real.sqrt (p * (Fintype.card ι : ℝ)) := by
          have hsq : (2 : ℝ) ^ 2 ≤ (5 * Real.sqrt (p * (Fintype.card ι : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hpn_pos.le]
            linarith
          exact le_of_sq_le_sq hsq (by positivity)
        have hpos5 : 0 < 5 * Real.sqrt (p * (Fintype.card ι : ℝ)) := by positivity
        calc 2 * (1 / (5 * Real.sqrt (p * (Fintype.card ι : ℝ))))
            = 2 / (5 * Real.sqrt (p * (Fintype.card ι : ℝ))) := by ring
          _ ≤ 1 := (div_le_one hpos5).mpr hden
      have h1_le_invq : 1 ≤ 1 / q := (one_le_div hq_pos).mpr hq_lt_one.le
      exact hL_le_one.trans h1_le_invq
    have hmgf : ∫ x, Real.exp (2 * g x) ∂μ ≤ Real.exp (3 / 25) := by
      have hquad := integral_exp_le_exp_quadratic hp hpq hsum h2g_lip h2g_mean h2L_le
      have hexp_eq : 3 * (2 * L) ^ 2 * p * q * (Fintype.card ι : ℝ) / 4 = 3 * q / 25 := by
        rw [hL]
        have hpn_ne : p * (Fintype.card ι : ℝ) ≠ 0 := hpn_pos.ne'
        have hsq : Real.sqrt (p * (Fintype.card ι : ℝ)) ^ 2 = p * (Fintype.card ι : ℝ) :=
          Real.sq_sqrt hpn_pos.le
        field_simp
        rw [hsq]
        ring
      rw [hexp_eq] at hquad
      exact hquad.trans (Real.exp_le_exp.mpr (by linarith))
    have hsqrt_tail : Real.sqrt (μ.real {x | 1 < |h x|}) ≤ Real.sqrt 2 * Real.exp (-25 / 6) := by
      calc Real.sqrt (μ.real {x | 1 < |h x|})
          ≤ Real.sqrt (2 * Real.exp (-25 / 3)) := Real.sqrt_le_sqrt hprob_tail
        _ = Real.sqrt 2 * Real.sqrt (Real.exp (-25 / 3)) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * Real.exp (-25 / 6) := by
            congr 1
            have hsq : Real.exp (-25 / 3) = Real.exp (-25 / 6) ^ 2 := by
              rw [sq, ← Real.exp_add]
              norm_num
            rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hsqrt_mgf : Real.sqrt (∫ x, Real.exp (2 * g x) ∂μ) ≤ Real.exp (3 / 50) := by
      calc Real.sqrt (∫ x, Real.exp (2 * g x) ∂μ)
          ≤ Real.sqrt (Real.exp (3 / 25)) := Real.sqrt_le_sqrt hmgf
        _ = Real.exp (3 / 50) := by
            have hsq : Real.exp (3 / 25) = Real.exp (3 / 50) ^ 2 := by
              rw [sq, ← Real.exp_add]
              norm_num
            rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
    calc Real.sqrt (μ.real {x | 1 < |h x|}) * Real.sqrt (∫ x, Real.exp (2 * g x) ∂μ)
        ≤ (Real.sqrt 2 * Real.exp (-25 / 6)) * Real.exp (3 / 50) :=
          mul_le_mul hsqrt_tail hsqrt_mgf (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt 2 * Real.exp (-308 / 75) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          norm_num
      _ ≤ (1415 / 1000 : ℝ) * (1 / 60 : ℝ) :=
          mul_le_mul sqrt_two_lt.le exp_neg_308_div_75_lt.le (Real.exp_pos _).le (by norm_num)
      _ = 283 / 12000 := by norm_num
  · have hcos := cos_one_ge
    nlinarith

/-- Sub-Gaussian phase-coherence lower bound on `ι → Bool` under the relaxed Lipschitz
assumption `L ≤ 1 / (5 * √(p * Fintype.card ι))`. -/
theorem half_mul_integral_norm_cexp_le_norm_integral_cexp_of_le {ι : Type*} [Fintype ι]
    {L p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hpn : 12 ≤ p * (Fintype.card ι : ℝ))
    (hL : L ≤ 1 / (5 * Real.sqrt (p * (Fintype.card ι : ℝ))))
    {f : (ι → Bool) → ℂ} (hf : IsHammingLipschitz L f) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum)‖ :=
  half_mul_integral_norm_cexp_le_norm_integral_cexp hp hpq hsum hpn rfl (hf.mono hL)

/-- Sub-Gaussian phase-coherence lower bound on `Fin n → Bool` for
`L = 1 / (5 * √(p * n))`. -/
theorem half_mul_integral_norm_cexp_le_norm_integral_cexp_fin {n : ℕ} {L p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hpn : 12 ≤ p * (n : ℝ))
    (hL : L = 1 / (5 * Real.sqrt (p * (n : ℝ))))
    {f : (Fin n → Bool) → ℂ} (hf : IsHammingLipschitz L f) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum)‖ := by
  simpa only [Fintype.card_fin] using
    half_mul_integral_norm_cexp_le_norm_integral_cexp hp hpq hsum
      (by simpa only [Fintype.card_fin] using hpn)
      (by simpa only [Fintype.card_fin] using hL) hf

/-- Sub-Gaussian phase-coherence lower bound on `Fin n → Bool` under the relaxed Lipschitz
assumption `L ≤ 1 / (5 * √(p * n))`. -/
theorem half_mul_integral_norm_cexp_le_norm_integral_cexp_of_le_fin {n : ℕ} {L p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hpn : 12 ≤ p * (n : ℝ))
    (hL : L ≤ 1 / (5 * Real.sqrt (p * (n : ℝ))))
    {f : (Fin n → Bool) → ℂ} (hf : IsHammingLipschitz L f) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum)‖ := by
  simpa only [Fintype.card_fin] using
    half_mul_integral_norm_cexp_le_norm_integral_cexp_of_le hp hpq hsum
      (by simpa only [Fintype.card_fin] using hpn)
      (by simpa only [Fintype.card_fin] using hL) hf

/-- Sub-Gaussian phase-coherence lower bound on `ι → Bool` when `Fintype.card ι ≤ r`,
`12 ≤ p * r`, and `L ≤ 1 / (5 * √(p * r))`, obtained by padding to `Fin r`. -/
theorem half_mul_integral_norm_cexp_le_norm_integral_cexp_of_card_le {ι : Type*} [Fintype ι]
    {r : ℕ} {L p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hcard : Fintype.card ι ≤ r) (hpr : 12 ≤ p * (r : ℝ))
    (hL : L ≤ 1 / (5 * Real.sqrt (p * (r : ℝ))))
    {f : (ι → Bool) → ℂ} (hf : IsHammingLipschitz L f) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum)‖ := by
  let pI : unitInterval := probParam hp hpq hsum
  let eCast : Fin (Fintype.card ι) ↪ Fin r :=
    ⟨Fin.castLE hcard, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let e : ι ↪ Fin r := (Fintype.equivFin ι).toEmbedding.trans eCast
  let F : (Fin r → Bool) → ℂ := fun x ↦ f (fun i ↦ x (e i))
  have hF_lip : IsHammingLipschitz L F := hf.comp_embedding e
  have hbound := half_mul_integral_norm_cexp_le_norm_integral_cexp_of_le_fin hp hpq hsum hpr hL
    hF_lip
  have hnum : ∫ x : Fin r → Bool, Complex.exp (F x) ∂bernoulliHomMeasure (Fin r) pI =
      ∫ y : ι → Bool, Complex.exp (f y) ∂bernoulliHomMeasure ι pI :=
    integral_bernoulliHomMeasure_pad e pI (fun y ↦ Complex.exp (f y))
  have hden : ∫ x : Fin r → Bool, ‖Complex.exp (F x)‖ ∂bernoulliHomMeasure (Fin r) pI =
      ∫ y : ι → Bool, ‖Complex.exp (f y)‖ ∂bernoulliHomMeasure ι pI :=
    integral_bernoulliHomMeasure_pad e pI (fun y ↦ ‖Complex.exp (f y)‖)
  rwa [hnum, hden] at hbound

/-- Sparse-field phase-coherence lower bound on `ι → Bool`: if `0 < p ≤ q`, `p + q = 1`,
`p * Fintype.card ι ≤ exp (-6 * L)`, and `f` is `L`-Lipschitz, then
`(1 / 5) * ∫ ‖exp (f x)‖ ∂μ ≤ ‖∫ exp (f x) ∂μ‖`. -/
theorem one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_of_mul_le {ι : Type*} [Fintype ι]
    {L p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    {f : (ι → Bool) → ℂ} (hf : IsHammingLipschitz L f)
    (hp_mul : p * (Fintype.card ι : ℝ) ≤ Real.exp (-6 * L)) :
    (1 / 5 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum)‖ := by
  let pI : unitInterval := probParam hp hpq hsum
  let μ := bernoulliHomMeasure ι pI
  rcases eq_or_ne (Fintype.card ι) 0 with hcard0 | hcard_ne
  · have hsub : ∀ x y : ι → Bool, x = y := by
      intro x y
      ext i
      have hi := (Fintype.equivFin ι i).isLt
      omega
    have hconst : (fun x : ι → Bool ↦ Complex.exp (f x)) =
        fun _ ↦ Complex.exp (f (fun _ ↦ false)) := funext fun x ↦ by rw [hsub x _]
    have hconst_norm : (fun x : ι → Bool ↦ ‖Complex.exp (f x)‖) =
        fun _ ↦ ‖Complex.exp (f (fun _ ↦ false))‖ := funext fun x ↦ by rw [hsub x _]
    rw [hconst, hconst_norm, integral_const, integral_const, probReal_univ, one_smul, one_smul]
    linarith [norm_nonneg (Complex.exp (f (fun _ ↦ false)))]
  · have hcard_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard_ne)
    rcases hf.nonneg.eq_or_lt with hL0 | hL_pos
    · have hconst_f : ∀ x : ι → Bool, f x = f (fun _ ↦ false) := by
        intro x
        have hnorm := hf.norm_sub_le x (fun _ ↦ false)
        rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
        exact hnorm
      have hconst : (fun x : ι → Bool ↦ Complex.exp (f x)) =
          fun _ ↦ Complex.exp (f (fun _ ↦ false)) :=
        funext fun x ↦ congrArg Complex.exp (hconst_f x)
      have hconst_norm : (fun x : ι → Bool ↦ ‖Complex.exp (f x)‖) =
          fun _ ↦ ‖Complex.exp (f (fun _ ↦ false))‖ :=
        funext fun x ↦ congrArg (fun z ↦ ‖Complex.exp z‖) (hconst_f x)
      rw [hconst, hconst_norm, integral_const, integral_const, probReal_univ, one_smul, one_smul]
      linarith [norm_nonneg (Complex.exp (f (fun _ ↦ false)))]
    · let α : ℝ := p * (Fintype.card ι : ℝ)
      have hα_pos : 0 < α := mul_pos hp hcard_pos
      have hpα : p = α / (Fintype.card ι : ℝ) := by
        dsimp only [α]
        exact (mul_div_cancel_right₀ p hcard_pos.ne').symm
      have hα_lt_invL : α < L⁻¹ := by
        have hexp_ge : 6 * L + 1 ≤ Real.exp (6 * L) := Real.add_one_le_exp (6 * L)
        have hL_lt_exp : L < Real.exp (6 * L) := by linarith
        have hexp_inv_lt : Real.exp (-6 * L) < L⁻¹ := by
          have hneg : (-6 * L : ℝ) = -(6 * L) := by ring
          rw [hneg, Real.exp_neg]
          exact inv_strictAnti₀ hL_pos hL_lt_exp
        exact hp_mul.trans_lt hexp_inv_lt
      refine phase_lower_bound_of_tail_mgf pI hf (B := 283 / 1476) ?_ ?_
      · intro g h hg_lip hh_lip hg_mean hh_mean
        let h₁ : (ι → Bool) → ℝ := fun x ↦ L⁻¹ * h x
        let h₂ : (ι → Bool) → ℝ := fun x ↦ -(L⁻¹ * h x)
        have hh₁_lip : IsHammingLipschitz 1 h₁ := by
          have hscaled := hh_lip.const_mul_real L⁻¹
          simpa only [abs_of_pos (inv_pos.mpr hL_pos), inv_mul_cancel₀ hL_pos.ne'] using hscaled
        have hh₂_lip : IsHammingLipschitz 1 h₂ := hh₁_lip.neg
        have hh₁_mean : ∫ x, h₁ x ∂μ = 0 := by
          dsimp only [h₁]
          rw [integral_const_mul, hh_mean, mul_zero]
        have hh₂_mean : ∫ x, h₂ x ∂μ = 0 := by
          dsimp only [h₂]
          rw [integral_neg, hh₁_mean, neg_zero]
        have htail_exp : Real.exp (L⁻¹ * (1 + Real.log (α / L⁻¹))) ≤ Real.exp (-5) := by
          refine Real.exp_le_exp.mpr ?_
          have hαL_pos : 0 < α * L := mul_pos hα_pos hL_pos
          have hαL_le : α * L ≤ Real.exp (-6 * L) * L :=
            mul_le_mul_of_nonneg_right hp_mul hL_pos.le
          have hlog_le : Real.log (α / L⁻¹) ≤ -6 * L + Real.log L := by
            rw [div_inv_eq_mul]
            calc Real.log (α * L)
                ≤ Real.log (Real.exp (-6 * L) * L) := Real.log_le_log hαL_pos hαL_le
              _ = -6 * L + Real.log L := by
                  rw [Real.log_mul (Real.exp_pos _).ne' hL_pos.ne', Real.log_exp]
          have hlogL : 1 + Real.log L ≤ L := by
            linarith [Real.log_le_sub_one_of_pos hL_pos]
          calc L⁻¹ * (1 + Real.log (α / L⁻¹))
              ≤ L⁻¹ * (1 + (-6 * L + Real.log L)) :=
                mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hL_pos).le
            _ = -6 + L⁻¹ * (1 + Real.log L) := by
                field_simp [hL_pos.ne']
                ring
            _ ≤ -6 + L⁻¹ * L := by
                linarith [mul_le_mul_of_nonneg_left hlogL (inv_pos.mpr hL_pos).le]
            _ = -5 := by
                rw [inv_mul_cancel₀ hL_pos.ne']
                norm_num
        have htail₁ : μ.real {x | L⁻¹ < h₁ x} ≤ Real.exp (-5) :=
          (measureReal_gt_le_exp_mul_one_add_log hp hpq hsum hh₁_lip hh₁_mean hpα
            hα_lt_invL).trans htail_exp
        have htail₂ : μ.real {x | L⁻¹ < h₂ x} ≤ Real.exp (-5) :=
          (measureReal_gt_le_exp_mul_one_add_log hp hpq hsum hh₂_lip hh₂_mean hpα
            hα_lt_invL).trans htail_exp
        have hprob_tail : μ.real {x | 1 < |h x|} ≤ 2 * Real.exp (-5) := by
          have hsplit := measureReal_one_lt_abs_le pI (h := h) hL_pos
          have h1 : μ.real {x | L⁻¹ < L⁻¹ * h x} ≤ Real.exp (-5) := htail₁
          have h2 : μ.real {x | L⁻¹ < -(L⁻¹ * h x)} ≤ Real.exp (-5) := htail₂
          linarith
        have h2g_lip : IsHammingLipschitz (2 * L) (fun x ↦ 2 * g x) := by
          simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hg_lip.const_mul_real 2
        have h2g_mean : ∫ x, 2 * g x ∂μ = 0 := by
          rw [integral_const_mul, hg_mean, mul_zero]
        have hmgf : ∫ x, Real.exp (2 * g x) ∂μ ≤ Real.exp 1 := by
          have hsp := integral_exp_le_exp_mul_exp hp hpq hsum h2g_lip h2g_mean hpα
          have hexp_le : α * Real.exp (2 * L) ≤ 1 := by
            calc α * Real.exp (2 * L)
                ≤ Real.exp (-6 * L) * Real.exp (2 * L) :=
                  mul_le_mul_of_nonneg_right hp_mul (Real.exp_pos _).le
              _ = Real.exp (-4 * L) := by
                  rw [← Real.exp_add]
                  congr 1
                  ring
              _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
              _ = 1 := Real.exp_zero
          exact hsp.trans (Real.exp_le_exp.mpr hexp_le)
        have hsqrt_tail : Real.sqrt (μ.real {x | 1 < |h x|}) ≤ Real.sqrt 2 * Real.exp (-5 / 2) := by
          calc Real.sqrt (μ.real {x | 1 < |h x|})
              ≤ Real.sqrt (2 * Real.exp (-5)) := Real.sqrt_le_sqrt hprob_tail
            _ = Real.sqrt 2 * Real.sqrt (Real.exp (-5)) := Real.sqrt_mul (by norm_num) _
            _ = Real.sqrt 2 * Real.exp (-5 / 2) := by
                congr 1
                have hsq : Real.exp (-5) = Real.exp (-5 / 2) ^ 2 := by
                  rw [sq, ← Real.exp_add]
                  norm_num
                rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
        have hsqrt_mgf : Real.sqrt (∫ x, Real.exp (2 * g x) ∂μ) ≤ Real.exp (1 / 2) := by
          calc Real.sqrt (∫ x, Real.exp (2 * g x) ∂μ)
              ≤ Real.sqrt (Real.exp 1) := Real.sqrt_le_sqrt hmgf
            _ = Real.exp (1 / 2) := by
                have hsq : Real.exp (1 : ℝ) = Real.exp (1 / 2) ^ 2 := by
                  rw [sq, ← Real.exp_add]
                  norm_num
                rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
        calc Real.sqrt (μ.real {x | 1 < |h x|}) * Real.sqrt (∫ x, Real.exp (2 * g x) ∂μ)
            ≤ (Real.sqrt 2 * Real.exp (-5 / 2)) * Real.exp (1 / 2) :=
              mul_le_mul hsqrt_tail hsqrt_mgf (Real.sqrt_nonneg _) (by positivity)
          _ = Real.sqrt 2 * Real.exp (-2) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2
              norm_num
          _ ≤ (1415 / 1000 : ℝ) * (100 / 738 : ℝ) :=
              mul_le_mul sqrt_two_lt.le exp_neg_two_lt.le (Real.exp_pos _).le (by norm_num)
          _ = 283 / 1476 := by norm_num
      · have hcos : (1 / 2 : ℝ) ≤ Real.cos 1 := by
          have h := Real.one_sub_sq_div_two_le_cos (x := (1 : ℝ))
          linarith
        nlinarith

/-- Sparse-field phase-coherence lower bound on `ι → Bool` when
`p = exp (-6 * L) / Fintype.card ι`. -/
theorem one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp {ι : Type*} [Fintype ι]
    {L p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    {f : (ι → Bool) → ℂ} (hf : IsHammingLipschitz L f)
    (hp_eq : p = Real.exp (-6 * L) / (Fintype.card ι : ℝ)) :
    (1 / 5 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum)‖ := by
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hp_eq
    linarith
  have hp_mul : p * (Fintype.card ι : ℝ) ≤ Real.exp (-6 * L) := by
    rw [hp_eq, div_mul_cancel₀ _ hcard_ne]
  exact one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_of_mul_le hp hpq hsum hf hp_mul

/-- Sparse-field phase-coherence lower bound on `Fin n → Bool` when `p = exp (-6 * L) / n`. -/
theorem one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_fin {n : ℕ} {L p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    {f : (Fin n → Bool) → ℂ} (hf : IsHammingLipschitz L f)
    (hp_eq : p = Real.exp (-6 * L) / (n : ℝ)) :
    (1 / 5 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum)‖ := by
  simpa only [Fintype.card_fin] using
    one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp hp hpq hsum hf
      (by simpa only [Fintype.card_fin] using hp_eq)

/-- Sparse-field phase-coherence lower bound on `Fin n → Bool` under the relaxed inequality
`p * n ≤ exp (-6 * L)`. -/
theorem one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_of_mul_le_fin {n : ℕ} {L p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    {f : (Fin n → Bool) → ℂ} (hf : IsHammingLipschitz L f)
    (hp_mul : p * (n : ℝ) ≤ Real.exp (-6 * L)) :
    (1 / 5 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum)‖ := by
  simpa only [Fintype.card_fin] using
    one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_of_mul_le hp hpq hsum hf
      (by simpa only [Fintype.card_fin] using hp_mul)

end TheoremThreeOne

end Papers.arxiv_2608_03687
