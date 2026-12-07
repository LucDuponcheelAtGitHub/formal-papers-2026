module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "TV between Bernoulli
   products, up to constants", arXiv:2609.19222, https://arxiv.org/abs/2609.19222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19222.Defs
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lower Bound on Total Variation Between Mirror-Pair Bernoulli Products

This module formalizes Section 3 of Gleb Smirnov,
*TV between Bernoulli products, up to constants* (`arXiv:2609.19222v2`), establishing the
matching lower bound
$$d_{\mathrm{TV}}(R^+(\alpha), R^-(\alpha))
  \ge c \min\Bigl\{1, \sqrt{\sum_{i=1}^m \alpha_i^2}\Bigr\}$$
for mirror-pair product Bernoulli measures
$R^\pm(\alpha) = \bigotimes_{i=1}^m \mathrm{Ber}((1 \pm \alpha_i)/2)$
with explicit constant $c = 1/20$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_19222.phaseTestFun`: the oscillatory phase test function
  $f_t(x) = \exp(i t \sum_{i=1}^m \alpha_i (2x_i - 1))$ on $\{0, 1\}^m$.
* `Papers.arxiv_2609_19222.phaseCharacteristic`: the product characteristic value
  $\zeta(\alpha, t) = \prod_{i=1}^m (\cos(t\alpha_i) + i\alpha_i\sin(t\alpha_i))$.
* `Papers.arxiv_2609_19222.sum_phaseTestFun_mul_mirrorBernoulliPlus`,
  `Papers.arxiv_2609_19222.sum_phaseTestFun_mul_mirrorBernoulliMinus`: exact product
  characteristic identities under $R^+(\alpha)$ and $R^-(\alpha)$.
* `Papers.arxiv_2609_19222.abs_im_phaseCharacteristic_le_probTvDist`: imaginary-part
  total-variation lower bound
  $|\Im \zeta(\alpha, t)| \le d_{\mathrm{TV}}(R^+(\alpha), R^-(\alpha))$.
* `Papers.arxiv_2609_19222.one_twentieth_min_one_sqrt_le_probTvDist_mirrorBernoulli`,
  `Papers.arxiv_2609_19222.dephasing_lower_bound`: Theorem 2 with
  explicit constant $c = 1/20$.

## Source correspondence

* `main.tex` (`arXiv:2609.19222v2`):
  Section 3, equation (3.1), and Theorem 2.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval BigOperators ComplexConjugate

namespace Papers.arxiv_2609_19222

/-! ### Oscillatory phase test function and characteristic product -/

/-- The oscillatory phase test function $f_t(x) = \exp\bigl(i t \sum_{i=1}^m \alpha_i z_i\bigr)$
on $\{0, 1\}^m$, where $z_i = 2x_i - 1 \in \{-1, 1\}$. -/
noncomputable def phaseTestFun {m : ℕ} (α : Fin m → ℝ) (t : ℝ) (x : Fin m → Bool) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * ∑ i : Fin m, (α i : ℂ) * (if x i then 1 else -1))

/-- Definitional formula for `phaseTestFun`. -/
theorem phaseTestFun_def {m : ℕ} (α : Fin m → ℝ) (t : ℝ) (x : Fin m → Bool) :
    phaseTestFun α t x =
      Complex.exp (Complex.I * (t : ℂ) * ∑ i : Fin m, (α i : ℂ) * (if x i then 1 else -1)) := by
  unfold phaseTestFun
  rfl

/-- The phase test function takes values on the unit circle: $\|f_t(x)\| = 1$. -/
@[simp]
theorem norm_phaseTestFun {m : ℕ} (α : Fin m → ℝ) (t : ℝ) (x : Fin m → Bool) :
    ‖phaseTestFun α t x‖ = 1 := by
  rw [phaseTestFun_def]
  have hsum :
      (∑ i : Fin m, (α i : ℂ) * (if x i then 1 else -1)) =
        ((∑ i : Fin m, α i * (if x i then (1 : ℝ) else -1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases x i <;> simp
  have harg :
      Complex.I * (t : ℂ) * ∑ i : Fin m, (α i : ℂ) * (if x i then 1 else -1) =
        ((t * ∑ i : Fin m, α i * (if x i then (1 : ℝ) else -1) : ℝ) : ℂ) * Complex.I := by
    rw [hsum]
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phaseTestFun_neg_neg {m : ℕ} (α : Fin m → ℝ) (t : ℝ) (x : Fin m → Bool) :
    phaseTestFun (fun i ↦ -α i) (-t) x = phaseTestFun α t x := by
  rw [phaseTestFun_def, phaseTestFun_def]
  congr 1
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- The product characteristic value
$\zeta(\alpha, t) = \prod_{i=1}^m \bigl(\cos(t\alpha_i) + i\alpha_i\sin(t\alpha_i)\bigr)$. -/
noncomputable def phaseCharacteristic {m : ℕ} (α : Fin m → ℝ) (t : ℝ) : ℂ :=
  ∏ i : Fin m,
    ((Real.cos (t * α i) : ℂ) + Complex.I * ((α i * Real.sin (t * α i) : ℝ) : ℂ))

/-- Definitional formula for `phaseCharacteristic`. -/
theorem phaseCharacteristic_def {m : ℕ} (α : Fin m → ℝ) (t : ℝ) :
    phaseCharacteristic α t =
      ∏ i : Fin m,
        ((Real.cos (t * α i) : ℂ) + Complex.I * ((α i * Real.sin (t * α i) : ℝ) : ℂ)) := by
  unfold phaseCharacteristic
  rfl

private theorem phaseCharacteristic_neg_neg {m : ℕ} (α : Fin m → ℝ) (t : ℝ) :
    phaseCharacteristic (fun i ↦ -α i) (-t) = starRingEnd ℂ (phaseCharacteristic α t) := by
  rw [phaseCharacteristic_def, phaseCharacteristic_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmul : -t * -α i = t * α i := by ring
  rw [hmul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem single_coord_phase_expectation (a t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ) * (a : ℂ) * 1) * (((1 + a) / 2 : ℝ) : ℂ) +
      Complex.exp (Complex.I * (t : ℂ) * (a : ℂ) * -1) * (((1 - a) / 2 : ℝ) : ℂ) =
      (Real.cos (t * a) : ℂ) + Complex.I * ((a * Real.sin (t * a) : ℝ) : ℂ) := by
  have h1 : Complex.I * (t : ℂ) * (a : ℂ) * 1 = ((t * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : Complex.I * (t : ℂ) * (a : ℂ) * -1 = ((-(t * a) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  apply Complex.ext <;> simp <;> ring

private theorem sum_phaseTestFun_mul_bernoulliProdMeasure {m : ℕ} (α : Fin m → ℝ)
    (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    ∑ x : Fin m → Bool,
        phaseTestFun α t x *
          ((bernoulliProdMeasure fun i ↦ mirrorBiasUnitInterval (α i) (hα i)).real {x} : ℂ) =
      phaseCharacteristic α t := by
  let g : Fin m → Bool → ℂ := fun i b ↦
    Complex.exp (Complex.I * (t : ℂ) * (α i : ℂ) * (if b then 1 else -1)) *
      (((if b then (1 + α i) / 2 else (1 - α i) / 2 : ℝ) : ℂ))
  have hterm (x : Fin m → Bool) :
      phaseTestFun α t x *
          ((bernoulliProdMeasure fun i ↦ mirrorBiasUnitInterval (α i) (hα i)).real {x} : ℂ) =
        ∏ i : Fin m, g i (x i) := by
    rw [phaseTestFun_def, bernoulliProdMeasure_real_singleton, Complex.ofReal_prod,
      Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    have hexp :
        Complex.I * (t : ℂ) * ((α i : ℂ) * (if x i then 1 else -1)) =
          Complex.I * (t : ℂ) * (α i : ℂ) * (if x i then 1 else -1) := by ring
    rw [hexp]
    cases x i
    · simp; ring
    · simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum g, phaseCharacteristic_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simpa [g] using single_coord_phase_expectation (α i) t

/-- Exact product identity $\sum_{x \in \{0, 1\}^m} f_t(x) R^+(\alpha)(x) = \zeta(\alpha, t)$
under the positive mirror-pair product Bernoulli measure. -/
theorem sum_phaseTestFun_mul_mirrorBernoulliPlus {m : ℕ} (α : Fin m → ℝ)
    (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    ∑ x : Fin m → Bool, phaseTestFun α t x * ((mirrorBernoulliPlus α hα).real {x} : ℂ) =
      phaseCharacteristic α t := by
  rw [mirrorBernoulliPlus_def]
  exact sum_phaseTestFun_mul_bernoulliProdMeasure α hα t

/-- Exact product identity
$\sum_{x \in \{0, 1\}^m} f_t(x) R^-(\alpha)(x) = \overline{\zeta(\alpha, t)}$
under the negative mirror-pair product Bernoulli measure. -/
theorem sum_phaseTestFun_mul_mirrorBernoulliMinus {m : ℕ} (α : Fin m → ℝ)
    (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    ∑ x : Fin m → Bool, phaseTestFun α t x * ((mirrorBernoulliMinus α hα).real {x} : ℂ) =
      starRingEnd ℂ (phaseCharacteristic α t) := by
  rw [mirrorBernoulliMinus_def]
  have hα' : ∀ i : Fin m, -α i ∈ Icc (-1 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hα i).2], by linarith [(hα i).1]⟩
  have h := sum_phaseTestFun_mul_bernoulliProdMeasure (fun i ↦ -α i) hα' (-t)
  simpa only [phaseTestFun_neg_neg, phaseCharacteristic_neg_neg] using h

/-! ### Imaginary-part total variation lower bound -/

/-- Equation (3.1): the imaginary part of $\zeta(\alpha, t)$ is bounded in
absolute value by $d_{\mathrm{TV}}(R^+(\alpha), R^-(\alpha))$. -/
theorem abs_im_phaseCharacteristic_le_probTvDist {m : ℕ} (α : Fin m → ℝ)
    (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    |(phaseCharacteristic α t).im| ≤
      probTvDist (mirrorBernoulliPlus α hα) (mirrorBernoulliMinus α hα) := by
  set ζ : ℂ := phaseCharacteristic α t
  have hsub_conj : ζ - starRingEnd ℂ ζ = (2 : ℂ) * (ζ.im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp; ring
  have hnorm_im : ‖ζ - starRingEnd ℂ ζ‖ = 2 * |ζ.im| := by
    rw [hsub_conj, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hdiff :
      ζ - starRingEnd ℂ ζ =
        ∑ x : Fin m → Bool,
          phaseTestFun α t x *
            (((mirrorBernoulliPlus α hα).real {x} -
              (mirrorBernoulliMinus α hα).real {x} : ℝ) : ℂ) := by
    calc ζ - starRingEnd ℂ ζ
        = phaseCharacteristic α t - starRingEnd ℂ (phaseCharacteristic α t) := rfl
      _ = (∑ x : Fin m → Bool, phaseTestFun α t x * ((mirrorBernoulliPlus α hα).real {x} : ℂ)) -
            (∑ x : Fin m → Bool,
              phaseTestFun α t x * ((mirrorBernoulliMinus α hα).real {x} : ℂ)) := by
          rw [sum_phaseTestFun_mul_mirrorBernoulliPlus, sum_phaseTestFun_mul_mirrorBernoulliMinus]
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          push_cast
          ring
  have hsum_le :
      ‖ζ - starRingEnd ℂ ζ‖ ≤
        ∑ x : Fin m → Bool,
          |(mirrorBernoulliPlus α hα).real {x} - (mirrorBernoulliMinus α hα).real {x}| := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [norm_mul, norm_phaseTestFun, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [InformationTheory.probTvDist_eq_half_sum_abs]
  linarith

/-! ### Elementary trigonometric and complex logarithm remainder bounds -/

private theorem abs_tan_sub_le_cube {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.tan u - u| ≤ |u| ^ 3 := by
  wlog hu0 : 0 ≤ u generalizing u
  · push Not at hu0
    have hneg : |-u| ≤ 1 / 2 := by rwa [abs_neg]
    have ih := this hneg (by linarith)
    rw [abs_neg, Real.tan_neg] at ih
    rwa [show -Real.tan u - -u = -(Real.tan u - u) by ring, abs_neg] at ih
  rw [abs_of_nonneg hu0] at hu ⊢
  have hu_lt_pi2 : u < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hcos_lb : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
  have hcos_pos : 0 < Real.cos u := by nlinarith
  have htan_ge : u ≤ Real.tan u := Real.le_tan hu0 hu_lt_pi2
  rw [abs_of_nonneg (sub_nonneg.mpr htan_ge), Real.tan_eq_sin_div_cos, sub_le_iff_le_add,
    div_le_iff₀ hcos_pos]
  have hsin_le : Real.sin u ≤ u := Real.sin_le hu0
  have h1 : (u + u ^ 3) * (1 - u ^ 2 / 2) ≤ (u + u ^ 3) * Real.cos u :=
    mul_le_mul_of_nonneg_left hcos_lb (by positivity)
  have h2 : u ≤ (u + u ^ 3) * (1 - u ^ 2 / 2) := by
    have hrem : 0 ≤ 1 - u - u ^ 2 := by nlinarith
    have : 0 ≤ u ^ 3 * (1 - u - u ^ 2) := mul_nonneg (pow_nonneg hu0 3) hrem
    nlinarith
  linarith

private theorem abs_arctan_sub_le_cube {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.arctan y - y| ≤ |y| ^ 3 := by
  wlog hy0 : 0 ≤ y generalizing y
  · push Not at hy0
    have hneg : |-y| ≤ 1 / 2 := by rwa [abs_neg]
    have ih := this hneg (by linarith)
    rw [abs_neg, Real.arctan_neg] at ih
    rwa [show -Real.arctan y - -y = -(Real.arctan y - y) by ring, abs_neg] at ih
  rw [abs_of_nonneg hy0] at hy ⊢
  have hub : Real.arctan y ≤ y := Real.arctan_le_self hy0
  have hy3_le_y2 : y ^ 3 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
  have hy3_le_y : y ^ 3 ≤ y := by nlinarith [sq_nonneg y]
  set θ : ℝ := y - y ^ 3
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
  have hθ_le : θ ≤ 1 / 2 := by dsimp only [θ]; nlinarith [pow_nonneg hy0 3]
  have hθ_lt_pi2 : θ < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hθ_gt_neg_pi2 : -(Real.pi / 2) < θ := by linarith [Real.two_le_pi]
  have hcos_lb : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hcos_pos : 0 < Real.cos θ := by nlinarith
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ0
  have htan_le : Real.tan θ ≤ y := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
    have hθsq : θ ^ 2 ≤ y ^ 2 := by
      have : θ ≤ y := by dsimp only [θ]; nlinarith [pow_nonneg hy0 3]
      nlinarith
    have h1 : y * (1 - y ^ 2 / 2) ≤ y * Real.cos θ :=
      mul_le_mul_of_nonneg_left (by linarith) hy0
    have h2 : θ ≤ y * (1 - y ^ 2 / 2) := by
      dsimp only [θ]
      nlinarith [pow_nonneg hy0 3]
    linarith
  have hlb : θ ≤ Real.arctan y := by
    have h1 := Real.arctan_mono htan_le
    rwa [Real.arctan_tan hθ_gt_neg_pi2 hθ_lt_pi2] at h1
  rw [abs_le]
  constructor
  · dsimp only [θ] at hlb
    linarith
  · nlinarith [pow_nonneg hy0 3]

private theorem log_factor_bounds {α u : ℝ} (hα : |α| ≤ 1) (hu : |u| ≤ 1 / 10) :
    let w : ℂ := (Real.cos u : ℂ) + Complex.I * ((α * Real.sin u : ℝ) : ℂ)
    0 < w.re ∧
      -(u ^ 2) ≤ (Complex.log w).re ∧ (Complex.log w).re ≤ 0 ∧
      |(Complex.log w).im - u * α| ≤ 9 * |u| ^ 3 * |α| := by
  intro w
  have husq : u ^ 2 ≤ 1 / 100 := by
    have : |u| ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at this
    linarith
  have hw_re : w.re = Real.cos u := by
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hw_im : w.im = α * Real.sin u := by
    simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  have hcos_lb : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
  have hw_re_pos : 0 < w.re := by linarith
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re_pos
  have hnorm_sq : ‖w‖ ^ 2 = Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw_re, hw_im]
    ring
  have hαsq : α ^ 2 ≤ 1 := by
    have : |α| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hα 2
    rw [sq_abs] at this
    linarith
  have hnorm_le_one : ‖w‖ ≤ 1 := by
    have hsq1 : ‖w‖ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.sin u)]
    nlinarith [norm_nonneg w]
  have hlog_re_ub : (Complex.log w).re ≤ 0 := by
    rw [Complex.log_re]
    exact Real.log_nonpos (norm_nonneg w) hnorm_le_one
  have hlog_re_lb : -(u ^ 2) ≤ (Complex.log w).re := by
    rw [Complex.log_re, Real.le_log_iff_exp_le (norm_pos_iff.mpr hw_ne)]
    have hexp_sq : Real.exp (-(u ^ 2)) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : Real.exp ((2 : ℕ) * -(u ^ 2)) * Real.exp (2 * u ^ 2) = 1 := by
        rw [← Real.exp_add]
        have : ((2 : ℕ) : ℝ) * -(u ^ 2) + 2 * u ^ 2 = 0 := by push_cast; ring
        rw [this, Real.exp_zero]
      have h2 : 1 + 2 * u ^ 2 ≤ Real.exp (2 * u ^ 2) := by
        linarith [Real.add_one_le_exp (2 * u ^ 2)]
      have hsin_sq : Real.sin u ^ 2 ≤ u ^ 2 := Real.sin_sq_le_sq
      have hw_lb : 1 - u ^ 2 ≤ ‖w‖ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg α, sq_nonneg (Real.sin u)]
      have hexp_pos : 0 < Real.exp ((2 : ℕ) * -(u ^ 2)) := Real.exp_pos _
      nlinarith
    nlinarith [Real.exp_pos (-(u ^ 2)), norm_nonneg w]
  have harg_eq : Complex.arg w = Real.arctan (α * Real.tan u) := by
    have hcos_arg_pos : 0 < Real.cos (Complex.arg w) := by
      rw [Complex.cos_arg hw_ne]
      exact div_pos hw_re_pos (norm_pos_iff.mpr hw_ne)
    have harg_gt : -(Real.pi / 2) < Complex.arg w := by
      by_contra hle
      push Not at hle
      have h1 : Real.pi / 2 ≤ -Complex.arg w := by linarith
      have h2 : -Complex.arg w ≤ Real.pi + Real.pi / 2 := by
        linarith [(Complex.arg_mem_Ioc w).1, Real.pi_pos]
      have hcos_np : Real.cos (Complex.arg w) ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le h1 h2
      linarith
    have harg_lt : Complex.arg w < Real.pi / 2 := by
      by_contra hle
      push Not at hle
      have h2 : Complex.arg w ≤ Real.pi + Real.pi / 2 := by
        linarith [(Complex.arg_mem_Ioc w).2, Real.pi_pos]
      have hcos_np : Real.cos (Complex.arg w) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hle h2
      linarith
    refine (Real.arctan_eq_of_tan_eq ?_ ⟨harg_gt, harg_lt⟩).symm
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hw_ne,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hw_ne), hw_im, hw_re,
      Real.tan_eq_sin_div_cos, mul_div_assoc]
  have htan_sub : |Real.tan u - u| ≤ |u| ^ 3 :=
    abs_tan_sub_le_cube (hu.trans (by norm_num))
  have htan_abs : |Real.tan u| ≤ 2 * |u| := by
    have htri : |Real.tan u| ≤ |Real.tan u - u| + |u| := by
      simpa using abs_add_le (Real.tan u - u) u
    have hcube : |u| ^ 3 ≤ |u| := by
      have : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
      nlinarith [abs_nonneg u]
    linarith
  set y : ℝ := α * Real.tan u
  have hy_abs : |y| ≤ 1 / 2 := by
    dsimp only [y]
    rw [abs_mul]
    nlinarith [abs_nonneg α, abs_nonneg u]
  have harctan_sub : |Real.arctan y - y| ≤ 8 * |u| ^ 3 * |α| := by
    have h1 : |Real.arctan y - y| ≤ |y| ^ 3 := abs_arctan_sub_le_cube hy_abs
    have h2 : |y| ^ 3 ≤ 8 * |u| ^ 3 * |α| := by
      dsimp only [y]
      rw [abs_mul, mul_pow]
      have hα3 : |α| ^ 3 ≤ |α| := by
        have : |α| ^ 2 ≤ 1 := by nlinarith [abs_nonneg α]
        nlinarith [abs_nonneg α]
      have htan3 : |Real.tan u| ^ 3 ≤ 8 * |u| ^ 3 := by
        have hpos1 : 0 ≤ |Real.tan u| := abs_nonneg _
        have hpos2 : 0 ≤ 2 * |u| := by positivity
        calc |Real.tan u| ^ 3 ≤ (2 * |u|) ^ 3 := pow_le_pow_left₀ hpos1 htan_abs 3
          _ = 8 * |u| ^ 3 := by ring
      calc |α| ^ 3 * |Real.tan u| ^ 3
          ≤ |α| * (8 * |u| ^ 3) := mul_le_mul hα3 htan3 (by positivity) (abs_nonneg _)
        _ = 8 * |u| ^ 3 * |α| := by ring
    exact h1.trans h2
  have hy_sub : |y - u * α| ≤ |u| ^ 3 * |α| := by
    have heq : y - u * α = α * (Real.tan u - u) := by dsimp only [y]; ring
    rw [heq, abs_mul]
    nlinarith [abs_nonneg α]
  have him_bound : |(Complex.log w).im - u * α| ≤ 9 * |u| ^ 3 * |α| := by
    rw [Complex.log_im, harg_eq]
    have htri : |Real.arctan y - u * α| ≤ |Real.arctan y - y| + |y - u * α| := by
      simpa using abs_add_le (Real.arctan y - y) (y - u * α)
    linarith
  exact ⟨hw_re_pos, hlog_re_lb, hlog_re_ub, him_bound⟩

/-! ### Explicit constant lower bound and Theorem 2 -/

private theorem one_twentieth_min_one_sqrt_le_im_phaseCharacteristic {m : ℕ} (α : Fin m → ℝ)
    (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) (hs : 0 < Real.sqrt (∑ i : Fin m, α i ^ 2)) :
    (1 / 20 : ℝ) * min 1 (Real.sqrt (∑ i : Fin m, α i ^ 2)) ≤
      (phaseCharacteristic α
        ((1 / 10 : ℝ) *
          min ((Real.sqrt (∑ i : Fin m, α i ^ 2))⁻¹ ^ 2)
            (Real.sqrt (∑ i : Fin m, α i ^ 2))⁻¹)).im := by
  set s2 : ℝ := ∑ i : Fin m, α i ^ 2
  set s : ℝ := Real.sqrt s2
  set t : ℝ := (1 / 10 : ℝ) * min (s⁻¹ ^ 2) s⁻¹
  have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hssq : s ^ 2 = s2 := Real.sq_sqrt hs2_nn
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have ht_pos : 0 < t := by
    dsimp only [t]
    positivity
  have hα_abs_le_one (i : Fin m) : |α i| ≤ 1 := abs_le.mpr (hα i)
  have hα_abs_le_s (i : Fin m) : |α i| ≤ s := by
    have h1 : α i ^ 2 ≤ s2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (α j)) (Finset.mem_univ i)
    rw [← hssq] at h1
    nlinarith [abs_nonneg (α i), sq_abs (α i)]
  have htα_abs (i : Fin m) : |t * α i| ≤ 1 / 10 := by
    rw [abs_mul, abs_of_pos ht_pos]
    rcases le_total s 1 with hs1 | hs1
    · have hmin : min (s⁻¹ ^ 2) s⁻¹ ≤ s⁻¹ := min_le_right _ _
      have ht_le : t ≤ (1 / 10 : ℝ) * s⁻¹ := by dsimp only [t]; nlinarith
      calc t * |α i| ≤ ((1 / 10 : ℝ) * s⁻¹) * s :=
            mul_le_mul ht_le (hα_abs_le_s i) (abs_nonneg _) (by positivity)
        _ = 1 / 10 := by field_simp [hs_ne]
    · have hinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      have hmin : min (s⁻¹ ^ 2) s⁻¹ ≤ 1 := (min_le_right _ _).trans hinv1
      have ht_le : t ≤ 1 / 10 := by dsimp only [t]; nlinarith
      calc t * |α i| ≤ (1 / 10 : ℝ) * 1 :=
            mul_le_mul ht_le (hα_abs_le_one i) (abs_nonneg _) (by positivity)
        _ = 1 / 10 := by ring
  have hts2 : t * s2 = (1 / 10 : ℝ) * min 1 s := by
    rw [← hssq]
    dsimp only [t]
    rcases le_total s 1 with hs1 | hs1
    · have hinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr hs1
      have hmin1 : min (s⁻¹ ^ 2) s⁻¹ = s⁻¹ := min_eq_right (by nlinarith)
      have hmin2 : min 1 s = s := min_eq_right hs1
      rw [hmin1, hmin2]
      field_simp [hs_ne]
    · have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      have hmin1 : min (s⁻¹ ^ 2) s⁻¹ = s⁻¹ ^ 2 := min_eq_left (by nlinarith [inv_nonneg.mpr hs.le])
      have hmin2 : min 1 s = 1 := min_eq_left hs1
      rw [hmin1, hmin2]
      field_simp [hs_ne]
  have ht2s2 : t ^ 2 * s2 ≤ 1 / 100 := by
    have h1 : t ^ 2 * s2 = t * ((1 / 10 : ℝ) * min 1 s) := by
      calc t ^ 2 * s2 = t * (t * s2) := by ring
        _ = t * ((1 / 10 : ℝ) * min 1 s) := by rw [hts2]
    rw [h1]
    rcases le_total s 1 with hs1 | hs1
    · have hmin1 : min (s⁻¹ ^ 2) s⁻¹ ≤ s⁻¹ := min_le_right _ _
      have hmin2 : min 1 s = s := min_eq_right hs1
      rw [hmin2]
      have ht_le : t ≤ (1 / 10 : ℝ) * s⁻¹ := by dsimp only [t]; nlinarith
      calc t * ((1 / 10 : ℝ) * s) ≤ ((1 / 10 : ℝ) * s⁻¹) * ((1 / 10 : ℝ) * s) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = 1 / 100 := by field_simp [hs_ne]; norm_num
    · have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      have hmin1 : min (s⁻¹ ^ 2) s⁻¹ ≤ 1 := (min_le_right _ _).trans hinv
      have hmin2 : min 1 s = 1 := min_eq_left hs1
      rw [hmin2]
      have ht_le : t ≤ 1 / 10 := by dsimp only [t]; nlinarith
      nlinarith
  have hsum4 : ∑ i : Fin m, α i ^ 4 ≤ s2 ^ 2 := by
    calc ∑ i : Fin m, α i ^ 4
        = ∑ i : Fin m, α i ^ 2 * α i ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : Fin m, s2 * α i ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : α i ^ 2 ≤ s2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (α j)) (Finset.mem_univ i)
          exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
      _ = s2 ^ 2 := by
          rw [← Finset.mul_sum]
          dsimp only [s2]
          ring
  let w : Fin m → ℂ := fun i ↦
    (Real.cos (t * α i) : ℂ) + Complex.I * ((α i * Real.sin (t * α i) : ℝ) : ℂ)
  let L : ℂ := ∑ i : Fin m, Complex.log (w i)
  have hL_exp : Complex.exp L = phaseCharacteristic α t := by
    dsimp only [L]
    rw [Complex.exp_sum, phaseCharacteristic_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpos := (log_factor_bounds (hα_abs_le_one i) (htα_abs i)).1
    have hw_ne : w i ≠ 0 := fun h ↦ by
      have hre0 : (w i).re = 0 := by rw [h]; simp
      linarith
    exact Complex.exp_log hw_ne
  have hL_re_lb : -(1 / 100 : ℝ) ≤ L.re := by
    have hsum_re : L.re = ∑ i : Fin m, (Complex.log (w i)).re := by
      dsimp only [L]; simp
    rw [hsum_re]
    have hterm_re (i : Fin m) : -(t ^ 2 * α i ^ 2) ≤ (Complex.log (w i)).re := by
      have h := (log_factor_bounds (hα_abs_le_one i) (htα_abs i)).2.1
      linarith [show (t * α i) ^ 2 = t ^ 2 * α i ^ 2 by ring]
    have hsum_lb : -(t ^ 2 * s2) ≤ ∑ i : Fin m, (Complex.log (w i)).re := by
      calc -(t ^ 2 * s2)
          = ∑ i : Fin m, -(t ^ 2 * α i ^ 2) := by
            dsimp only [s2]; rw [Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ ∑ i : Fin m, (Complex.log (w i)).re := Finset.sum_le_sum fun i _ ↦ hterm_re i
    linarith
  have hL_im_err : |L.im - t * s2| ≤ (9 / 100 : ℝ) * (t * s2) := by
    have hsum_im : L.im = ∑ i : Fin m, (Complex.log (w i)).im := by
      dsimp only [L]; simp
    have hdiff_eq : L.im - t * s2 = ∑ i : Fin m, ((Complex.log (w i)).im - t * α i ^ 2) := by
      rw [hsum_im]
      dsimp only [s2]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hdiff_eq]
    have hterm_im (i : Fin m) : |(Complex.log (w i)).im - t * α i ^ 2| ≤ 9 * t ^ 3 * α i ^ 4 := by
      have h := (log_factor_bounds (hα_abs_le_one i) (htα_abs i)).2.2.2
      have heq1 : (t * α i) * α i = t * α i ^ 2 := by ring
      have heq2 : 9 * |t * α i| ^ 3 * |α i| = 9 * t ^ 3 * α i ^ 4 := by
        rw [abs_mul, abs_of_pos ht_pos, mul_pow]
        have h4 : |α i| ^ 3 * |α i| = α i ^ 4 := by
          calc |α i| ^ 3 * |α i| = (|α i| ^ 2) ^ 2 := by ring
            _ = (α i ^ 2) ^ 2 := by rw [sq_abs]
            _ = α i ^ 4 := by ring
        nlinarith [pow_nonneg ht_pos.le 3]
      rwa [heq1, heq2] at h
    calc |∑ i : Fin m, ((Complex.log (w i)).im - t * α i ^ 2)|
        ≤ ∑ i : Fin m, |(Complex.log (w i)).im - t * α i ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, 9 * t ^ 3 * α i ^ 4 := Finset.sum_le_sum fun i _ ↦ hterm_im i
      _ = 9 * t ^ 3 * ∑ i : Fin m, α i ^ 4 := by rw [← Finset.mul_sum]
      _ ≤ 9 * t ^ 3 * s2 ^ 2 := mul_le_mul_of_nonneg_left hsum4 (by positivity)
      _ = (9 * (t ^ 2 * s2)) * (t * s2) := by ring
      _ ≤ (9 * (1 / 100 : ℝ)) * (t * s2) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg ht_pos.le hs2_nn)
          linarith
      _ = (9 / 100 : ℝ) * (t * s2) := by ring
  have hs2_pos : 0 < s2 := by nlinarith
  have hts2_pos : 0 < t * s2 := mul_pos ht_pos hs2_pos
  have hts2_le : t * s2 ≤ 1 / 10 := by
    rw [hts2]
    nlinarith [min_le_left (1 : ℝ) s]
  have hL_im_lb : (91 / 100 : ℝ) * (t * s2) ≤ L.im := by
    linarith [(abs_le.mp hL_im_err).1]
  have hL_im_ub : L.im ≤ 1 / 5 := by
    have : L.im ≤ (109 / 100 : ℝ) * (t * s2) := by linarith [(abs_le.mp hL_im_err).2]
    linarith
  have hL_im_nn : 0 ≤ L.im := by nlinarith
  have hsin_lb : (4 / 5 : ℝ) * (t * s2) ≤ Real.sin L.im := by
    have h1 := Real.sin_ge_sub_cube hL_im_nn
    have hsq : L.im ^ 2 ≤ 1 / 25 := by nlinarith
    have hcube : L.im ^ 3 ≤ (1 / 25 : ℝ) * L.im := by nlinarith
    nlinarith
  have hexp_lb : (99 / 100 : ℝ) ≤ Real.exp L.re := by
    have h1 := Real.add_one_le_exp L.re
    linarith
  have him_eq : (phaseCharacteristic α t).im = Real.exp L.re * Real.sin L.im := by
    rw [← hL_exp, Complex.exp_im]
  rw [him_eq]
  nlinarith [mul_nonneg ht_pos.le (mul_nonneg ht_pos.le hs2_nn)]

/-- Explicit-constant version of Theorem 2: for every
$\alpha \in [-1, 1]^m$,
$$d_{\mathrm{TV}}(R^+(\alpha), R^-(\alpha))
  \ge \frac{1}{20} \min\Bigl\{1, \sqrt{\sum_{i=1}^m \alpha_i^2}\Bigr\}.$$ -/
theorem one_twentieth_min_one_sqrt_le_probTvDist_mirrorBernoulli {m : ℕ} (α : Fin m → ℝ)
    (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) :
    (1 / 20 : ℝ) * min 1 (Real.sqrt (∑ i : Fin m, α i ^ 2)) ≤
      probTvDist (mirrorBernoulliPlus α hα) (mirrorBernoulliMinus α hα) := by
  set s : ℝ := Real.sqrt (∑ i : Fin m, α i ^ 2)
  rcases le_or_gt s 0 with hs0 | hspos
  · have hs_eq : s = 0 := le_antisymm hs0 (Real.sqrt_nonneg _)
    have hmin_le : min 1 s ≤ 0 := (min_le_right 1 s).trans_eq hs_eq
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hmin_le).trans (probTvDist_nonneg _ _)
  · set t : ℝ := (1 / 10 : ℝ) * min (s⁻¹ ^ 2) s⁻¹
    have h1 := one_twentieth_min_one_sqrt_le_im_phaseCharacteristic α hα hspos
    have h2 : (phaseCharacteristic α t).im ≤ |(phaseCharacteristic α t).im| := le_abs_self _
    have h3 := abs_im_phaseCharacteristic_le_probTvDist α hα t
    exact h1.trans (h2.trans h3)

/-- **Theorem 2** of `arXiv:2609.19222v2`: there exists an absolute
constant $c > 0$ (namely $c = 1/20$) such that for all $m \in \mathbb{N}$ and all
$\alpha \in [-1, 1]^m$,
$$d_{\mathrm{TV}}(R^+(\alpha), R^-(\alpha))
  \ge c \min\Bigl\{1, \sqrt{\sum_{i=1}^m \alpha_i^2}\Bigr\}.$$ -/
theorem dephasing_lower_bound :
    ∃ c > (0 : ℝ), ∀ (m : ℕ) (α : Fin m → ℝ) (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1),
      c * min 1 (Real.sqrt (∑ i : Fin m, α i ^ 2)) ≤
        probTvDist (mirrorBernoulliPlus α hα) (mirrorBernoulliMinus α hα) :=
  ⟨1 / 20, by norm_num, fun _ α hα ↦
    one_twentieth_min_one_sqrt_le_probTvDist_mirrorBernoulli α hα⟩

end Papers.arxiv_2609_19222
