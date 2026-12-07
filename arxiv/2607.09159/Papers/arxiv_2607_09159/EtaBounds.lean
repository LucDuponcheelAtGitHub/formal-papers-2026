module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Barman, Kamalakshya Mahatab,
   "Asymptotic Formula for Multipartitions", arXiv:2607.09159, https://arxiv.org/abs/2607.09159v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.DedekindEta

import PaperLib.NumberTheory.Modular.TruncatedDomain
import PaperLib.NumberTheory.ModularForms.HalfWeightEta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Discriminant
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Dedekind Eta Imaginary-Axis Asymptotics, Minor-Arc Bounds, and Tyler's Gaussian Integral

This module formalizes the analytic Dedekind eta estimates and perturbed Gaussian saddle-point
integral from Section 3 of Jayanta Barman and Kamalakshya Mahatab, *Asymptotic Formula for
Multipartitions* (`arXiv:2607.09159`), proved in Lean with standard axioms:

1. **Imaginary-axis positivity and modular inversion estimate**: for every $y > 0$,
   $\eta(i y)$ is a positive real number, and for $0 < y < \frac{\sqrt{3}}{2}$ there exists
   $v \in (1, 1.01)$ such that
   $$\eta(i y) = y^{-1/2} \exp\!\left(-\frac{\pi}{12 y} - v e^{-2\pi / y}\right).$$
2. **Minor-arc Dedekind eta ratio bounds**: using $\mathrm{SL}_2(\mathbb{Z})$ reduction to the
   standard fundamental domain $\mathcal{D}$ (where $\mathrm{Im}(\gamma \cdot z) \ge \sqrt{3}/2$)
   together with weight-$12$ invariance of $\eta^{24}$, for $0 < y \le \frac{9}{50}$ and
   $\frac{y}{3} \le |x| \le \frac{1}{2}$ we establish the pointwise estimate
   $$\left|\frac{\eta(i y)}{\eta(x + i y)}\right| \le 1.05 \exp\!\left(-\frac{\pi}{120 y}\right)$$
   and integrate its $t$-th power over $\{x \in \mathbb{R} : \frac{y}{3} \le |x| \le \frac{1}{2}\}$
   (both for $y \le \frac{9}{50}$ and for $y \le \frac{1}{1000}$).
3. **Tyler's perturbed Gaussian integral**: for $\vartheta > 38$, $|\rho| < \frac{2}{25}$,
   $\xi \in (-1, 1)$, and any continuous remainder $\theta : [-\frac{1}{3}, \frac{1}{3}] \to
   \mathbb{C}$ satisfying $|\theta(w)| \le 1$ (as well as constant $\theta \in \mathbb{C}$ with
   $|\theta| \le 1$), there exists $\theta' \in \mathbb{C}$ with $|\theta'| \le 1$ such that
   $$\int_{-1/3}^{1/3} e^{2\pi i \rho w}
     \exp\!\left(-\pi \vartheta w^2 (1 + 2 i \xi w + 3 \theta(w) w^2)\right) dw
     = \frac{1}{\sqrt{\vartheta}} \left(1 + \theta' \frac{3.45}{\vartheta}\right).$$

## Main declarations

* `Papers.arxiv_2607_09159.eta_mul_I_im`: `(ModularForm.eta (Complex.I * y)).im = 0` for `0 < y`.
* `Papers.arxiv_2607_09159.eta_mul_I_re_pos`: `0 < (ModularForm.eta (Complex.I * y)).re` for
  `0 < y`.
* `Papers.arxiv_2607_09159.eta_mul_I_eq_ofReal`: real-valuedness of `η(i y)` on the positive
  imaginary axis.
* `Papers.arxiv_2607_09159.exists_eta_imag_small`: small-`y` modular inversion representation of
  `η(i y)` with $1 < v < 1.01$ for $0 < y < \sqrt{3} / 2$.
* `Papers.arxiv_2607_09159.norm_eta_imag_div_eta_le_of_le_nine_fiftieths`: pointwise minor-arc
  bound on `‖η(i y) / η(x + i y)‖` for `0 < y ≤ 9 / 50` and `y / 3 ≤ |x| ≤ 1 / 2`.
* `Papers.arxiv_2607_09159.integral_minorArc_eta_ratio_le_of_le_nine_fiftieths`,
  `Papers.arxiv_2607_09159.integral_minorArc_eta_ratio_le`: integrated minor-arc bounds on
  `‖(η(x + i y)^t)⁻¹ / (η(i y)^t)⁻¹‖` for `y ≤ 9 / 50` and `y ≤ 1 / 1000`.
* `Papers.arxiv_2607_09159.integral_tyler_gaussian`,
  `Papers.arxiv_2607_09159.integral_tyler_gaussian_const`: Tyler's Gaussian integral asymptotic
  with explicit error constant `3.45` for varying and constant `θ`.

## Source correspondence

Corresponds to `VERSION-4.tex` (`arXiv:2607.09159`, Section 3,
lines 264–322):

* Lemma 3.1: `eta_mul_I_im`, `eta_mul_I_re_pos`, `eta_mul_I_eq_ofReal`,
  `exists_eta_imag_small`.
* Lemma 3.2: `norm_eta_imag_div_eta_le_of_le_nine_fiftieths`,
  `integral_minorArc_eta_ratio_le_of_le_nine_fiftieths`, `integral_minorArc_eta_ratio_le`.
* Lemma 3.3: `integral_tyler_gaussian`, `integral_tyler_gaussian_const`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped ModularForm MatrixGroups Real Topology

namespace Papers.arxiv_2607_09159

/-! ### 1. Imaginary-Axis Positivity and Small-`y` Eta Representation -/

private lemma summable_neg_pow_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ -(q ^ (n + 1)) := by
  have hs : Summable fun n : ℕ ↦ q ^ n * q :=
    (summable_geometric_of_lt_one hq0 hq1).mul_right q
  exact (hs.congr fun n ↦ (pow_succ q n).symm).neg

private lemma summable_log_one_sub_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ Real.log (1 - q ^ (n + 1)) := by
  simpa only [sub_eq_add_neg] using
    Real.summable_log_one_add_of_summable (summable_neg_pow_succ hq0 hq1)

private lemma one_sub_pow_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    0 < 1 - q ^ (n + 1) := by
  have hle : q ^ (n + 1) ≤ q :=
    (pow_le_pow_of_le_one hq0 hq1.le (Nat.succ_pos n)).trans_eq (pow_one q)
  linarith

private lemma tprod_one_sub_pow_eq_exp_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∏' n : ℕ, (1 - q ^ (n + 1)) = Real.exp (∑' n : ℕ, Real.log (1 - q ^ (n + 1))) :=
  (Real.rexp_tsum_eq_tprod (one_sub_pow_pos hq0 hq1) (summable_log_one_sub_pow hq0 hq1)).symm

private lemma ofReal_tprod_one_sub_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ((∏' n : ℕ, (1 - q ^ (n + 1)) : ℝ) : ℂ) = ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1)) := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq_norm (1 : ℝ)
  have hmap := (hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  simpa only [Function.comp_def, map_sub, map_one, map_pow, Complex.ofRealHom_eq_coe] using
    hmap.symm

private lemma eta_mul_I_eq_real_euler {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (Complex.I * y) =
      ((Real.exp (-Real.pi * y / 12) *
        ∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * y) ^ (n + 1)) : ℝ) : ℂ) := by
  set q : ℝ := Real.exp (-2 * Real.pi * y)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have harg1 : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)) / 24 =
      ((-Real.pi * y / 12 : ℝ) : ℂ) := by
    calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)) / 24
        = (Real.pi : ℂ) * (Complex.I ^ 2) * (y : ℂ) / 12 := by ring
      _ = ((-Real.pi * y / 12 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have harg2 : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)) =
      ((-2 * Real.pi * y : ℝ) : ℂ) := by
    calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ))
        = 2 * (Real.pi : ℂ) * (Complex.I ^ 2) * (y : ℂ) := by ring
      _ = ((-2 * Real.pi * y : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, harg1, harg2, ← Complex.ofReal_exp,
    ← Complex.ofReal_exp, ← ofReal_tprod_one_sub_pow hq0 hq1, Complex.ofReal_mul]

/-- Along the positive imaginary axis `y > 0`, `ModularForm.eta (Complex.I * y)` has zero
imaginary part. -/
theorem eta_mul_I_im {y : ℝ} (hy : 0 < y) :
    (ModularForm.eta (Complex.I * y)).im = 0 := by
  rw [eta_mul_I_eq_real_euler hy, Complex.ofReal_im]

/-- Along the positive imaginary axis `y > 0`, `ModularForm.eta (Complex.I * y)` has strictly
positive real part. -/
theorem eta_mul_I_re_pos {y : ℝ} (hy : 0 < y) :
    0 < (ModularForm.eta (Complex.I * y)).re := by
  set q : ℝ := Real.exp (-2 * Real.pi * y)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  rw [eta_mul_I_eq_real_euler hy, Complex.ofReal_re, tprod_one_sub_pow_eq_exp_tsum hq0 hq1]
  positivity

/-- Along the positive imaginary axis `y > 0`, `ModularForm.eta (Complex.I * y)` coincides with
the complex coercion of its real part. -/
theorem eta_mul_I_eq_ofReal {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (Complex.I * y) = ((ModularForm.eta (Complex.I * y)).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [eta_mul_I_im hy]

private lemma neg_log_one_sub_gt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u < -Real.log (1 - u) := by
  have h1 : 1 - u < Real.exp (-u) := Real.one_sub_lt_exp_neg hu0.ne'
  have hlog : Real.log (1 - u) < -u :=
    (Real.log_lt_iff_lt_exp (sub_pos.mpr hu1)).mpr h1
  linarith

private lemma neg_log_one_sub_le {u : ℝ} (hu1 : u < 1) :
    -Real.log (1 - u) ≤ u / (1 - u) := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu1
  have hinv : (1 - u)⁻¹ = u / (1 - u) + 1 := by
    field_simp [hpos.ne']
    ring
  have hexp : (1 - u)⁻¹ ≤ Real.exp (u / (1 - u)) := by
    rw [hinv]
    exact Real.add_one_le_exp (u / (1 - u))
  have hlog := (Real.log_le_iff_le_exp (inv_pos.mpr hpos)).mpr hexp
  rwa [Real.log_inv] at hlog

private lemma tsum_neg_log_one_sub_pow_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    q < ∑' n : ℕ, -Real.log (1 - q ^ (n + 1)) ∧
      ∑' n : ℕ, -Real.log (1 - q ^ (n + 1)) ≤ q / (1 - q) ^ 2 := by
  have hs : Summable fun n : ℕ ↦ -Real.log (1 - q ^ (n + 1)) :=
    (summable_log_one_sub_pow hq0.le hq1).neg
  refine ⟨?_, ?_⟩
  · have hnonneg : ∀ n : ℕ, 0 ≤ -Real.log (1 - q ^ (n + 1)) := fun n ↦
      (pow_pos hq0 (n + 1)).le.trans
        (neg_log_one_sub_gt (pow_pos hq0 (n + 1)) (pow_lt_one₀ hq0.le hq1 n.succ_ne_zero)).le
    have h0 : -Real.log (1 - q ^ 1) ≤ ∑' n : ℕ, -Real.log (1 - q ^ (n + 1)) := by
      simpa using hs.sum_le_tsum ({0} : Finset ℕ) fun n _ ↦ hnonneg n
    have hgt : q < -Real.log (1 - q ^ 1) := by
      simpa only [pow_one] using neg_log_one_sub_gt hq0 hq1
    exact hgt.trans_le h0
  · have hmaj_sum : Summable fun n : ℕ ↦ q ^ (n + 1) / (1 - q) := by
      have hg : Summable fun n : ℕ ↦ q ^ n * (q / (1 - q)) :=
        (summable_geometric_of_lt_one hq0.le hq1).mul_right (q / (1 - q))
      exact hg.congr fun n ↦ by rw [pow_succ]; ring
    have hle : ∑' n : ℕ, -Real.log (1 - q ^ (n + 1)) ≤ ∑' n : ℕ, q ^ (n + 1) / (1 - q) := by
      refine hs.tsum_le_tsum (fun n ↦ ?_) hmaj_sum
      have hqn0 : 0 ≤ q ^ (n + 1) := pow_nonneg hq0.le (n + 1)
      have hqn_le : q ^ (n + 1) ≤ q :=
        (pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_pos n)).trans_eq (pow_one q)
      have hqn1 : q ^ (n + 1) < 1 := hqn_le.trans_lt hq1
      calc -Real.log (1 - q ^ (n + 1))
          ≤ q ^ (n + 1) / (1 - q ^ (n + 1)) := neg_log_one_sub_le hqn1
        _ ≤ q ^ (n + 1) / (1 - q) :=
            div_le_div_of_nonneg_left hqn0 (sub_pos.mpr hq1) (by linarith)
    have hval : ∑' n : ℕ, q ^ (n + 1) / (1 - q) = q / (1 - q) ^ 2 := by
      have heq : (fun n : ℕ ↦ q ^ (n + 1) / (1 - q)) =
          fun n : ℕ ↦ q ^ n * (q / (1 - q)) := by
        ext n; rw [pow_succ]; ring
      rw [heq, tsum_mul_right, tsum_geometric_of_lt_one hq0.le hq1]
      field_simp [(sub_pos.mpr hq1).ne']
    exact hle.trans_eq hval

private lemma eta_mul_I_re_inv {y : ℝ} (hy : 0 < y) :
    (ModularForm.eta (Complex.I * y)).re =
      y ^ (-(1 / 2 : ℝ)) * (ModularForm.eta (Complex.I * ((1 / y : ℝ) : ℂ))).re := by
  have hy_inv : 0 < 1 / y := one_div_pos.mpr hy
  have him : 0 < (Complex.I * (y : ℂ)).im := by simp [hy]
  have hsq := TauCeti.ModularForm.eta_neg_one_div_sq him
  have hneg_div : -1 / (Complex.I * (y : ℂ)) = Complex.I * ((1 / y : ℝ) : ℂ) := by
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    push_cast
    field_simp [Complex.I_ne_zero, hyc]
    rw [Complex.I_sq]
  have hmul_I : -Complex.I * (Complex.I * (y : ℂ)) = (y : ℂ) := by
    calc -Complex.I * (Complex.I * (y : ℂ)) = -(Complex.I ^ 2) * (y : ℂ) := by ring
      _ = (y : ℂ) := by rw [Complex.I_sq]; ring
  rw [hneg_div, hmul_I, eta_mul_I_eq_ofReal hy_inv, eta_mul_I_eq_ofReal hy] at hsq
  have hsq_re : ((ModularForm.eta (Complex.I * ((1 / y : ℝ) : ℂ))).re) ^ 2 =
      y * ((ModularForm.eta (Complex.I * (y : ℂ))).re) ^ 2 := by
    exact_mod_cast hsq
  have ha_pos : 0 < (ModularForm.eta (Complex.I * ((1 / y : ℝ) : ℂ))).re :=
    eta_mul_I_re_pos hy_inv
  have hb_pos : 0 < (ModularForm.eta (Complex.I * (y : ℂ))).re := eta_mul_I_re_pos hy
  have hsq' : ((ModularForm.eta (Complex.I * ((1 / y : ℝ) : ℂ))).re) ^ 2 =
      (Real.sqrt y * (ModularForm.eta (Complex.I * (y : ℂ))).re) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hy.le, hsq_re]
  have hab : (ModularForm.eta (Complex.I * ((1 / y : ℝ) : ℂ))).re =
      Real.sqrt y * (ModularForm.eta (Complex.I * (y : ℂ))).re :=
    (sq_eq_sq₀ ha_pos.le (by positivity)).mp hsq'
  rw [hab, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hy]
  norm_num

/-- Small-height modular inversion formula for the Dedekind eta function on the imaginary axis:
for every `0 < y < √3 / 2`, there exists `v ∈ (1, 1.01)` such that
`η(i y) = y^(-1/2) * exp(-π / (12 y) - v * exp(-2π / y))`. -/
theorem exists_eta_imag_small {y : ℝ} (hy0 : 0 < y) (hy : y < Real.sqrt 3 / 2) :
    ∃ v : ℝ, 1 < v ∧ v < (1.01 : ℝ) ∧
      ModularForm.eta (Complex.I * y) =
        ((y ^ (-(1 / 2 : ℝ)) *
          Real.exp (-Real.pi / (12 * y) - v * Real.exp (-2 * Real.pi / y)) : ℝ) : ℂ) := by
  set q : ℝ := Real.exp (-2 * Real.pi / y)
  have hq0 : 0 < q := Real.exp_pos _
  have hsqrt3 : Real.sqrt 3 < 7 / 4 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hy_lt : y < 7 / 8 := by linarith
  have h2pi_y : 7 < 2 * Real.pi / y := by
    rw [lt_div_iff₀ hy0]
    linarith [Real.pi_gt_d2]
  have hq_lt : q < 1 / 500 := by
    have hexp7 : Real.exp (-2 * Real.pi / y) < Real.exp (-7) := by
      rw [Real.exp_lt_exp, show -2 * Real.pi / y = -(2 * Real.pi / y) by ring]
      linarith
    have hexp_pow : Real.exp (-7) = Real.exp (-1) ^ (7 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp1 : Real.exp (-1) < 2 / 5 := Real.exp_neg_one_lt_d9.trans (by norm_num)
    have hpow : Real.exp (-1) ^ (7 : ℕ) < (2 / 5 : ℝ) ^ (7 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos _).le (by norm_num)
    exact hexp7.trans (hexp_pow.trans_lt (hpow.trans (by norm_num)))
  have hq1 : q < 1 := hq_lt.trans (by norm_num)
  set S : ℝ := ∑' n : ℕ, -Real.log (1 - q ^ (n + 1))
  obtain ⟨hS_gt, hS_le⟩ := tsum_neg_log_one_sub_pow_bounds hq0 hq1
  refine ⟨S / q, ?_, ?_, ?_⟩
  · exact (one_lt_div hq0).mpr hS_gt
  · have hv_le : S / q ≤ 1 / (1 - q) ^ 2 := by
      rw [div_le_iff₀ hq0]
      simpa [div_eq_mul_inv, mul_comm] using hS_le
    have h1q : (499 / 500 : ℝ) < 1 - q := by linarith
    have hsq : (499 / 500 : ℝ) ^ 2 < (1 - q) ^ 2 :=
      pow_lt_pow_left₀ h1q (by norm_num) two_ne_zero
    have hinv : 1 / (1 - q) ^ 2 < 1 / (499 / 500 : ℝ) ^ 2 :=
      one_div_lt_one_div_of_lt (by norm_num) hsq
    exact hv_le.trans_lt (hinv.trans (by norm_num))
  · rw [eta_mul_I_eq_ofReal hy0]
    congr 1
    rw [eta_mul_I_re_inv hy0]
    congr 1
    have hy_inv : 0 < 1 / y := one_div_pos.mpr hy0
    have heuler := congrArg Complex.re (eta_mul_I_eq_real_euler hy_inv)
    rw [Complex.ofReal_re] at heuler
    rw [heuler]
    have hq_eq : Real.exp (-2 * Real.pi * (1 / y)) = q := by
      dsimp only [q]; congr 1; ring
    rw [hq_eq, tprod_one_sub_pow_eq_exp_tsum hq0.le hq1, ← Real.exp_add]
    congr 1
    have htsum_neg : ∑' n : ℕ, Real.log (1 - q ^ (n + 1)) = -S := by
      dsimp only [S]
      rw [tsum_neg, neg_neg]
    rw [htsum_neg, div_mul_cancel₀ _ hq0.ne']
    ring

/-! ### 2. Minor-Arc Pointwise and Integrated Dedekind Eta Ratio Bounds -/

private lemma norm_eta_mul_I_le {y : ℝ} (hy0 : 0 < y) :
    ‖ModularForm.eta (Complex.I * y)‖ ≤
      y ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi / (12 * y)) := by
  rw [eta_mul_I_eq_ofReal hy0, Complex.norm_of_nonneg (eta_mul_I_re_pos hy0).le,
    eta_mul_I_re_inv hy0]
  gcongr
  have hy_inv : 0 < 1 / y := one_div_pos.mpr hy0
  have heuler := congrArg Complex.re (eta_mul_I_eq_real_euler hy_inv)
  rw [Complex.ofReal_re] at heuler
  rw [heuler]
  set q : ℝ := Real.exp (-2 * Real.pi * (1 / y))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    have hpos : 0 < 2 * Real.pi * (1 / y) := mul_pos (mul_pos two_pos Real.pi_pos) hy_inv
    linarith)
  rw [tprod_one_sub_pow_eq_exp_tsum hq0 hq1]
  have hlog_nonpos : ∑' n : ℕ, Real.log (1 - q ^ (n + 1)) ≤ 0 :=
    tsum_nonpos fun n ↦ Real.log_nonpos (one_sub_pow_pos hq0 hq1 n).le
      (by linarith [pow_nonneg hq0 (n + 1)])
  have hexp_le : Real.exp (∑' n : ℕ, Real.log (1 - q ^ (n + 1))) ≤ 1 :=
    Real.exp_le_one_iff.mpr hlog_nonpos
  have h12 : -Real.pi * (1 / y) / 12 = -Real.pi / (12 * y) := by ring
  rw [h12]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hexp_le

private lemma norm_eta_ge_of_sqrt_three_div_two_le_im {w : ℂ}
    (hw : Real.sqrt 3 / 2 ≤ w.im) :
    Real.exp (-Real.pi * w.im / 12 - 1 / 100) ≤ ‖ModularForm.eta w‖ := by
  set Y : ℝ := w.im
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < Real.sqrt 3 / 2).trans_le hw
  set qc : ℂ := Complex.exp (2 * Real.pi * Complex.I * w)
  set r : ℝ := Real.exp (-2 * Real.pi * Y)
  have hr_eq : ‖qc‖ = r := by
    dsimp only [qc, r]
    rw [Complex.norm_exp]
    congr 1
    have hre : (2 * (Real.pi : ℂ) * Complex.I * w).re = -2 * Real.pi * Y := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * w =
        ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * w) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im]
      dsimp only [Y]; ring
    exact hre
  have hr0 : 0 < r := Real.exp_pos _
  have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2piY : 5 < 2 * Real.pi * Y := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hr_lt : r < 7 / 1000 := by
    have hexp5 : Real.exp (-2 * Real.pi * Y) < Real.exp (-5) := by
      rw [Real.exp_lt_exp]; linarith
    have hexp_pow : Real.exp (-5) = Real.exp (-1) ^ (5 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp1 : Real.exp (-1) < 37 / 100 := Real.exp_neg_one_lt_d9.trans (by norm_num)
    have hpow : Real.exp (-1) ^ (5 : ℕ) < (37 / 100 : ℝ) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos _).le (by norm_num)
    exact hexp5.trans (hexp_pow.trans_lt (hpow.trans (by norm_num)))
  have hr1 : r < 1 := hr_lt.trans (by norm_num)
  have hm_r : Multipliable fun n : ℕ ↦ 1 - r ^ (n + 1) := by
    have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hrn (1 : ℝ)
  have hm_c : Multipliable fun n : ℕ ↦ 1 - qc ^ (n + 1) := by
    have hqcn : ‖qc‖ < 1 := hr_eq.trans_lt hr1
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hqcn (1 : ℂ)
  have htprod_le : ∏' n : ℕ, (1 - r ^ (n + 1)) ≤ ‖∏' n : ℕ, (1 - qc ^ (n + 1))‖ := by
    refine le_of_tendsto_of_tendsto hm_r.hasProd hm_c.hasProd.norm ?_
    refine Filter.Eventually.of_forall fun s ↦ ?_
    change ∏ n ∈ s, (1 - r ^ (n + 1)) ≤ ‖∏ n ∈ s, (1 - qc ^ (n + 1))‖
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun n _ ↦ (one_sub_pow_pos hr0.le hr1 n).le) fun n _ ↦ ?_
    have htri := norm_sub_norm_le (1 : ℂ) (qc ^ (n + 1))
    simpa only [norm_one, norm_pow, hr_eq] using htri
  have h100 : ∑' n : ℕ, -Real.log (1 - r ^ (n + 1)) ≤ 1 / 100 := by
    obtain ⟨-, hle⟩ := tsum_neg_log_one_sub_pow_bounds hr0 hr1
    have h1r : (993 / 1000 : ℝ) < 1 - r := by linarith
    have hsq : (993 / 1000 : ℝ) ^ 2 < (1 - r) ^ 2 :=
      pow_lt_pow_left₀ h1r (by norm_num) two_ne_zero
    calc ∑' n : ℕ, -Real.log (1 - r ^ (n + 1))
        ≤ r / (1 - r) ^ 2 := hle
      _ ≤ (7 / 1000) / (993 / 1000 : ℝ) ^ 2 := by
          exact div_le_div₀ (by norm_num) hr_lt.le (by norm_num) hsq.le
      _ ≤ 1 / 100 := by norm_num
  have hprod_ge : Real.exp (-(1 / 100 : ℝ)) ≤ ∏' n : ℕ, (1 - r ^ (n + 1)) := by
    rw [tprod_one_sub_pow_eq_exp_tsum hr0.le hr1, Real.exp_le_exp]
    have hts : -(∑' n : ℕ, Real.log (1 - r ^ (n + 1))) ≤ 1 / 100 := by
      rwa [tsum_neg] at h100
    linarith
  have hnorm_lead : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w / 24)‖ =
      Real.exp (-Real.pi * Y / 12) := by
    rw [Complex.norm_exp]
    congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * w / 24 =
      ((Real.pi / 12 : ℝ) : ℂ) * (Complex.I * w) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im]
    dsimp only [Y]; ring
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, norm_mul, hnorm_lead, sub_eq_add_neg,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_left (hprod_ge.trans htprod_le) (Real.exp_pos _).le

private lemma rpow_neg_quarter_mul_exp_le {y α : ℝ} (hy0 : 0 < y) (hy : y ≤ 9 / 50)
    (hα_lo : Real.sqrt 3 / 2 * y ≤ α) (hα_hi : α ≤ 9 / 10) :
    α ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * α / (12 * y)) ≤
      (10 / 9 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (3 * Real.pi / (40 * y)) := by
  have hα0 : 0 < α := (mul_pos (by positivity) hy0).trans_le hα_lo
  have h_log_form : ∀ u > 0,
      u ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * u / (12 * y)) =
        Real.exp (-(1 / 4 : ℝ) * Real.log u + Real.pi * u / (12 * y)) := fun u hu ↦ by
    rw [Real.rpow_def_of_pos hu, ← Real.exp_add]; ring_nf
  have h_rhs_form : (10 / 9 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (3 * Real.pi / (40 * y)) =
      Real.exp (-(1 / 4 : ℝ) * Real.log (9 / 10) + Real.pi * (9 / 10) / (12 * y)) := by
    have h10_9 : (10 / 9 : ℝ) ^ (1 / 4 : ℝ) = (9 / 10 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [show (10 / 9 : ℝ) = (9 / 10 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    have h340 : (3 * Real.pi / (40 * y) : ℝ) = Real.pi * (9 / 10) / (12 * y) := by ring
    rw [h10_9, h340, h_log_form (9 / 10) (by norm_num)]
  rcases le_or_gt (3 * y / Real.pi) α with hcrit | hcrit
  · rw [h_log_form α hα0, h_rhs_form, Real.exp_le_exp]
    have hlog_div : Real.log ((9 / 10) / α) ≤ (9 / 10 - α) / α := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 9 / 10) hα0)
      exact h1.trans_eq (by field_simp [hα0.ne'])
    have hlog_sub : Real.log (9 / 10) - Real.log α ≤ (9 / 10 - α) * (Real.pi / (3 * y)) := by
      rw [← Real.log_div (by norm_num) hα0.ne']
      have hinv : 1 / α ≤ Real.pi / (3 * y) := by
        have hle := (one_div_le_one_div hα0 (div_pos (by positivity) Real.pi_pos)).mpr hcrit
        rwa [one_div_div] at hle
      calc Real.log ((9 / 10) / α)
          ≤ (9 / 10 - α) * (1 / α) := by simpa [div_eq_mul_inv] using hlog_div
        _ ≤ (9 / 10 - α) * (Real.pi / (3 * y)) :=
            mul_le_mul_of_nonneg_left hinv (sub_nonneg.mpr hα_hi)
    linarith [show (1 / 4 : ℝ) * ((9 / 10 - α) * (Real.pi / (3 * y))) =
      Real.pi * (9 / 10) / (12 * y) - Real.pi * α / (12 * y) by ring]
  · set α₁ : ℝ := Real.sqrt 3 / 2 * y
    have hα₁0 : 0 < α₁ := mul_pos (by positivity) hy0
    have hstep1 : α ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * α / (12 * y)) ≤
        α₁ ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * α₁ / (12 * y)) := by
      rw [h_log_form α hα0, h_log_form α₁ hα₁0, Real.exp_le_exp]
      have hlog_div : Real.log (α₁ / α) ≤ -(α - α₁) / α := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hα₁0 hα0)
        exact h1.trans_eq (by field_simp [hα0.ne']; ring)
      have hinv : Real.pi / (3 * y) ≤ 1 / α := by
        have hle := (one_div_le_one_div (div_pos (by positivity) Real.pi_pos) hα0).mpr hcrit.le
        rwa [one_div_div] at hle
      have hlog_sub : Real.log α₁ - Real.log α ≤ -(α - α₁) * (Real.pi / (3 * y)) := by
        rw [← Real.log_div hα₁0.ne' hα0.ne']
        calc Real.log (α₁ / α)
            ≤ -(α - α₁) * (1 / α) := by simpa [div_eq_mul_inv] using hlog_div
          _ ≤ -(α - α₁) * (Real.pi / (3 * y)) :=
              mul_le_mul_of_nonpos_left hinv (neg_nonpos.mpr (sub_nonneg.mpr hα_lo))
      linarith [show -(1 / 4 : ℝ) * ((α - α₁) * (Real.pi / (3 * y))) =
        Real.pi * α₁ / (12 * y) - Real.pi * α / (12 * y) by ring]
    refine hstep1.trans ?_
    suffices hpow4 : (α₁ ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * α₁ / (12 * y))) ^ (4 : ℕ) ≤
        ((10 / 9 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (3 * Real.pi / (40 * y))) ^ (4 : ℕ) from
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
    have hpow_lhs : (α₁ ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * α₁ / (12 * y))) ^ (4 : ℕ) =
        (2 / (Real.sqrt 3 * y)) * Real.exp (Real.pi * Real.sqrt 3 / 6) := by
      rw [mul_pow, ← Real.rpow_natCast (α₁ ^ _), ← Real.rpow_mul hα₁0.le,
        show -(1 / 4 : ℝ) * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one, ← Real.exp_nat_mul]
      dsimp only [α₁]
      congr 1
      · field_simp [hy0.ne']
      · congr 1; field_simp [hy0.ne']; ring
    have hpow_rhs : ((10 / 9 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (3 * Real.pi / (40 * y))) ^ (4 : ℕ) =
        (10 / 9) * Real.exp (3 * Real.pi / (10 * y)) := by
      rw [mul_pow, ← Real.rpow_natCast ((10 / 9 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hpow_lhs, hpow_rhs]
    set t : ℝ := 1 / y
    have ht_ge : 50 / 9 ≤ t := by
      dsimp only [t]
      rw [le_div_iff₀ hy0]
      linarith
    have ht0 : 0 < t := one_div_pos.mpr hy0
    have hexp_c : Real.exp (Real.pi * Real.sqrt 3 / 6) < 3 := by
      have hsqrt3 : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hlt1 : Real.pi * Real.sqrt 3 / 6 < 1 := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hs0 : 0 < Real.sqrt 3 := by positivity
        nlinarith [Real.pi_lt_d2]
      exact (Real.exp_lt_exp.mpr hlt1).trans Real.exp_one_lt_three
    have h1_sqrt3 : 1 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlhs_le : (2 / (Real.sqrt 3 * y)) * Real.exp (Real.pi * Real.sqrt 3 / 6) ≤ 6 * t := by
      have h2t : 2 / (Real.sqrt 3 * y) ≤ 2 * t := by
        dsimp only [t]
        rw [one_div, div_eq_mul_inv, mul_inv, ← mul_assoc]
        have h2s : 2 * (Real.sqrt 3)⁻¹ ≤ 2 := by
          rw [← div_eq_mul_inv]; exact div_le_self (by norm_num) h1_sqrt3.le
        exact mul_le_mul_of_nonneg_right h2s (inv_nonneg.mpr hy0.le)
      nlinarith [Real.exp_pos (Real.pi * Real.sqrt 3 / 6)]
    set u : ℝ := 3 * Real.pi / (10 * y)
    have hu_eq : u = (3 * Real.pi / 10) * t := by dsimp only [u, t]; ring
    have hu_ge_t : (9 / 10) * t ≤ u := by
      rw [hu_eq]; nlinarith [Real.pi_gt_three]
    have hu_ge_5 : 5 ≤ u := by linarith
    have hexp_u : u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      linarith [pow_nonneg (by positivity : 0 ≤ u) 2]
    have hrhs_ge : 6 * t ≤ (10 / 9) * Real.exp u := by
      have hu3 : 25 * u ≤ u ^ 3 := by nlinarith [sq_nonneg (u - 5)]
      have hu4 : 125 * u ≤ u ^ 4 := by nlinarith
      linarith
    exact hlhs_le.trans hrhs_ge

/-- Pointwise minor-arc Dedekind eta bound for `0 < y ≤ 9 / 50` and `y / 3 ≤ |x| ≤ 1 / 2`:
`‖η(i y) / η(x + i y)‖ ≤ 1.05 * exp(-π / (120 y))`. -/
theorem norm_eta_imag_div_eta_le_of_le_nine_fiftieths {x y : ℝ} (hy0 : 0 < y)
    (hy : y ≤ 9 / 50) (hx1 : y / 3 ≤ |x|) (hx2 : |x| ≤ 1 / 2) :
    ‖ModularForm.eta (Complex.I * y) / ModularForm.eta ((x : ℂ) + Complex.I * y)‖ ≤
      (1.05 : ℝ) * Real.exp (-Real.pi / (120 * y)) := by
  let z : ℂ := (x : ℂ) + Complex.I * y
  have hz_im : z.im = y := by simp [z]
  have hz_re : z.re = x := by simp [z]
  have hz_pos : 0 < z.im := by rw [hz_im]; exact hy0
  let τ : UpperHalfPlane := ⟨z, hz_pos⟩
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  set Y : ℝ := (γ • τ).im
  have hY_ge : Real.sqrt 3 / 2 ≤ Y := ModularGroup.sqrt_three_div_two_le_im_of_mem_fd hγ
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < Real.sqrt 3 / 2).trans_le hY_ge
  set c : ℤ := γ 1 0
  set d : ℤ := γ 1 1
  have hden_ns : Complex.normSq (UpperHalfPlane.denom γ τ) =
      ((c : ℝ) * x + d) ^ 2 + (c : ℝ) ^ 2 * y ^ 2 := by
    have hden : UpperHalfPlane.denom γ τ =
        (((c : ℝ) * x + d : ℝ) : ℂ) + Complex.I * (((c : ℝ) * y : ℝ) : ℂ) := by
      rw [ModularGroup.denom_apply]
      have hτ_coe : (τ : ℂ) = (x : ℂ) + Complex.I * y := rfl
      rw [hτ_coe]
      dsimp only [c, d]
      push_cast; ring
    rw [hden, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    ring
  have hY_eq : Y = y / Complex.normSq (UpperHalfPlane.denom γ τ) := by
    simpa [Y, τ, hz_im] using UpperHalfPlane.im_smul_eq_div_normSq γ τ
  have hden_pos : 0 < Complex.normSq (UpperHalfPlane.denom γ τ) := by
    by_contra hle
    have h0 : Complex.normSq (UpperHalfPlane.denom γ τ) = 0 :=
      le_antisymm (not_lt.mp hle) (Complex.normSq_nonneg _)
    rw [h0, div_zero] at hY_eq
    linarith
  set α : ℝ := y * Y
  have hα_lo : Real.sqrt 3 / 2 * y ≤ α := by dsimp only [α]; nlinarith
  have hα_eq : α = y ^ 2 / (((c : ℝ) * x + d) ^ 2 + (c : ℝ) ^ 2 * y ^ 2) := by
    dsimp only [α]
    rw [hY_eq, hden_ns]
    ring
  have hα_hi : α ≤ 9 / 10 := by
    rw [hα_eq, div_le_div_iff₀ (hden_ns ▸ hden_pos) (by norm_num)]
    rcases eq_or_ne c 0 with hc0 | hc0
    · exfalso
      have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.2
      rw [Matrix.det_fin_two, show γ 1 0 = 0 from hc0, mul_zero, sub_zero] at hdet
      have hd_sq : (d : ℝ) ^ 2 = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨_, hd1⟩ | ⟨_, hd1⟩ <;>
          simp [d, hd1]
      have hns1 : Complex.normSq (UpperHalfPlane.denom γ τ) = 1 := by
        rw [hden_ns, hc0]; simp [hd_sq]
      rw [hns1, div_one] at hY_eq
      have hsqrt3 : (9 / 50 : ℝ) < Real.sqrt 3 / 2 := by
        rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
        have hs : (1 : ℝ) < Real.sqrt 3 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      linarith
    · rcases lt_or_ge |c| 2 with hc1 | hc2
      · have hc_abs : |c| = 1 := by have := Int.one_le_abs hc0; omega
        have hc_sq : (c : ℝ) ^ 2 = 1 := by
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hc_abs with hc' | hc' <;> simp [hc']
        rcases eq_or_ne d 0 with hd0 | hd0
        · have hx_sq : (y / 3) ^ 2 ≤ x ^ 2 := by
            have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg x)).mpr hx1
            rwa [sq_abs] at hsq
          rw [hd0, Int.cast_zero, add_zero, mul_pow, hc_sq, one_mul]
          linarith
        · have hd_abs : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd0
          have hcx_abs : |(c : ℝ) * x| ≤ 1 / 2 := by
            have hcr : |(c : ℝ)| = 1 := by exact_mod_cast hc_abs
            rw [abs_mul, hcr, one_mul]; exact hx2
          have hlin : (1 / 2 : ℝ) ≤ |(c : ℝ) * x + d| := by
            have htri := abs_sub_abs_le_abs_add (d : ℝ) ((c : ℝ) * x)
            rw [add_comm] at htri; linarith
          have hlin_sq : (1 / 4 : ℝ) ≤ ((c : ℝ) * x + d) ^ 2 := by
            have hsq := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mpr hlin
            nlinarith [sq_abs ((c : ℝ) * x + d)]
          rw [hc_sq, one_mul]
          nlinarith
      · have hc_r : (2 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hc2
        have hc_sq : (4 : ℝ) ≤ (c : ℝ) ^ 2 := by
          have hsq := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mpr hc_r
          rw [sq_abs] at hsq; linarith
        nlinarith [sq_nonneg ((c : ℝ) * x + d), sq_nonneg y]
  have heta24 := congrArg norm (Derivative.eta_pow_24_SL γ τ)
  simp only [norm_pow, norm_mul] at heta24
  have hden_pow12 : ‖UpperHalfPlane.denom γ τ‖ ^ 12 = (y / Y) ^ 6 := by
    have hns_eq : ‖UpperHalfPlane.denom γ τ‖ ^ 2 = y / Y := by
      rw [← Complex.normSq_eq_norm_sq, hY_eq, div_div_cancel₀ hy0.ne']
    rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, hns_eq]
  rw [hden_pow12] at heta24
  have hmod_norm : α ^ (1 / 4 : ℝ) * ‖ModularForm.eta ((γ • τ : UpperHalfPlane) : ℂ)‖ =
      y ^ (1 / 2 : ℝ) * ‖ModularForm.eta z‖ := by
    have hα0 : 0 < α := mul_pos hy0 hY0
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 24 ≠ 0)).mp ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (α ^ _), ← Real.rpow_mul hα0.le,
      show (1 / 4 : ℝ) * (24 : ℕ) = (6 : ℕ) by norm_num, Real.rpow_natCast,
      ← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy0.le,
      show (1 / 2 : ℝ) * (24 : ℕ) = (12 : ℕ) by norm_num, Real.rpow_natCast,
      heta24]
    dsimp only [α, τ]
    field_simp [hY0.ne']
  have hnum_le : y ^ (1 / 2 : ℝ) * ‖ModularForm.eta (Complex.I * y)‖ ≤
      Real.exp (-Real.pi / (12 * y)) := by
    calc y ^ (1 / 2 : ℝ) * ‖ModularForm.eta (Complex.I * y)‖
        ≤ y ^ (1 / 2 : ℝ) * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi / (12 * y))) :=
          mul_le_mul_of_nonneg_left (norm_eta_mul_I_le hy0) (by positivity)
      _ = Real.exp (-Real.pi / (12 * y)) := by
          rw [← mul_assoc, ← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero, one_mul]
  have hden_ge : α ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * Y / 12 - 1 / 100) ≤
      y ^ (1 / 2 : ℝ) * ‖ModularForm.eta z‖ := by
    rw [← hmod_norm]
    exact mul_le_mul_of_nonneg_left (norm_eta_ge_of_sqrt_three_div_two_le_im hY_ge)
      (by positivity)
  have hα0 : 0 < α := mul_pos hy0 hY0
  have hratio : ‖ModularForm.eta (Complex.I * y) / ModularForm.eta z‖ ≤
      α ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * α / (12 * y)) *
        Real.exp (-Real.pi / (12 * y) + 1 / 100) := by
    rw [norm_div, ← mul_div_mul_left ‖ModularForm.eta (Complex.I * y)‖ ‖ModularForm.eta z‖
      (Real.rpow_pos_of_pos hy0 (1 / 2 : ℝ)).ne']
    calc (y ^ (1 / 2 : ℝ) * ‖ModularForm.eta (Complex.I * y)‖) /
          (y ^ (1 / 2 : ℝ) * ‖ModularForm.eta z‖)
        ≤ Real.exp (-Real.pi / (12 * y)) /
            (α ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * Y / 12 - 1 / 100)) :=
          div_le_div₀ (Real.exp_pos _).le hnum_le (by positivity) hden_ge
      _ = α ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * α / (12 * y)) *
            Real.exp (-Real.pi / (12 * y) + 1 / 100) := by
          have hYα : -Real.pi * Y / 12 = -(Real.pi * α / (12 * y)) := by
            dsimp only [α]; field_simp [hy0.ne']
          have hα_inv : (α ^ (1 / 4 : ℝ))⁻¹ = α ^ (-(1 / 4 : ℝ)) :=
            (Real.rpow_neg hα0.le _).symm
          have hexp_inv : (Real.exp (-Real.pi * Y / 12 - 1 / 100))⁻¹ =
              Real.exp (Real.pi * α / (12 * y) + 1 / 100) := by
            rw [← Real.exp_neg, hYα]; congr 1; ring
          rw [div_eq_mul_inv, mul_inv, hα_inv, hexp_inv]
          calc Real.exp (-Real.pi / (12 * y)) *
                (α ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * α / (12 * y) + 1 / 100))
              = α ^ (-(1 / 4 : ℝ)) *
                  (Real.exp (Real.pi * α / (12 * y) + 1 / 100) *
                    Real.exp (-Real.pi / (12 * y))) := by ring
            _ = α ^ (-(1 / 4 : ℝ)) *
                  (Real.exp (Real.pi * α / (12 * y)) *
                    Real.exp (-Real.pi / (12 * y) + 1 / 100)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
            _ = α ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * α / (12 * y)) *
                  Real.exp (-Real.pi / (12 * y) + 1 / 100) := by ring
  have h105 : (10 / 9 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (1 / 100) ≤ 1.05 := by
    suffices h4 : ((10 / 9 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (1 / 100)) ^ (4 : ℕ) ≤ (1.05 : ℝ) ^ (4 : ℕ)
      from le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
    rw [mul_pow, ← Real.rpow_natCast ((10 / 9 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one, ← Real.exp_nat_mul,
      show (4 : ℕ) * (1 / 100 : ℝ) = 1 / 25 by norm_num]
    have hexp25 : Real.exp (1 / 25) ≤ 25 / 24 := by
      have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 25) (by norm_num) (by norm_num)
      exact h.trans_eq (by norm_num)
    linarith
  calc ‖ModularForm.eta (Complex.I * y) / ModularForm.eta z‖
      ≤ ((10 / 9 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (3 * Real.pi / (40 * y))) *
          Real.exp (-Real.pi / (12 * y) + 1 / 100) :=
        hratio.trans (mul_le_mul_of_nonneg_right
          (rpow_neg_quarter_mul_exp_le hy0 hy hα_lo hα_hi) (Real.exp_pos _).le)
    _ = ((10 / 9 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (1 / 100)) *
          Real.exp (-Real.pi / (120 * y)) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring
    _ ≤ (1.05 : ℝ) * Real.exp (-Real.pi / (120 * y)) :=
        mul_le_mul_of_nonneg_right h105 (Real.exp_pos _).le

/-- Integrated minor-arc Dedekind eta ratio bound for `0 < y ≤ 9 / 50`:
the integral of `‖(η(x + i y)^t)⁻¹ / (η(i y)^t)⁻¹‖` over `y / 3 ≤ |x| ≤ 1 / 2` is at most
`(1.05)^t * exp(-π t / (120 y))`. -/
theorem integral_minorArc_eta_ratio_le_of_le_nine_fiftieths (t : ℕ) {y : ℝ}
    (hy0 : 0 < y) (hy : y ≤ 9 / 50) :
    ∫ x in {x : ℝ | y / 3 ≤ |x| ∧ |x| ≤ 1 / 2},
      ‖((ModularForm.eta ((x : ℂ) + Complex.I * y) ^ t)⁻¹) /
        ((ModularForm.eta (Complex.I * y) ^ t)⁻¹)‖ ≤
      (1.05 : ℝ) ^ t * Real.exp (-Real.pi * (t : ℝ) / (120 * y)) := by
  set S : Set ℝ := {x : ℝ | y / 3 ≤ |x| ∧ |x| ≤ 1 / 2}
  set f : ℝ → ℝ := fun x ↦
    ‖((ModularForm.eta ((x : ℂ) + Complex.I * y) ^ t)⁻¹) /
      ((ModularForm.eta (Complex.I * y) ^ t)⁻¹)‖
  set C : ℝ := (1.05 : ℝ) ^ t * Real.exp (-Real.pi * (t : ℝ) / (120 * y))
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have hS_sub : S ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := fun x hx ↦ abs_le.mp hx.2
  have hS_vol : volume S ≤ 1 := by
    calc volume S
        ≤ volume (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := measure_mono hS_sub
      _ = ENNReal.ofReal (1 / 2 - -(1 / 2)) := Real.volume_Icc
      _ = 1 := by norm_num
  have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hS_vol
  have heta_cont : Continuous fun x : ℝ ↦ ModularForm.eta ((x : ℂ) + Complex.I * y) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hz : ((x : ℂ) + Complex.I * y).im > 0 := by simp [hy0]
    have hd := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have hc_inner : Continuous fun u : ℝ ↦ (u : ℂ) + Complex.I * y :=
      Complex.continuous_ofReal.add continuous_const
    exact ContinuousAt.comp (f := fun u : ℝ ↦ (u : ℂ) + Complex.I * y)
      hd.continuousAt hc_inner.continuousAt
  have hf_cont : Continuous f :=
    (((heta_cont.pow t).inv₀ fun x ↦ pow_ne_zero t
      (ModularForm.eta_ne_zero (by simp [hy0]))).div_const _).norm
  have hf_int : IntegrableOn f S :=
    (hf_cont.integrableOn_Icc).mono_set hS_sub
  have hf_le : ∀ x ∈ S, f x ≤ C := fun x hx ↦ by
    have ha_ne : ModularForm.eta ((x : ℂ) + Complex.I * y) ≠ 0 :=
      ModularForm.eta_ne_zero (by simp [hy0])
    have hb_ne : ModularForm.eta (Complex.I * y) ≠ 0 :=
      ModularForm.eta_ne_zero (by simp [hy0])
    have hsimp : f x =
        ‖ModularForm.eta (Complex.I * y) / ModularForm.eta ((x : ℂ) + Complex.I * y)‖ ^ t := by
      dsimp only [f]
      rw [← norm_pow, div_pow, inv_div_inv]
    rw [hsimp]
    have hpt := norm_eta_imag_div_eta_le_of_le_nine_fiftieths hy0 hy hx.1 hx.2
    calc ‖ModularForm.eta (Complex.I * y) / ModularForm.eta ((x : ℂ) + Complex.I * y)‖ ^ t
        ≤ ((1.05 : ℝ) * Real.exp (-Real.pi / (120 * y))) ^ t :=
          pow_le_pow_left₀ (norm_nonneg _) hpt t
      _ = C := by
          dsimp only [C]
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
  calc ∫ x in S, f x
      ≤ ∫ _ in S, C := setIntegral_mono_on hf_int (integrableOn_const hS_fin) hS_meas hf_le
    _ = volume.real S * C := by simp [smul_eq_mul]
    _ ≤ 1 * C := by
        have hvr : volume.real S ≤ 1 := by
          rw [measureReal_def]
          exact ENNReal.toReal_mono ENNReal.one_ne_top hS_vol |>.trans_eq ENNReal.toReal_one
        exact mul_le_mul_of_nonneg_right hvr (by positivity)
    _ = C := one_mul C

/-- Minor-arc error integral bound for `0 < y ≤ 1 / 1000`:
the integral of `‖(η(x + i y)^t)⁻¹ / (η(i y)^t)⁻¹‖` over `y / 3 ≤ |x| ≤ 1 / 2` is at most
`(1.05)^t * exp(-π t / (120 y))`. -/
theorem integral_minorArc_eta_ratio_le (t : ℕ) {y : ℝ}
    (hy0 : 0 < y) (hy : y ≤ 1 / 1000) :
    ∫ x in {x : ℝ | y / 3 ≤ |x| ∧ |x| ≤ 1 / 2},
      ‖((ModularForm.eta ((x : ℂ) + Complex.I * y) ^ t)⁻¹) /
        ((ModularForm.eta (Complex.I * y) ^ t)⁻¹)‖ ≤
      (1.05 : ℝ) ^ t * Real.exp (-Real.pi * (t : ℝ) / (120 * y)) :=
  integral_minorArc_eta_ratio_le_of_le_nine_fiftieths t hy0 (hy.trans (by norm_num))

/-! ### 3. Tyler's Perturbed Gaussian Integral Estimate -/

private lemma norm_cexp_I_mul_sub_one_sub_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦
    (u ^ 2 / 2) ^ 2 - ((Real.cos u - 1) ^ 2 + (Real.sin u - u) ^ 2)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (u ^ 3 - 2 * u * (1 - Real.cos u)) u := fun u ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 / 2) ^ 2) (u ^ 3) u := by
      refine (((hasDerivAt_pow 2 u).div_const 2).pow 2).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ (Real.cos x - 1) ^ 2)
        (2 * (Real.cos u - 1) * (-Real.sin u)) u := by
      refine (((Real.hasDerivAt_cos u).sub_const 1).pow 2).congr_deriv ?_
      ring
    have hd3 : HasDerivAt (fun x : ℝ ↦ (Real.sin x - x) ^ 2)
        (2 * (Real.sin u - u) * (Real.cos u - 1)) u := by
      have hsub : HasDerivAt (fun x : ℝ ↦ Real.sin x - x) (Real.cos u - 1) u :=
        (Real.hasDerivAt_sin u).sub (hasDerivAt_id u)
      refine (hsub.pow 2).congr_deriv ?_
      ring
    exact (hd1.sub (hd2.add hd3)).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf_deriv u).hasDerivWithinAt) fun u hu ↦ ?_
    have hu0 : 0 ≤ u := interior_subset hu
    have hcos : 1 - Real.cos u ≤ u ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
    nlinarith
  have hf0 : f 0 = 0 := by simp [f]
  have hf_even : f |t| = f t := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht]
      dsimp only [f]
      rw [neg_sq, Real.cos_neg, Real.sin_neg]
      ring
  have hf_nonneg : 0 ≤ f t := by
    rw [← hf_even, ← hf0]
    exact hf_mono (Set.mem_Ici.mpr le_rfl) (abs_nonneg t) (abs_nonneg t)
  have hns : ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ^ 2 =
      (Real.cos t - 1) ^ 2 + (Real.sin t - t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm Complex.I (t : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I - 1 - (t : ℂ) * Complex.I) =
        ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t - t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ^ 2 ≤
      (t ^ 2 / 2) ^ 2 := by
    rw [hns]; dsimp only [f] at hf_nonneg; linarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_cexp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ)) hk
  exact h.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [Real.rpow_natCast])

private lemma integral_Ioi_pow_succ_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (m + 1) * Real.exp (-b * x ^ 2) =
      ((m : ℝ) / (2 * b)) * ∫ x in Set.Ioi (0 : ℝ), x ^ (m - 1) * Real.exp (-b * x ^ 2) := by
  let P : ℝ → ℝ := fun x ↦ -(1 / (2 * b)) * x ^ m * Real.exp (-b * x ^ 2)
  let P' : ℝ → ℝ := fun x ↦
    -((m : ℝ) / (2 * b)) * (x ^ (m - 1) * Real.exp (-b * x ^ 2)) +
      x ^ (m + 1) * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt P (P' x) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -(1 / (2 * b)) * u ^ m)
        (-(1 / (2 * b)) * ((m : ℝ) * x ^ (m - 1))) x :=
      (hasDerivAt_pow m x).const_mul (-(1 / (2 * b)))
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-b * u ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x ^ (2 - 1)))) x :=
      ((hasDerivAt_pow 2 x).const_mul (-b)).exp
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [P']
    have hpow : x ^ m * x = x ^ (m + 1) := (pow_succ x m).symm
    simp only [Nat.reduceSub, pow_one]
    calc -(1 / (2 * b)) * ((m : ℝ) * x ^ (m - 1)) * Real.exp (-b * x ^ 2) +
          -(1 / (2 * b)) * x ^ m * (Real.exp (-b * x ^ 2) * (-b * (2 * x)))
        = -((m : ℝ) / (2 * b)) * (x ^ (m - 1) * Real.exp (-b * x ^ 2)) +
            (x ^ m * x) * Real.exp (-b * x ^ 2) := by field_simp [hb.ne']
      _ = -((m : ℝ) / (2 * b)) * (x ^ (m - 1) * Real.exp (-b * x ^ 2)) +
            x ^ (m + 1) * Real.exp (-b * x ^ 2) := by rw [hpow]
  have htend : Tendsto P atTop (𝓝 0) := by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (m : ℝ)
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
    have h0 := (ho.tendsto_zero_of_tendsto hexp0).const_mul (-(1 / (2 * b)))
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x _
    dsimp only [P]
    rw [Real.rpow_natCast, mul_assoc]
  have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ (m - 1) * Real.exp (-b * x ^ 2)) (Set.Ioi 0) :=
    (integrable_pow_mul_exp_neg_mul_sq hb (m - 1)).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ ↦ x ^ (m + 1) * Real.exp (-b * x ^ 2)) (Set.Ioi 0) :=
    (integrable_pow_mul_exp_neg_mul_sq hb (m + 1)).integrableOn
  have hintP' : IntegrableOn P' (Set.Ioi 0) := (hint1.const_mul _).add hint2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintP' htend
  have hP0 : P 0 = 0 := by simp [P, zero_pow (by omega : m ≠ 0)]
  rw [hP0, sub_zero] at hftc
  have hsplit : ∫ x in Set.Ioi (0 : ℝ), P' x =
      -((m : ℝ) / (2 * b)) * (∫ x in Set.Ioi (0 : ℝ), x ^ (m - 1) * Real.exp (-b * x ^ 2)) +
        ∫ x in Set.Ioi (0 : ℝ), x ^ (m + 1) * Real.exp (-b * x ^ 2) := by
    dsimp only [P']
    rw [integral_add (hint1.const_mul _) hint2, integral_const_mul]
  linarith

private lemma intervalIntegral_even_pow_exp_le {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), w ^ (2 * k) * Real.exp (-b * w ^ 2) ≤
      2 * ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * k) * Real.exp (-b * w ^ 2) := by
  let h : ℝ → ℝ := fun w ↦ w ^ (2 * k) * Real.exp (-b * w ^ 2)
  have hh_cont : Continuous h := by fun_prop
  have hh_nonneg : ∀ w : ℝ, 0 ≤ h w := fun w ↦ by
    dsimp only [h]
    rw [pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg w) k) (Real.exp_pos _).le
  have hh_even : ∀ w : ℝ, h (-w) = h w := fun w ↦ by
    dsimp only [h]
    rw [pow_mul, neg_sq, ← pow_mul]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (μ := volume) (-1 / 3) 0)
    (hh_cont.intervalIntegrable (μ := volume) 0 (1 / 3))
  have hleft : ∫ w in (-1 / 3 : ℝ)..(0 : ℝ), h w = ∫ w in (0 : ℝ)..(1 / 3 : ℝ), h w := by
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 3 : ℝ)) h
    simpa only [neg_zero, neg_div, hh_even] using hneg.symm
  have htwo : ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), h w =
      2 * ∫ w in Set.Ioc (0 : ℝ) (1 / 3 : ℝ), h w := by
    rw [← hsplit, hleft, two_mul, intervalIntegral.integral_of_le (by norm_num)]
  rw [htwo]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (integrable_pow_mul_exp_neg_mul_sq hb (2 * k)).integrableOn
      (ae_of_all _ hh_nonneg) (Eventually.of_forall Set.Ioc_subset_Ioi_self))
    zero_le_two

private lemma intervalIntegral_sq_exp_le {b : ℝ} (hb : 0 < b) :
    ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), w ^ 2 * Real.exp (-b * w ^ 2) ≤
      (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  calc ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), w ^ 2 * Real.exp (-b * w ^ 2)
      ≤ 2 * ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * 1) * Real.exp (-b * w ^ 2) :=
        intervalIntegral_even_pow_exp_le hb 1
    _ = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
        rw [show 2 * 1 = 1 + 1 from rfl, integral_Ioi_pow_succ_exp_neg_mul_sq hb le_rfl]
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one, integral_gaussian_Ioi b]
        ring

private lemma intervalIntegral_pow4_exp_le {b : ℝ} (hb : 0 < b) :
    ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), w ^ 4 * Real.exp (-b * w ^ 2) ≤
      (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) := by
  calc ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), w ^ 4 * Real.exp (-b * w ^ 2)
      ≤ 2 * ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * 2) * Real.exp (-b * w ^ 2) :=
        intervalIntegral_even_pow_exp_le hb 2
    _ = (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) := by
        rw [show 2 * 2 = 3 + 1 from rfl,
          integral_Ioi_pow_succ_exp_neg_mul_sq hb (by norm_num : 1 ≤ 3),
          show 3 - 1 = 1 + 1 from rfl, integral_Ioi_pow_succ_exp_neg_mul_sq hb le_rfl]
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_ofNat, Nat.cast_one,
          integral_gaussian_Ioi b]
        ring

private lemma intervalIntegral_pow6_exp_le {b : ℝ} (hb : 0 < b) :
    ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), w ^ 6 * Real.exp (-b * w ^ 2) ≤
      (15 / (8 * b ^ 3)) * Real.sqrt (Real.pi / b) := by
  calc ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), w ^ 6 * Real.exp (-b * w ^ 2)
      ≤ 2 * ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * 3) * Real.exp (-b * w ^ 2) :=
        intervalIntegral_even_pow_exp_le hb 3
    _ = (15 / (8 * b ^ 3)) * Real.sqrt (Real.pi / b) := by
        rw [show 2 * 3 = 5 + 1 from rfl,
          integral_Ioi_pow_succ_exp_neg_mul_sq hb (by norm_num : 1 ≤ 5),
          show 5 - 1 = 3 + 1 from rfl,
          integral_Ioi_pow_succ_exp_neg_mul_sq hb (by norm_num : 1 ≤ 3),
          show 3 - 1 = 1 + 1 from rfl, integral_Ioi_pow_succ_exp_neg_mul_sq hb le_rfl]
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_ofNat, Nat.cast_one,
          integral_gaussian_Ioi b]
        ring

private lemma gaussian_tail_bound {ϑ : ℝ} (hϑ : 38 < ϑ) :
    ‖((∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), Real.exp (-Real.pi * ϑ * w ^ 2) : ℝ) : ℂ) -
        (1 / (Real.sqrt ϑ : ℂ))‖ ≤ (0.01 : ℝ) / (ϑ * Real.sqrt ϑ) := by
  have hϑ0 : 0 < ϑ := by linarith
  set b : ℝ := Real.pi * ϑ
  have hb : 0 < b := mul_pos Real.pi_pos hϑ0
  let g : ℝ → ℝ := fun w ↦ Real.exp (-b * w ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g := integrable_exp_neg_mul_sq hb
  have h_interval : ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), g w =
      2 * ∫ w in Set.Ioc (0 : ℝ) (1 / 3 : ℝ), g w := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-1 / 3) 0)
      (hg_cont.intervalIntegrable (μ := volume) 0 (1 / 3))
    have hleft : ∫ w in (-1 / 3 : ℝ)..(0 : ℝ), g w = ∫ w in (0 : ℝ)..(1 / 3 : ℝ), g w := by
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 3 : ℝ)) g
      simpa only [neg_zero, neg_div, g, neg_sq] using hneg.symm
    rw [← hsplit, hleft, two_mul, intervalIntegral.integral_of_le (by norm_num)]
  have h_Ioi_split : ∫ w in Set.Ioi (0 : ℝ), g w =
      (∫ w in Set.Ioc (0 : ℝ) (1 / 3 : ℝ), g w) + ∫ w in Set.Ioi (1 / 3 : ℝ), g w := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 3),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg_int.integrableOn
        hg_int.integrableOn]
  have h_gauss : 2 * ∫ w in Set.Ioi (0 : ℝ), g w = 1 / Real.sqrt ϑ := by
    rw [integral_gaussian_Ioi b]
    have hdiv : Real.pi / b = 1 / ϑ := by dsimp only [b]; field_simp [Real.pi_ne_zero]
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring
  have h_diff_eq : (1 / Real.sqrt ϑ) - ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), g w =
      2 * ∫ w in Set.Ioi (1 / 3 : ℝ), g w := by linarith
  have h_tail_nonneg : 0 ≤ ∫ w in Set.Ioi (1 / 3 : ℝ), g w :=
    setIntegral_nonneg measurableSet_Ioi fun w _ ↦ (Real.exp_pos _).le
  have h_tail_dom : ∫ w in Set.Ioi (1 / 3 : ℝ), g w ≤
      3 * ∫ w in Set.Ioi (1 / 3 : ℝ), w * Real.exp (-b * w ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hg_int.integrableOn
      ((integrable_mul_exp_neg_mul_sq hb).integrableOn.const_mul 3) measurableSet_Ioi fun w hw ↦ ?_
    have hw3 : (1 : ℝ) ≤ 3 * w := by linarith [Set.mem_Ioi.mp hw]
    dsimp only [g]
    calc Real.exp (-b * w ^ 2) = 1 * Real.exp (-b * w ^ 2) := (one_mul _).symm
      _ ≤ (3 * w) * Real.exp (-b * w ^ 2) :=
          mul_le_mul_of_nonneg_right hw3 (Real.exp_pos _).le
      _ = 3 * (w * Real.exp (-b * w ^ 2)) := by ring
  have h_tail_exact : ∫ w in Set.Ioi (1 / 3 : ℝ), w * Real.exp (-b * w ^ 2) =
      (1 / (2 * b)) * Real.exp (-b / 9) := by
    let Q : ℝ → ℝ := fun x ↦ -(1 / (2 * b)) * Real.exp (-b * x ^ 2)
    have hQ_deriv : ∀ x ∈ Set.Ici (1 / 3 : ℝ),
        HasDerivAt Q (x * Real.exp (-b * x ^ 2)) x := fun x _ ↦ by
      refine (((hasDerivAt_pow 2 x).const_mul (-b)).exp.const_mul (-(1 / (2 * b)))).congr_deriv ?_
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp [hb.ne']
    have hQ_tend : Tendsto Q atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
      have hmul := hexp0.const_mul (-(1 / (2 * b)))
      rw [mul_zero] at hmul
      exact hmul
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hQ_deriv
      (integrable_mul_exp_neg_mul_sq hb).integrableOn hQ_tend
    rw [hftc]
    dsimp only [Q]; ring_nf
  have h_norm_cast : ‖((∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), g w : ℝ) : ℂ) -
        (1 / (Real.sqrt ϑ : ℂ))‖ =
      2 * ∫ w in Set.Ioi (1 / 3 : ℝ), g w := by
    rw [show (1 / (Real.sqrt ϑ : ℂ)) = ((1 / Real.sqrt ϑ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, h_diff_eq,
      abs_of_nonneg (mul_nonneg zero_le_two h_tail_nonneg)]
  have hg_simp : (fun w : ℝ ↦ Real.exp (-Real.pi * ϑ * w ^ 2)) = g := by
    ext w; dsimp only [g, b]; ring_nf
  rw [hg_simp, h_norm_cast]
  have h2_le : 2 * ∫ w in Set.Ioi (1 / 3 : ℝ), g w ≤ (3 / b) * Real.exp (-b / 9) := by
    calc 2 * ∫ w in Set.Ioi (1 / 3 : ℝ), g w
        ≤ 2 * (3 * ((1 / (2 * b)) * Real.exp (-b / 9))) := by
          rw [← h_tail_exact]; linarith
      _ = (3 / b) * Real.exp (-b / 9) := by field_simp [hb.ne']
  refine h2_le.trans ?_
  set u : ℝ := b / 9
  have hu_ge_t : ϑ / 3 < u := by dsimp only [u, b]; nlinarith [Real.pi_gt_three]
  have hu_ge_12 : 12 < u := by linarith
  have hexp_u : u ^ 6 / 720 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u) 7
    have hmem : (6 : ℕ) ∈ Finset.range 7 := by decide
    have h6 := Finset.single_le_sum (fun m _ ↦ by positivity :
      ∀ m ∈ Finset.range 7, (0 : ℝ) ≤ u ^ m / m.factorial) hmem
    have hfac : (u ^ 6 / (Nat.factorial 6 : ℝ)) = u ^ 6 / 720 := by norm_num [Nat.factorial]
    linarith
  have hexp_neg_u : Real.exp (-b / 9) ≤ 720 / u ^ 6 := by
    rw [show -b / 9 = -u by dsimp only [u]; ring, Real.exp_neg]
    have hinv := (one_div_le_one_div (Real.exp_pos u) (by positivity)).mpr hexp_u
    simpa [one_div_div] using hinv
  have hsqrt_lt : Real.sqrt ϑ < ϑ := by
    have h1 : 1 < Real.sqrt ϑ := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    nlinarith [Real.sq_sqrt hϑ0.le]
  have h3_pi : 3 / b ≤ 1 / ϑ := by
    dsimp only [b]
    rw [div_le_div_iff₀ hb hϑ0]
    nlinarith [Real.pi_gt_three]
  calc (3 / b) * Real.exp (-b / 9)
      ≤ (1 / ϑ) * (720 / u ^ 6) :=
        mul_le_mul h3_pi hexp_neg_u (Real.exp_pos _).le (by positivity)
    _ ≤ (0.01 : ℝ) / (ϑ * Real.sqrt ϑ) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        have hu4 : (12 : ℝ) ^ 4 < u ^ 4 := pow_lt_pow_left₀ hu_ge_12 (by norm_num) (by norm_num)
        have hu2 : (ϑ / 3) ^ 2 < u ^ 2 := pow_lt_pow_left₀ hu_ge_t (by positivity) two_ne_zero
        have hu6 : (12 : ℝ) ^ 4 * (ϑ / 3) ^ 2 < u ^ 6 := by
          calc (12 : ℝ) ^ 4 * (ϑ / 3) ^ 2 < u ^ 4 * u ^ 2 :=
                mul_lt_mul'' hu4 hu2 (by positivity) (by positivity)
            _ = u ^ 6 := by ring
        nlinarith

/-- Perturbed Gaussian saddle-point integral asymptotic (varying-remainder form): for `38 < ϑ`,
`|ρ| < 2 / 25`, `ξ ∈ (-1, 1)`, and a continuous function `θ : ℝ → ℂ` on `[-1 / 3, 1 / 3]`
satisfying `‖θ w‖ ≤ 1`, there exists `θ' : ℂ` with `‖θ'‖ ≤ 1` such that
`∫_{-1/3}^{1/3} exp(2π i ρ w) exp(-π ϑ w^2 (1 + 2 i ξ w + θ(w) 3 w^2)) dw =
(1 / √ϑ) * (1 + θ' * (3.45 / ϑ))`. -/
theorem integral_tyler_gaussian {ϑ ρ ξ : ℝ} (hϑ : 38 < ϑ) (hρ : |ρ| < 2 / 25)
    (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) {θ : ℝ → ℂ}
    (hθ_cont : ContinuousOn θ (Set.Icc (-1 / 3) (1 / 3)))
    (hθ_bound : ∀ w ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3), ‖θ w‖ ≤ 1) :
    ∃ θ' : ℂ, ‖θ'‖ ≤ 1 ∧
      ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * (ρ : ℂ) * (w : ℂ)) *
          Complex.exp (-Real.pi * (ϑ : ℂ) * (w : ℂ) ^ 2 *
            (1 + 2 * Complex.I * (ξ : ℂ) * (w : ℂ) + θ w * 3 * (w : ℂ) ^ 2)) =
        (1 / (Real.sqrt ϑ : ℂ)) * (1 + θ' * ((3.45 : ℂ) / (ϑ : ℂ))) := by
  have hϑ0 : 0 < ϑ := by linarith
  have hξ_abs : |ξ| < 1 := abs_lt.mpr hξ
  set b : ℝ := Real.pi * ϑ
  have hb : 0 < b := mul_pos Real.pi_pos hϑ0
  let g : ℝ → ℝ := fun w ↦ Real.exp (-Real.pi * ϑ * w ^ 2)
  let A : ℝ → ℝ := fun w ↦ 2 * Real.pi * (ρ * w - ϑ * ξ * w ^ 3)
  let B : ℝ → ℂ := fun w ↦ -3 * (Real.pi : ℂ) * (ϑ : ℂ) * θ w * (w : ℂ) ^ 4
  let F : ℝ → ℂ := fun w ↦
    Complex.exp (2 * Real.pi * Complex.I * (ρ : ℂ) * (w : ℂ)) *
      Complex.exp (-Real.pi * (ϑ : ℂ) * (w : ℂ) ^ 2 *
        (1 + 2 * Complex.I * (ξ : ℂ) * (w : ℂ) + θ w * 3 * (w : ℂ) ^ 2))
  let R₁ : ℝ → ℂ := fun w ↦
    (g w : ℂ) * (Complex.exp (Complex.I * (A w : ℂ)) - 1 - Complex.I * (A w : ℂ))
  let R₂ : ℝ → ℂ := fun w ↦
    (g w : ℂ) * Complex.exp (Complex.I * (A w : ℂ)) * (Complex.exp (B w) - 1)
  have hF_decomp : ∀ w : ℝ,
      F w = (g w : ℂ) + (g w : ℂ) * (Complex.I * (A w : ℂ)) + R₁ w + R₂ w := fun w ↦ by
    dsimp only [F, R₁, R₂, g, A, B]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ) * (w : ℂ) +
        (-Real.pi * (ϑ : ℂ) * (w : ℂ) ^ 2 *
          (1 + 2 * Complex.I * (ξ : ℂ) * (w : ℂ) + θ w * 3 * (w : ℂ) ^ 2)) =
        ((-Real.pi * ϑ * w ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * Real.pi * (ρ * w - ϑ * ξ * w ^ 3) : ℝ) : ℂ) +
          (-3 * (Real.pi : ℂ) * (ϑ : ℂ) * θ w * (w : ℂ) ^ 4) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_add]
    ring
  have hg_cont : Continuous g := by fun_prop
  have hA_cont : Continuous A := by fun_prop
  have hB_cont : ContinuousOn B (Set.Icc (-1 / 3) (1 / 3)) :=
    (continuousOn_const.mul hθ_cont).mul (by fun_prop)
  have hi0 : IntervalIntegrable (fun w ↦ (g w : ℂ)) volume (-1 / 3) (1 / 3) :=
    (Complex.continuous_ofReal.comp hg_cont).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun w ↦ (g w : ℂ) * (Complex.I * (A w : ℂ)))
      volume (-1 / 3) (1 / 3) :=
    ((Complex.continuous_ofReal.comp hg_cont).mul
      (continuous_const.mul (Complex.continuous_ofReal.comp hA_cont))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable R₁ volume (-1 / 3) (1 / 3) := by
    have hc : Continuous R₁ := (Complex.continuous_ofReal.comp hg_cont).mul
      (((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp hA_cont))).sub continuous_const).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp hA_cont)))
    exact hc.intervalIntegrable _ _
  have hi3 : IntervalIntegrable R₂ volume (-1 / 3) (1 / 3) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact ((Complex.continuous_ofReal.comp hg_cont).continuousOn.mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp hA_cont))).continuousOn).mul
      ((Complex.continuous_exp.comp_continuousOn hB_cont).sub continuousOn_const)
  have hodd : ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), (g w : ℂ) * (Complex.I * (A w : ℂ)) = 0 := by
    set h : ℝ → ℂ := fun w ↦ (g w : ℂ) * (Complex.I * (A w : ℂ))
    have hh_cont : Continuous h :=
      (Complex.continuous_ofReal.comp hg_cont).mul
        (continuous_const.mul (Complex.continuous_ofReal.comp hA_cont))
    have hh_odd : ∀ w : ℝ, h (-w) = -h w := fun w ↦ by
      dsimp only [h, g, A]
      have hg_ev : -Real.pi * ϑ * (-w) ^ 2 = -Real.pi * ϑ * w ^ 2 := by ring
      have hA_od : 2 * Real.pi * (ρ * (-w) - ϑ * ξ * (-w) ^ 3) =
          -(2 * Real.pi * (ρ * w - ϑ * ξ * w ^ 3)) := by ring
      rw [hg_ev, hA_od, Complex.ofReal_neg]; ring
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) (-1 / 3) 0)
      (hh_cont.intervalIntegrable (μ := volume) 0 (1 / 3))
    have hleft : ∫ w in (-1 / 3 : ℝ)..(0 : ℝ), h w = -∫ w in (0 : ℝ)..(1 / 3 : ℝ), h w := by
      have hn := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 3 : ℝ)) h
      simp only [neg_zero, hh_odd, intervalIntegral.integral_neg] at hn
      rw [show -(1 / 3 : ℝ) = -1 / 3 by norm_num] at hn
      exact hn.symm
    rw [← hsplit, hleft, neg_add_cancel]
  have hJ_split : ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), F w =
      (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), (g w : ℂ)) +
        (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₁ w) +
        (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₂ w) := by
    simp_rw [hF_decomp]
    rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1, hodd, add_zero]
  have hI₂_le : ‖∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₁ w‖ ≤ (1.454 : ℝ) / (ϑ * Real.sqrt ϑ) := by
    let m2 : ℝ → ℝ := fun w ↦ w ^ 2 * Real.exp (-b * w ^ 2)
    let m4 : ℝ → ℝ := fun w ↦ w ^ 4 * Real.exp (-b * w ^ 2)
    let m6 : ℝ → ℝ := fun w ↦ w ^ 6 * Real.exp (-b * w ^ 2)
    let M₁ : ℝ → ℝ := fun w ↦
      (8 * Real.pi ^ 2 / 625) * m2 w + (8 * Real.pi ^ 2 * ϑ / 25) * m4 w +
        (2 * Real.pi ^ 2 * ϑ ^ 2) * m6 w
    have hR₁_le : ∀ w ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3), ‖R₁ w‖ ≤ M₁ w := fun w _ ↦ by
      dsimp only [R₁, M₁, m2, m4, m6, g, A, b]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := norm_cexp_I_mul_sub_one_sub_le (2 * Real.pi * (ρ * w - ϑ * ξ * w ^ 3))
      have hlin : |ρ * w - ϑ * ξ * w ^ 3| ≤ (2 / 25) * |w| + ϑ * |w| ^ 3 := by
        calc |ρ * w - ϑ * ξ * w ^ 3|
            ≤ |ρ * w| + |ϑ * ξ * w ^ 3| := abs_sub _ _
          _ = |ρ| * |w| + ϑ * |ξ| * |w| ^ 3 := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hϑ0, abs_pow]
          _ ≤ (2 / 25) * |w| + ϑ * 1 * |w| ^ 3 := by
              have hρ_le : |ρ| ≤ 2 / 25 := hρ.le
              have hξ_le : |ξ| ≤ 1 := hξ_abs.le
              gcongr
          _ = (2 / 25) * |w| + ϑ * |w| ^ 3 := by ring
      have hsq : (ρ * w - ϑ * ξ * w ^ 3) ^ 2 ≤
          (4 / 625) * w ^ 2 + (4 / 25) * ϑ * w ^ 4 + ϑ ^ 2 * w ^ 6 := by
        have hsq' := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlin
        rw [sq_abs] at hsq'
        have hw2 : |w| ^ 2 = w ^ 2 := sq_abs w
        have hw4 : |w| * |w| ^ 3 = w ^ 4 := by
          calc |w| * |w| ^ 3 = (|w| ^ 2) ^ 2 := by ring
            _ = w ^ 4 := by rw [hw2]; ring
        have hw6 : (|w| ^ 3) ^ 2 = w ^ 6 := by
          calc (|w| ^ 3) ^ 2 = (|w| ^ 2) ^ 3 := by ring
            _ = w ^ 6 := by rw [hw2]; ring
        nlinarith
      have hA2 : (2 * Real.pi * (ρ * w - ϑ * ξ * w ^ 3)) ^ 2 / 2 ≤
          2 * Real.pi ^ 2 * ((4 / 625) * w ^ 2 + (4 / 25) * ϑ * w ^ 4 + ϑ ^ 2 * w ^ 6) := by
        nlinarith [sq_nonneg Real.pi]
      have hprod := mul_le_mul_of_nonneg_left (h1.trans hA2)
        (Real.exp_pos (-Real.pi * ϑ * w ^ 2)).le
      have hexp_eq : Real.exp (-(Real.pi * ϑ) * w ^ 2) = Real.exp (-Real.pi * ϑ * w ^ 2) := by
        congr 1; ring
      exact hprod.trans_eq (by rw [← hexp_eq]; ring)
    have hm2i : IntervalIntegrable m2 volume (-1 / 3) (1 / 3) :=
      (by dsimp only [m2]; fun_prop : Continuous m2).intervalIntegrable _ _
    have hm4i : IntervalIntegrable m4 volume (-1 / 3) (1 / 3) :=
      (by dsimp only [m4]; fun_prop : Continuous m4).intervalIntegrable _ _
    have hm6i : IntervalIntegrable m6 volume (-1 / 3) (1 / 3) :=
      (by dsimp only [m6]; fun_prop : Continuous m6).intervalIntegrable _ _
    have hM₁i : IntervalIntegrable M₁ volume (-1 / 3) (1 / 3) :=
      ((hm2i.const_mul _).add (hm4i.const_mul _)).add (hm6i.const_mul _)
    have hint_norm : ‖∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₁ w‖ ≤
        ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), M₁ w :=
      intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun w hw ↦ hR₁_le w (Set.Ioc_subset_Icc_self hw)) hM₁i
    have hM₁_split : ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), M₁ w =
        (8 * Real.pi ^ 2 / 625) * (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), m2 w) +
          (8 * Real.pi ^ 2 * ϑ / 25) * (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), m4 w) +
          (2 * Real.pi ^ 2 * ϑ ^ 2) * (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), m6 w) := by
      dsimp only [M₁]
      rw [intervalIntegral.integral_add ((hm2i.const_mul _).add (hm4i.const_mul _))
        (hm6i.const_mul _),
        intervalIntegral.integral_add (hm2i.const_mul _) (hm4i.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hsqrt_b : Real.sqrt (Real.pi / b) = 1 / Real.sqrt ϑ := by
      have hdiv : Real.pi / b = 1 / ϑ := by dsimp only [b]; field_simp [Real.pi_ne_zero]
      rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hb2 := intervalIntegral_sq_exp_le hb
    have hb4 := intervalIntegral_pow4_exp_le hb
    have hb6 := intervalIntegral_pow6_exp_le hb
    rw [hsqrt_b] at hb2 hb4 hb6
    have hsum_le : ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), M₁ w ≤
        (4 * Real.pi / 625 + 6 / 25 + 15 / (4 * Real.pi)) / (ϑ * Real.sqrt ϑ) := by
      rw [hM₁_split]
      calc (8 * Real.pi ^ 2 / 625) * (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), m2 w) +
            (8 * Real.pi ^ 2 * ϑ / 25) * (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), m4 w) +
            (2 * Real.pi ^ 2 * ϑ ^ 2) * (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), m6 w)
          ≤ (8 * Real.pi ^ 2 / 625) * ((1 / (2 * b)) * (1 / Real.sqrt ϑ)) +
              (8 * Real.pi ^ 2 * ϑ / 25) * ((3 / (4 * b ^ 2)) * (1 / Real.sqrt ϑ)) +
              (2 * Real.pi ^ 2 * ϑ ^ 2) * ((15 / (8 * b ^ 3)) * (1 / Real.sqrt ϑ)) := by
            gcongr
        _ = (4 * Real.pi / 625 + 6 / 25 + 15 / (4 * Real.pi)) / (ϑ * Real.sqrt ϑ) := by
            dsimp only [b]
            field_simp [Real.pi_ne_zero, hϑ0.ne', (Real.sqrt_pos.mpr hϑ0).ne']
            ring
    have hc_num : 4 * Real.pi / 625 + 6 / 25 + 15 / (4 * Real.pi) ≤ 1.454 := by
      have h1 : 4 * Real.pi / 625 < 0.0202 := by linarith [Real.pi_lt_d4]
      have h2 : 15 / (4 * Real.pi) < 1.1938 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [Real.pi_gt_d4]
      linarith
    exact hint_norm.trans (hsum_le.trans
      (div_le_div_of_nonneg_right hc_num (by positivity)))
  have hI₃_le : ‖∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₂ w‖ ≤ (1.974 : ℝ) / (ϑ * Real.sqrt ϑ) := by
    set b' : ℝ := (2 / 3) * Real.pi * ϑ
    have hb' : 0 < b' := by dsimp only [b']; positivity
    let M₂ : ℝ → ℝ := fun w ↦ (3 * Real.pi * ϑ) * (w ^ 4 * Real.exp (-b' * w ^ 2))
    have hR₂_le : ∀ w ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3), ‖R₂ w‖ ≤ M₂ w := fun w hw ↦ by
      dsimp only [R₂, M₂, g, B, b']
      have hw_abs : |w| ≤ 1 / 3 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
      have hw_sq : w ^ 2 ≤ 1 / 9 := by
        have hsq := (sq_le_sq₀ (abs_nonneg w) (by norm_num)).mpr hw_abs
        rw [sq_abs] at hsq; linarith
      have hB_norm : ‖-3 * (Real.pi : ℂ) * (ϑ : ℂ) * θ w * (w : ℂ) ^ 4‖ ≤
          3 * Real.pi * ϑ * w ^ 4 := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
          Real.norm_of_nonneg hϑ0.le, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          show |w| ^ 4 = w ^ 4 by calc |w| ^ 4 = (|w| ^ 2) ^ 2 := by ring
            _ = w ^ 4 := by rw [sq_abs]; ring]
        have hθw : ‖θ w‖ ≤ 1 := hθ_bound w hw
        calc 3 * Real.pi * ϑ * ‖θ w‖ * w ^ 4
            ≤ 3 * Real.pi * ϑ * 1 * w ^ 4 := by gcongr
          _ = 3 * Real.pi * ϑ * w ^ 4 := by ring
      have hB_quad : ‖-3 * (Real.pi : ℂ) * (ϑ : ℂ) * θ w * (w : ℂ) ^ 4‖ ≤
          (1 / 3) * Real.pi * ϑ * w ^ 2 := by
        refine hB_norm.trans ?_
        have hw42 : 3 * w ^ 4 ≤ (1 / 3) * w ^ 2 := by nlinarith [sq_nonneg w]
        nlinarith [Real.pi_pos]
      have hcexp_A : ‖Complex.exp (Complex.I * (A w : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        hcexp_A, mul_one]
      have hexpB := norm_cexp_sub_one_le (-3 * (Real.pi : ℂ) * (ϑ : ℂ) * θ w * (w : ℂ) ^ 4)
      calc Real.exp (-Real.pi * ϑ * w ^ 2) *
            ‖Complex.exp (-3 * (Real.pi : ℂ) * (ϑ : ℂ) * θ w * (w : ℂ) ^ 4) - 1‖
          ≤ Real.exp (-Real.pi * ϑ * w ^ 2) *
              ((3 * Real.pi * ϑ * w ^ 4) * Real.exp ((1 / 3) * Real.pi * ϑ * w ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact hexpB.trans (mul_le_mul hB_norm (Real.exp_le_exp.mpr hB_quad)
              (Real.exp_pos _).le (by positivity))
        _ = 3 * Real.pi * ϑ * (w ^ 4 * Real.exp (-((2 / 3) * Real.pi * ϑ) * w ^ 2)) := by
            calc Real.exp (-Real.pi * ϑ * w ^ 2) *
                  ((3 * Real.pi * ϑ * w ^ 4) * Real.exp ((1 / 3) * Real.pi * ϑ * w ^ 2))
                = 3 * Real.pi * ϑ * (w ^ 4 *
                    (Real.exp (-Real.pi * ϑ * w ^ 2) *
                      Real.exp ((1 / 3) * Real.pi * ϑ * w ^ 2))) := by ring
              _ = 3 * Real.pi * ϑ * (w ^ 4 * Real.exp (-((2 / 3) * Real.pi * ϑ) * w ^ 2)) := by
                  rw [← Real.exp_add]; congr 3; ring
    have hM₂i : IntervalIntegrable M₂ volume (-1 / 3) (1 / 3) :=
      (by dsimp only [M₂]; fun_prop : Continuous M₂).intervalIntegrable _ _
    have hint_norm : ‖∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₂ w‖ ≤
        ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), M₂ w :=
      intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun w hw ↦ hR₂_le w (Set.Ioc_subset_Icc_self hw)) hM₂i
    have hb4 := intervalIntegral_pow4_exp_le hb'
    have hsqrt_b' : Real.sqrt (Real.pi / b') = Real.sqrt (3 / 2) / Real.sqrt ϑ := by
      have hdiv : Real.pi / b' = (3 / 2) / ϑ := by dsimp only [b']; field_simp [Real.pi_ne_zero]
      rw [hdiv, Real.sqrt_div (by norm_num)]
    rw [hsqrt_b'] at hb4
    have hM₂_le : ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), M₂ w ≤
        (81 * Real.sqrt (3 / 2) / (16 * Real.pi)) / (ϑ * Real.sqrt ϑ) := by
      dsimp only [M₂]
      rw [intervalIntegral.integral_const_mul]
      calc (3 * Real.pi * ϑ) * ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), w ^ 4 * Real.exp (-b' * w ^ 2)
          ≤ (3 * Real.pi * ϑ) * ((3 / (4 * b' ^ 2)) * (Real.sqrt (3 / 2) / Real.sqrt ϑ)) :=
            mul_le_mul_of_nonneg_left hb4 (by positivity)
        _ = (81 * Real.sqrt (3 / 2) / (16 * Real.pi)) / (ϑ * Real.sqrt ϑ) := by
            dsimp only [b']
            field_simp [Real.pi_ne_zero, hϑ0.ne', (Real.sqrt_pos.mpr hϑ0).ne']
            ring
    have hd_num : 81 * Real.sqrt (3 / 2) / (16 * Real.pi) ≤ 1.974 := by
      have hs : Real.sqrt (3 / 2) < 1.2248 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_d4]
    exact hint_norm.trans (hM₂_le.trans
      (div_le_div_of_nonneg_right hd_num (by positivity)))
  have hI₀_cast : ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), (g w : ℂ) =
      ((∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), g w : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have hI₀_le : ‖(∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), (g w : ℂ)) - 1 / (Real.sqrt ϑ : ℂ)‖ ≤
      (0.01 : ℝ) / (ϑ * Real.sqrt ϑ) := by
    rw [hI₀_cast]
    exact gaussian_tail_bound hϑ
  let J : ℂ := ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), F w
  have hJ_err : ‖J - 1 / (Real.sqrt ϑ : ℂ)‖ ≤ (3.45 : ℝ) / (ϑ * Real.sqrt ϑ) := by
    have hdiff : J - 1 / (Real.sqrt ϑ : ℂ) =
        ((∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), (g w : ℂ)) - 1 / (Real.sqrt ϑ : ℂ)) +
          (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₁ w) +
          (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₂ w) := by
      change (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), F w) - 1 / (Real.sqrt ϑ : ℂ) = _
      rw [hJ_split]; ring
    rw [hdiff]
    calc ‖((∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), (g w : ℂ)) - 1 / (Real.sqrt ϑ : ℂ)) +
            (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₁ w) +
            (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₂ w)‖
        ≤ ‖(∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), (g w : ℂ)) - 1 / (Real.sqrt ϑ : ℂ)‖ +
            ‖∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₁ w‖ +
            ‖∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), R₂ w‖ :=
          norm_add₃_le
      _ ≤ (0.01 : ℝ) / (ϑ * Real.sqrt ϑ) + (1.454 : ℝ) / (ϑ * Real.sqrt ϑ) +
            (1.974 : ℝ) / (ϑ * Real.sqrt ϑ) :=
          add_le_add (add_le_add hI₀_le hI₂_le) hI₃_le
      _ ≤ (3.45 : ℝ) / (ϑ * Real.sqrt ϑ) := by
          rw [← add_div, ← add_div]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  let θ' : ℂ := (J - 1 / (Real.sqrt ϑ : ℂ)) * (Real.sqrt ϑ : ℂ) * ((ϑ : ℂ) / (3.45 : ℂ))
  refine ⟨θ', ?_, ?_⟩
  · dsimp only [θ']
    have h345_eq : ((3.45 : ℂ)) = ((3.45 : ℝ) : ℂ) := by norm_num
    rw [h345_eq, norm_mul, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg ϑ), Complex.norm_real, Real.norm_of_nonneg hϑ0.le,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3.45)]
    calc ‖J - 1 / (Real.sqrt ϑ : ℂ)‖ * Real.sqrt ϑ * (ϑ / 3.45)
        ≤ ((3.45 : ℝ) / (ϑ * Real.sqrt ϑ)) * Real.sqrt ϑ * (ϑ / 3.45) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hJ_err (Real.sqrt_nonneg ϑ)) (by positivity)
      _ = 1 := by field_simp [hϑ0.ne', (Real.sqrt_pos.mpr hϑ0).ne']
  · change J = _
    dsimp only [θ']
    have hs_ne : (Real.sqrt ϑ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hϑ0).ne'
    have hϑ_ne : (ϑ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϑ0.ne'
    have h345_ne : (3.45 : ℂ) ≠ 0 := by norm_num
    field_simp [hs_ne, hϑ_ne, h345_ne]
    ring

/-- Perturbed Gaussian saddle-point integral asymptotic (constant-remainder specialization):
for `38 < ϑ`, `|ρ| < 2 / 25`, `ξ ∈ (-1, 1)`, and `θ : ℂ` with `‖θ‖ ≤ 1`, there exists
`θ' : ℂ` with `‖θ'‖ ≤ 1` such that
`∫_{-1/3}^{1/3} exp(2π i ρ w) exp(-π ϑ w^2 (1 + 2 i ξ w + θ 3 w^2)) dw =
(1 / √ϑ) * (1 + θ' * (3.45 / ϑ))`. -/
theorem integral_tyler_gaussian_const {ϑ ρ ξ : ℝ} (hϑ : 38 < ϑ) (hρ : |ρ| < 2 / 25)
    (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) {θ : ℂ} (hθ : ‖θ‖ ≤ 1) :
    ∃ θ' : ℂ, ‖θ'‖ ≤ 1 ∧
      ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * (ρ : ℂ) * (w : ℂ)) *
          Complex.exp (-Real.pi * (ϑ : ℂ) * (w : ℂ) ^ 2 *
            (1 + 2 * Complex.I * (ξ : ℂ) * (w : ℂ) + θ * 3 * (w : ℂ) ^ 2)) =
        (1 / (Real.sqrt ϑ : ℂ)) * (1 + θ' * ((3.45 : ℂ) / (ϑ : ℂ))) :=
  integral_tyler_gaussian hϑ hρ hξ (θ := fun _ ↦ θ) continuousOn_const fun _ _ ↦ hθ

end Papers.arxiv_2607_09159

end

