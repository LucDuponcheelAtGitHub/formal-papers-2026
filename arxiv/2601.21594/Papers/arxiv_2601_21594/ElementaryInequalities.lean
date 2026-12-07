module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asadollah Aghajani, Juha Kinnunen, "New
   inequalities related to sums of $L^p$ functions in connection with Carbery's problems",
   arXiv:2601.21594 (2026-01-29), https://arxiv.org/abs/2601.21594. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Elementary Real Inequalities for Sums of $L^p$ Functions

This module formalizes the scalar inequalities underlying the $L^p$ sum and two-function
estimates of Aghajani and Kinnunen (`arXiv:2601.21594v1`):

* The sharp two-parameter constants $C_p = \max\{p, (2^p - 2)/2^{p-2}\}$ and
  $C'_p = (2^p - 2)/2^{p-2}$ (`cpConst`, `cpPrimeConst`).
* The extremization of $\varphi_p(t) = ((1 + t)^p - 1 - t^p)/(t(1 + t)^{p-2})$ on $(0, 1]$,
  together with its two-variable and $n$-variable power-sum consequences.
* The two-variable Ivanisvili--Mooney inequalities on $[0, \infty)^2$ across $p \in [0, 1]$,
  $[1, 2]$, and $[2, \infty)$, and the hyperbolic-cosine gap comparison showing when the
  one-sided $L^p$ bounds improve on the Ivanisvili--Mooney scalar envelope.
* Convexity, secant-scaling, monotonicity, and Lipschitz bounds for $(1 + t)^p - 1 - t^p$ and
  $(1 + t)^p - t^p$.

## Main declarations

* `Papers.arxiv_2601_21594.cpConst`, `Papers.arxiv_2601_21594.cpConst_def`,
  `Papers.arxiv_2601_21594.cpPrimeConst`, `Papers.arxiv_2601_21594.cpPrimeConst_def`,
  `Papers.arxiv_2601_21594.cpConst_nonneg`, `Papers.arxiv_2601_21594.cpPrimeConst_nonneg`,
  `Papers.arxiv_2601_21594.cpPrimeConst_one`, `Papers.arxiv_2601_21594.cpConst_two`,
  `Papers.arxiv_2601_21594.cpPrimeConst_two`, `Papers.arxiv_2601_21594.cpConst_three`.
* `Papers.arxiv_2601_21594.phiRatio`, `Papers.arxiv_2601_21594.phiRatio_def`,
  `Papers.arxiv_2601_21594.phiRatio_one`, `Papers.arxiv_2601_21594.phiRatio_le_cpConst`,
  `Papers.arxiv_2601_21594.isLUB_phiRatio`, `Papers.arxiv_2601_21594.sSup_phiRatio`,
  `Papers.arxiv_2601_21594.cpPrimeConst_le_phiRatio`, `Papers.arxiv_2601_21594.isGLB_phiRatio`,
  `Papers.arxiv_2601_21594.sInf_phiRatio`.
* `Papers.arxiv_2601_21594.rpow_add_le_add_rpow_add_cpConst`,
  `Papers.arxiv_2601_21594.rpow_add_ge_add_rpow_add_cpPrimeConst`,
  `Papers.arxiv_2601_21594.pairProdSum`, `Papers.arxiv_2601_21594.pairProdSum_def`,
  `Papers.arxiv_2601_21594.pairProdSum_zero`, `Papers.arxiv_2601_21594.pairProdSum_succ`,
  `Papers.arxiv_2601_21594.pairProdSum_nonneg`,
  `Papers.arxiv_2601_21594.rpow_sum_le_sum_rpow_add_cpConst`,
  `Papers.arxiv_2601_21594.rpow_sum_ge_sum_rpow_add_cpPrimeConst`.
* `Papers.arxiv_2601_21594.rpow_add_ge_mooney`, `Papers.arxiv_2601_21594.rpow_add_le_mooney`,
  `Papers.arxiv_2601_21594.rpow_add_ge_mooney_of_le_one`,
  `Papers.arxiv_2601_21594.mooneyScalarCoeff`, `Papers.arxiv_2601_21594.mooneyScalarCoeff_def`,
  `Papers.arxiv_2601_21594.mooneyScalarRHS`, `Papers.arxiv_2601_21594.mooneyScalarRHS_def`,
  `Papers.arxiv_2601_21594.lt_mooneyScalarRHS_of_two_lt`,
  `Papers.arxiv_2601_21594.mooneyScalarRHS_lt_of_lt_two`.
* `Papers.arxiv_2601_21594.convexOn_rpow_add_one_sub_rpow`,
  `Papers.arxiv_2601_21594.rpow_add_one_sub_mul_le`,
  `Papers.arxiv_2601_21594.abs_rpow_add_one_sub_rpow_sub_le`,
  `Papers.arxiv_2601_21594.strictMonoOn_rpow_add_one_sub_rpow`.

## Source correspondence

* `pams.tex` (`arXiv:2601.21594`):
  * Eq. (1.8) (line 285): `cpConst`, `cpPrimeConst`.
  * Lemma 3.1 (lines 576--600), Eqs. (3.1)--(3.4): `phiRatio` extremization and
    two-variable / finite-sum power inequalities.
  * Eq. (2.4) (line 466) and Example 2.5 (line 558):
    `rpow_add_ge_mooney`, `rpow_add_le_mooney`, `rpow_add_ge_mooney_of_le_one`,
    `mooneyScalarCoeff`, `mooneyScalarRHS`, `lt_mooneyScalarRHS_of_two_lt`,
    `mooneyScalarRHS_lt_of_lt_two`.
  * Line 441 and Eq. (2.6) (line 511): `convexOn_rpow_add_one_sub_rpow`,
    `rpow_add_one_sub_mul_le`, `abs_rpow_add_one_sub_rpow_sub_le`,
    `strictMonoOn_rpow_add_one_sub_rpow`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Real Set
open scoped Interval Topology

namespace Papers.arxiv_2601_21594

/-! ### Constants $C_p$ and $C'_p$ -/

/-- The upper-bound constant $C_p = \max\{p, (2^p - 2) / 2^{p-2}\}$ for $p$-th powers of sums. -/
@[expose] noncomputable def cpConst (p : ℝ) : ℝ := max p ((2 ^ p - 2) / 2 ^ (p - 2))

/-- Definitional expansion of `Real.cpConst`. -/
theorem cpConst_def (p : ℝ) : cpConst p = max p ((2 ^ p - 2) / 2 ^ (p - 2)) := rfl

/-- The lower-bound constant $C'_p = (2^p - 2) / 2^{p-2}$ for $p$-th powers of sums. -/
@[expose] noncomputable def cpPrimeConst (p : ℝ) : ℝ := (2 ^ p - 2) / 2 ^ (p - 2)

/-- Definitional expansion of `Real.cpPrimeConst`. -/
theorem cpPrimeConst_def (p : ℝ) : cpPrimeConst p = (2 ^ p - 2) / 2 ^ (p - 2) := rfl

/-- Nonnegativity of `Real.cpConst p` for `0 ≤ p`. -/
theorem cpConst_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ cpConst p := hp.trans (le_max_left _ _)

/-- Nonnegativity of `Real.cpPrimeConst p` for `1 ≤ p`. -/
theorem cpPrimeConst_nonneg {p : ℝ} (hp : 1 ≤ p) : 0 ≤ cpPrimeConst p := by
  have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le one_le_two hp
  exact div_nonneg (sub_nonneg.mpr h2p) (by positivity)

/-- Evaluation `Real.cpPrimeConst 1 = 0`. -/
@[simp] theorem cpPrimeConst_one : cpPrimeConst 1 = 0 := by rw [cpPrimeConst_def]; norm_num

/-- Evaluation `Real.cpPrimeConst 2 = 2`. -/
@[simp] theorem cpPrimeConst_two : cpPrimeConst 2 = 2 := by rw [cpPrimeConst_def]; norm_num

/-- Evaluation `Real.cpConst 2 = 2`. -/
@[simp] theorem cpConst_two : cpConst 2 = 2 := by rw [cpConst_def]; norm_num

/-- Evaluation `Real.cpConst 3 = 3`. -/
@[simp] theorem cpConst_three : cpConst 3 = 3 := by rw [cpConst_def]; norm_num

/-! ### Extremization of `phiRatio` and finite-sum power inequalities -/

/-- The ratio $((1 + t)^p - 1 - t^p) / (t (1 + t)^{p - 2})$ governing two-term power bounds. -/
@[expose] noncomputable def phiRatio (p t : ℝ) : ℝ :=
  ((1 + t) ^ p - 1 - t ^ p) / (t * (1 + t) ^ (p - 2))

/-- Definitional expansion of `Real.phiRatio`. -/
theorem phiRatio_def (p t : ℝ) :
    phiRatio p t = ((1 + t) ^ p - 1 - t ^ p) / (t * (1 + t) ^ (p - 2)) := rfl

/-- Evaluation of `Real.phiRatio` at `t = 1`. -/
@[simp] theorem phiRatio_one (p : ℝ) : phiRatio p 1 = cpPrimeConst p := by
  rw [phiRatio_def, cpPrimeConst_def]; norm_num; ring

private lemma intervalIntegrable_phiIntegrand {p s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntervalIntegrable
      (fun u : ℝ ↦ (s + u * (1 - s)) ^ (p - 2) + ((1 - s) + u * s) ^ (p - 2)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (ContinuousOn.add ?_ ?_)
  · exact ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
      Or.inl (add_pos_of_pos_of_nonneg hs0 (mul_nonneg hu.1 (sub_nonneg.mpr hs1.le))).ne'
  · exact ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
      Or.inl (add_pos_of_pos_of_nonneg (sub_pos.mpr hs1) (mul_nonneg hu.1 hs0.le)).ne'

private lemma integral_affine_rpow {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : r ≠ 0) :
    ∫ u in (0 : ℝ)..1, (a + u * b) ^ (r - 1) = ((a + b) ^ r - a ^ r) / (r * b) := by
  have hpos : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < a + u * b := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg hu.1 hb.le)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ (a + u * b) ^ r / (r * b)) ((a + u * b) ^ (r - 1)) u := by
    intro u hu
    have haff : HasDerivAt (fun x : ℝ ↦ a + x * b) b u := by
      simpa using ((hasDerivAt_id u).mul_const b).const_add a
    convert (haff.rpow_const (p := r) (Or.inl (hpos u hu).ne')).div_const (r * b) using 1
    field_simp [hr, hb.ne']
  have hcont : ContinuousOn (fun u : ℝ ↦ (a + u * b) ^ (r - 1)) (uIcc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (hpos u hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [sub_div]

private lemma phiRatio_eq_integral {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    let s := 1 / (1 + t)
    phiRatio p t =
      (p - 1) * ∫ u in (0 : ℝ)..1,
        ((s + u * (1 - s)) ^ (p - 2) + ((1 - s) + u * s) ^ (p - 2)) := by
  intro s
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_lt : s < 1 := by dsimp [s]; rw [div_lt_one (by linarith)]; linarith
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  have hp1 : p - 1 ≠ 0 := by linarith
  have hphi_unit : phiRatio p t = (1 - s ^ p - (1 - s) ^ p) / (s * (1 - s)) := by
    have ht_eq : t = (1 - s) / s := by dsimp [s]; field_simp; ring
    have h1t_eq : 1 + t = s⁻¹ := by dsimp [s]; field_simp
    have hsp_ne : s ^ p ≠ 0 := (rpow_pos_of_pos hs_pos p).ne'
    have hp2 : s ^ p / s ^ (p - 2) = s ^ (2 : ℕ) := by
      rw [← rpow_sub hs_pos, show p - (p - 2) = 2 by ring, rpow_ofNat]
    rw [phiRatio_def, h1t_eq, ht_eq, inv_rpow hs_pos.le, inv_rpow hs_pos.le,
      div_rpow h1s_pos.le hs_pos.le, ← mul_div_mul_left _ _ hsp_ne]
    have hden : s ^ p * ((1 - s) / s * (s ^ (p - 2))⁻¹) = s * (1 - s) := by
      calc s ^ p * ((1 - s) / s * (s ^ (p - 2))⁻¹)
          = (s ^ p / s ^ (p - 2)) * ((1 - s) / s) := by ring
        _ = s ^ (2 : ℕ) * ((1 - s) / s) := by rw [hp2]
        _ = s * (1 - s) := by field_simp [hs_pos.ne']
    have hnum : s ^ p * ((s ^ p)⁻¹ - 1 - (1 - s) ^ p / s ^ p) = 1 - s ^ p - (1 - s) ^ p := by
      field_simp [hsp_ne]
    rw [hden, hnum]
  have hc1 : ContinuousOn (fun u : ℝ ↦ (s + u * (1 - s)) ^ (p - 2)) (uIcc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu
      exact Or.inl (add_pos_of_pos_of_nonneg hs_pos (mul_nonneg hu.1 h1s_pos.le)).ne'
  have hc2 : ContinuousOn (fun u : ℝ ↦ ((1 - s) + u * s) ^ (p - 2)) (uIcc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu
      exact Or.inl (add_pos_of_pos_of_nonneg h1s_pos (mul_nonneg hu.1 hs_pos.le)).ne'
  have hi1 := integral_affine_rpow hs_pos h1s_pos hp1
  have hi2 := integral_affine_rpow h1s_pos hs_pos hp1
  rw [show p - 1 - 1 = p - 2 by ring, show s + (1 - s) = 1 by ring, one_rpow] at hi1
  rw [show p - 1 - 1 = p - 2 by ring, show (1 - s) + s = 1 by ring, one_rpow] at hi2
  rw [hphi_unit, intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable,
    hi1, hi2]
  have hsp : s ^ p = s * s ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, rpow_add hs_pos, rpow_one]
  have h1sp : (1 - s) ^ p = (1 - s) * (1 - s) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, rpow_add h1s_pos, rpow_one]
  have hA : (p - 1) * ((1 - s ^ (p - 1)) / ((p - 1) * (1 - s))) = (1 - s ^ (p - 1)) / (1 - s) := by
    field_simp [hp1]
  have hB : (p - 1) * ((1 - (1 - s) ^ (p - 1)) / ((p - 1) * s)) =
      (1 - (1 - s) ^ (p - 1)) / s := by field_simp [hp1]
  rw [mul_add, hA, hB, div_add_div _ _ h1s_pos.ne' hs_pos.ne', hsp, h1sp]
  ring

private lemma rpow_add_le_two_mul_mid {q x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ q + y ^ q ≤ 2 * ((x + y) / 2) ^ q := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · simp; norm_num
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![x ^ q, y ^ q]
    (by simp [Fin.forall_fin_two]) (by simp [Fin.sum_univ_two]; norm_num)
    (by simp [Fin.forall_fin_two, rpow_nonneg hx, rpow_nonneg hy]) ((one_le_div hq_pos).mpr hq1)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hmean
  rw [← rpow_mul hx, mul_one_div_cancel hq_pos.ne', rpow_one,
    ← rpow_mul hy, mul_one_div_cancel hq_pos.ne', rpow_one] at hmean
  have hrhs := rpow_le_rpow (by positivity) hmean hq0
  rw [← rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', rpow_one,
    show (1 / 2 : ℝ) * x + 1 / 2 * y = (x + y) / 2 by ring] at hrhs
  linarith [hrhs]

private lemma phiRatio_le_cpPrimeConst_of_le_three {p t : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    (ht : t ∈ Ioc 0 1) : phiRatio p t ≤ cpPrimeConst p := by
  have hp1 : 1 < p := by linarith
  let s : ℝ := 1 / (1 + t)
  have hs_pos : 0 < s := by dsimp [s]; exact div_pos one_pos (by linarith [ht.1])
  have hs_lt : s < 1 := by dsimp [s]; rw [div_lt_one (by linarith [ht.1])]; linarith [ht.1]
  rw [phiRatio_eq_integral hp1 ht.1, ← phiRatio_one p, phiRatio_eq_integral hp1 one_pos]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_phiIntegrand hs_pos hs_lt)
    (intervalIntegrable_phiIntegrand (by norm_num) (by norm_num)) fun u hu ↦ ?_
  have ha : 0 ≤ s + u * (1 - s) :=
    add_nonneg hs_pos.le (mul_nonneg hu.1 (sub_nonneg.mpr hs_lt.le))
  have hb : 0 ≤ (1 - s) + u * s :=
    add_nonneg (sub_nonneg.mpr hs_lt.le) (mul_nonneg hu.1 hs_pos.le)
  have hmid := rpow_add_le_two_mul_mid (sub_nonneg.mpr hp2) (by linarith) ha hb
  rw [show (s + u * (1 - s) + ((1 - s) + u * s)) / 2 =
    (1 : ℝ) / (1 + 1) + u * (1 - 1 / (1 + 1)) by ring] at hmid
  rw [show (1 : ℝ) - 1 / (1 + 1) + u * (1 / (1 + 1)) =
    (1 : ℝ) / (1 + 1) + u * (1 - 1 / (1 + 1)) by ring]
  linarith [hmid]

private lemma phiRatio_le_self_of_three_le {p t : ℝ} (hp3 : 3 ≤ p) (ht : t ∈ Ioc 0 1) :
    phiRatio p t ≤ p := by
  have hp1 : 1 < p := by linarith
  let s : ℝ := 1 / (1 + t)
  have hs_pos : 0 < s := by dsimp [s]; exact div_pos one_pos (by linarith [ht.1])
  have hs_lt : s < 1 := by dsimp [s]; rw [div_lt_one (by linarith [ht.1])]; linarith [ht.1]
  have h1s_nonneg : 0 ≤ 1 - s := sub_nonneg.mpr hs_lt.le
  have hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ (p - 2)) := convexOn_rpow (by linarith)
  rw [phiRatio_eq_integral hp1 ht.1]
  have hint_le : ∫ u in (0 : ℝ)..1,
      ((s + u * (1 - s)) ^ (p - 2) + ((1 - s) + u * s) ^ (p - 2)) ≤
      ∫ u in (0 : ℝ)..1, (1 + u ^ (p - 2)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_phiIntegrand hs_pos hs_lt)
      (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (continuousOn_const.add
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith)))) fun u hu ↦ ?_
    have ha := hconv.2 (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hu.1) hs_pos.le h1s_nonneg (by ring)
    have hb := hconv.2 (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hu.1) h1s_nonneg hs_pos.le (by ring)
    simp only [smul_eq_mul, one_rpow] at ha hb
    rw [show s + u * (1 - s) = s * 1 + (1 - s) * u by ring,
      show 1 - s + u * s = (1 - s) * 1 + s * u by ring]
    linarith [ha, hb]
  have hi : ∫ u in (0 : ℝ)..1, u ^ (p - 2) = 1 / (p - 1) := by
    rw [integral_rpow (Or.inl (by linarith)), show p - 2 + 1 = p - 1 by ring,
      zero_rpow (by linarith), one_rpow, sub_zero]
  have hint_rhs : ∫ u in (0 : ℝ)..1, (1 + u ^ (p - 2)) = p / (p - 1) := by
    have hcont : IntervalIntegrable (fun u : ℝ ↦ u ^ (p - 2)) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith))
    have hadd : (∫ u in (0 : ℝ)..1, (1 : ℝ) + u ^ (p - 2)) =
        (∫ _ in (0 : ℝ)..1, (1 : ℝ)) + ∫ u in (0 : ℝ)..1, u ^ (p - 2) :=
      intervalIntegral.integral_add intervalIntegrable_const hcont
    rw [hadd, intervalIntegral.integral_const, sub_zero, one_smul, hi]
    field_simp [show p - 1 ≠ 0 by linarith]; ring
  calc
    (p - 1) * ∫ u in (0 : ℝ)..1, ((s + u * (1 - s)) ^ (p - 2) + ((1 - s) + u * s) ^ (p - 2))
        ≤ (p - 1) * ∫ u in (0 : ℝ)..1, (1 + u ^ (p - 2)) :=
      mul_le_mul_of_nonneg_left hint_le (by linarith)
    _ = p := by rw [hint_rhs]; field_simp [show p - 1 ≠ 0 by linarith]

private lemma tendsto_phiRatio_nhdsGT {p : ℝ} (hp : 1 < p) :
    Tendsto (phiRatio p) (𝓝[>] 0) (𝓝 p) := by
  have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := p) (Or.inl (by norm_num))
  have h1 : Tendsto (fun t : ℝ ↦ ((1 + t) ^ p - 1) / t) (𝓝[>] 0) (𝓝 p) := by
    simpa [slope_def_field, zero_add, one_rpow, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have h2 : Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ (p - 1)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
    simpa [zero_rpow (by linarith : p - 1 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun t : ℝ ↦ (1 + t) ^ (p - 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (ContinuousAt.rpow_const (by fun_prop)
      (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ ↦ (((1 + t) ^ p - 1) / t - t ^ (p - 1)) / (1 + t) ^ (p - 2))
      (𝓝[>] 0) (𝓝 p) := by
    have hdiv := (h1.sub h2).div h3 one_ne_zero
    simp only [sub_zero, div_one] at hdiv
    exact hdiv
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have htp : t ^ p = t * t ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, rpow_add ht, rpow_one]
  rw [phiRatio_def, htp]; field_simp [ht.ne']

/-- For `2 ≤ p` and `t ∈ (0, 1]`, `Real.phiRatio p t ≤ Real.cpConst p`. -/
theorem phiRatio_le_cpConst {p t : ℝ} (hp : 2 ≤ p) (ht : t ∈ Ioc 0 1) :
    phiRatio p t ≤ cpConst p := by
  rcases le_total p 3 with hp3 | hp3
  · exact (phiRatio_le_cpPrimeConst_of_le_three hp hp3 ht).trans (le_max_right _ _)
  · exact (phiRatio_le_self_of_three_le hp3 ht).trans (le_max_left _ _)

/-- For `2 ≤ p`, `Real.cpConst p` is the least upper bound of `Real.phiRatio p '' Set.Ioc 0 1`. -/
theorem isLUB_phiRatio {p : ℝ} (hp : 2 ≤ p) : IsLUB (phiRatio p '' Ioc 0 1) (cpConst p) := by
  refine ⟨by rintro _ ⟨t, ht, rfl⟩; exact phiRatio_le_cpConst hp ht, fun b hb ↦ ?_⟩
  rcases le_total p 3 with hp3 | hp3
  · have h_ev : ∀ᶠ t in 𝓝[>] 0, phiRatio p t ≤ cpPrimeConst p := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact phiRatio_le_cpPrimeConst_of_le_three hp hp3 ht
    rw [show cpConst p = cpPrimeConst p from
      max_eq_right (le_of_tendsto (tendsto_phiRatio_nhdsGT (by linarith)) h_ev), ← phiRatio_one p]
    exact hb ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  · have hcp1 : cpPrimeConst p ≤ p := by
      rw [← phiRatio_one p]; exact phiRatio_le_self_of_three_le hp3 ⟨zero_lt_one, le_rfl⟩
    rw [show cpConst p = p from max_eq_left hcp1]
    have h_ev : ∀ᶠ t in 𝓝[>] 0, phiRatio p t ≤ b := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact hb ⟨t, ht, rfl⟩
    exact le_of_tendsto (tendsto_phiRatio_nhdsGT (by linarith)) h_ev

/-- For `2 ≤ p`, `sSup (Real.phiRatio p '' Set.Ioc 0 1) = Real.cpConst p`. -/
theorem sSup_phiRatio {p : ℝ} (hp : 2 ≤ p) : sSup (phiRatio p '' Ioc 0 1) = cpConst p :=
  (isLUB_phiRatio hp).csSup_eq ⟨phiRatio p 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩

/-- For `1 ≤ p ≤ 2` and `t ∈ (0, 1]`, `Real.cpPrimeConst p ≤ Real.phiRatio p t`. -/
theorem cpPrimeConst_le_phiRatio {p t : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (ht : t ∈ Ioc 0 1) :
    cpPrimeConst p ≤ phiRatio p t := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · simp [phiRatio_def]
  let s : ℝ := 1 / (1 + t)
  have hs_pos : 0 < s := by dsimp [s]; exact div_pos one_pos (by linarith [ht.1])
  have hs_lt : s < 1 := by dsimp [s]; rw [div_lt_one (by linarith [ht.1])]; linarith [ht.1]
  have hconv : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x ^ (p - 2)) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx))
      (f' := fun x ↦ (p - 2) * x ^ (p - 3))
      (f'' := fun x ↦ (p - 2) * (p - 3) * x ^ (p - 4))
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        simpa [show p - 2 - 1 = p - 3 by ring] using
          (hasDerivAt_rpow_const (p := p - 2) (Or.inl hx.ne')).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        convert ((hasDerivAt_rpow_const (p := p - 3) (Or.inl hx.ne')).const_mul
          (p - 2)).hasDerivWithinAt using 1
        · rw [show p - 3 - 1 = p - 4 by ring]; ring)
      fun x hx ↦ by
        rw [interior_Ioi] at hx
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          (rpow_nonneg hx.le _)
  rw [← phiRatio_one p, phiRatio_eq_integral hp1_lt one_pos, phiRatio_eq_integral hp1_lt ht.1]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_phiIntegrand (by norm_num) (by norm_num))
    (intervalIntegrable_phiIntegrand hs_pos hs_lt) fun u hu ↦ ?_
  have ha : 0 < s + u * (1 - s) :=
    add_pos_of_pos_of_nonneg hs_pos (mul_nonneg hu.1 (sub_nonneg.mpr hs_lt.le))
  have hb : 0 < (1 - s) + u * s :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hs_lt) (mul_nonneg hu.1 hs_pos.le)
  have hmid :=
    hconv.2 ha hb (by positivity) (by positivity) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hmid
  rw [show 1 / 2 * (s + u * (1 - s)) + 1 / 2 * ((1 - s) + u * s) =
    1 / (1 + 1) + u * (1 - 1 / (1 + 1)) by ring] at hmid
  rw [show (1 : ℝ) - 1 / (1 + 1) + u * (1 / (1 + 1)) =
    (1 : ℝ) / (1 + 1) + u * (1 - 1 / (1 + 1)) by ring]
  linarith [hmid]

/-- For `1 ≤ p ≤ 2`, `Real.cpPrimeConst p` is the greatest lower bound of
`Real.phiRatio p '' Set.Ioc 0 1`. -/
theorem isGLB_phiRatio {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    IsGLB (phiRatio p '' Ioc 0 1) (cpPrimeConst p) := by
  refine ⟨by rintro _ ⟨t, ht, rfl⟩; exact cpPrimeConst_le_phiRatio hp1 hp2 ht, fun b hb ↦ ?_⟩
  rw [← phiRatio_one p]; exact hb ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩

/-- For `1 ≤ p ≤ 2`, `sInf (Real.phiRatio p '' Set.Ioc 0 1) = Real.cpPrimeConst p`. -/
theorem sInf_phiRatio {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    sInf (phiRatio p '' Ioc 0 1) = cpPrimeConst p :=
  (isGLB_phiRatio hp1 hp2).csInf_eq ⟨phiRatio p 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩

private lemma phiRatio_mul_scale {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ p - a ^ p - b ^ p = phiRatio p (b / a) * (a + b) ^ (p - 2) * (a * b) := by
  have hden : (b / a) * (1 + b / a) ^ (p - 2) ≠ 0 := by positivity
  rw [phiRatio_def, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hden]
  have hL : a ^ p * (1 + b / a) ^ p = (a + b) ^ p := by
    rw [← mul_rpow ha.le (by positivity), mul_add, mul_one, mul_div_cancel₀ _ ha.ne']
  have hR1 : a ^ p * (b / a) ^ p = b ^ p := by
    rw [← mul_rpow ha.le (by positivity), mul_div_cancel₀ _ ha.ne']
  have hap2 : a ^ p = a ^ (p - 2) * a ^ (2 : ℕ) := by
    rw [← rpow_natCast, ← rpow_add ha, show p - 2 + (2 : ℕ) = p by ring]
  have h1ba : a ^ (p - 2) * (1 + b / a) ^ (p - 2) = (a + b) ^ (p - 2) := by
    rw [← mul_rpow ha.le (by positivity), mul_add, mul_one, mul_div_cancel₀ _ ha.ne']
  have hscale : a ^ p * ((b / a) * (1 + b / a) ^ (p - 2)) = (a + b) ^ (p - 2) * (a * b) := by
    calc a ^ p * ((b / a) * (1 + b / a) ^ (p - 2))
        = (a ^ (p - 2) * (1 + b / a) ^ (p - 2)) * (a ^ (2 : ℕ) * (b / a)) := by rw [hap2]; ring
      _ = (a + b) ^ (p - 2) * (a * b) := by rw [h1ba]; field_simp [ha.ne']
  have hnum : (a + b) ^ p - a ^ p - b ^ p = a ^ p * ((1 + b / a) ^ p - 1 - (b / a) ^ p) := by
    rw [mul_sub, mul_sub, hL, mul_one, hR1]
  rw [hnum, show ((1 + b / a) ^ p - 1 - (b / a) ^ p) * (a + b) ^ (p - 2) * (a * b) =
      ((1 + b / a) ^ p - 1 - (b / a) ^ p) * ((a + b) ^ (p - 2) * (a * b)) by ring, ← hscale]
  ring

/-- Two-variable upper power inequality (`2 ≤ p`):
`(a + b) ^ p ≤ a ^ p + b ^ p + Real.cpConst p * (a + b) ^ (p - 2) * (a * b)`. -/
theorem rpow_add_le_add_rpow_add_cpConst {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ a ^ p + b ^ p + cpConst p * (a + b) ^ (p - 2) * (a * b) := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [add_comm, mul_comm] using this hb ha (le_of_not_ge hba)
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show p ≠ 0 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show p ≠ 0 by linarith]
  have hphi := phiRatio_le_cpConst hp ⟨div_pos hb_pos ha_pos, (div_le_one ha_pos).mpr hba⟩
  have hmul := mul_le_mul_of_nonneg_right hphi
    (mul_nonneg (rpow_nonneg (add_nonneg ha hb) (p - 2)) (mul_nonneg ha hb))
  have hid := phiRatio_mul_scale (p := p) ha_pos hb_pos
  linarith [hmul, hid]

/-- Two-variable lower power inequality (`1 ≤ p ≤ 2`):
`a ^ p + b ^ p + Real.cpPrimeConst p * (a * b) / (a + b) ^ (2 - p) ≤ (a + b) ^ p`. -/
theorem rpow_add_ge_add_rpow_add_cpPrimeConst {p a b : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + b ^ p + cpPrimeConst p * (a * b) / (a + b) ^ (2 - p) ≤ (a + b) ^ p := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [add_comm, mul_comm] using this hb ha (le_of_not_ge hba)
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show p ≠ 0 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show p ≠ 0 by linarith]
  have hphi := cpPrimeConst_le_phiRatio hp1 hp2
    ⟨div_pos hb_pos ha_pos, (div_le_one ha_pos).mpr hba⟩
  have hmul := mul_le_mul_of_nonneg_right hphi
    (mul_nonneg (rpow_nonneg (add_nonneg ha hb) (p - 2)) (mul_nonneg ha hb))
  have hneg : (a + b) ^ (p - 2) = ((a + b) ^ (2 - p))⁻¹ := by
    rw [← rpow_neg (by positivity), neg_sub]
  have hid := phiRatio_mul_scale (p := p) ha_pos hb_pos
  rw [hneg] at hmul hid
  have hrew : cpPrimeConst p * ((a + b) ^ (2 - p))⁻¹ * (a * b) =
      cpPrimeConst p * (a * b) / (a + b) ^ (2 - p) := by ring
  linarith [hmul, hid, hrew]

/-- The sum of all off-diagonal unordered pairs `∑_{0 ≤ i < j < n} a i * a j`. -/
@[expose] noncomputable def pairProdSum (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ioo i n, a i * a j

/-- Definitional expansion of `Real.pairProdSum`. -/
theorem pairProdSum_def (n : ℕ) (a : ℕ → ℝ) :
    pairProdSum n a = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ioo i n, a i * a j := rfl

/-- Evaluation `Real.pairProdSum 0 a = 0`. -/
@[simp] theorem pairProdSum_zero (a : ℕ → ℝ) : pairProdSum 0 a = 0 := by simp [pairProdSum_def]

/-- Inductive step for `Real.pairProdSum` on `n + 1`. -/
theorem pairProdSum_succ (n : ℕ) (a : ℕ → ℝ) :
    pairProdSum (n + 1) a = pairProdSum n a + (∑ i ∈ Finset.range n, a i) * a n := by
  have hlast : Finset.Ioo n (n + 1) = ∅ := by
    ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
  rw [pairProdSum_def, Finset.sum_range_succ, hlast, Finset.sum_empty, add_zero]
  have hsum : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ioo i (n + 1), a i * a j =
      ∑ i ∈ Finset.range n, (∑ j ∈ Finset.Ioo i n, a i * a j + a i * a n) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    rw [show Finset.Ioo i (n + 1) = insert n (Finset.Ioo i n) by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ioo]; omega, Finset.sum_insert (by simp),
      add_comm]
  rw [hsum, Finset.sum_add_distrib, ← pairProdSum_def, ← Finset.sum_mul]

/-- Nonnegativity of `Real.pairProdSum n a` for sequences nonnegative on `0 .. n - 1`. -/
theorem pairProdSum_nonneg {n : ℕ} {a : ℕ → ℝ} (ha : ∀ j < n, 0 ≤ a j) : 0 ≤ pairProdSum n a :=
  Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
    mul_nonneg (ha i (Finset.mem_range.mp hi)) (ha j (Finset.mem_Ioo.mp hj).2)

/-- Finite-sum upper power inequality (`2 ≤ p`):
`(∑_{j < n} a j) ^ p ≤ ∑_{j < n} a j ^ p + cpConst p * (∑_{j < n} a j) ^ (p - 2) * S_2`
where `S_2 = pairProdSum n a`. -/
theorem rpow_sum_le_sum_rpow_add_cpConst {p : ℝ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j < n, 0 ≤ a j) :
    (∑ j ∈ Finset.range n, a j) ^ p ≤
      ∑ j ∈ Finset.range n, a j ^ p +
        cpConst p * (∑ j ∈ Finset.range n, a j) ^ (p - 2) * pairProdSum n a := by
  induction n with
  | zero => simp [show p ≠ 0 by linarith]
  | succ n ih =>
    have ha_n : ∀ j < n, 0 ≤ a j := fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)
    have han : 0 ≤ a n := ha n (Nat.lt_succ_self n)
    have hSn : 0 ≤ ∑ j ∈ Finset.range n, a j :=
      Finset.sum_nonneg fun j hj ↦ ha_n j (Finset.mem_range.mp hj)
    have hS_mono : (∑ j ∈ Finset.range n, a j) ^ (p - 2) ≤
        (∑ j ∈ Finset.range n, a j + a n) ^ (p - 2) :=
      rpow_le_rpow hSn (le_add_of_nonneg_right han) (by linarith)
    have hterm : cpConst p * (∑ j ∈ Finset.range n, a j) ^ (p - 2) * pairProdSum n a ≤
        cpConst p * (∑ j ∈ Finset.range n, a j + a n) ^ (p - 2) * pairProdSum n a := by
      have hcp := cpConst_nonneg (by linarith : 0 ≤ p)
      have hpps := pairProdSum_nonneg ha_n
      gcongr
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pairProdSum_succ]
    linarith [ih ha_n, rpow_add_le_add_rpow_add_cpConst hp hSn han]

/-- Finite-sum lower power inequality (`1 ≤ p ≤ 2`) when `∑_{j < n} a j ≠ 0`. -/
theorem rpow_sum_ge_sum_rpow_add_cpPrimeConst {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ}
    {a : ℕ → ℝ} (ha : ∀ j < n, 0 ≤ a j) (hsum : ∑ j ∈ Finset.range n, a j ≠ 0) :
    ∑ j ∈ Finset.range n, a j ^ p +
        cpPrimeConst p * pairProdSum n a / (∑ j ∈ Finset.range n, a j) ^ (2 - p) ≤
      (∑ j ∈ Finset.range n, a j) ^ p := by
  induction n with
  | zero => exact absurd (by simp) hsum
  | succ n ih =>
    have ha_n : ∀ j < n, 0 ≤ a j := fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)
    have han : 0 ≤ a n := ha n (Nat.lt_succ_self n)
    have hSn : 0 ≤ ∑ j ∈ Finset.range n, a j :=
      Finset.sum_nonneg fun j hj ↦ ha_n j (Finset.mem_range.mp hj)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pairProdSum_succ]
    rcases eq_or_lt_of_le hSn with hSn0 | hSn_pos
    · have ha0 : ∀ j ∈ Finset.range n, a j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ ha_n j (Finset.mem_range.mp hj)).mp hSn0.symm
      have hr0 : ∑ j ∈ Finset.range n, a j ^ p = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [ha0 j hj, zero_rpow (by linarith)]
      have hpps0 : pairProdSum n a = 0 := by
        rw [pairProdSum_def]
        exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦
          by rw [ha0 i hi, zero_mul]
      rw [← hSn0, hr0, hpps0]; simp
    · have hden_pos : 0 < (∑ j ∈ Finset.range n, a j) ^ (2 - p) := rpow_pos_of_pos hSn_pos _
      have hden_le : (∑ j ∈ Finset.range n, a j) ^ (2 - p) ≤
          (∑ j ∈ Finset.range n, a j + a n) ^ (2 - p) :=
        rpow_le_rpow hSn (le_add_of_nonneg_right han) (by linarith)
      have hterm : cpPrimeConst p * pairProdSum n a / (∑ j ∈ Finset.range n, a j + a n) ^ (2 - p) ≤
          cpPrimeConst p * pairProdSum n a / (∑ j ∈ Finset.range n, a j) ^ (2 - p) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
          ((inv_le_inv₀ (hden_pos.trans_le hden_le) hden_pos).mpr hden_le)
          (mul_nonneg (cpPrimeConst_nonneg hp1) (pairProdSum_nonneg ha_n))
      have hsplit : cpPrimeConst p * (pairProdSum n a + (∑ i ∈ Finset.range n, a i) * a n) /
          (∑ j ∈ Finset.range n, a j + a n) ^ (2 - p) =
          cpPrimeConst p * pairProdSum n a / (∑ j ∈ Finset.range n, a j + a n) ^ (2 - p) +
            cpPrimeConst p * ((∑ i ∈ Finset.range n, a i) * a n) /
              (∑ j ∈ Finset.range n, a j + a n) ^ (2 - p) := by ring
      linarith [ih ha_n hSn_pos.ne', rpow_add_ge_add_rpow_add_cpPrimeConst hp1 hp2 hSn han]

/-! ### Ivanisvili--Mooney inequalities and hyperbolic-cosine comparison -/

private lemma hasDerivAt_cosh_real (x : ℝ) : HasDerivAt cosh (sinh x) x := by
  have h := ((hasDerivAt_exp x).add ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  convert h using 1
  · ext z; simp [cosh_eq]
  · simp [sinh_eq]; ring

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < sinh x := by
  rw [sinh_eq]; linarith [one_lt_exp_iff.mpr hx, exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)]

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sinh x := by
  rw [sinh_eq]; linarith [one_le_exp hx, exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

private lemma one_le_cosh_real (x : ℝ) : 1 ≤ cosh x := by
  rw [← abs_of_nonneg zero_le_one, ← abs_of_nonneg (cosh_pos x).le, ← sq_le_sq]
  linarith [cosh_sq_sub_sinh_sq x, sq_nonneg (sinh x)]

private lemma cosh_lt_cosh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : cosh x < cosh y :=
  (strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) continuous_cosh.continuousOn
    (fun z _ ↦ (hasDerivAt_cosh_real z).hasDerivWithinAt)
    fun z hz ↦ sinh_pos_of_pos (by simpa using hz))
    (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hxy.le)) hxy

private noncomputable def mooneyAux (p t : ℝ) : ℝ := (1 + t) ^ p - (1 - t) ^ p

private lemma continuousOn_mooneyAux {p : ℝ} (hp : 0 < p) :
    ContinuousOn (mooneyAux p) (Icc 0 1) :=
  (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (by linarith [hx.1])).sub
    (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr hp.le)

private lemma hasDerivAt_mooneyAux {p t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (mooneyAux p) (p * (1 + t) ^ (p - 1) + p * (1 - t) ^ (p - 1)) t ∧
      HasDerivAt (fun u ↦ p * (1 + u) ^ (p - 1) + p * (1 - u) ^ (p - 1))
        (p * (p - 1) * ((1 + t) ^ (p - 2) - (1 - t) ^ (p - 2))) t := by
  have h1p : (1 + t) ≠ 0 := by linarith [ht.1]
  have h1m : (1 - t) ≠ 0 := by linarith [ht.2]
  have hd1 := ((hasDerivAt_id t).const_add 1).rpow_const (p := p) (Or.inl h1p)
  have hd2 := ((hasDerivAt_id t).const_sub 1).rpow_const (p := p) (Or.inl h1m)
  refine ⟨?_, ?_⟩
  · rw [show p * (1 + t) ^ (p - 1) + p * (1 - t) ^ (p - 1) =
        1 * p * (1 + id t) ^ (p - 1) - -1 * p * (1 - id t) ^ (p - 1) by simp]
    exact hd1.sub hd2
  · have hdd1 := (((hasDerivAt_id t).const_add 1).rpow_const (p := p - 1) (Or.inl h1p)).const_mul p
    have hdd2 := (((hasDerivAt_id t).const_sub 1).rpow_const (p := p - 1) (Or.inl h1m)).const_mul p
    convert hdd1.add hdd2 using 1
    · ext u; simp
    · simp only [id_eq, one_mul, neg_mul, show p - 1 - 1 = p - 2 by ring]; ring

private lemma deriv2_mooneyAux {p t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv^[2] (mooneyAux p) t = p * (p - 1) * ((1 + t) ^ (p - 2) - (1 - t) ^ (p - 2)) := by
  have hev : deriv (mooneyAux p) =ᶠ[𝓝 t] fun u ↦ p * (1 + u) ^ (p - 1) + p * (1 - u) ^ (p - 1) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ (hasDerivAt_mooneyAux hu).1.deriv
  change deriv (deriv (mooneyAux p)) t = _
  rw [hev.deriv_eq, (hasDerivAt_mooneyAux ht).2.deriv]

private lemma mooneyAux_lt_two_rpow_mul {p t : ℝ} (hp : (0 < p ∧ p < 1) ∨ 2 < p)
    (ht : t ∈ Ioo 0 1) : (1 + t) ^ p - (1 - t) ^ p < 2 ^ p * t := by
  have hp0 : 0 < p := by rcases hp with ⟨h, _⟩ | h <;> linarith
  have hconv : StrictConvexOn ℝ (Icc 0 1) (mooneyAux p) := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1) (continuousOn_mooneyAux hp0) fun u hu ↦ ?_
    rw [interior_Icc] at hu; rw [deriv2_mooneyAux hu]
    rcases hp with ⟨_, hp1⟩ | hp2
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hp0 (by linarith))
        (sub_neg.mpr (rpow_lt_rpow_of_neg (by linarith [hu.2]) (by linarith [hu.1]) (by linarith)))
    · exact mul_pos (mul_pos hp0 (by linarith))
        (sub_pos.mpr (rpow_lt_rpow (by linarith [hu.2]) (by linarith [hu.1]) (by linarith)))
  have hsc := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one
    (sub_pos.mpr ht.2) ht.1 (by ring)
  simp only [mooneyAux, smul_eq_mul, add_zero, sub_zero, one_rpow, zero_rpow hp0.ne',
    one_add_one_eq_two, sub_self, mul_zero, zero_add, mul_one] at hsc
  simpa [mul_comm] using hsc

private lemma two_rpow_mul_lt_mooneyAux {p t : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (ht : t ∈ Ioo 0 1) : 2 ^ p * t < (1 + t) ^ p - (1 - t) ^ p := by
  have hconc : StrictConcaveOn ℝ (Icc 0 1) (mooneyAux p) := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1)
      (continuousOn_mooneyAux (by linarith)) fun u hu ↦ ?_
    rw [interior_Icc] at hu; rw [deriv2_mooneyAux hu]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith))
      (sub_neg.mpr (rpow_lt_rpow_of_neg (by linarith [hu.2]) (by linarith [hu.1]) (by linarith)))
  have hsc := hconc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one
    (sub_pos.mpr ht.2) ht.1 (by ring)
  simp only [mooneyAux, smul_eq_mul, add_zero, sub_zero, one_rpow, zero_rpow (by linarith : p ≠ 0),
    one_add_one_eq_two, sub_self, mul_zero, zero_add, mul_one] at hsc
  simpa [mul_comm] using hsc

private noncomputable def coshMooneyGap (p θ : ℝ) : ℝ :=
  2 ^ (p - 1) * cosh θ ^ p - cosh (p * θ)

private lemma continuousOn_coshMooneyGap (p : ℝ) : ContinuousOn (coshMooneyGap p) (Ici 0) :=
  ((continuous_const.mul (continuous_cosh.rpow_const fun x ↦ Or.inl (cosh_pos x).ne')).sub
    (continuous_cosh.comp (continuous_const.mul continuous_id))).continuousOn

private lemma hasDerivAt_coshMooneyGap (p θ : ℝ) :
    HasDerivAt (coshMooneyGap p)
      (p * ((cosh θ ^ p / 2) *
        (2 ^ p * tanh θ - ((1 + tanh θ) ^ p - (1 - tanh θ) ^ p)))) θ := by
  have hc_pos : 0 < cosh θ := cosh_pos θ
  have hd1 := ((hasDerivAt_cosh_real θ).rpow_const (p := p) (Or.inl hc_pos.ne')).const_mul
    ((2 : ℝ) ^ (p - 1))
  have hd2 := (hasDerivAt_cosh_real (p * θ)).comp θ
    (by simpa using (hasDerivAt_id θ).const_mul p)
  have hadd_t : 1 + tanh θ = exp θ / cosh θ := by
    rw [tanh_eq_sinh_div_cosh, one_add_div hc_pos.ne', cosh_add_sinh]
  have hsub_t : 1 - tanh θ = exp (-θ) / cosh θ := by
    rw [tanh_eq_sinh_div_cosh, one_sub_div hc_pos.ne', cosh_sub_sinh]
  have hp1 : (cosh θ ^ p / 2) * ((1 + tanh θ) ^ p - (1 - tanh θ) ^ p) = sinh (p * θ) := by
    rw [hadd_t, hsub_t, div_rpow (exp_pos _).le hc_pos.le, div_rpow (exp_pos _).le hc_pos.le,
      ← exp_mul, ← exp_mul, show (-θ) * p = -(p * θ) by ring, mul_comm θ p]
    field_simp [(rpow_pos_of_pos hc_pos p).ne']
    rw [sinh_eq]; ring
  have hp2 : (cosh θ ^ p / 2) * (2 ^ p * tanh θ) =
      2 ^ (p - 1) * (sinh θ * cosh θ ^ (p - 1)) := by
    rw [tanh_eq_sinh_div_cosh, show (cosh θ ^ p / 2) * (2 ^ p * (sinh θ / cosh θ)) =
        (2 ^ p / 2) * (sinh θ * (cosh θ ^ p / cosh θ)) by ring,
      rpow_sub zero_lt_two, rpow_one, rpow_sub hc_pos, rpow_one]
  convert hd1.sub hd2 using 1
  · ext x; rfl
  · rw [mul_sub, hp2, hp1]; ring

private lemma strictMonoOn_coshMooneyGap {p : ℝ} (hp : (0 < p ∧ p < 1) ∨ 2 < p) :
    StrictMonoOn (coshMooneyGap p) (Ici 0) := by
  have hp0 : 0 < p := by rcases hp with ⟨h, _⟩ | h <;> linarith
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (continuousOn_coshMooneyGap p)
    (fun θ _ ↦ (hasDerivAt_coshMooneyGap p θ).hasDerivWithinAt) fun θ hθ ↦ ?_
  rw [interior_Ici, mem_Ioi] at hθ
  have ht_pos : 0 < tanh θ := by
    rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_of_pos hθ) (cosh_pos θ)
  exact mul_pos hp0 (mul_pos (half_pos (rpow_pos_of_pos (cosh_pos θ) p))
    (sub_pos.mpr (mooneyAux_lt_two_rpow_mul hp ⟨ht_pos, tanh_lt_one θ⟩)))

private lemma strictAntiOn_coshMooneyGap {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    StrictAntiOn (coshMooneyGap p) (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) (continuousOn_coshMooneyGap p)
    (fun θ _ ↦ (hasDerivAt_coshMooneyGap p θ).hasDerivWithinAt) fun θ hθ ↦ ?_
  rw [interior_Ici, mem_Ioi] at hθ
  have ht_pos : 0 < tanh θ := by
    rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_of_pos hθ) (cosh_pos θ)
  exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg
    (half_pos (rpow_pos_of_pos (cosh_pos θ) p))
    (sub_neg.mpr (two_rpow_mul_lt_mooneyAux hp1 hp2 ⟨ht_pos, tanh_lt_one θ⟩)))

private lemma pair_cosh_param {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    let θ : ℝ := Real.log (a / b) / 2
    0 ≤ θ ∧ (a + b) ^ p = 2 ^ p * (a * b) ^ (p / 2) * cosh θ ^ p ∧
      a ^ p + b ^ p = 2 * (a * b) ^ (p / 2) * cosh (p * θ) := by
  intro θ
  have hθ : 0 ≤ θ := div_nonneg (log_nonneg ((one_le_div hb).mpr hba)) zero_le_two
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hexp2 : exp (2 * θ) = a / b := by
    dsimp [θ]; rw [mul_div_cancel₀ _ two_ne_zero, exp_log (div_pos ha hb)]
  have ha_eq : a = √(a * b) * exp θ := by
    have hsq : (√(a * b) * exp θ) ^ 2 = a ^ 2 := by
      rw [mul_pow, sq (exp θ), ← exp_add, ← two_mul, sq_sqrt hab_pos.le, hexp2]
      field_simp [hb.ne']
    exact (sq_eq_sq₀ (by positivity) ha.le).mp hsq |>.symm
  have hb_eq : b = √(a * b) * exp (-θ) := by
    have hsq : (√(a * b) * exp (-θ)) ^ 2 = b ^ 2 := by
      rw [mul_pow, sq (exp (-θ)), ← exp_add, show -θ + -θ = -(2 * θ) by ring, exp_neg,
        sq_sqrt hab_pos.le, hexp2]
      field_simp [ha.ne', hb.ne']
    exact (sq_eq_sq₀ (by positivity) hb.le).mp hsq |>.symm
  have hsqrt_pow : √(a * b) ^ p = (a * b) ^ (p / 2) := by
    rw [sqrt_eq_rpow, ← rpow_mul hab_pos.le, one_div_mul_eq_div]
  refine ⟨hθ, ?_, ?_⟩
  · have hsum : a + b = 2 * √(a * b) * cosh θ := by
      rw [congrArg₂ (· + ·) ha_eq hb_eq, cosh_eq]; ring
    rw [hsum, mul_rpow (by positivity) (cosh_pos θ).le, mul_rpow zero_le_two (sqrt_nonneg _),
      hsqrt_pow]
  · have hap : a ^ p = (a * b) ^ (p / 2) * exp (p * θ) := by
      rw [congrArg (· ^ p) ha_eq, mul_rpow (sqrt_nonneg _) (exp_pos _).le, hsqrt_pow, ← exp_mul,
        mul_comm θ p]
    have hbp : b ^ p = (a * b) ^ (p / 2) * exp (-(p * θ)) := by
      rw [congrArg (· ^ p) hb_eq, mul_rpow (sqrt_nonneg _) (exp_pos _).le, hsqrt_pow, ← exp_mul,
        show -θ * p = -(p * θ) by ring]
    rw [hap, hbp, ← mul_add, cosh_eq]; ring

private lemma rpow_add_mooney_sub_eq {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    0 ≤ Real.log (a / b) / 2 ∧
      (a + b) ^ p - (a ^ p + b ^ p + (2 ^ p - 2) * (a * b) ^ (p / 2)) =
        2 * (a * b) ^ (p / 2) * (coshMooneyGap p (Real.log (a / b) / 2) - coshMooneyGap p 0) := by
  obtain ⟨hθ, h1, h2⟩ := pair_cosh_param (p := p) ha hb hba
  have h2p : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, rpow_add zero_lt_two, rpow_one]
  refine ⟨hθ, ?_⟩
  rw [h1, h2]
  simp only [coshMooneyGap, cosh_zero, one_rpow, mul_one, mul_zero, h2p]; ring

/-- Ivanisvili--Mooney two-variable inequality for `2 ≤ p`:
`a ^ p + b ^ p + (2 ^ p - 2) * (a * b) ^ (p / 2) ≤ (a + b) ^ p`. -/
theorem rpow_add_ge_mooney {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + b ^ p + (2 ^ p - 2) * (a * b) ^ (p / 2) ≤ (a + b) ^ p := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [add_comm, mul_comm] using this hb ha (le_of_not_ge hba)
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show p ≠ 0 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show p ≠ 0 by linarith]
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp only [rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, rpow_one]
    linarith [show (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) by ring]
  obtain ⟨hθ, hdiff⟩ := rpow_add_mooney_sub_eq (p := p) ha_pos hb_pos hba
  have hmono := (strictMonoOn_coshMooneyGap (Or.inr hp_gt)).monotoneOn (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr hθ) hθ
  have hprod := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hmono)
    (mul_nonneg zero_le_two (rpow_nonneg (mul_nonneg ha hb) (p / 2)))
  linarith [hdiff, hprod]

/-- Ivanisvili--Mooney two-variable inequality for `1 ≤ p ≤ 2`:
`(a + b) ^ p ≤ a ^ p + b ^ p + (2 ^ p - 2) * (a * b) ^ (p / 2)`. -/
theorem rpow_add_le_mooney {p a b : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ a ^ p + b ^ p + (2 ^ p - 2) * (a * b) ^ (p / 2) := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [add_comm, mul_comm] using this hb ha (le_of_not_ge hba)
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt; · simp
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · simp only [rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, rpow_one]
    linarith [show (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) by ring]
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show p ≠ 0 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show p ≠ 0 by linarith]
  obtain ⟨hθ, hdiff⟩ := rpow_add_mooney_sub_eq (p := p) ha_pos hb_pos hba
  have hanti := (strictAntiOn_coshMooneyGap hp1_lt hp2_lt).antitoneOn (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr hθ) hθ
  have hprod := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg zero_le_two (rpow_nonneg (mul_nonneg ha hb) (p / 2))) (sub_nonpos.mpr hanti)
  linarith [hdiff, hprod]

/-- Ivanisvili--Mooney two-variable inequality for `0 ≤ p ≤ 1`:
`a ^ p + b ^ p + (2 ^ p - 2) * (a * b) ^ (p / 2) ≤ (a + b) ^ p`. -/
theorem rpow_add_ge_mooney_of_le_one {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + b ^ p + (2 ^ p - 2) * (a * b) ^ (p / 2) ≤ (a + b) ^ p := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [add_comm, mul_comm] using this hb ha (le_of_not_ge hba)
  rcases eq_or_lt_of_le hp0 with rfl | hp0_lt; · simp; norm_num
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt; · simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [hp0_lt.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [hp0_lt.ne']
  obtain ⟨hθ, hdiff⟩ := rpow_add_mooney_sub_eq (p := p) ha_pos hb_pos hba
  have hmono := (strictMonoOn_coshMooneyGap (Or.inl ⟨hp0_lt, hp1_lt⟩)).monotoneOn
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hθ) hθ
  have hprod := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hmono)
    (mul_nonneg zero_le_two (rpow_nonneg (mul_nonneg ha hb) (p / 2)))
  linarith [hdiff, hprod]

/-- The Ivanisvili--Mooney coefficient function
`(((1 + √(1 - γ ^ 2)) / 2) ^ (1 / p) + ((1 - √(1 - γ ^ 2)) / 2) ^ (1 / p)) ^ p`. -/
@[expose] noncomputable def mooneyScalarCoeff (p γ : ℝ) : ℝ :=
  (((1 + √(1 - γ ^ 2)) / 2) ^ (1 / p) + ((1 - √(1 - γ ^ 2)) / 2) ^ (1 / p)) ^ p

/-- Definitional expansion of `Real.mooneyScalarCoeff`. -/
theorem mooneyScalarCoeff_def (p γ : ℝ) :
    mooneyScalarCoeff p γ =
      (((1 + √(1 - γ ^ 2)) / 2) ^ (1 / p) + ((1 - √(1 - γ ^ 2)) / 2) ^ (1 / p)) ^ p := rfl

/-- The scalar Ivanisvili--Mooney right-hand side `mooneyScalarCoeff p (2 * c / S) * S`. -/
@[expose] noncomputable def mooneyScalarRHS (p S c : ℝ) : ℝ := mooneyScalarCoeff p (2 * c / S) * S

/-- Definitional expansion of `Real.mooneyScalarRHS`. -/
theorem mooneyScalarRHS_def (p S c : ℝ) :
    mooneyScalarRHS p S c = mooneyScalarCoeff p (2 * c / S) * S := rfl

private lemma mooneyScalarCoeff_inv_cosh {p θ : ℝ} (hp : 0 < p) (hθ : 0 ≤ θ) :
    mooneyScalarCoeff p (1 / cosh (p * θ)) = 2 ^ (p - 1) * cosh θ ^ p / cosh (p * θ) := by
  let u : ℝ := p * θ
  have hcu_pos : 0 < cosh u := cosh_pos u
  have hrt : √(1 - (1 / cosh u) ^ 2) = sinh u / cosh u := by
    have hsq : 1 - (1 / cosh u) ^ 2 = (sinh u / cosh u) ^ 2 := by
      have h := cosh_sq_sub_sinh_sq u; field_simp [hcu_pos.ne']; linarith
    rw [hsq, sqrt_sq (div_nonneg (sinh_nonneg_of_nonneg (mul_nonneg hp.le hθ)) hcu_pos.le)]
  have hplus : (1 + √(1 - (1 / cosh u) ^ 2)) / 2 = exp u / (2 * cosh u) := by
    rw [hrt]; field_simp [hcu_pos.ne']; rw [cosh_add_sinh]
  have hminus : (1 - √(1 - (1 / cosh u) ^ 2)) / 2 = exp (-u) / (2 * cosh u) := by
    rw [hrt]; field_simp [hcu_pos.ne']; rw [cosh_sub_sinh]
  have he1 : (exp u / (2 * cosh u)) ^ (1 / p) = exp θ / (2 * cosh u) ^ (1 / p) := by
    rw [div_rpow (exp_pos _).le (by positivity), ← exp_mul,
      show u * (1 / p) = θ by (dsimp [u]; field_simp [hp.ne'])]
  have he2 : (exp (-u) / (2 * cosh u)) ^ (1 / p) = exp (-θ) / (2 * cosh u) ^ (1 / p) := by
    rw [div_rpow (exp_pos _).le (by positivity), ← exp_mul,
      show (-u) * (1 / p) = -θ by (dsimp [u]; field_simp [hp.ne'])]
  rw [mooneyScalarCoeff_def, show p * θ = u from rfl, hplus, hminus, he1, he2, ← add_div,
    show exp θ + exp (-θ) = 2 * cosh θ by rw [cosh_eq]; ring,
    div_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
    one_div_mul_cancel hp.ne', rpow_one, mul_rpow zero_le_two (cosh_pos θ).le,
    show 2 ^ p * cosh θ ^ p / (2 * cosh u) = (2 ^ p / 2) * cosh θ ^ p / cosh u by ring,
    rpow_sub zero_lt_two, rpow_one]

private lemma mooneyScalarRHS_sub_eq_coshGap {p α β X Y : ℝ} (hp : 0 < p)
    (hα : 0 < α) (hβ : 0 < β) (hX : 0 < X) (hY : 0 < Y) (hβα : β ≤ α) :
    ∃ θ₀ θ₁ : ℝ, 0 ≤ θ₀ ∧ θ₀ < θ₁ ∧
      mooneyScalarRHS p ((α ^ p + β ^ p) * X + Y) ((α * β) ^ (p / 2) * X) -
          ((α + β) ^ p * X + Y) =
        2 * ((α * β) ^ (p / 2) * X) * (coshMooneyGap p θ₁ - coshMooneyGap p θ₀) := by
  let c : ℝ := (α * β) ^ (p / 2) * X
  let S₀ : ℝ := (α ^ p + β ^ p) * X
  let S : ℝ := S₀ + Y
  have hc_pos : 0 < c := by positivity
  obtain ⟨hθ₀, hsum_eq, hpow_eq⟩ := pair_cosh_param (p := p) hα hβ hβα
  let θ₀ : ℝ := Real.log (α / β) / 2
  have hS₀_eq : S₀ = 2 * c * cosh (p * θ₀) := by dsimp [S₀, c, θ₀]; rw [hpow_eq]; ring
  have hB_eq : (α + β) ^ p * X = 2 ^ p * c * cosh θ₀ ^ p := by dsimp [c, θ₀]; rw [hsum_eq]; ring
  have hratio_gt : cosh (p * θ₀) < S / (2 * c) := by
    rw [lt_div_iff₀ (by positivity)]; dsimp [S]; linarith [hS₀_eq]
  have h1_lt_ratio : 1 < S / (2 * c) := (one_le_cosh_real (p * θ₀)).trans_lt hratio_gt
  let r : ℝ := S / (2 * c)
  let u : ℝ := Real.log (r + √(r ^ 2 - 1))
  let θ₁ : ℝ := u / p
  have hcu_eq : cosh u = r := by
    have hr2 : 0 ≤ r ^ 2 - 1 := by
      linarith [mul_nonneg (sub_nonneg.mpr h1_lt_ratio.le) (by linarith : 0 ≤ r + 1)]
    have hpos : 0 < r + √(r ^ 2 - 1) := by positivity
    have hmul : (r + √(r ^ 2 - 1)) * (r - √(r ^ 2 - 1)) = 1 := by
      calc (r + √(r ^ 2 - 1)) * (r - √(r ^ 2 - 1)) = r ^ 2 - (√(r ^ 2 - 1)) ^ 2 := by ring
        _ = 1 := by rw [sq_sqrt hr2]; ring
    rw [cosh_eq, exp_neg, exp_log hpos, inv_eq_of_mul_eq_one_right hmul]; ring
  have hu_pos : 0 < u := log_pos (by
    have hr2 : 0 < √(r ^ 2 - 1) := sqrt_pos.mpr (by
      linarith [mul_pos (sub_pos.mpr h1_lt_ratio) (by linarith : 0 < r + 1)])
    linarith)
  have hpu : p * θ₁ = u := mul_div_cancel₀ _ hp.ne'
  have hθ₀_lt_θ₁ : θ₀ < θ₁ := by
    by_contra hle
    rcases eq_or_lt_of_le (mul_le_mul_of_nonneg_left (not_lt.mp hle) hp.le) with heq | hlt
    · rw [← hpu, heq] at hcu_eq; rw [hcu_eq] at hratio_gt; exact lt_irrefl _ hratio_gt
    · have hc_lt := cosh_lt_cosh_of_nonneg (mul_nonneg hp.le (div_pos hu_pos hp).le) hlt
      rw [hpu, hcu_eq] at hc_lt; linarith [hratio_gt]
  have hS_eq : S = 2 * c * cosh (p * θ₁) := by rw [hpu, hcu_eq]; dsimp [r]; field_simp [hc_pos.ne']
  have h2p : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, rpow_add zero_lt_two, rpow_one]
  have hrhs_eq : mooneyScalarRHS p S c = 2 ^ p * c * cosh θ₁ ^ p := by
    rw [mooneyScalarRHS_def, show 2 * c / S = 1 / cosh (p * θ₁) by
      rw [hS_eq]; field_simp [hc_pos.ne', (cosh_pos _).ne'],
      mooneyScalarCoeff_inv_cosh hp (hθ₀.trans hθ₀_lt_θ₁.le), hS_eq]
    calc 2 ^ (p - 1) * cosh θ₁ ^ p / cosh (p * θ₁) * (2 * c * cosh (p * θ₁))
        = (2 * 2 ^ (p - 1)) * c * cosh θ₁ ^ p := by field_simp [(cosh_pos _).ne']
      _ = 2 ^ p * c * cosh θ₁ ^ p := by rw [← h2p]
  have hY_eq : Y = 2 * c * (cosh (p * θ₁) - cosh (p * θ₀)) := by
    rw [show Y = S - S₀ by dsimp [S]; ring, hS_eq, hS₀_eq]; ring
  refine ⟨θ₀, θ₁, hθ₀, hθ₀_lt_θ₁, ?_⟩
  change mooneyScalarRHS p S c - ((α + β) ^ p * X + Y) =
    2 * c * (coshMooneyGap p θ₁ - coshMooneyGap p θ₀)
  rw [hrhs_eq, hB_eq, hY_eq]; simp only [coshMooneyGap, h2p]; ring

/-- Strict comparison for Example 2.5 (`2 < p`):
`(α + β) ^ p * X + Y < mooneyScalarRHS p ((α ^ p + β ^ p) * X + Y) ((α * β) ^ (p / 2) * X)`. -/
theorem lt_mooneyScalarRHS_of_two_lt {p α β X Y : ℝ} (hp : 2 < p)
    (hα : 0 < α) (hβ : 0 < β) (hX : 0 < X) (hY : 0 < Y) :
    (α + β) ^ p * X + Y <
      mooneyScalarRHS p ((α ^ p + β ^ p) * X + Y) ((α * β) ^ (p / 2) * X) := by
  wlog hβα : β ≤ α generalizing α β
  · simpa only [add_comm, mul_comm] using this hβ hα (le_of_not_ge hβα)
  obtain ⟨θ₀, θ₁, hθ₀, hlt, hdiff⟩ :=
    mooneyScalarRHS_sub_eq_coshGap (p := p) (by linarith) hα hβ hX hY hβα
  have hgap := (strictMonoOn_coshMooneyGap (Or.inr hp)) (mem_Ici.mpr hθ₀)
    (mem_Ici.mpr (hθ₀.trans hlt.le)) hlt
  linarith [mul_pos (by positivity : 0 < 2 * ((α * β) ^ (p / 2) * X)) (sub_pos.mpr hgap)]

/-- Strict comparison for Example 2.5 (`1 < p < 2`):
`mooneyScalarRHS p ((α ^ p + β ^ p) * X + Y) ((α * β) ^ (p / 2) * X) < (α + β) ^ p * X + Y`. -/
theorem mooneyScalarRHS_lt_of_lt_two {p α β X Y : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hα : 0 < α) (hβ : 0 < β) (hX : 0 < X) (hY : 0 < Y) :
    mooneyScalarRHS p ((α ^ p + β ^ p) * X + Y) ((α * β) ^ (p / 2) * X) <
      (α + β) ^ p * X + Y := by
  wlog hβα : β ≤ α generalizing α β
  · simpa only [add_comm, mul_comm] using this hβ hα (le_of_not_ge hβα)
  obtain ⟨θ₀, θ₁, hθ₀, hlt, hdiff⟩ :=
    mooneyScalarRHS_sub_eq_coshGap (p := p) (by linarith) hα hβ hX hY hβα
  have hgap := (strictAntiOn_coshMooneyGap hp1 hp2) (mem_Ici.mpr hθ₀)
    (mem_Ici.mpr (hθ₀.trans hlt.le)) hlt
  linarith [mul_neg_of_pos_of_neg
    (by positivity : 0 < 2 * ((α * β) ^ (p / 2) * X)) (sub_neg.mpr hgap)]

/-! ### Convexity, monotonicity, and Lipschitz bounds for `(1 + t)^p - t^p` -/

private lemma hasDerivAt_rpow_add_one_sub {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (1 + u) ^ p - u ^ p) (p * ((1 + t) ^ (p - 1) - t ^ (p - 1))) t := by
  have h1t : (1 : ℝ) + id t ≠ 0 := by dsimp; linarith
  have hd1 := ((hasDerivAt_id t).const_add 1).rpow_const (p := p) (Or.inl h1t)
  have hd2 := hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
  convert hd1.sub hd2 using 1
  · ext u; simp
  · simp; ring

/-- For `2 ≤ p`, the function `t ↦ (1 + t) ^ p - 1 - t ^ p` is convex on `[0, ∞)`. -/
theorem convexOn_rpow_add_one_sub_rpow {p : ℝ} (hp : 2 ≤ p) :
    ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ (1 + t) ^ p - 1 - t ^ p) := by
  have hp0 : 0 < p := by linarith
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) ?_
    (f' := fun t ↦ p * (1 + t) ^ (p - 1) - p * t ^ (p - 1))
    (f'' := fun t ↦ p * (p - 1) * ((1 + t) ^ (p - 2) - t ^ (p - 2))) ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp0.le)
    exact (ContinuousOn.rpow_const (by fun_prop)
      fun x hx ↦ Or.inl (by linarith [mem_Ici.mp hx])).sub continuousOn_const
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have hd := (hasDerivAt_rpow_add_one_sub (p := p) ht).sub (hasDerivAt_const t 1)
    convert hd.hasDerivWithinAt using 1
    · ext u; dsimp; ring
    · simp; ring
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have h1t : (1 : ℝ) + id t ≠ 0 := by dsimp; linarith
    have hdd1 := (((hasDerivAt_id t).const_add 1).rpow_const
      (p := p - 1) (Or.inl h1t)).const_mul p
    have hdd2 := (hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul p
    convert (hdd1.sub hdd2).hasDerivWithinAt using 1
    · ext u; simp
    · simp only [id_eq, one_mul, show p - 1 - 1 = p - 2 by ring]; ring
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    exact mul_nonneg (mul_nonneg hp0.le (by linarith))
      (sub_nonneg.mpr (rpow_le_rpow ht.le (by linarith) (by linarith)))

/-- Secant bound for `2 ≤ p`, `0 ≤ l ≤ 1`, and `0 ≤ T`:
`(1 + l * T) ^ p - 1 - (l * T) ^ p ≤ l * ((1 + T) ^ p - 1 - T ^ p)`. -/
theorem rpow_add_one_sub_mul_le {p l T : ℝ} (hp : 2 ≤ p) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hT : 0 ≤ T) :
    (1 + l * T) ^ p - 1 - (l * T) ^ p ≤ l * ((1 + T) ^ p - 1 - T ^ p) := by
  have hconv := (convexOn_rpow_add_one_sub_rpow hp).2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT)
    (sub_nonneg.mpr hl1) hl0 (by ring)
  simpa [smul_eq_mul, zero_rpow (by linarith : p ≠ 0)] using hconv

/-- For `1 < p`, `t ↦ (1 + t) ^ p - t ^ p` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_rpow_add_one_sub_rpow {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (fun t : ℝ ↦ (1 + t) ^ p - t ^ p) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) ?_
    (f' := fun t ↦ p * ((1 + t) ^ (p - 1) - t ^ (p - 1)))
    (fun t ht ↦ (hasDerivAt_rpow_add_one_sub (by simpa using ht)).hasDerivWithinAt)
    fun t ht ↦ ?_
  · exact (ContinuousOn.rpow_const (by fun_prop)
      fun x hx ↦ Or.inl (by linarith [mem_Ici.mp hx])).sub
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith))
  · rw [interior_Ici, mem_Ioi] at ht
    exact mul_pos (by linarith) (sub_pos.mpr (rpow_lt_rpow ht.le (by linarith) (by linarith)))

/-- Lipschitz bound on `[0, 1]` for `t ↦ (1 + t) ^ p - t ^ p` (`1 < p`):
`|(1 + t₂) ^ p - t₂ ^ p - ((1 + t₁) ^ p - t₁ ^ p)| ≤ p * 2 ^ (p - 1) * |t₂ - t₁|`. -/
theorem abs_rpow_add_one_sub_rpow_sub_le {p t₁ t₂ : ℝ} (hp : 1 < p)
    (ht₁ : t₁ ∈ Icc 0 1) (ht₂ : t₂ ∈ Icc 0 1) :
    |(1 + t₂) ^ p - t₂ ^ p - ((1 + t₁) ^ p - t₁ ^ p)| ≤ p * 2 ^ (p - 1) * |t₂ - t₁| := by
  wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₂ t₁]
    exact this ht₂ ht₁ (le_of_not_ge h12)
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  let H : ℝ → ℝ := fun t ↦ (1 + t) ^ p - t ^ p
  have hcont : ContinuousOn H (Icc t₁ t₂) :=
    (ContinuousOn.rpow_const (by fun_prop)
      fun x hx ↦ Or.inl (by linarith [ht₁.1, hx.1])).sub
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope H _ hlt hcont
    fun c hc ↦ hasDerivAt_rpow_add_one_sub (lt_of_le_of_lt ht₁.1 hc.1)
  have hdiff : H t₂ - H t₁ = p * ((1 + c) ^ (p - 1) - c ^ (p - 1)) * (t₂ - t₁) := by
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; linarith
  have hc_pos : 0 < c := lt_of_le_of_lt ht₁.1 hc.1
  have hc_le : c ≤ 1 := hc.2.le.trans ht₂.2
  have h1c_le : (1 + c) ^ (p - 1) ≤ 2 ^ (p - 1) :=
    rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hcrp_le : c ^ (p - 1) ≤ (1 + c) ^ (p - 1) :=
    rpow_le_rpow hc_pos.le (by linarith) (by linarith)
  have hcrp_nonneg : 0 ≤ c ^ (p - 1) := rpow_nonneg hc_pos.le _
  change |H t₂ - H t₁| ≤ p * 2 ^ (p - 1) * |t₂ - t₁|
  rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hcrp_le))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    (abs_nonneg _)

end Papers.arxiv_2601_21594
