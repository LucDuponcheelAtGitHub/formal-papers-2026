module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On Wagstaff primes in the
   $k$-Lucas number sequence", arXiv:2602.20387, https://arxiv.org/abs/2602.20387. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2602_20387.CharacteristicPoly
public import Papers.arxiv_2602_20387.NormAndHeight

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Certified Smooth-Logarithm Enclosures and Baker–Davenport Certificate Verifier

This module provides certified rational interval arithmetic for logarithms and a decidable
Baker–Davenport linear-form reduction verifier supporting the small-$k$ reduction step in
Section 3.2.3 of Herbert Batte, "On Wagstaff primes in the $k$-Lucas number sequence"
(`arXiv:2602.20387v1`).

## Main declarations

- `artanhPartialQ`, `artanhErrQ`, `log_div_one_sub_bounds_of_nonneg`,
  `abs_log_div_one_sub_sub_artanhPartialQ_le`: Taylor partial sums and certified remainder bounds
  for $\log\frac{1 + x}{1 - x} = 2\,\mathrm{artanh}(x)$ on $(-1, 1)$.
- `smallPrime`, `primeLogScale`, `primeLogLo`, `primeLogHi`, `primeLog_mem_Icc`: certified
  60-digit rational enclosures for $\log 2, \log 3, \log 5, \log 7, \log 11, \log 13$, together
  with `log_two_gt_693_div_1000` and `log_two_lt_seven_tenths`.
- `dominantRoot_mem_Ioo_of_poly_signs`, `auxRatFunQ`, `coe_auxRatFunQ`,
  `auxRatFun_strictAnti_of_pos_den`: sign-change root localization for $\alpha(k)$ and strict
  antitonicity of $f_k(x)$ where its denominator is positive.
- `SmoothExp`, `smoothRat`, `smoothTermLogLo`, `smoothTermLogHi`, `smoothLogLo`, `smoothLogHi`,
  `artanh5Lo`, `artanh5Hi`, `artanh5Lo_eq`, `artanh5Hi_eq`, `logIntervalQ`,
  `log_mem_Icc_of_logIntervalQ`: certified rational enclosures of $\log x$ via $13$-smooth
  rational factorization and degree-$9$ $\mathrm{artanh}$ approximation.
- `SmallKCert`, `verifySmallKCert`, `baker_davenport_of_verifySmallKCert`,
  `verifySmallKCert_two_sample`: decidable rational Baker–Davenport certificate checker, its
  soundness theorem bounding $n \le N_{\mathrm{out}}$, and a kernel-verified $k = 2$ sample.

## Source correspondence

- `Wagstaff_k-Lucas_numbers.tex` (Section 3.2.3, small-$k$
  reduction): `SmallKCert`, `verifySmallKCert`, and `baker_davenport_of_verifySmallKCert`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_20387

/-! ### 1. Artanh Taylor Remainder Theorem -/

/-- The `N`-term rational Taylor partial sum
`2 * ∑_{j < N} x ^ (2 * j + 1) / (2 * j + 1)` approximating `log ((1 + x) / (1 - x))`. -/
def artanhPartialQ (N : ℕ) (x : ℚ) : ℚ :=
  2 * ∑ j ∈ Finset.range N, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ)

/-- Certified rational remainder bound
`2 * |x| ^ (2 * N + 1) / ((2 * N + 1) * (1 - x ^ 2))` for `artanhPartialQ N x`. -/
@[expose] def artanhErrQ (N : ℕ) (x : ℚ) : ℚ :=
  2 * |x| ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℚ) * (1 - x ^ 2))

private lemma geom_sum_even_mul (N : ℕ) (t : ℝ) :
    (1 - t ^ 2) * ∑ j ∈ Finset.range N, t ^ (2 * j) = 1 - t ^ (2 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : t ^ (2 * (N + 1)) = t ^ 2 * t ^ (2 * N) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring

private lemma hasDerivAt_artanh_remainder (N : ℕ) {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt
      (fun s : ℝ ↦
        Real.log ((1 + s) / (1 - s)) -
          2 * ∑ j ∈ Finset.range N, s ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
      (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have h1sq : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hfrac : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    exact hnum.div hden h1m.ne'
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
    have hcomp := (Real.hasDerivAt_log (div_pos h1p h1m).ne').comp t hfrac
    refine hcomp.congr_deriv ?_
    have h1m_ne : 1 - t ≠ 0 := h1m.ne'
    have h1p_ne : 1 + t ≠ 0 := h1p.ne'
    field_simp; ring
  have hterm : ∀ j ∈ Finset.range N,
      HasDerivAt (fun s : ℝ ↦ s ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) (t ^ (2 * j)) t := by
    intro j _
    refine (((hasDerivAt_id t).pow (2 * j + 1)).div_const ((2 * j + 1 : ℕ) : ℝ)).congr_deriv ?_
    have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, id_eq, mul_one]
    exact mul_div_cancel_left₀ (t ^ (2 * j)) hne
  have hsum : HasDerivAt
      (fun s : ℝ ↦ 2 * ∑ j ∈ Finset.range N, s ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
      (2 * ∑ j ∈ Finset.range N, t ^ (2 * j)) t :=
    (HasDerivAt.fun_sum hterm).const_mul 2
  refine (hlog.sub hsum).congr_deriv ?_
  have hgeom := geom_sum_even_mul N t
  field_simp [h1sq]; linarith

/-- Two-sided Taylor remainder bounds for `log ((1 + x) / (1 - x))` when `0 ≤ x < 1`. -/
theorem log_div_one_sub_bounds_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    0 ≤ Real.log ((1 + x) / (1 - x)) -
        2 * ∑ j ∈ Finset.range N, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) ∧
      Real.log ((1 + x) / (1 - x)) -
        2 * ∑ j ∈ Finset.range N, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) ≤
        2 * x ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)) := by
  let g : ℝ → ℝ := fun t ↦
    Real.log ((1 + t) / (1 - t)) -
      2 * ∑ j ∈ Finset.range N, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (2 * t ^ (2 * N) / (1 - t ^ 2)) t :=
    fun t ht ↦ hasDerivAt_artanh_remainder N (by linarith [ht.1]) (by linarith [ht.2])
  have hg_mono : MonotoneOn g (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htIcc := interior_subset ht
    have ht0 : 0 ≤ t := htIcc.1
    rw [(hg_deriv t htIcc).deriv]
    have hden : 0 < 1 - t ^ 2 := by nlinarith [htIcc.2]
    positivity
  have hlow : 0 ≤ g x := hg0 ▸ hg_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  let h : ℝ → ℝ := fun t ↦
    2 / (1 - x ^ 2) * (t ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) - g t
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt h (2 / (1 - x ^ 2) * t ^ (2 * N) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ))
        (t ^ (2 * N)) t := by
      refine (((hasDerivAt_id t).pow (2 * N + 1)).div_const ((2 * N + 1 : ℕ) : ℝ)).congr_deriv ?_
      have hne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, id_eq, mul_one]
      exact mul_div_cancel_left₀ (t ^ (2 * N)) hne
    exact (hpow.const_mul (2 / (1 - x ^ 2))).sub (hg_deriv t ht)
  have hh_mono : MonotoneOn h (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htIcc := interior_subset ht
    have ht0 : 0 ≤ t := htIcc.1
    rw [(hh_deriv t htIcc).deriv]
    have hdx : 0 < 1 - x ^ 2 := by nlinarith
    have hinv : 1 / (1 - t ^ 2) ≤ 1 / (1 - x ^ 2) :=
      one_div_le_one_div_of_le hdx (by nlinarith [htIcc.2])
    have hrew : 2 / (1 - x ^ 2) * t ^ (2 * N) - 2 * t ^ (2 * N) / (1 - t ^ 2) =
        2 * t ^ (2 * N) * (1 / (1 - x ^ 2) - 1 / (1 - t ^ 2)) := by ring
    rw [hrew]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hinv)
  have hup : 0 ≤ h x := hh0 ▸ hh_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have heq : 2 / (1 - x ^ 2) * (x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) =
      2 * x ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)) := by
    rw [div_mul_div_comm, mul_comm (1 - x ^ 2)]
  exact ⟨hlow, by linarith [show 0 ≤ 2 / (1 - x ^ 2) * (x ^ (2 * N + 1) /
    ((2 * N + 1 : ℕ) : ℝ)) - g x from hup]⟩

/-- Certified absolute-error bound for `artanhPartialQ N x` on rational inputs `|x| < 1`. -/
theorem abs_log_div_one_sub_sub_artanhPartialQ_le {x : ℚ} (hx : |x| < 1) (N : ℕ) :
    |Real.log ((1 + (x : ℝ)) / (1 - (x : ℝ))) - (artanhPartialQ N x : ℝ)| ≤
      (artanhErrQ N x : ℝ) := by
  have hpart : (artanhPartialQ N x : ℝ) =
      2 * ∑ j ∈ Finset.range N, (x : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
    rw [artanhPartialQ]; push_cast; rfl
  have herr : (artanhErrQ N x : ℝ) =
      2 * |(x : ℝ)| ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - (x : ℝ) ^ 2)) := by
    rw [artanhErrQ]; push_cast; rfl
  rw [hpart, herr]
  have hx_abs : |(x : ℝ)| < 1 := by exact_mod_cast hx
  rcases le_or_gt (0 : ℝ) (x : ℝ) with hx0 | hxneg
  · have hx1 : (x : ℝ) < 1 := by rwa [abs_of_nonneg hx0] at hx_abs
    obtain ⟨hlo, hhi⟩ := log_div_one_sub_bounds_of_nonneg hx0 hx1 N
    rw [abs_of_nonneg hlo, abs_of_nonneg hx0]
    exact hhi
  · set y : ℝ := -(x : ℝ)
    have hy0 : 0 ≤ y := by linarith
    have hy1 : y < 1 := by linarith [(abs_lt.mp hx_abs).1]
    obtain ⟨hlo, hhi⟩ := log_div_one_sub_bounds_of_nonneg hy0 hy1 N
    have hlog_neg : Real.log ((1 + (x : ℝ)) / (1 - (x : ℝ))) =
        -Real.log ((1 + y) / (1 - y)) := by
      have h1 : 1 + (x : ℝ) = 1 - y := by linarith
      have h2 : 1 - (x : ℝ) = 1 + y := by linarith
      rw [h1, h2, ← inv_div, Real.log_inv]
    have hsum_neg :
        ∑ j ∈ Finset.range N, (x : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) =
          -(∑ j ∈ Finset.range N, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (x : ℝ) = -y by linarith, Odd.neg_pow ⟨j, rfl⟩, neg_div]
    have hdiff : Real.log ((1 + (x : ℝ)) / (1 - (x : ℝ))) -
        2 * ∑ j ∈ Finset.range N, (x : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) =
        -(Real.log ((1 + y) / (1 - y)) -
          2 * ∑ j ∈ Finset.range N, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
      rw [hlog_neg, hsum_neg]; ring
    rw [hdiff, abs_neg, abs_of_nonneg hlo, abs_of_neg hxneg]
    simpa [y, neg_sq] using hhi

/-! ### 2. Certified 60-Digit Enclosures for `log 2, log 3, log 5, log 7, log 11, log 13` -/

/-- The six small primes `2, 3, 5, 7, 11, 13` used as the smooth-factor base. -/
def smallPrime : Fin 6 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13

/-- Common denominator `10 ^ 60` for the certified rational enclosures of `log p`. -/
@[expose] def primeLogScale : ℕ := 10 ^ 60

/-- Certified 60-digit rational lower bound for `Real.log (smallPrime i)`. -/
@[expose] def primeLogLo : Fin 6 → ℚ
  | 0 => 693147180559945309417232121458176568075500134360255254120680 / (primeLogScale : ℚ)
  | 1 => 1098612288668109691395245236922525704647490557822749451734694 / (primeLogScale : ℚ)
  | 2 => 1609437912434100374600759333226187639525601354268517721912647 / (primeLogScale : ℚ)
  | 3 => 1945910149055313305105352743443179729637084729581861188459390 / (primeLogScale : ℚ)
  | 4 => 2397895272798370544061943577965129299821706853937417175218567 / (primeLogScale : ℚ)
  | 5 => 2564949357461536736053487441565318604805267944760207116419045 / (primeLogScale : ℚ)

/-- Certified 60-digit rational upper bound for `Real.log (smallPrime i)`. -/
@[expose] def primeLogHi : Fin 6 → ℚ
  | 0 => 693147180559945309417232121458176568075500134360255254120681 / (primeLogScale : ℚ)
  | 1 => 1098612288668109691395245236922525704647490557822749451734695 / (primeLogScale : ℚ)
  | 2 => 1609437912434100374600759333226187639525601354268517721912648 / (primeLogScale : ℚ)
  | 3 => 1945910149055313305105352743443179729637084729581861188459391 / (primeLogScale : ℚ)
  | 4 => 2397895272798370544061943577965129299821706853937417175218568 / (primeLogScale : ℚ)
  | 5 => 2564949357461536736053487441565318604805267944760207116419046 / (primeLogScale : ℚ)

private def artanhPartialRec : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, x => artanhPartialRec n x + 2 * (x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ))

private lemma artanhPartialQ_eq_rec (N : ℕ) (x : ℚ) :
    artanhPartialQ N x = artanhPartialRec N x := by
  induction N with
  | zero => simp [artanhPartialQ, artanhPartialRec]
  | succ N ih =>
    rw [artanhPartialQ, Finset.sum_range_succ, mul_add, ← artanhPartialQ, ih, artanhPartialRec]

private lemma log_rat_mem_Icc_of_artanh {N : ℕ} {x r lo hi : ℚ}
    (hx : |x| < 1) (hr : (1 + x) / (1 - x) = r)
    (hlo : lo ≤ artanhPartialRec N x - artanhErrQ N x)
    (hhi : artanhPartialRec N x + artanhErrQ N x ≤ hi) :
    (lo : ℝ) ≤ Real.log (r : ℝ) ∧ Real.log (r : ℝ) ≤ (hi : ℝ) := by
  have habs := abs_log_div_one_sub_sub_artanhPartialQ_le hx N
  rw [artanhPartialQ_eq_rec] at habs
  have hr_real : (1 + (x : ℝ)) / (1 - (x : ℝ)) = (r : ℝ) := by exact_mod_cast hr
  rw [hr_real] at habs
  obtain ⟨h1, h2⟩ := abs_le.mp habs
  have hlo_r : (lo : ℝ) ≤ (artanhPartialRec N x : ℝ) - (artanhErrQ N x : ℝ) := by
    exact_mod_cast hlo
  have hhi_r : (artanhPartialRec N x : ℝ) + (artanhErrQ N x : ℝ) ≤ (hi : ℝ) := by
    exact_mod_cast hhi
  exact ⟨by linarith, by linarith⟩

private def scale64 : ℚ := (10 ^ 64 : ℕ)
private def l16Lo : ℚ :=
  645385211375711716729239156839929281289086253497538428353778128 / scale64
private def l16Hi : ℚ :=
  645385211375711716729239156839929281289086253497538428353778129 / scale64
private def l25Lo : ℚ :=
  408219945202551295545770651553198701772117476335202297285614205 / scale64
private def l25Hi : ℚ :=
  408219945202551295545770651553198701772117476335202297285614209 / scale64
private def l81Lo : ℚ :=
  124225199985571533112931286312089067623603395814590685434094050 / scale64
private def l81Hi : ℚ :=
  124225199985571533112931286312089067623603395814590685434094052 / scale64
private def l2401Lo : ℚ :=
  4165798852162327384864631069350944721449801663835876741704356 / scale64
private def l2401Hi : ℚ :=
  4165798852162327384864631069350944721449801663835876741704357 / scale64
private def l121Lo : ℚ :=
  82988028146950938761862214070155512438213927028014144277531646 / scale64
private def l121Hi : ℚ :=
  82988028146950938761862214070155512438213927028014144277531647 / scale64
private def l169Lo : ℚ :=
  59347355198145473546805383904020710994601990350378302819665091 / scale64
private def l169Hi : ℚ :=
  59347355198145473546805383904020710994601990350378302819665093 / scale64

private def p2Lo : ℚ := 7 * l16Lo + 5 * l25Lo + 3 * l81Lo
private def p2Hi : ℚ := 7 * l16Hi + 5 * l25Hi + 3 * l81Hi
private def p3Lo : ℚ := 11 * l16Lo + 8 * l25Lo + 5 * l81Lo
private def p3Hi : ℚ := 11 * l16Hi + 8 * l25Hi + 5 * l81Hi
private def p5Lo : ℚ := 16 * l16Lo + 12 * l25Lo + 7 * l81Lo
private def p5Hi : ℚ := 16 * l16Hi + 12 * l25Hi + 7 * l81Hi
private def p7Lo : ℚ := (5 * p2Lo + p3Lo + 2 * p5Lo + l2401Lo) / 4
private def p7Hi : ℚ := (5 * p2Hi + p3Hi + 2 * p5Hi + l2401Hi) / 4
private def p11Lo : ℚ := (3 * p2Lo + p3Lo + p5Lo + l121Lo) / 2
private def p11Hi : ℚ := (3 * p2Hi + p3Hi + p5Hi + l121Hi) / 2
private def p13Lo : ℚ := (3 * p2Lo + p3Lo + p7Lo + l169Lo) / 2
private def p13Hi : ℚ := (3 * p2Hi + p3Hi + p7Hi + l169Hi) / 2

private lemma log_16_15_mem_Icc :
    (l16Lo : ℝ) ≤ Real.log ((16 / 15 : ℚ) : ℝ) ∧ Real.log ((16 / 15 : ℚ) : ℝ) ≤ (l16Hi : ℝ) :=
  log_rat_mem_Icc_of_artanh (N := 21) (x := 1 / 31)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma log_25_24_mem_Icc :
    (l25Lo : ℝ) ≤ Real.log ((25 / 24 : ℚ) : ℝ) ∧ Real.log ((25 / 24 : ℚ) : ℝ) ≤ (l25Hi : ℝ) :=
  log_rat_mem_Icc_of_artanh (N := 18) (x := 1 / 49)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma log_81_80_mem_Icc :
    (l81Lo : ℝ) ≤ Real.log ((81 / 80 : ℚ) : ℝ) ∧ Real.log ((81 / 80 : ℚ) : ℝ) ≤ (l81Hi : ℝ) :=
  log_rat_mem_Icc_of_artanh (N := 14) (x := 1 / 161)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma log_2401_2400_mem_Icc :
    (l2401Lo : ℝ) ≤ Real.log ((2401 / 2400 : ℚ) : ℝ) ∧
      Real.log ((2401 / 2400 : ℚ) : ℝ) ≤ (l2401Hi : ℝ) :=
  log_rat_mem_Icc_of_artanh (N := 9) (x := 1 / 4801)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma log_121_120_mem_Icc :
    (l121Lo : ℝ) ≤ Real.log ((121 / 120 : ℚ) : ℝ) ∧
      Real.log ((121 / 120 : ℚ) : ℝ) ≤ (l121Hi : ℝ) :=
  log_rat_mem_Icc_of_artanh (N := 13) (x := 1 / 241)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma log_169_168_mem_Icc :
    (l169Lo : ℝ) ≤ Real.log ((169 / 168 : ℚ) : ℝ) ∧
      Real.log ((169 / 168 : ℚ) : ℝ) ≤ (l169Hi : ℝ) :=
  log_rat_mem_Icc_of_artanh (N := 12) (x := 1 / 337)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma log_machin_235 {p : ℝ} {a b c : ℕ}
    (hprod : p = ((16 / 15 : ℚ) : ℝ) ^ a * ((25 / 24 : ℚ) : ℝ) ^ b * ((81 / 80 : ℚ) : ℝ) ^ c) :
    Real.log p =
      (a : ℝ) * Real.log ((16 / 15 : ℚ) : ℝ) + (b : ℝ) * Real.log ((25 / 24 : ℚ) : ℝ) +
        (c : ℝ) * Real.log ((81 / 80 : ℚ) : ℝ) := by
  rw [hprod, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]

private lemma log_two_64 : (p2Lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (p2Hi : ℝ) := by
  have hm := log_machin_235 (p := 2) (a := 7) (b := 5) (c := 3) (by norm_num)
  obtain ⟨h1L, h1H⟩ := log_16_15_mem_Icc
  obtain ⟨h2L, h2H⟩ := log_25_24_mem_Icc
  obtain ⟨h3L, h3H⟩ := log_81_80_mem_Icc
  rw [p2Lo, p2Hi, hm]; push_cast; constructor <;> linarith

private lemma log_three_64 : (p3Lo : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (p3Hi : ℝ) := by
  have hm := log_machin_235 (p := 3) (a := 11) (b := 8) (c := 5) (by norm_num)
  obtain ⟨h1L, h1H⟩ := log_16_15_mem_Icc
  obtain ⟨h2L, h2H⟩ := log_25_24_mem_Icc
  obtain ⟨h3L, h3H⟩ := log_81_80_mem_Icc
  rw [p3Lo, p3Hi, hm]; push_cast; constructor <;> linarith

private lemma log_five_64 : (p5Lo : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (p5Hi : ℝ) := by
  have hm := log_machin_235 (p := 5) (a := 16) (b := 12) (c := 7) (by norm_num)
  obtain ⟨h1L, h1H⟩ := log_16_15_mem_Icc
  obtain ⟨h2L, h2H⟩ := log_25_24_mem_Icc
  obtain ⟨h3L, h3H⟩ := log_81_80_mem_Icc
  rw [p5Lo, p5Hi, hm]; push_cast; constructor <;> linarith

private lemma log_seven_64 : (p7Lo : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (p7Hi : ℝ) := by
  have hprod : (7 : ℝ) ^ 4 = (2 : ℝ) ^ 5 * 3 * (5 : ℝ) ^ 2 * ((2401 / 2400 : ℚ) : ℝ) := by
    norm_num
  have hlog := congr_arg Real.log hprod
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  obtain ⟨h2L, h2H⟩ := log_two_64
  obtain ⟨h3L, h3H⟩ := log_three_64
  obtain ⟨h5L, h5H⟩ := log_five_64
  obtain ⟨hdL, hdH⟩ := log_2401_2400_mem_Icc
  rw [p7Lo, p7Hi]; push_cast; constructor <;> linarith

private lemma log_eleven_64 : (p11Lo : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ (p11Hi : ℝ) := by
  have hprod : (11 : ℝ) ^ 2 = (2 : ℝ) ^ 3 * 3 * 5 * ((121 / 120 : ℚ) : ℝ) := by norm_num
  have hlog := congr_arg Real.log hprod
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hlog
  push_cast at hlog
  obtain ⟨h2L, h2H⟩ := log_two_64
  obtain ⟨h3L, h3H⟩ := log_three_64
  obtain ⟨h5L, h5H⟩ := log_five_64
  obtain ⟨hdL, hdH⟩ := log_121_120_mem_Icc
  rw [p11Lo, p11Hi]; push_cast; constructor <;> linarith

private lemma log_thirteen_64 : (p13Lo : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ (p13Hi : ℝ) := by
  have hprod : (13 : ℝ) ^ 2 = (2 : ℝ) ^ 3 * 3 * 7 * ((169 / 168 : ℚ) : ℝ) := by norm_num
  have hlog := congr_arg Real.log hprod
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hlog
  push_cast at hlog
  obtain ⟨h2L, h2H⟩ := log_two_64
  obtain ⟨h3L, h3H⟩ := log_three_64
  obtain ⟨h7L, h7H⟩ := log_seven_64
  obtain ⟨hdL, hdH⟩ := log_169_168_mem_Icc
  rw [p13Lo, p13Hi]; push_cast; constructor <;> linarith

/-- Certified 60-digit rational enclosures for `Real.log p` for `p ∈ {2, 3, 5, 7, 11, 13}`. -/
theorem primeLog_mem_Icc (i : Fin 6) :
    (primeLogLo i : ℝ) ≤ Real.log (smallPrime i : ℝ) ∧
      Real.log (smallPrime i : ℝ) ≤ (primeLogHi i : ℝ) := by
  fin_cases i
  · change (primeLogLo 0 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (primeLogHi 0 : ℝ)
    exact ⟨le_trans (Rat.cast_le.mpr (by decide +kernel : primeLogLo 0 ≤ p2Lo)) log_two_64.1,
      le_trans log_two_64.2 (Rat.cast_le.mpr (by decide +kernel : p2Hi ≤ primeLogHi 0))⟩
  · change (primeLogLo 1 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (primeLogHi 1 : ℝ)
    exact ⟨le_trans (Rat.cast_le.mpr (by decide +kernel : primeLogLo 1 ≤ p3Lo)) log_three_64.1,
      le_trans log_three_64.2 (Rat.cast_le.mpr (by decide +kernel : p3Hi ≤ primeLogHi 1))⟩
  · change (primeLogLo 2 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (primeLogHi 2 : ℝ)
    exact ⟨le_trans (Rat.cast_le.mpr (by decide +kernel : primeLogLo 2 ≤ p5Lo)) log_five_64.1,
      le_trans log_five_64.2 (Rat.cast_le.mpr (by decide +kernel : p5Hi ≤ primeLogHi 2))⟩
  · change (primeLogLo 3 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (primeLogHi 3 : ℝ)
    exact ⟨le_trans (Rat.cast_le.mpr (by decide +kernel : primeLogLo 3 ≤ p7Lo)) log_seven_64.1,
      le_trans log_seven_64.2 (Rat.cast_le.mpr (by decide +kernel : p7Hi ≤ primeLogHi 3))⟩
  · change (primeLogLo 4 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ (primeLogHi 4 : ℝ)
    exact ⟨le_trans (Rat.cast_le.mpr (by decide +kernel : primeLogLo 4 ≤ p11Lo)) log_eleven_64.1,
      le_trans log_eleven_64.2 (Rat.cast_le.mpr (by decide +kernel : p11Hi ≤ primeLogHi 4))⟩
  · change (primeLogLo 5 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ (primeLogHi 5 : ℝ)
    exact ⟨le_trans (Rat.cast_le.mpr (by decide +kernel : primeLogLo 5 ≤ p13Lo)) log_thirteen_64.1,
      le_trans log_thirteen_64.2 (Rat.cast_le.mpr (by decide +kernel : p13Hi ≤ primeLogHi 5))⟩

/-- Strict lower bound `693 / 1000 < Real.log 2`. -/
theorem log_two_gt_693_div_1000 : (693 / 1000 : ℝ) < Real.log 2 := by
  have h1 : ((693 / 1000 : ℚ) : ℝ) < (primeLogLo 0 : ℝ) :=
    Rat.cast_lt.mpr (by decide +kernel)
  have h2 : (primeLogLo 0 : ℝ) ≤ Real.log 2 := by simpa [smallPrime] using (primeLog_mem_Icc 0).1
  push_cast at h1; exact lt_of_lt_of_le h1 h2

/-- Strict upper bound `Real.log 2 < 7 / 10`. -/
theorem log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have h1 : (primeLogHi 0 : ℝ) < ((7 / 10 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr (by decide +kernel)
  have h2 : Real.log 2 ≤ (primeLogHi 0 : ℝ) := by simpa [smallPrime] using (primeLog_mem_Icc 0).2
  push_cast at h1; exact lt_of_le_of_lt h2 h1

/-! ### 3. Root Enclosure, Smooth-Log Interval, and Baker–Davenport Certificate Verifier -/

/-- Sign-change localization for `dominantRoot k`: if `3 / 2 ≤ L < U ≤ 2` and
`x ^ (k + 1) - 2 * x ^ k + 1` is negative at `L` and positive at `U`, then
`L < dominantRoot k < U`. -/
theorem dominantRoot_mem_Ioo_of_poly_signs {k : ℕ} (hk : 2 ≤ k) {L U : ℚ}
    (h32 : (3 / 2 : ℚ) ≤ L) (hLU : L < U) (hU2 : U ≤ 2)
    (hneg : L ^ (k + 1) - 2 * L ^ k + 1 < 0)
    (hpos : 0 < U ^ (k + 1) - 2 * U ^ k + 1) :
    (L : ℝ) < dominantRoot k ∧ dominantRoot k < (U : ℝ) := by
  have hL32 : (3 / 2 : ℝ) ≤ (L : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr h32
  have hLU_r : (L : ℝ) < (U : ℝ) := Rat.cast_lt.mpr hLU
  have hU2_r : (U : ℝ) ≤ 2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hU2
  have hneg_r : (L : ℝ) ^ (k + 1) - 2 * (L : ℝ) ^ k + 1 < 0 := by exact_mod_cast hneg
  have hpos_r : 0 < (U : ℝ) ^ (k + 1) - 2 * (U : ℝ) ^ k + 1 := by exact_mod_cast hpos
  have hL_eval : Polynomial.aeval (L : ℝ) (charPoly ℝ k) < 0 := by
    have hmul : ((L : ℝ) - 1) * Polynomial.aeval (L : ℝ) (charPoly ℝ k) < 0 := by
      rw [aeval_sub_one_mul_charPoly (R := ℝ)]; exact hneg_r
    exact neg_of_mul_neg_right hmul (by linarith)
  have hU_eval : 0 < Polynomial.aeval (U : ℝ) (charPoly ℝ k) := by
    have hmul : 0 < ((U : ℝ) - 1) * Polynomial.aeval (U : ℝ) (charPoly ℝ k) := by
      rw [aeval_sub_one_mul_charPoly (R := ℝ)]; exact hpos_r
    exact pos_of_mul_pos_right hmul (by linarith)
  have hL_le : (L : ℝ) ≤ dominantRoot k := by
    rw [dominantRoot_def]
    exact le_csSup ⟨2, fun _ hx ↦ hx.1.2⟩ ⟨⟨by linarith, by linarith⟩, hL_eval.le⟩
  have hL_lt : (L : ℝ) < dominantRoot k :=
    lt_of_le_of_ne hL_le fun heq ↦ by linarith [heq ▸ hL_eval, aeval_dominantRoot_eq_zero hk]
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc hLU_r.le
    (charPoly ℝ k).continuous_aeval.continuousOn ⟨hL_eval.le, hU_eval.le⟩
  have hr_eq : r = dominantRoot k :=
    eq_dominantRoot_of_aeval_real_eq_zero_of_one_le hk hr0 (by linarith [hrIcc.1])
  have hU_gt : dominantRoot k < (U : ℝ) :=
    lt_of_le_of_ne (hr_eq ▸ hrIcc.2) fun heq ↦ by linarith [heq ▸ aeval_dominantRoot_eq_zero hk]
  exact ⟨hL_lt, hU_gt⟩

/-- Rational version of the auxiliary function
`f_k(x) = (x - 1) / (2 + (k + 1) * (x - 2))`. -/
@[expose] def auxRatFunQ (k : ℕ) (x : ℚ) : ℚ :=
  (x - 1) / (2 + ((k : ℚ) + 1) * (x - 2))

/-- Coercing `auxRatFunQ k x` to `ℝ` agrees with `auxRatFun k (x : ℝ)`. -/
@[simp]
theorem coe_auxRatFunQ (k : ℕ) (x : ℚ) :
    (auxRatFunQ k x : ℝ) = auxRatFun k (x : ℝ) := by
  rw [auxRatFunQ, auxRatFun_def]; push_cast; rfl

/-- On any interval where the denominator `2 + (k + 1) * (x - 2)` is positive and `2 ≤ k`,
`auxRatFun k` is strictly antitone. -/
theorem auxRatFun_strictAnti_of_pos_den {k : ℕ} (hk : 2 ≤ k) {x y : ℝ} (hxy : x < y)
    (hx : 0 < 2 + ((k : ℝ) + 1) * (x - 2))
    (hy : 0 < 2 + ((k : ℝ) + 1) * (y - 2)) :
    auxRatFun k y < auxRatFun k x := by
  rw [auxRatFun_def, auxRatFun_def, div_lt_div_iff₀ hy hx]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- Integer exponent tuple `(e2, e3, e5, e7, e11, e13)` specifying a positive `13`-smooth
rational number `2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13`. -/
structure SmoothExp where
  /-- Exponent of the prime `2`. -/
  e2 : ℤ
  /-- Exponent of the prime `3`. -/
  e3 : ℤ
  /-- Exponent of the prime `5`. -/
  e5 : ℤ
  /-- Exponent of the prime `7`. -/
  e7 : ℤ
  /-- Exponent of the prime `11`. -/
  e11 : ℤ
  /-- Exponent of the prime `13`. -/
  e13 : ℤ
  deriving DecidableEq, Repr

/-- The positive `13`-smooth rational number associated to `e : SmoothExp`. -/
@[expose] def smoothRat (e : SmoothExp) : ℚ :=
  (2 : ℚ) ^ e.e2 * (3 : ℚ) ^ e.e3 * (5 : ℚ) ^ e.e5 *
    (7 : ℚ) ^ e.e7 * (11 : ℚ) ^ e.e11 * (13 : ℚ) ^ e.e13

/-- Certified lower bound for a single signed prime-logarithm term `c * log (smallPrime i)`. -/
@[expose] def smoothTermLogLo (c : ℤ) (i : Fin 6) : ℚ :=
  if 0 ≤ c then (c : ℚ) * primeLogLo i else (c : ℚ) * primeLogHi i

/-- Certified upper bound for a single signed prime-logarithm term `c * log (smallPrime i)`. -/
@[expose] def smoothTermLogHi (c : ℤ) (i : Fin 6) : ℚ :=
  if 0 ≤ c then (c : ℚ) * primeLogHi i else (c : ℚ) * primeLogLo i

/-- Certified rational lower bound for `Real.log (smoothRat e)`. -/
@[expose] def smoothLogLo (e : SmoothExp) : ℚ :=
  smoothTermLogLo e.e2 0 + smoothTermLogLo e.e3 1 + smoothTermLogLo e.e5 2 +
    smoothTermLogLo e.e7 3 + smoothTermLogLo e.e11 4 + smoothTermLogLo e.e13 5

/-- Certified rational upper bound for `Real.log (smoothRat e)`. -/
@[expose] def smoothLogHi (e : SmoothExp) : ℚ :=
  smoothTermLogHi e.e2 0 + smoothTermLogHi e.e3 1 + smoothTermLogHi e.e5 2 +
    smoothTermLogHi e.e7 3 + smoothTermLogHi e.e11 4 + smoothTermLogHi e.e13 5

private lemma smoothRat_pos (e : SmoothExp) : (0 : ℚ) < smoothRat e := by
  rw [smoothRat]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ e.e2 := zpow_pos (by norm_num) _
  have h3 : (0 : ℚ) < (3 : ℚ) ^ e.e3 := zpow_pos (by norm_num) _
  have h5 : (0 : ℚ) < (5 : ℚ) ^ e.e5 := zpow_pos (by norm_num) _
  have h7 : (0 : ℚ) < (7 : ℚ) ^ e.e7 := zpow_pos (by norm_num) _
  have h11 : (0 : ℚ) < (11 : ℚ) ^ e.e11 := zpow_pos (by norm_num) _
  have h13 : (0 : ℚ) < (13 : ℚ) ^ e.e13 := zpow_pos (by norm_num) _
  positivity

private lemma smoothTermLog_mem_Icc (c : ℤ) (i : Fin 6) :
    (smoothTermLogLo c i : ℝ) ≤ (c : ℝ) * Real.log (smallPrime i : ℝ) ∧
      (c : ℝ) * Real.log (smallPrime i : ℝ) ≤ (smoothTermLogHi c i : ℝ) := by
  obtain ⟨hlo, hhi⟩ := primeLog_mem_Icc i
  by_cases hc : 0 ≤ c
  · simp only [smoothTermLogLo, smoothTermLogHi, hc, ↓reduceIte, Rat.cast_mul, Rat.cast_intCast]
    have hc_r : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    exact ⟨mul_le_mul_of_nonneg_left hlo hc_r, mul_le_mul_of_nonneg_left hhi hc_r⟩
  · simp only [smoothTermLogLo, smoothTermLogHi, hc, ↓reduceIte, Rat.cast_mul, Rat.cast_intCast]
    have hc_r : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    exact ⟨mul_le_mul_of_nonpos_left hhi hc_r, mul_le_mul_of_nonpos_left hlo hc_r⟩

private lemma log_smoothRat_mem_Icc (e : SmoothExp) :
    (smoothLogLo e : ℝ) ≤ Real.log (smoothRat e : ℝ) ∧
      Real.log (smoothRat e : ℝ) ≤ (smoothLogHi e : ℝ) := by
  have hlog : Real.log (smoothRat e : ℝ) =
      (e.e2 : ℝ) * Real.log (smallPrime 0 : ℝ) + (e.e3 : ℝ) * Real.log (smallPrime 1 : ℝ) +
        (e.e5 : ℝ) * Real.log (smallPrime 2 : ℝ) + (e.e7 : ℝ) * Real.log (smallPrime 3 : ℝ) +
        (e.e11 : ℝ) * Real.log (smallPrime 4 : ℝ) + (e.e13 : ℝ) * Real.log (smallPrime 5 : ℝ) := by
    rw [smoothRat]; push_cast
    have h2 : ((2 : ℝ) ^ e.e2) ≠ 0 := (zpow_pos (by norm_num) _).ne'
    have h3 : ((3 : ℝ) ^ e.e3) ≠ 0 := (zpow_pos (by norm_num) _).ne'
    have h5 : ((5 : ℝ) ^ e.e5) ≠ 0 := (zpow_pos (by norm_num) _).ne'
    have h7 : ((7 : ℝ) ^ e.e7) ≠ 0 := (zpow_pos (by norm_num) _).ne'
    have h11 : ((11 : ℝ) ^ e.e11) ≠ 0 := (zpow_pos (by norm_num) _).ne'
    have h13 : ((13 : ℝ) ^ e.e13) ≠ 0 := (zpow_pos (by norm_num) _).ne'
    rw [Real.log_mul (by positivity) h13, Real.log_mul (by positivity) h11,
      Real.log_mul (by positivity) h7, Real.log_mul (by positivity) h5,
      Real.log_mul h2 h3,
      Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_zpow]
    simp [smallPrime]
  have ht0 := smoothTermLog_mem_Icc e.e2 0
  have ht1 := smoothTermLog_mem_Icc e.e3 1
  have ht2 := smoothTermLog_mem_Icc e.e5 2
  have ht3 := smoothTermLog_mem_Icc e.e7 3
  have ht4 := smoothTermLog_mem_Icc e.e11 4
  have ht5 := smoothTermLog_mem_Icc e.e13 5
  rw [hlog, smoothLogLo, smoothLogHi]; push_cast; constructor <;> linarith

/-- Certified degree-9 rational lower bound for `log ((1 + u) / (1 - u))`, evaluated in Horner
form for fast kernel reduction. -/
@[expose] def artanh5Lo (u : ℚ) : ℚ :=
  let u2 := u * u
  2 * u * (1 + u2 * (1 / 3 + u2 * (1 / 5 + u2 * (1 / 7 + u2 / 9)))) - artanhErrQ 5 u

/-- Certified degree-9 rational upper bound for `log ((1 + u) / (1 - u))`, evaluated in Horner
form for fast kernel reduction. -/
@[expose] def artanh5Hi (u : ℚ) : ℚ :=
  let u2 := u * u
  2 * u * (1 + u2 * (1 / 3 + u2 * (1 / 5 + u2 * (1 / 7 + u2 / 9)))) + artanhErrQ 5 u

/-- `artanh5Lo u` equals `artanhPartialQ 5 u - artanhErrQ 5 u`. -/
theorem artanh5Lo_eq (u : ℚ) : artanh5Lo u = artanhPartialQ 5 u - artanhErrQ 5 u := by
  simp only [artanh5Lo, artanhPartialQ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  ring

/-- `artanh5Hi u` equals `artanhPartialQ 5 u + artanhErrQ 5 u`. -/
theorem artanh5Hi_eq (u : ℚ) : artanh5Hi u = artanhPartialQ 5 u + artanhErrQ 5 u := by
  simp only [artanh5Hi, artanhPartialQ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  ring

/-- Certified rational interval `(lo, hi)` enclosing `Real.log x` for `x ∈ [L, U]`,
computed by factoring out the `13`-smooth rational `smoothRat e` and applying `artanh5Lo` /
`artanh5Hi` to the residual ratios. -/
def logIntervalQ (L U : ℚ) (e : SmoothExp) : ℚ × ℚ :=
  let r := smoothRat e
  let uLo := (L - r) / (L + r)
  let uHi := (U - r) / (U + r)
  (smoothLogLo e + artanh5Lo uLo, smoothLogHi e + artanh5Hi uHi)

private lemma abs_sub_div_add_lt_one {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    |(a - b) / (a + b)| < 1 := by
  have hab : 0 < a + b := add_pos ha hb
  rw [abs_div, abs_of_pos hab, div_lt_one hab, abs_lt]
  constructor <;> linarith

/-- Soundness of `logIntervalQ`: if `0 < L` and `L ≤ x ≤ U`, then `Real.log x` lies in the
closed rational interval returned by `logIntervalQ L U e`. -/
theorem log_mem_Icc_of_logIntervalQ {L U : ℚ} {x : ℝ} (e : SmoothExp)
    (hL : 0 < L) (hLx : (L : ℝ) ≤ x) (hxU : x ≤ (U : ℝ)) :
    ((logIntervalQ L U e).1 : ℝ) ≤ Real.log x ∧ Real.log x ≤ ((logIntervalQ L U e).2 : ℝ) := by
  set r : ℚ := smoothRat e
  set uLo : ℚ := (L - r) / (L + r)
  set uHi : ℚ := (U - r) / (U + r)
  have hr : 0 < r := smoothRat_pos e
  have hL_r : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hL
  have hU_r : (0 : ℝ) < (U : ℝ) := by linarith
  have hU : 0 < U := Rat.cast_pos.mp hU_r
  have hr_r : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hx_pos : 0 < x := by linarith
  have hlog_split : Real.log x = Real.log (r : ℝ) + Real.log (x / (r : ℝ)) := by
    rw [← Real.log_mul hr_r.ne' (div_pos hx_pos hr_r).ne', mul_div_cancel₀ _ hr_r.ne']
  have hlog_L : Real.log ((L : ℝ) / (r : ℝ)) ≤ Real.log (x / (r : ℝ)) :=
    Real.log_le_log (div_pos hL_r hr_r) (div_le_div_of_nonneg_right hLx hr_r.le)
  have hlog_U : Real.log (x / (r : ℝ)) ≤ Real.log ((U : ℝ) / (r : ℝ)) :=
    Real.log_le_log (div_pos hx_pos hr_r) (div_le_div_of_nonneg_right hxU hr_r.le)
  have huLo_eq : (1 + (uLo : ℝ)) / (1 - (uLo : ℝ)) = (L : ℝ) / (r : ℝ) := by
    have hLr_ne : (L : ℝ) + (r : ℝ) ≠ 0 := by linarith
    have hr_ne : (r : ℝ) ≠ 0 := hr_r.ne'
    change (1 + (((L - r) / (L + r) : ℚ) : ℝ)) / (1 - (((L - r) / (L + r) : ℚ) : ℝ)) = _
    push_cast; field_simp [hLr_ne, hr_ne]; ring
  have huHi_eq : (1 + (uHi : ℝ)) / (1 - (uHi : ℝ)) = (U : ℝ) / (r : ℝ) := by
    have hUr_ne : (U : ℝ) + (r : ℝ) ≠ 0 := by linarith
    have hr_ne : (r : ℝ) ≠ 0 := hr_r.ne'
    change (1 + (((U - r) / (U + r) : ℚ) : ℝ)) / (1 - (((U - r) / (U + r) : ℚ) : ℝ)) = _
    push_cast; field_simp [hUr_ne, hr_ne]; ring
  have habs_lo := abs_log_div_one_sub_sub_artanhPartialQ_le (abs_sub_div_add_lt_one hL hr) 5
  have habs_hi := abs_log_div_one_sub_sub_artanhPartialQ_le (abs_sub_div_add_lt_one hU hr) 5
  have hlo_art : (artanh5Lo uLo : ℝ) ≤ Real.log ((L : ℝ) / (r : ℝ)) := by
    have h1 := (abs_le.mp habs_lo).1
    rw [artanh5Lo_eq]; push_cast
    change -((artanhErrQ 5 uLo : ℝ)) ≤
      Real.log ((1 + (uLo : ℝ)) / (1 - (uLo : ℝ))) - (artanhPartialQ 5 uLo : ℝ) at h1
    rw [huLo_eq] at h1; linarith
  have hhi_art : Real.log ((U : ℝ) / (r : ℝ)) ≤ (artanh5Hi uHi : ℝ) := by
    have h2 := (abs_le.mp habs_hi).2
    rw [artanh5Hi_eq]; push_cast
    change Real.log ((1 + (uHi : ℝ)) / (1 - (uHi : ℝ))) - (artanhPartialQ 5 uHi : ℝ) ≤
      (artanhErrQ 5 uHi : ℝ) at h2
    rw [huHi_eq] at h2; linarith
  obtain ⟨hsLo, hsHi⟩ := log_smoothRat_mem_Icc e
  change ((smoothLogLo e + artanh5Lo uLo : ℚ) : ℝ) ≤ Real.log x ∧
    Real.log x ≤ ((smoothLogHi e + artanh5Hi uHi : ℚ) : ℝ)
  push_cast; constructor <;> linarith

/-- Certificate data for a single Baker–Davenport reduction step at parameter `k`. -/
structure SmallKCert where
  /-- Recurrence order `k ≥ 2`. -/
  k : ℕ
  /-- Rational lower bound for `dominantRoot k`. -/
  alphaLo : ℚ
  /-- Rational upper bound for `dominantRoot k`. -/
  alphaHi : ℚ
  /-- `13`-smooth exponent approximation to `dominantRoot k`. -/
  expAlpha : SmoothExp
  /-- `13`-smooth exponent approximation to `3 * (2 * α - 1) * f_k(α)`. -/
  expGamma : SmoothExp
  /-- Upper bound `M` on `n - 1` entering the reduction step. -/
  M : ℕ
  /-- Denominator `q > 0` of the Baker–Davenport convergent `a / q ≈ μ`. -/
  q : ℕ
  /-- Numerator `a` of the convergent `a / q ≈ μ`. -/
  a : ℤ
  /-- Floor integer `b` separating `q * ν` from `ℤ` inside `(b, b + 1)`. -/
  b : ℤ
  /-- Reduced upper bound `Nout` on `n` certified by this step. -/
  Nout : ℕ
  deriving DecidableEq, Repr

/-- Decidable rational verifier for a Baker–Davenport reduction certificate `c : SmallKCert`. -/
@[expose] def verifySmallKCert (c : SmallKCert) : Bool :=
  let gLo := 3 * (2 * c.alphaLo - 1) * auxRatFunQ c.k c.alphaHi
  let gHi := 3 * (2 * c.alphaHi - 1) * auxRatFunQ c.k c.alphaLo
  let rA := smoothRat c.expAlpha
  let uALo := (c.alphaLo - rA) / (c.alphaLo + rA)
  let uAHi := (c.alphaHi - rA) / (c.alphaHi + rA)
  let rG := smoothRat c.expGamma
  let uGLo := (gLo - rG) / (gLo + rG)
  let uGHi := (gHi - rG) / (gHi + rG)
  let la := (smoothLogLo c.expAlpha + artanh5Lo uALo, smoothLogHi c.expAlpha + artanh5Hi uAHi)
  let lg := (smoothLogLo c.expGamma + artanh5Lo uGLo, smoothLogHi c.expGamma + artanh5Hi uGHi)
  let muLo := la.1 / primeLogHi 0
  let muHi := la.2 / primeLogLo 0
  let nuLo := lg.1 / primeLogHi 0
  let nuHi := lg.2 / primeLogLo 0
  let delta := max |(c.q : ℚ) * muLo - c.a| |(c.q : ℚ) * muHi - c.a|
  let eps := min ((c.q : ℚ) * nuLo - c.b) ((c.b : ℚ) + 1 - (c.q : ℚ) * nuHi)
  let margin := eps - (c.M : ℚ) * delta
  decide (2 ≤ c.k) &&
  decide ((3 / 2 : ℚ) ≤ c.alphaLo) &&
  decide (c.alphaLo < c.alphaHi) &&
  decide (c.alphaHi ≤ 2) &&
  decide (0 < 2 + ((c.k : ℚ) + 1) * (c.alphaLo - 2)) &&
  decide ((c.alphaLo - 2) * c.alphaLo ^ c.k + 1 < 0) &&
  decide (0 < (c.alphaHi - 2) * c.alphaHi ^ c.k + 1) &&
  decide (0 < gLo) &&
  decide (|uALo| < 1) &&
  decide (|uAHi| < 1) &&
  decide (|uGLo| < 1) &&
  decide (|uGHi| < 1) &&
  decide (0 ≤ la.1) &&
  decide (0 ≤ lg.1) &&
  decide (0 < c.q) &&
  decide (0 < margin) &&
  decide (8 * (c.q : ℚ) ≤ margin * c.alphaLo ^ (c.Nout + 1))

private lemma abs_le_max_abs_of_mem_Icc {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    |y| ≤ max |x| |z| := by
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le x, le_max_left |x| |z|],
    by linarith [le_abs_self z, le_max_right |x| |z|]⟩

private lemma quotient_mem_Icc_of_bounds {x lo hi d dLo dHi : ℝ}
    (hlo0 : 0 ≤ lo) (hlox : lo ≤ x) (hxhi : x ≤ hi)
    (hdLo0 : 0 < dLo) (hdLo : dLo ≤ d) (hdHi : d ≤ dHi) :
    lo / dHi ≤ x / d ∧ x / d ≤ hi / dLo := by
  have hd0 : 0 < d := lt_of_lt_of_le hdLo0 hdLo
  exact ⟨(div_le_div_of_nonneg_left hlo0 hd0 hdHi).trans
      (div_le_div_of_nonneg_right hlox hd0.le),
    (div_le_div_of_nonneg_right hxhi hd0.le).trans
      (div_le_div_of_nonneg_left (by linarith) hdLo0 hdLo)⟩

private lemma baker_davenport_core {k M q Nout : ℕ} {a b : ℤ}
    {alphaLo muLo muHi nuLo nuHi : ℚ} {μ ν : ℝ}
    (hk : 2 ≤ k) (hαLo_pos : (0 : ℝ) < (alphaLo : ℝ)) (hαLo : (alphaLo : ℝ) < dominantRoot k)
    (hμLo : (muLo : ℝ) ≤ μ) (hμHi : μ ≤ (muHi : ℝ))
    (hνLo : (nuLo : ℝ) ≤ ν) (hνHi : ν ≤ (nuHi : ℝ))
    (hq_pos : 0 < q)
    (hmargin_pos : 0 < min ((q : ℚ) * nuLo - b) ((b : ℚ) + 1 - (q : ℚ) * nuHi) -
      (M : ℚ) * max |(q : ℚ) * muLo - a| |(q : ℚ) * muHi - a|)
    (hbound : 8 * (q : ℚ) ≤
      (min ((q : ℚ) * nuLo - b) ((b : ℚ) + 1 - (q : ℚ) * nuHi) -
        (M : ℚ) * max |(q : ℚ) * muLo - a| |(q : ℚ) * muHi - a|) * alphaLo ^ (Nout + 1))
    {n p : ℕ} (hnM : n - 1 ≤ M)
    (hlin : |((n - 1 : ℕ) : ℝ) * μ - (p : ℝ) + ν| < 8 * dominantRoot k ^ (-(n : ℤ))) :
    n ≤ Nout := by
  set α : ℝ := dominantRoot k
  set delta : ℚ := max |(q : ℚ) * muLo - a| |(q : ℚ) * muHi - a|
  set eps : ℚ := min ((q : ℚ) * nuLo - b) ((b : ℚ) + 1 - (q : ℚ) * nuHi)
  set margin : ℚ := eps - (M : ℚ) * delta
  have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hdelta_bound : |(q : ℝ) * μ - (a : ℝ)| ≤ (delta : ℝ) := by
    have hlo : (q : ℝ) * (muLo : ℝ) - (a : ℝ) ≤ (q : ℝ) * μ - (a : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hμLo hq_r.le]
    have hhi : (q : ℝ) * μ - (a : ℝ) ≤ (q : ℝ) * (muHi : ℝ) - (a : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hμHi hq_r.le]
    have hmax := abs_le_max_abs_of_mem_Icc hlo hhi
    have hcast : (delta : ℝ) =
        max |(q : ℝ) * (muLo : ℝ) - (a : ℝ)| |(q : ℝ) * (muHi : ℝ) - (a : ℝ)| := by
      simp [delta]
    rwa [hcast]
  have hmargin_r : (0 : ℝ) < (margin : ℝ) := Rat.cast_pos.mpr hmargin_pos
  have hmargin_eq : (margin : ℝ) = (eps : ℝ) - (M : ℝ) * (delta : ℝ) := by simp [margin]
  have heps_pos : (0 : ℝ) < (eps : ℝ) := by
    have hdelta0 : (0 : ℝ) ≤ (delta : ℝ) := le_trans (abs_nonneg _) hdelta_bound
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have heps_dist : ∀ m : ℤ, (eps : ℝ) ≤ |(q : ℝ) * ν - (m : ℝ)| := by
    intro m
    have he1 : (eps : ℝ) ≤ (q : ℝ) * (nuLo : ℝ) - (b : ℝ) := by
      have h : (eps : ℝ) ≤ (((q : ℚ) * nuLo - b : ℚ) : ℝ) :=
        Rat.cast_le.mpr (min_le_left _ _)
      push_cast at h; exact h
    have he2 : (eps : ℝ) ≤ (b : ℝ) + 1 - (q : ℝ) * (nuHi : ℝ) := by
      have h : (eps : ℝ) ≤ (((b : ℚ) + 1 - (q : ℚ) * nuHi : ℚ) : ℝ) :=
        Rat.cast_le.mpr (min_le_right _ _)
      push_cast at h; exact h
    have hqν_lo : (eps : ℝ) ≤ (q : ℝ) * ν - (b : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hνLo hq_r.le]
    have hqν_hi : (eps : ℝ) ≤ (b : ℝ) + 1 - (q : ℝ) * ν := by
      linarith [mul_le_mul_of_nonneg_left hνHi hq_r.le]
    rcases le_or_gt m b with hmb | hbm
    · have hm_r : (m : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr hmb
      rw [abs_of_pos (by linarith)]; linarith
    · have hm_r : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show b + 1 ≤ m by omega)
      rw [abs_of_neg (by linarith)]; linarith
  set m : ℤ := (q : ℤ) * (p : ℤ) - ((n - 1 : ℕ) : ℤ) * a
  have hident : (q : ℝ) * (((n - 1 : ℕ) : ℝ) * μ - (p : ℝ) + ν) =
      ((n - 1 : ℕ) : ℝ) * ((q : ℝ) * μ - (a : ℝ)) + ((q : ℝ) * ν - (m : ℝ)) := by
    simp only [m]; push_cast; ring
  have htri : (margin : ℝ) ≤ |(q : ℝ) * (((n - 1 : ℕ) : ℝ) * μ - (p : ℝ) + ν)| := by
    have h1 := heps_dist m
    have h2 : |((n - 1 : ℕ) : ℝ) * ((q : ℝ) * μ - (a : ℝ))| ≤ (M : ℝ) * (delta : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (Nat.cast_le.mpr hnM) hdelta_bound (abs_nonneg _) (Nat.cast_nonneg M)
    have hrev := abs_sub_abs_le_abs_add ((q : ℝ) * ν - (m : ℝ))
      (((n - 1 : ℕ) : ℝ) * ((q : ℝ) * μ - (a : ℝ)))
    rw [add_comm] at hrev
    rw [hident, hmargin_eq]; linarith
  have hq_lin : |(q : ℝ) * (((n - 1 : ℕ) : ℝ) * μ - (p : ℝ) + ν)| <
      8 * (q : ℝ) * α ^ (-(n : ℤ)) := by
    rw [abs_mul, abs_of_pos hq_r]
    linarith [mul_lt_mul_of_pos_left hlin hq_r]
  have hα_pow_pos : 0 < α ^ n := pow_pos (dominantRoot_pos hk) n
  have hmul_pow : (margin : ℝ) * α ^ n < 8 * (q : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right (lt_of_le_of_lt htri hq_lin) hα_pow_pos
    have hinv : α ^ (-(n : ℤ)) * α ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ hα_pow_pos.ne']
    calc (margin : ℝ) * α ^ n
        < 8 * (q : ℝ) * α ^ (-(n : ℤ)) * α ^ n := h1
      _ = 8 * (q : ℝ) * (α ^ (-(n : ℤ)) * α ^ n) := by ring
      _ = 8 * (q : ℝ) := by rw [hinv, mul_one]
  have hbound_r : 8 * (q : ℝ) ≤ (margin : ℝ) * (alphaLo : ℝ) ^ (Nout + 1) := by
    simpa [margin, eps, delta] using (Rat.cast_le (K := ℝ)).mpr hbound
  have hpow_lt : (alphaLo : ℝ) ^ (Nout + 1) < α ^ (Nout + 1) :=
    pow_lt_pow_left₀ hαLo hαLo_pos.le (Nat.succ_ne_zero Nout)
  have hα_lt : α ^ n < α ^ (Nout + 1) :=
    lt_of_mul_lt_mul_left
      (lt_of_lt_of_le hmul_pow (hbound_r.trans_lt
        (mul_lt_mul_of_pos_left hpow_lt hmargin_r)).le) hmargin_r.le
  have hn_lt : n < Nout + 1 := (pow_lt_pow_iff_right₀ (one_lt_dominantRoot hk)).mp hα_lt
  omega

/-- Soundness of `verifySmallKCert`: if a certificate `c` passes `verifySmallKCert c = true`,
then any integers `n, p : ℕ` with `n - 1 ≤ c.M` satisfying the Baker–Davenport linear form
inequality `|(n - 1) * (log α / log 2) - p + log γ₂ / log 2| < 8 * α ^ (-n)` must obey
`n ≤ c.Nout`. -/
theorem baker_davenport_of_verifySmallKCert (c : SmallKCert)
    (hcert : verifySmallKCert c = true) {n p : ℕ} (hnM : n - 1 ≤ c.M)
    (hlin : |((n - 1 : ℕ) : ℝ) * (Real.log (dominantRoot c.k) / Real.log 2) - (p : ℝ) +
        Real.log (3 * (2 * dominantRoot c.k - 1) * auxRatFun c.k (dominantRoot c.k)) /
          Real.log 2| <
      8 * dominantRoot c.k ^ (-(n : ℤ))) :
    n ≤ c.Nout := by
  dsimp only [verifySmallKCert] at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, h32⟩, hLU⟩, hU2⟩, hdenLo⟩, hneg⟩, hpos⟩, hgLo_pos⟩,
    _⟩, _⟩, _⟩, _⟩, hla0⟩, hlg0⟩, hq_pos⟩, hmargin_pos⟩, hbound⟩
  have hneg' : c.alphaLo ^ (c.k + 1) - 2 * c.alphaLo ^ c.k + 1 < 0 := by
    have : c.alphaLo ^ (c.k + 1) - 2 * c.alphaLo ^ c.k + 1 =
        (c.alphaLo - 2) * c.alphaLo ^ c.k + 1 := by rw [pow_succ']; ring
    linarith
  have hpos' : 0 < c.alphaHi ^ (c.k + 1) - 2 * c.alphaHi ^ c.k + 1 := by
    have : c.alphaHi ^ (c.k + 1) - 2 * c.alphaHi ^ c.k + 1 =
        (c.alphaHi - 2) * c.alphaHi ^ c.k + 1 := by rw [pow_succ']; ring
    linarith
  obtain ⟨hαLo, hαHi⟩ := dominantRoot_mem_Ioo_of_poly_signs hk h32 hLU hU2 hneg' hpos'
  have hαLo_ge : (3 / 2 : ℝ) ≤ (c.alphaLo : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr h32
  have hdenLo_r : 0 < 2 + ((c.k : ℝ) + 1) * ((c.alphaLo : ℝ) - 2) := by exact_mod_cast hdenLo
  have hdenα_r : 0 < 2 + ((c.k : ℝ) + 1) * (dominantRoot c.k - 2) := by
    nlinarith [show (0 : ℝ) < (c.k : ℝ) + 1 by positivity]
  have hdenHi_r : 0 < 2 + ((c.k : ℝ) + 1) * ((c.alphaHi : ℝ) - 2) := by
    nlinarith [show (0 : ℝ) < (c.k : ℝ) + 1 by positivity]
  have hf_lo := auxRatFun_strictAnti_of_pos_den hk hαHi hdenα_r hdenHi_r
  have hf_hi := auxRatFun_strictAnti_of_pos_den hk hαLo hdenLo_r hdenα_r
  have hfHi_pos : 0 < auxRatFun c.k (c.alphaHi : ℝ) := by
    rw [auxRatFun_def]; exact div_pos (by linarith) hdenHi_r
  set gLo : ℚ := 3 * (2 * c.alphaLo - 1) * auxRatFunQ c.k c.alphaHi
  set gHi : ℚ := 3 * (2 * c.alphaHi - 1) * auxRatFunQ c.k c.alphaLo
  set γ₂ : ℝ := 3 * (2 * dominantRoot c.k - 1) * auxRatFun c.k (dominantRoot c.k)
  have hγLo : (gLo : ℝ) < γ₂ := by
    have hcast : (gLo : ℝ) = 3 * (2 * (c.alphaLo : ℝ) - 1) * auxRatFun c.k (c.alphaHi : ℝ) := by
      simp [gLo]
    rw [hcast]
    nlinarith [show (0 : ℝ) < 3 * (2 * (c.alphaLo : ℝ) - 1) by linarith]
  have hγHi : γ₂ < (gHi : ℝ) := by
    have hcast : (gHi : ℝ) = 3 * (2 * (c.alphaHi : ℝ) - 1) * auxRatFun c.k (c.alphaLo : ℝ) := by
      simp [gHi]
    rw [hcast]
    nlinarith [show (0 : ℝ) < 3 * (2 * dominantRoot c.k - 1) by linarith,
      lt_trans hfHi_pos hf_lo]
  obtain ⟨hlaLo, hlaHi⟩ :=
    log_mem_Icc_of_logIntervalQ c.expAlpha (by linarith : (0 : ℚ) < c.alphaLo) hαLo.le hαHi.le
  obtain ⟨hlgLo, hlgHi⟩ :=
    log_mem_Icc_of_logIntervalQ c.expGamma hgLo_pos hγLo.le hγHi.le
  obtain ⟨hl2Lo, hl2Hi⟩ := primeLog_mem_Icc 0
  have hl2Lo_pos : (0 : ℝ) < (primeLogLo 0 : ℝ) :=
    Rat.cast_pos.mpr (by decide +kernel : (0 : ℚ) < primeLogLo 0)
  have hl2Lo' : (primeLogLo 0 : ℝ) ≤ Real.log 2 := by simpa [smallPrime] using hl2Lo
  have hl2Hi' : Real.log 2 ≤ (primeLogHi 0 : ℝ) := by simpa [smallPrime] using hl2Hi
  obtain ⟨hμLo, hμHi⟩ := quotient_mem_Icc_of_bounds
    (Rat.cast_nonneg.mpr hla0) hlaLo hlaHi hl2Lo_pos hl2Lo' hl2Hi'
  obtain ⟨hνLo, hνHi⟩ := quotient_mem_Icc_of_bounds
    (Rat.cast_nonneg.mpr hlg0) hlgLo hlgHi hl2Lo_pos hl2Lo' hl2Hi'
  exact baker_davenport_core hk (by linarith) hαLo
    (by simpa [logIntervalQ] using hμLo) (by simpa [logIntervalQ] using hμHi)
    (by simpa [logIntervalQ] using hνLo) (by simpa [logIntervalQ] using hνHi)
    hq_pos hmargin_pos hbound hnM hlin

/-- Concrete non-vacuity sanity check: `verifySmallKCert` accepts a `k = 2` Baker–Davenport
certificate reducing `n - 1 ≤ 10 ^ 25` to `n ≤ 140` via `decide +kernel`. -/
theorem verifySmallKCert_two_sample :
    verifySmallKCert
      { k := 2
        alphaLo :=
          16180339887498948482045868343656381177203091798057628621354 / ((10 ^ 58 : ℕ) : ℚ)
        alphaHi :=
          16180339887498948482045868343656381177203091798057628621355 / ((10 ^ 58 : ℕ) : ℚ)
        expAlpha := ⟨11, -2, -3, 1, -3, 2⟩
        expGamma := ⟨11, -1, -3, 1, -3, 2⟩
        M := 10 ^ 25
        q := 112969149263360633599442156
        a := 78427918365818327167155927
        b := 257479783686615955703354385
        Nout := 140 } = true := by
  decide +kernel

end Papers.arxiv_2602_20387
