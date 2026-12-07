module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Analytical continuation of
   prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)", arXiv:2603.25076v2,
   https://arxiv.org/abs/2603.25076v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Complex
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Integrals, Prime Counting, and Eq (13) (`arXiv:2603.25076v2`)

This module formalizes Eq (4)–(10) and Eq (13) from Sections 1–2 of Artur Kawalec, *Analytical
continuation of prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)* (`arXiv:2603.25076v2`):

- **Eq (4)–(5)**: the slit-plane contour representation $E_1(z) = \int_0^\infty
  \frac{e^{-(z+t)}}{z+t}\,dt$ for $z \in \mathbb{C} \setminus (-\infty, 0]$ and its alternating
  series expansion.
- **Eq (6)–(10)**: the two prime-counting conventions in the paper (`primeCountingStd` and
  `primeCountingAvg`), a concrete prime-integer discrepancy witness at $x = 2$, the uniform
  $\le 1/2$ difference bound, and the Cauchy principal-value logarithmic integral
  `Real.pvLogIntegral`.
- **Eq (13)**: pointwise derivative $\frac{d}{dt} E_1((s - 1)\log t) = -t^{-s}(\log t)^{-1}$
  for all $t > 1$ and $s \ne 1$, the improper integral identity $\int_x^\infty t^{-s}
  (\log t)^{-1}\,dt = E_1((s - 1)\log x)$ for $\mathrm{Re}(s) > 1$, and a divergence witness at
  $s = 3/4$ showing that the improper integral diverges for $\mathrm{Re}(s) < 1$.

## Main declarations

- `Papers.arxiv_2603_25076.expIntegralE1_eq_integral_add_Ioi`,
  `Papers.arxiv_2603_25076.expIntegralE1_eq_tsum_neg_sub`
- `Papers.arxiv_2603_25076.primeCountingStd`,
  `Papers.arxiv_2603_25076.primeCountingAvg`,
  `Papers.arxiv_2603_25076.primeCountingStd_two`,
  `Papers.arxiv_2603_25076.primeCountingAvg_two`,
  `Papers.arxiv_2603_25076.abs_primeCountingAvg_sub_primeCountingStd_le`,
  `Papers.arxiv_2603_25076.pvLogIntegral_eq_cauchyPV`,
  `Papers.arxiv_2603_25076.pvLogIntegral_hasDerivAt`
- `Papers.arxiv_2603_25076.expIntegralE1_sub_one_mul_log_hasDerivAt`,
  `Papers.arxiv_2603_25076.integral_cpow_neg_div_log_eq_sub_expIntegralE1`,
  `Papers.arxiv_2603_25076.integral_Ioi_cpow_neg_div_log_eq_expIntegralE1`,
  `Papers.arxiv_2603_25076.not_tendsto_integral_cpow_neg_div_log_three_quarters`

## Source correspondence

- `prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex`:
  - Eq (4)–(5) (L65–72): `expIntegralE1_eq_integral_add_Ioi`, `expIntegralE1_eq_tsum_neg_sub`.
  - Eq (6)–(10) (L82–103): `primeCountingStd`, `primeCountingAvg`, `primeCountingStd_two`,
    `primeCountingAvg_two`, `abs_primeCountingAvg_sub_primeCountingStd_le`,
    `pvLogIntegral_eq_cauchyPV`, `pvLogIntegral_hasDerivAt`.
  - Eq (13) (L123–128): `expIntegralE1_sub_one_mul_log_hasDerivAt`,
    `integral_cpow_neg_div_log_eq_sub_expIntegralE1`,
    `integral_Ioi_cpow_neg_div_log_eq_expIntegralE1`,
    `not_tendsto_integral_cpow_neg_div_log_three_quarters`.

## Formalization notes

- Lines 82–90 define $\pi(x)$ both as $\sum_{p \le x} 1$ for positive integers (Eq (6)) and as
  $\frac{1}{2}[\sum_{p < x} 1 + \sum_{p \le x} 1]$ for positive reals (Eq (7)), which disagree by
  $1/2$ at prime integers (`primeCountingStd_two` vs `primeCountingAvg_two`).
- Lines 111–127 use Eq (13) for $\mathrm{Re}(s) > 1/2$, whereas the improper integral diverges
  when $\mathrm{Re}(s) < 1$ (`not_tendsto_integral_cpow_neg_div_log_three_quarters`).
-/

public section

namespace Papers.arxiv_2603_25076

open Complex Filter MeasureTheory Real Set
open scoped Topology

/-! ### Complex Exponential Integral Representations (Eq (4)–(5)) -/

/-- **Eq (4)**: slit-plane contour representation of the complex exponential integral along the
horizontal ray $t \mapsto z + t$ for every $z \in \mathbb{C} \setminus (-\infty, 0]$:
$$E_1(z) = \int_0^{\infty} \frac{e^{-(z + t)}}{z + t}\,dt.$$ -/
theorem expIntegralE1_eq_integral_add_Ioi {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.expIntegralE1 z =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(z + (t : ℂ))) / (z + (t : ℂ)) := by
  have hz_mem : 0 < z.re ∨ z.im ≠ 0 := Complex.mem_slitPlane_iff.mp hz
  set r : ℝ := if 0 < z.re then z.re else |z.im|
  have hr_pos : 0 < r := by
    dsimp only [r]
    rcases hz_mem with hzre | hzim
    · simp [hzre]
    · split_ifs with h
      · exact h
      · exact abs_pos.mpr hzim
  have hslit_add : ∀ {t : ℝ}, 0 ≤ t → z + (t : ℂ) ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    rcases hz_mem with hzre | hzim
    · left; simp [add_re]; linarith
    · right; simp [hzim]
  have hnorm_ge : ∀ {t : ℝ}, 0 ≤ t → r ≤ ‖z + (t : ℂ)‖ := by
    intro t ht
    dsimp only [r]
    split_ifs with hre
    · calc z.re ≤ z.re + t := by linarith
        _ = (z + (t : ℂ)).re := by simp
        _ ≤ ‖z + (t : ℂ)‖ := Complex.re_le_norm _
    · calc |z.im| = |(z + (t : ℂ)).im| := by simp
        _ ≤ ‖z + (t : ℂ)‖ := Complex.abs_im_le_norm _
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.exp (-(z + (t : ℂ))) / (z + (t : ℂ)))
      (Ici 0) := by
    refine ContinuousOn.div ?_ ?_ fun t ht ↦ Complex.slitPlane_ne_zero (hslit_add ht)
    · exact (Complex.continuous_exp.comp
        ((continuous_const.add Complex.continuous_ofReal).neg)).continuousOn
    · exact (continuous_const.add Complex.continuous_ofReal).continuousOn
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z + (t : ℂ))) / (z + (t : ℂ)))
      (Ioi 0) := by
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have hdom : IntegrableOn (fun t : ℝ ↦ (Real.exp (-z.re) / r) * Real.exp (-t)) (Ioi 0) :=
      hexp.const_mul _
    refine hdom.mono' ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_div, Complex.norm_exp]
    have hre : (-(z + (t : ℂ))).re = -z.re + (-t) := by simp; ring
    rw [hre, Real.exp_add]
    calc Real.exp (-z.re) * Real.exp (-t) / ‖z + (t : ℂ)‖
        ≤ Real.exp (-z.re) * Real.exp (-t) / r :=
          div_le_div_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
            hr_pos (hnorm_ge ht.le)
      _ = (Real.exp (-z.re) / r) * Real.exp (-t) := by ring
  have hftc : ∀ R : ℝ, 0 ≤ R →
      ∫ t in (0 : ℝ)..R, Complex.exp (-(z + (t : ℂ))) / (z + (t : ℂ)) =
        Complex.expIntegralE1 z - Complex.expIntegralE1 (z + (R : ℂ)) := by
    intro R hR
    have hint_R : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-(z + (t : ℂ))) / (z + (t : ℂ))) volume 0 R :=
      (hcont.mono (by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun u : ℝ ↦ -Complex.expIntegralE1 (z + (u : ℂ)))
          (Complex.exp (-(z + (t : ℂ))) / (z + (t : ℂ))) t := by
      intro t ht
      rw [uIcc_of_le hR] at ht
      have hd0 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hd1 : HasDerivAt (fun u : ℝ ↦ z + (u : ℂ)) 1 t := hd0.const_add z
      have hd2 := ((Complex.hasDerivAt_expIntegralE1 (hslit_add ht.1)).comp t hd1).fun_neg
      refine hd2.congr_deriv ?_
      ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_R
    rw [heq]
    simp only [Complex.ofReal_zero, add_zero]
    ring
  have hlim_lhs :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Complex.exp (-(z + (t : ℂ))) / (z + (t : ℂ)))
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), Complex.exp (-(z + (t : ℂ))) / (z + (t : ℂ)))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
  have hlim_rhs :
      Tendsto (fun R : ℝ ↦ Complex.expIntegralE1 z - Complex.expIntegralE1 (z + (R : ℂ)))
        atTop (𝓝 (Complex.expIntegralE1 z)) := by
    have h_zero : Tendsto (fun R : ℝ ↦ Complex.expIntegralE1 (z + (R : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (g := fun R : ℝ ↦ Real.exp (-z.re) * Real.exp (-R)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (max 0 (-z.re) + 1)] with R hR
        have hR1 : 1 < z.re + R := by linarith [le_max_right (0 : ℝ) (-z.re)]
        have hzR_pos : 0 < (z + (R : ℂ)).re := by simp; linarith
        refine (Complex.norm_expIntegralE1_le_exp_neg_div hzR_pos).trans ?_
        have hre : (z + (R : ℂ)).re = z.re + R := by simp
        rw [hre]
        calc Real.exp (-(z.re + R)) / (z.re + R)
            ≤ Real.exp (-(z.re + R)) / 1 :=
              div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one hR1.le
          _ = Real.exp (-z.re) * Real.exp (-R) := by
              rw [div_one, neg_add, Real.exp_add]
      · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (Real.exp (-z.re))
    simpa using (tendsto_const_nhds (x := Complex.expIntegralE1 z)).sub h_zero
  have h_ev :
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Complex.exp (-(z + (t : ℂ))) / (z + (t : ℂ))) =ᶠ[atTop]
        fun R : ℝ ↦ Complex.expIntegralE1 z - Complex.expIntegralE1 (z + (R : ℂ)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact hftc R hR
  exact (tendsto_nhds_unique (hlim_lhs.congr' h_ev) hlim_rhs).symm

/-- **Eq (5)**: power-series representation
$$E_1(z) = -\gamma - \log z - \sum_{k=0}^{\infty} \frac{(-z)^{k+1}}{(k + 1)(k + 1)!}$$
for every $z \in \mathbb{C}$. -/
theorem expIntegralE1_eq_tsum_neg_sub (z : ℂ) :
    Complex.expIntegralE1 z =
      -(Real.eulerMascheroniConstant : ℂ) - Complex.log z -
        ∑' k : ℕ, (-z) ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * ((k + 1).factorial : ℂ)) := by
  rw [Complex.expIntegralE1_eq_tsum]
  rw [sub_eq_add_neg (-(Real.eulerMascheroniConstant : ℂ) - Complex.log z), ← tsum_neg]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [neg_pow z (k + 1), pow_succ (-1 : ℂ) k]
  ring

/-! ### Prime-Counting Functions, Discrepancy, and `pvLogIntegral` (Eq (6)–(10)) -/

/-- Standard prime-counting function $\pi(x) = \sum_{p \le x} 1 = \pi(\lfloor x \rfloor_+)$
(Eq (6)). -/
noncomputable def primeCountingStd (x : ℝ) : ℝ :=
  (⌊x⌋₊.primeCounting : ℝ)

/-- Definitional unfolding lemma for `primeCountingStd`. -/
lemma primeCountingStd_def : primeCountingStd = fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) := by rfl

/-- Pointwise evaluation of `primeCountingStd`. -/
@[simp]
lemma primeCountingStd_apply (x : ℝ) : primeCountingStd x = (⌊x⌋₊.primeCounting : ℝ) := by rfl

/-- Normalized average-step prime-counting function
$\pi_{\mathrm{avg}}(x) = \frac{1}{2}\left[\sum_{p < x} 1 + \sum_{p \le x} 1\right]$ (Eq (7)). -/
noncomputable def primeCountingAvg (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (((Nat.primesBelow ⌈x⌉₊).card : ℝ) + (⌊x⌋₊.primeCounting : ℝ))

/-- Definitional unfolding lemma for `primeCountingAvg`. -/
lemma primeCountingAvg_def :
    primeCountingAvg =
      fun x : ℝ ↦ (1 / 2 : ℝ) * (((Nat.primesBelow ⌈x⌉₊).card : ℝ) + (⌊x⌋₊.primeCounting : ℝ)) := by
  rfl

/-- Pointwise evaluation of `primeCountingAvg`. -/
@[simp]
lemma primeCountingAvg_apply (x : ℝ) :
    primeCountingAvg x =
      (1 / 2 : ℝ) * (((Nat.primesBelow ⌈x⌉₊).card : ℝ) + (⌊x⌋₊.primeCounting : ℝ)) := by
  rfl

/-- Characterization of `primeCountingStd` as the sum $\sum_{p \le \lfloor x \rfloor_+} 1$. -/
theorem primeCountingStd_eq_sum (x : ℝ) :
    primeCountingStd x = ∑ _p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) := by
  simp [primeCountingStd_apply, Nat.primesLE_card_eq_primeCounting]

/-- Characterization of `primeCountingAvg` as $\frac{1}{2}[\sum_{p < x} 1 + \sum_{p \le x} 1]$. -/
theorem primeCountingAvg_eq_sum (x : ℝ) :
    primeCountingAvg x =
      (1 / 2 : ℝ) * ((∑ _p ∈ Nat.primesBelow ⌈x⌉₊, (1 : ℝ)) +
        (∑ _p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ))) := by
  simp [primeCountingAvg_apply, Nat.primesLE_card_eq_primeCounting]

private lemma primesBelow_ceil_eq_primesLE_floor_of_not_nat {x : ℝ}
    (hx_pos : 0 ≤ x) (hnot : ∀ n : ℕ, x ≠ (n : ℝ)) :
    Nat.primesBelow ⌈x⌉₊ = Nat.primesLE ⌊x⌋₊ := by
  have hgt : (⌊x⌋₊ : ℝ) < x := (Nat.floor_le hx_pos).lt_of_ne (hnot ⌊x⌋₊).symm
  have hlt : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
  have hceil : ⌈x⌉₊ = ⌊x⌋₊ + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
    exact ⟨by push_cast; exact hgt, hlt.le⟩
  rw [hceil]
  rfl

/-- Outside prime integers, `primeCountingAvg x = primeCountingStd x` for all $x \ge 0$. -/
theorem primeCountingAvg_eq_primeCountingStd_of_not_prime {x : ℝ} (hx : 0 ≤ x)
    (hnp : ∀ p : ℕ, p.Prime → x ≠ (p : ℝ)) :
    primeCountingAvg x = primeCountingStd x := by
  by_cases hnat : ∃ n : ℕ, x = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hnat
    have hnp_n : ¬ n.Prime := fun hp ↦ hnp n hp rfl
    rw [primeCountingAvg_apply, primeCountingStd_apply, Nat.ceil_natCast, Nat.floor_natCast,
      Nat.primesBelow_card_eq_primeCounting', ← Nat.primeCounting_sub_one]
    cases n with
    | zero => simp
    | succ m =>
      have hsub : Nat.primesLE (m + 1) = Nat.primesLE m := by
        rw [Nat.primesLE_succ, ite_eq_right hnp_n]
      have hcnt : (m + 1).primeCounting = m.primeCounting := by
        rw [← Nat.primesLE_card_eq_primeCounting, hsub, Nat.primesLE_card_eq_primeCounting]
      simp only [Nat.add_sub_cancel, hcnt]
      ring
  · push Not at hnat
    rw [primeCountingAvg_apply, primeCountingStd_apply,
      primesBelow_ceil_eq_primesLE_floor_of_not_nat hx hnat,
      Nat.primesLE_card_eq_primeCounting]
    ring

/-- At every prime integer $p$, Eq (6) exceeds Eq (7) by exactly $1/2$:
`primeCountingStd p - primeCountingAvg p = 1 / 2`. -/
theorem primeCountingStd_sub_primeCountingAvg_at_prime {p : ℕ} (hp : p.Prime) :
    primeCountingStd (p : ℝ) - primeCountingAvg (p : ℝ) = 1 / 2 := by
  rw [primeCountingStd_apply, primeCountingAvg_apply, Nat.floor_natCast, Nat.ceil_natCast,
    Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting_eq_primeCounting'_succ]
  have hsucc : Nat.primesBelow (p + 1) = insert p (Nat.primesBelow p) := by
    rw [Nat.primesBelow_succ, ite_eq_left hp]
  have hcard : p.primeCounting' + 1 = (p + 1).primeCounting' := by
    rw [← Nat.primesBelow_card_eq_primeCounting', ← Nat.primesBelow_card_eq_primeCounting', hsucc,
      Finset.card_insert_of_notMem (Nat.notMem_primesBelow p)]
  rw [← hcard]
  push_cast
  ring

/-- Concrete prime-integer discrepancy at $x = 2$: Eq (6) gives `1`, whereas Eq (7) gives
`1 / 2`. -/
theorem primeCountingStd_two : primeCountingStd 2 = 1 := by
  rw [primeCountingStd_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.floor_natCast,
    ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ, ite_eq_left Nat.prime_two,
    Nat.primesLE_one]
  simp

/-- Concrete evaluation of Eq (7) at $x = 2$: `primeCountingAvg 2 = 1 / 2`. -/
theorem primeCountingAvg_two : primeCountingAvg 2 = 1 / 2 := by
  have h := primeCountingStd_sub_primeCountingAvg_at_prime Nat.prime_two
  have h2 := primeCountingStd_two
  norm_num at h h2 ⊢
  linarith

/-- Discrepancy witness between Eq (6) and Eq (7) at the positive integer $x = 2$. -/
theorem primeCountingStd_two_ne_primeCountingAvg_two :
    primeCountingStd 2 ≠ primeCountingAvg 2 := by
  rw [primeCountingStd_two, primeCountingAvg_two]
  norm_num

/-- Uniform step bound `|primeCountingAvg x - primeCountingStd x| ≤ 1 / 2` for all
$x \in \mathbb{R}$. -/
theorem abs_primeCountingAvg_sub_primeCountingStd_le (x : ℝ) :
    |primeCountingAvg x - primeCountingStd x| ≤ 1 / 2 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [primeCountingAvg_apply, primeCountingStd_apply, Nat.ceil_eq_zero.mpr hx0,
      Nat.floor_eq_zero.mpr (by linarith : x < 1)]
    simp
  · by_cases hprime : ∃ p : ℕ, p.Prime ∧ x = (p : ℝ)
    · obtain ⟨p, hp, rfl⟩ := hprime
      have hsub := primeCountingStd_sub_primeCountingAvg_at_prime hp
      rw [show primeCountingAvg (p : ℝ) - primeCountingStd (p : ℝ) = -(1 / 2) by linarith]
      norm_num
    · push Not at hprime
      rw [primeCountingAvg_eq_primeCountingStd_of_not_prime hx0.le hprime, sub_self, abs_zero]
      norm_num

/-- **Eq (9)**: Cauchy principal-value integral representation of `Real.pvLogIntegral` for $x > 1$.
-/
theorem pvLogIntegral_eq_cauchyPV {x : ℝ} (hx : 1 < x) :
    Tendsto
      (fun ε : ℝ ↦ (∫ u in (0 : ℝ)..(1 - ε), (Real.log u)⁻¹) + ∫ u in (1 + ε)..x, (Real.log u)⁻¹)
      (𝓝[>] 0) (𝓝 (Real.pvLogIntegral x)) :=
  Real.tendsto_cauchyPV_logIntegral hx

/-- **Eq (10)**: derivative $\frac{d}{dx}\mathrm{li}(x) = (\log x)^{-1}$ for $x > 0$, $x \ne 1$. -/
theorem pvLogIntegral_hasDerivAt {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt Real.pvLogIntegral (Real.log x)⁻¹ x :=
  Real.hasDerivAt_pvLogIntegral hx0 hx1

/-! ### Exponential-Integral Derivative, Eq (13), and Divergence at $s = 3/4$ -/

private lemma expIntegralE1_sub_one_mul_log_hasDerivAt_real {σ : ℝ} (hσ : σ < 1) {t : ℝ}
    (ht : 1 < t) :
    HasDerivAt
      (fun u : ℝ ↦ Complex.expIntegralE1 (((σ : ℂ) - 1) * (Real.log u : ℂ)))
      (-((t : ℂ) ^ (-(σ : ℂ)) / (Real.log t : ℂ))) t := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hev : (fun u : ℝ ↦
      (-(Real.cauchyExpIntegral ((1 - σ) * Real.log u) : ℂ) - Real.pi * I)) =ᶠ[𝓝 t]
      fun u : ℝ ↦ Complex.expIntegralE1 (((σ : ℂ) - 1) * (Real.log u : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with u (hu : 1 < u)
    have hu_log : 0 < (1 - σ) * Real.log u := mul_pos h1mσ (Real.log_pos hu)
    have harg : ((σ : ℂ) - 1) * (Real.log u : ℂ) = -(((1 - σ) * Real.log u : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.expIntegralE1_ofReal_neg hu_log]
  have hd_arg : HasDerivAt (fun u : ℝ ↦ (1 - σ) * Real.log u) ((1 - σ) * t⁻¹) t :=
    (Real.hasDerivAt_log ht_pos.ne').const_mul (1 - σ)
  have hd_ei : HasDerivAt (fun u : ℝ ↦ Real.cauchyExpIntegral ((1 - σ) * Real.log u))
      ((Real.exp ((1 - σ) * Real.log t) / ((1 - σ) * Real.log t)) * ((1 - σ) * t⁻¹)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cauchyExpIntegral (mul_pos h1mσ hlog_pos).ne').comp t hd_arg
  have hd_c : HasDerivAt (fun u : ℝ ↦
      (-(Real.cauchyExpIntegral ((1 - σ) * Real.log u) : ℂ) - Real.pi * I))
      (-(((Real.exp ((1 - σ) * Real.log t) / ((1 - σ) * Real.log t)) * ((1 - σ) * t⁻¹) : ℝ) : ℂ))
      t :=
    hd_ei.ofReal_comp.fun_neg.sub_const (Real.pi * I)
  refine (hd_c.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hpow : ((t : ℂ) ^ (-(σ : ℂ))) = (((Real.exp ((1 - σ) * Real.log t) / t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg σ, ← Complex.ofReal_cpow ht_pos.le]
    congr 1
    rw [Real.rpow_def_of_pos ht_pos, sub_mul, one_mul, Real.exp_sub, Real.exp_log ht_pos]
    field_simp [ht_pos.ne']
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hpow]
  have h1mσ_c : (1 : ℂ) - (σ : ℂ) ≠ 0 := by exact_mod_cast h1mσ.ne'
  have ht_c : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
  have hlog_c : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast hlog_pos.ne'
  push_cast
  field_simp [h1mσ_c, hlog_c, ht_c]

/-- Pointwise derivative identity $\frac{d}{dt} E_1((s - 1)\log t) = -t^{-s}(\log t)^{-1}$ for
all $t > 1$ and all $s \in \mathbb{C} \setminus \{1\}$ (including the real cut $(-\infty, 1)$). -/
theorem expIntegralE1_sub_one_mul_log_hasDerivAt {s : ℂ} (hs : s ≠ 1) {t : ℝ} (ht : 1 < t) :
    HasDerivAt
      (fun u : ℝ ↦ Complex.expIntegralE1 ((s - 1) * (Real.log u : ℂ)))
      (-((t : ℂ) ^ (-s) / (Real.log t : ℂ))) t := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  by_cases hcut : s.im = 0 ∧ s.re < 1
  · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl hcut.1
    rw [hs_eq]
    exact expIntegralE1_sub_one_mul_log_hasDerivAt_real hcut.2 ht
  · have hz_slit : (s - 1) * (Real.log t : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases ne_or_eq s.im 0 with him | him
      · right
        have h : ((s - 1) * (Real.log t : ℂ)).im = s.im * Real.log t := by simp
        rw [h]
        exact mul_ne_zero him hlog_pos.ne'
      · have hnotlt : ¬ s.re < 1 := fun hlt ↦ hcut ⟨him, hlt⟩
        have hne_re : s.re ≠ 1 := fun hre ↦ hs (Complex.ext hre him)
        have hgt : 1 < s.re := lt_of_le_of_ne (not_lt.mp hnotlt) hne_re.symm
        left
        have h : ((s - 1) * (Real.log t : ℂ)).re = (s.re - 1) * Real.log t := by simp
        rw [h]
        exact mul_pos (sub_pos.mpr hgt) hlog_pos
    have hd_log : HasDerivAt (fun u : ℝ ↦ (s - 1) * (Real.log u : ℂ))
        ((s - 1) * ((t⁻¹ : ℝ) : ℂ)) t :=
      (Real.hasDerivAt_log ht_pos.ne').ofReal_comp.const_mul (s - 1)
    have hd_e1 := (Complex.hasDerivAt_expIntegralE1 hz_slit).comp t hd_log
    refine hd_e1.congr_deriv ?_
    have hexp : Complex.exp (-((s - 1) * (Real.log t : ℂ))) = (t : ℂ) ^ (-(s - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
        ← Complex.ofReal_log ht_pos.le]
      congr 1
      ring
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hpow_div : (t : ℂ) ^ (-(s - 1)) / (t : ℂ) = (t : ℂ) ^ (-s) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ht_c]
      congr 1
      ring
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hlog_c : (Real.log t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
    rw [hexp, Complex.ofReal_inv]
    calc (-((t : ℂ) ^ (-(s - 1))) / ((s - 1) * (Real.log t : ℂ))) * ((s - 1) * (t : ℂ)⁻¹)
        = -(((t : ℂ) ^ (-(s - 1)) / (t : ℂ)) / (Real.log t : ℂ)) := by
          field_simp [hs1, hlog_c, ht_c]
      _ = -((t : ℂ) ^ (-s) / (Real.log t : ℂ)) := by rw [hpow_div]

/-- Interval integrability of $t \mapsto t^{-s} (\log t)^{-1}$ on $[x, y]$ for $2 \le x \le y$. -/
lemma intervalIntegrable_cpow_neg_div_log {s : ℂ} {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s) / (Real.log t : ℂ)) volume x y := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hxy]
  refine ContinuousOn.div ?_ (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : t ≠ 0))) ?_
  · refine continuousOn_of_forall_continuousAt fun t (ht : t ∈ Icc x y) ↦ ?_
    have ht_re : 0 < (t : ℂ).re := by simp; linarith [ht.1]
    exact (continuousAt_cpow_const (Or.inl ht_re)).comp Complex.continuous_ofReal.continuousAt
  · intro t ht
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [ht.1])).ne'

/-- Finite-interval integral evaluation of $\int_x^y t^{-s} (\log t)^{-1}\,dt$ for all $s \ne 1$
and $2 \le x \le y$. -/
theorem integral_cpow_neg_div_log_eq_sub_expIntegralE1 {s : ℂ} (hs : s ≠ 1) {x y : ℝ}
    (hx : 2 ≤ x) (hxy : x ≤ y) :
    ∫ t in x..y, (t : ℂ) ^ (-s) / (Real.log t : ℂ) =
      Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
        Complex.expIntegralE1 ((s - 1) * (Real.log y : ℂ)) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s) / (Real.log t : ℂ)) volume x y :=
    intervalIntegrable_cpow_neg_div_log hx hxy
  have hderiv : ∀ t ∈ uIcc x y,
      HasDerivAt (fun u : ℝ ↦ -Complex.expIntegralE1 ((s - 1) * (Real.log u : ℂ)))
        ((t : ℂ) ^ (-s) / (Real.log t : ℂ)) t := by
    intro t ht
    rw [uIcc_of_le hxy] at ht
    simpa only [neg_neg] using
      (expIntegralE1_sub_one_mul_log_hasDerivAt hs (by linarith [ht.1])).fun_neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  ring

/-- Vanishing of $E_1((s - 1)\log y)$ as $y \to \infty$ when $1 < \mathrm{Re}(s)$. -/
lemma tendsto_expIntegralE1_sub_one_mul_log {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun y : ℝ ↦ Complex.expIntegralE1 ((s - 1) * (Real.log y : ℂ))) atTop (𝓝 0) := by
  have hs1 : 0 < s.re - 1 := sub_pos.mpr hs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun y : ℝ ↦ y ^ (1 - s.re) / (s.re - 1)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with y hy
    have hy1 : 1 < y := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hy
    have hlog1 : 1 < Real.log y := (Real.lt_log_iff_exp_lt (zero_lt_one.trans hy1)).mpr hy
    have hlog_pos : 0 < Real.log y := zero_lt_one.trans hlog1
    have hz_re : ((s - 1) * (Real.log y : ℂ)).re = (s.re - 1) * Real.log y := by simp
    have hz_pos : 0 < ((s - 1) * (Real.log y : ℂ)).re := by rw [hz_re]; exact mul_pos hs1 hlog_pos
    refine (Complex.norm_expIntegralE1_le_exp_neg_div hz_pos).trans ?_
    rw [hz_re]
    have hden : s.re - 1 ≤ (s.re - 1) * Real.log y := le_mul_of_one_le_right hs1.le hlog1.le
    calc Real.exp (-((s.re - 1) * Real.log y)) / ((s.re - 1) * Real.log y)
        ≤ Real.exp (-((s.re - 1) * Real.log y)) / (s.re - 1) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) hs1 hden
      _ = y ^ (1 - s.re) / (s.re - 1) := by
          rw [Real.rpow_def_of_pos (zero_lt_one.trans hy1)]
          congr 2
          ring
  · have hlim : Tendsto (fun y : ℝ ↦ y ^ (1 - s.re)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop hs1
    simpa using hlim.div_const (s.re - 1)

/-- Integrability of $t \mapsto t^{-s} (\log t)^{-1}$ on $(x, \infty)$ for $\mathrm{Re}(s) > 1$
and $x \ge 2$. -/
theorem integrableOn_cpow_neg_div_log {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s) / (Real.log t : ℂ)) (Ioi x) := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdom : IntegrableOn (fun t : ℝ ↦ (Real.log 2)⁻¹ * t ^ (-s.re)) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) hx_pos).const_mul _
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-s) / (Real.log t : ℂ))
      (volume.restrict (Ioi x)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div ?_ (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun t (ht : x < t) ↦ (by linarith : t ≠ 0))) ?_
    · refine continuousOn_of_forall_continuousAt fun t (ht : x < t) ↦ ?_
      have ht_re : 0 < (t : ℂ).re := by simp; linarith
      exact (continuousAt_cpow_const (Or.inl ht_re)).comp Complex.continuous_ofReal.continuousAt
    · intro t (ht : x < t)
      exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  have ht_pos : 0 < t := hx_pos.trans ht
  have hlog_ge : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (hx.trans ht.le)
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, neg_re, Complex.norm_real,
    Real.norm_of_nonneg (hlog2.le.trans hlog_ge), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hlog2 hlog_ge) (Real.rpow_nonneg ht_pos.le _)

/-- **Eq (13) on its genuine convergence domain $\mathrm{Re}(s) > 1$**:
$$\int_x^\infty \frac{1}{t^s \log t}\,dt = E_1\bigl((s - 1)\log x\bigr) \qquad (x \ge 2).$$ -/
theorem integral_Ioi_cpow_neg_div_log_eq_expIntegralE1 {s : ℂ} (hs : 1 < s.re) {x : ℝ}
    (hx : 2 ≤ x) :
    ∫ t in Ioi x, (t : ℂ) ^ (-s) / (Real.log t : ℂ) =
      Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hint := integrableOn_cpow_neg_div_log hs hx
  have hlim_lhs : Tendsto (fun y : ℝ ↦ ∫ t in x..y, (t : ℂ) ^ (-s) / (Real.log t : ℂ))
      atTop (𝓝 (∫ t in Ioi x, (t : ℂ) ^ (-s) / (Real.log t : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi x hint tendsto_id
  have hlim_rhs : Tendsto (fun y : ℝ ↦ Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
      Complex.expIntegralE1 ((s - 1) * (Real.log y : ℂ))) atTop
      (𝓝 (Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)))) := by
    simpa using (tendsto_const_nhds (x := Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)))).sub
      (tendsto_expIntegralE1_sub_one_mul_log hs)
  have h_ev : (fun y : ℝ ↦ ∫ t in x..y, (t : ℂ) ^ (-s) / (Real.log t : ℂ)) =ᶠ[atTop]
      fun y : ℝ ↦ Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
        Complex.expIntegralE1 ((s - 1) * (Real.log y : ℂ)) := by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact integral_cpow_neg_div_log_eq_sub_expIntegralE1 hs1 hx hy
  exact tendsto_nhds_unique (hlim_lhs.congr' h_ev) hlim_rhs

/-- Divergence witness for Eq (13) in the critical strip: at $s = 3/4$ (and for every real
$x \ge 2$), the norms of the truncated integrals $\int_x^y t^{-3/4} (\log t)^{-1}\,dt$ tend to
$+\infty$, so Eq (13) has no finite improper limit at $s = 3/4$. -/
theorem not_tendsto_integral_cpow_neg_div_log_three_quarters {x : ℝ} (hx : 2 ≤ x) :
    ¬ ∃ L : ℂ, Tendsto (fun y : ℝ ↦ ∫ t in x..y, (t : ℂ) ^ (-(3 / 4 : ℂ)) / (Real.log t : ℂ))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hnorm_lim := hL.norm
  have hblow : Tendsto
      (fun y : ℝ ↦ ‖∫ t in x..y, (t : ℂ) ^ (-(3 / 4 : ℂ)) / (Real.log t : ℂ)‖)
      atTop atTop := by
    refine tendsto_atTop_mono' atTop
      (f₁ := fun y : ℝ ↦ (1 / 4 : ℝ) * Real.log y +
        (Real.eulerMascheroniConstant -
          ‖Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log x : ℂ))‖)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max x (Real.exp 4))] with y hy
      have hxy : x ≤ y := (le_max_left _ _).trans hy
      have hy4 : Real.exp 4 ≤ y := (le_max_right _ _).trans hy
      have hs1 : (3 / 4 : ℂ) ≠ 1 := by norm_num
      rw [integral_cpow_neg_div_log_eq_sub_expIntegralE1 hs1 hx hxy]
      have hy_log : 0 < (1 / 4 : ℝ) * Real.log y := by
        have : 1 < y := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hy4
        linarith [Real.log_pos this]
      have h_e1_y : Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log y : ℂ)) =
          -(Real.cauchyExpIntegral ((1 / 4 : ℝ) * Real.log y) : ℂ) - Real.pi * I := by
        have harg : ((3 / 4 : ℂ) - 1) * (Real.log y : ℂ) =
            -(((1 / 4 : ℝ) * Real.log y : ℝ) : ℂ) := by push_cast; ring
        rw [harg, Complex.expIntegralE1_ofReal_neg hy_log]
      have hser_ge : (1 / 4 : ℝ) * Real.log y ≤
          Real.expIntegralSeries ((1 / 4 : ℝ) * Real.log y) :=
        Real.le_expIntegralSeries hy_log.le
      have hlog_ge1 : 1 ≤ (1 / 4 : ℝ) * Real.log y := by
        have := Real.log_le_log (Real.exp_pos 4) hy4
        rw [Real.log_exp] at this
        linarith
      have hloglog_nn : 0 ≤ Real.log ((1 / 4 : ℝ) * Real.log y) := Real.log_nonneg hlog_ge1
      have hnorm_e1 : (1 / 4 : ℝ) * Real.log y + Real.eulerMascheroniConstant ≤
          ‖Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log y : ℂ))‖ := by
        rw [h_e1_y]
        have hre : (-(Real.cauchyExpIntegral ((1 / 4 : ℝ) * Real.log y) : ℂ) - Real.pi * I).re =
            -Real.cauchyExpIntegral ((1 / 4 : ℝ) * Real.log y) := by simp
        have habs : Real.cauchyExpIntegral ((1 / 4 : ℝ) * Real.log y) ≤
            ‖-(Real.cauchyExpIntegral ((1 / 4 : ℝ) * Real.log y) : ℂ) - Real.pi * I‖ := by
          calc Real.cauchyExpIntegral ((1 / 4 : ℝ) * Real.log y)
              ≤ |(-(Real.cauchyExpIntegral ((1 / 4 : ℝ) * Real.log y) : ℂ) - Real.pi * I).re| := by
                rw [hre, abs_neg]
                exact le_abs_self _
            _ ≤ ‖-(Real.cauchyExpIntegral ((1 / 4 : ℝ) * Real.log y) : ℂ) - Real.pi * I‖ :=
                Complex.abs_re_le_norm _
        have hval : (1 / 4 : ℝ) * Real.log y + Real.eulerMascheroniConstant ≤
            Real.cauchyExpIntegral ((1 / 4 : ℝ) * Real.log y) := by
          rw [Real.cauchyExpIntegral_of_ne_zero hy_log.ne', abs_of_pos hy_log]
          linarith
        exact hval.trans habs
      have htri :
          ‖Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log y : ℂ))‖ ≤
            ‖Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log y : ℂ)) -
              Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log x : ℂ))‖ +
            ‖Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log x : ℂ))‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log y : ℂ)) -
            Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log x : ℂ)))
          (Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log x : ℂ)))
      have hnorm_symm :
          ‖Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log y : ℂ)) -
            Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log x : ℂ))‖ =
          ‖Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log x : ℂ)) -
            Complex.expIntegralE1 (((3 / 4 : ℂ) - 1) * (Real.log y : ℂ))‖ := norm_sub_rev _ _
      linarith
    · exact tendsto_atTop_add_const_right atTop _
        (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
  exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim hblow

end Papers.arxiv_2603_25076
