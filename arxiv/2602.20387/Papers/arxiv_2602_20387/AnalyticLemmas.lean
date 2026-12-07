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

public import PaperLib.NumberTheory.Transcendental.ApproximationLattice

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Analytic and Lattice-Reduction Lemmas for Wagstaff Primes in $k$-Lucas Sequences

This module formalizes the analytic, Diophantine-approximation, and lattice-reduction lemmas from
Section 2.3 and Section 3 of Herbert Batte, "On Wagstaff primes in the $k$-Lucas number sequence"
(`arXiv:2602.20387v1`).

## Main declarations

- `Papers.arxiv_2602_20387.guzman_luca_bound`: the Guzmán-Sánchez–Luca logarithmic height
  inversion bound ($p / (\log p)^r < T \implies p < 2^r T (\log T)^r$ for $r \ge 1$ and
  $T > (4 r^2)^r$).
- `Papers.arxiv_2602_20387.abs_log_one_add_le_three_halves_mul`,
  `Papers.arxiv_2602_20387.abs_log_one_add_lt_three_halves_mul`,
  `Papers.arxiv_2602_20387.not_abs_log_one_add_lt_at_zero`: logarithmic proximity estimates
  $|\log(1 + x)| \le \frac{3}{2}|x|$ for $|x| < 1 / 2$, strict inequality for $x \ne 0$, and
  the $x = 0$ counterexample to strictness.
- `Papers.arxiv_2602_20387.abs_mul_log_sub_int_le_half_of_exp_bounds`: rational-interval
  logarithm rounding certification $|C \log \beta - m| \le 1 / 2$ from exponential enclosures.
- `Papers.arxiv_2602_20387.nearestIntDist`, `Papers.arxiv_2602_20387.smartInhomogFactor`,
  `Papers.arxiv_2602_20387.smart_shortest_dist_lower_bound`: Smart's Gram–Schmidt lower bound on
  the inhomogeneous distance $l(\mathcal{L}, y)$ in a full-rank lattice.
- `Papers.arxiv_2602_20387.smartSquareLatticeGen`,
  `Papers.arxiv_2602_20387.smartSquareTargetVec`,
  `Papers.arxiv_2602_20387.smart_inhomogeneous_reduction`,
  `Papers.arxiv_2602_20387.smart_inhomogeneous_reduction_floor`,
  `Papers.arxiv_2602_20387.counterexample_smart_inhomogeneous_reduction_floor_threshold`:
  Smart's square approximation lattice and Baker–Smart exponent reduction lemmas (nearest-integer
  and floor variants) together with a genuine counterexample showing that the floor-rounded
  lattice cannot use the half-threshold $T$.

## Source correspondence

- `Wagstaff_k-Lucas_numbers.tex` (Section 2.3, Lemma 2.4):
  `guzman_luca_bound`.
- `Wagstaff_k-Lucas_numbers.tex` (Section 3.2.2, Eq. (3.5)):
  `abs_log_one_add_le_three_halves_mul`, `abs_log_one_add_lt_three_halves_mul`,
  `not_abs_log_one_add_lt_at_zero`.
- `Wagstaff_k-Lucas_numbers.tex` (Section 2.3, Lemma 2.2):
  `nearestIntDist`, `smartInhomogFactor`, `smart_shortest_dist_lower_bound`.
- `Wagstaff_k-Lucas_numbers.tex` (Section 2.3, Lemma 2.3):
  `smartSquareLatticeGen`, `smartSquareTargetVec`, `smart_inhomogeneous_reduction`,
  `smart_inhomogeneous_reduction_floor`,
  `counterexample_smart_inhomogeneous_reduction_floor_threshold`.

## Formalization notes

- `Wagstaff_k-Lucas_numbers.tex` (Section 3.2.2, Eq. (3.5),
  `arXiv:2602.20387v1`): the strict bound $|\log(1+x)| < \frac{3}{2}|x|$ requires $x \ne 0$
  (at $x = 0$, equality $0 = 0$ holds; see `not_abs_log_one_add_lt_at_zero`). We provide both
  the non-strict inequality for all $|x| < 1 / 2$ and the strict inequality under $x \ne 0$.
- `Wagstaff_k-Lucas_numbers.tex` (Section 2.3, Lemma 2.3,
  `arXiv:2602.20387v1`): the source defines the $k \times k$ approximation matrix $\mathcal{A}$
  using floor rounding $\lfloor C \eta_i \rfloor$ (whose coordinate rounding error is bounded by
  $1$, yielding total error $1 + \sum_{i=1}^k X_i = 2 T$) while stating the threshold
  $\delta^2 \ge T^2 + S$ and $\sqrt{\delta^2 - S} - T$ with $T = (1 + \sum_{i=1}^k X_i) / 2$
  from Smart's nearest-integer formulation (see
  `counterexample_smart_inhomogeneous_reduction_floor_threshold`). We formalize Smart's
  nearest-integer theorem (`smart_inhomogeneous_reduction`) with $T$ and the floor-rounding
  bound (`smart_inhomogeneous_reduction_floor`) with $2 T$.
-/

public section

namespace Papers.arxiv_2602_20387

/-! ### 1. Guzmán-Sánchez and Luca Logarithmic Inversion Bound -/

section GuzmanLuca

private lemma log_le_div_exp_one {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
  rw [Real.log_div hy.ne' (Real.exp_ne_zero 1), Real.log_exp] at h
  linarith

private lemma monotoneOn_div_log_rpow {r : ℝ} (hr : 1 ≤ r) :
    MonotoneOn (fun x : ℝ ↦ x / Real.log x ^ r) (Set.Ici (Real.exp r)) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hexp1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexpr_gt1 : 1 < Real.exp r := lt_of_lt_of_le hexp1 (Real.exp_le_exp.mpr hr)
  have hcont_log : ContinuousOn Real.log (Set.Ici (Real.exp r)) :=
    Real.continuousOn_log.mono fun x hx ↦
      ne_of_gt (lt_of_lt_of_le (lt_trans zero_lt_one hexpr_gt1) hx)
  have hcont_den : ContinuousOn (fun x : ℝ ↦ Real.log x ^ r) (Set.Ici (Real.exp r)) :=
    hcont_log.rpow_const fun x hx ↦ Or.inl (by
      have hlog : r ≤ Real.log x := by simpa using Real.log_le_log (by positivity) hx
      linarith)
  have hcont : ContinuousOn (fun x : ℝ ↦ x / Real.log x ^ r) (Set.Ici (Real.exp r)) :=
    continuousOn_id.div hcont_den fun x hx ↦ by
      have hlog : r ≤ Real.log x := by simpa using Real.log_le_log (by positivity) hx
      exact ne_of_gt (Real.rpow_pos_of_pos (by linarith) r)
  have hderiv : ∀ x ∈ interior (Set.Ici (Real.exp r)),
      HasDerivAt (fun t : ℝ ↦ t / Real.log t ^ r)
        ((1 * Real.log x ^ r - x * (r * Real.log x ^ (r - 1) * x⁻¹)) /
          (Real.log x ^ r) ^ 2) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans (by positivity) hx
    have hlog : r < Real.log x := by simpa using Real.log_lt_log (by positivity) hx
    have hlog_pos : 0 < Real.log x := lt_trans hr_pos hlog
    have hnum_deriv : HasDerivAt (fun t : ℝ ↦ Real.log t ^ r)
        (r * Real.log x ^ (r - 1) * x⁻¹) x :=
      ((Real.hasDerivAt_log hx_pos.ne').rpow_const (Or.inl hlog_pos.ne')).congr_deriv (by ring)
    exact (hasDerivAt_id x).div hnum_deriv (ne_of_gt (Real.rpow_pos_of_pos hlog_pos r))
  refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp r)) hcont
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [(hderiv x hx).deriv]
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := lt_trans (by positivity) hx
  have hlog : r ≤ Real.log x := le_of_lt (by simpa using Real.log_lt_log (by positivity) hx)
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le hr_pos hlog
  have hsplit : Real.log x ^ r = Real.log x * Real.log x ^ (r - 1) := by
    have hsub := Real.rpow_sub_one hlog_pos.ne' r
    rw [hsub, mul_div_cancel₀ _ hlog_pos.ne']
  have hnum : 0 ≤ 1 * Real.log x ^ r - x * (r * Real.log x ^ (r - 1) * x⁻¹) := by
    have hcancel : x * (r * Real.log x ^ (r - 1) * x⁻¹) = r * Real.log x ^ (r - 1) := by
      field_simp [hx_pos.ne']
    rw [one_mul, hsplit, hcancel, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr hlog) (Real.rpow_nonneg hlog_pos.le _)
  exact div_nonneg hnum (sq_nonneg _)

/-- Logarithmic height inversion bound: if $r \ge 1$, $T > (4 r^2)^r$, and
$p / (\log p)^r < T$, then $p < 2^r T (\log T)^r$. -/
theorem guzman_luca_bound {r T p : ℝ} (hr : 1 ≤ r) (hT : (4 * r ^ 2) ^ r < T)
    (hTp : p / Real.log p ^ r < T) : p < 2 ^ r * T * Real.log T ^ r := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h4r2_ge4 : 4 ≤ 4 * r ^ 2 := by nlinarith
  have h4_le_base : (4 : ℝ) ^ r ≤ (4 * r ^ 2) ^ r :=
    Real.rpow_le_rpow (by positivity) h4r2_ge4 hr_pos.le
  have h4_lt_T : (4 : ℝ) < T := by
    have h4_le : (4 : ℝ) ≤ (4 : ℝ) ^ r := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hr
    linarith
  have hT_pos : 0 < T := by linarith
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      nlinarith
    calc Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
      _ ≤ 2 * 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      _ = 4 := by norm_num
  have hexp1_lt_T : Real.exp 1 < T := lt_of_le_of_lt hexp1_le4 h4_lt_T
  have hlogT_gt1 : 1 < Real.log T := by
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp1_lt_T
  have hlogT_pos : 0 < Real.log T := lt_trans zero_lt_one hlogT_gt1
  by_contra! hle
  set a := 2 ^ r * T * Real.log T ^ r
  have hexpr_lt_T : Real.exp r < T := by
    have hbase : Real.exp 1 ≤ 4 * r ^ 2 := le_trans hexp1_le4 h4r2_ge4
    calc Real.exp r = Real.exp 1 ^ r := by rw [← Real.exp_mul, one_mul]
      _ ≤ (4 * r ^ 2) ^ r := Real.rpow_le_rpow (Real.exp_pos 1).le hbase hr_pos.le
      _ < T := hT
  have h2r_ge1 : (1 : ℝ) ≤ 2 ^ r := Real.one_le_rpow (by norm_num) hr_pos.le
  have hlogTr_ge1 : (1 : ℝ) ≤ Real.log T ^ r := Real.one_le_rpow hlogT_gt1.le hr_pos.le
  have hT_le_a : T ≤ a := by
    calc T = 1 * T * 1 := by ring
      _ ≤ 2 ^ r * T * Real.log T ^ r := by gcongr
  have ha_mem : a ∈ Set.Ici (Real.exp r) := le_of_lt (lt_of_lt_of_le hexpr_lt_T hT_le_a)
  have hp_mem : p ∈ Set.Ici (Real.exp r) := le_trans ha_mem hle
  have hmono : a / Real.log a ^ r ≤ p / Real.log p ^ r :=
    monotoneOn_div_log_rpow hr ha_mem hp_mem hle
  have ha_lt : a / Real.log a ^ r < T := lt_of_le_of_lt hmono hTp
  have ha_pos : 0 < a := lt_of_lt_of_le hT_pos hT_le_a
  have ha_gt1 : 1 < a := lt_of_lt_of_le (by linarith) hT_le_a
  have hloga_pos : 0 < Real.log a := Real.log_pos ha_gt1
  have ha_lt_mul : a < T * Real.log a ^ r :=
    (div_lt_iff₀ (Real.rpow_pos_of_pos hloga_pos r)).mp ha_lt
  have h2logT_rpow : (2 * Real.log T) ^ r < Real.log a ^ r := by
    rw [Real.mul_rpow (by norm_num) hlogT_pos.le]
    have hmul : T * (2 ^ r * Real.log T ^ r) < T * Real.log a ^ r := by
      have : T * (2 ^ r * Real.log T ^ r) = a := by dsimp [a]; ring
      rwa [this]
    exact lt_of_mul_lt_mul_left hmul hT_pos.le
  have h2logT_lt_loga : 2 * Real.log T < Real.log a := by
    by_contra! hge
    have hpow := Real.rpow_le_rpow hloga_pos.le hge hr_pos.le
    linarith
  have hloga_eq : Real.log a = r * Real.log 2 + Real.log T + r * Real.log (Real.log T) := by
    dsimp [a]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hT_pos.ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow hlogT_pos]
  have hlogT_lt_log2logT : Real.log T < Real.log ((2 * Real.log T) ^ r) := by
    rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) hlogT_pos.ne', mul_add]
    linarith
  have hT_lt_pow : T < (2 * Real.log T) ^ r := by
    have hexp := Real.exp_lt_exp.mpr hlogT_lt_log2logT
    rwa [Real.exp_log hT_pos, Real.exp_log (by positivity)] at hexp
  set u := T ^ (1 / (2 * r))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hT_pos _
  have hu_sq : u ^ 2 = T ^ (1 / r) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
    congr 1; push_cast; field_simp [hr_pos.ne']
  have hu_pow : u ^ (2 * r) = T := by
    dsimp [u]
    rw [← Real.rpow_mul hT_pos.le]
    have : (1 / (2 * r)) * (2 * r) = 1 := by field_simp [hr_pos.ne']
    rw [this, Real.rpow_one]
  have hTr_lt : T ^ (1 / r) < 2 * Real.log T := by
    calc T ^ (1 / r) < ((2 * Real.log T) ^ r) ^ (1 / r) :=
          Real.rpow_lt_rpow hT_pos.le hT_lt_pow (by positivity)
      _ = 2 * Real.log T := by
          rw [← Real.rpow_mul (by positivity)]
          have : r * (1 / r) = 1 := by field_simp [hr_pos.ne']
          rw [this, Real.rpow_one]
  have hlogT_eq_u : Real.log T = (2 * r) * Real.log u := by
    conv_lhs => rw [← hu_pow, Real.log_rpow hu_pos]
  have h2logT_lt_u : 2 * Real.log T < (2 * r) * u := by
    have hlog_u := log_le_div_exp_one hu_pos
    have h1 : 2 * Real.log T ≤ 4 * r * (u / Real.exp 1) := by nlinarith
    have h2 : 4 * r * (u / Real.exp 1) < (2 * r) * u := by
      have hdiv : u / Real.exp 1 < u / 2 := div_lt_div_of_pos_left hu_pos zero_lt_two hexp1_gt2
      nlinarith
    linarith
  have hu_lt_2r : u < 2 * r := by nlinarith [hu_sq, hTr_lt, h2logT_lt_u]
  have hT_lt_4r2 : T < (4 * r ^ 2) ^ r := by
    calc T = u ^ (2 * r) := hu_pow.symm
      _ < (2 * r) ^ (2 * r) := Real.rpow_lt_rpow hu_pos.le hu_lt_2r (by positivity)
      _ = ((2 * r) ^ (2 : ℕ)) ^ r := by
          rw [← Real.rpow_natCast (2 * r) 2, ← Real.rpow_mul (by positivity)]
          norm_num
      _ = (4 * r ^ 2) ^ r := by congr 1; ring
  exact not_lt_of_gt hT_lt_4r2 hT

end GuzmanLuca

/-! ### 2. Logarithmic Proximity and Rational-Interval Certification -/

section LogBounds

/-- If $|x| < 1 / 2$ and $x \ne 0$, then $|\log(1 + x)| < \frac{3}{2} |x|$. -/
theorem abs_log_one_add_lt_three_halves_mul {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 2) :
    |Real.log (1 + x)| < 3 / 2 * |x| := by
  have hpos : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos_x
  · rw [abs_of_neg hneg]
    have hlog_neg : Real.log (1 + x) < 0 := Real.log_neg hpos (by linarith)
    rw [abs_of_neg hlog_neg]
    by_contra! hge
    set y := -Real.log (1 + x)
    have hy_nonneg : 0 ≤ y := by dsimp [y]; linarith
    have hexp_y : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
      have h := Real.sum_le_exp_of_nonneg hy_nonneg 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.mul_one, Nat.cast_one] at h
      norm_num at h
      linarith
    have hexp_val : Real.exp y = (1 + x)⁻¹ := by
      dsimp [y]; rw [Real.exp_neg, Real.exp_log hpos]
    have hquad : 1 + 3 / 2 * (-x) + (3 / 2 * (-x)) ^ 2 / 2 ≤ 1 + y + y ^ 2 / 2 := by nlinarith
    have hprod : (1 + x) * (1 + 3 / 2 * (-x) + (3 / 2 * (-x)) ^ 2 / 2) ≤ 1 := by
      calc (1 + x) * (1 + 3 / 2 * (-x) + (3 / 2 * (-x)) ^ 2 / 2)
        _ ≤ (1 + x) * Real.exp y :=
            mul_le_mul_of_nonneg_left (hquad.trans hexp_y) hpos.le
        _ = 1 := by rw [hexp_val, mul_inv_cancel₀ hpos.ne']
    have ht_lt : -x < 1 / 2 := by linarith [(abs_lt.mp hx).1]
    have hpos_prod : 0 < (-x) * (1 / 2 - (-x)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (-x)]
  · exact absurd rfl hx0
  · rw [abs_of_pos hpos_x]
    have hlog_nonneg : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hlog_nonneg]
    have hle : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos hpos]
    linarith

/-- If $|x| < 1 / 2$, then $|\log(1 + x)| \le \frac{3}{2} |x|$. -/
theorem abs_log_one_add_le_three_halves_mul {x : ℝ} (hx : |x| < 1 / 2) :
    |Real.log (1 + x)| ≤ 3 / 2 * |x| := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · exact (abs_log_one_add_lt_three_halves_mul hx0 hx).le

/-- Counterexample at $x = 0$ showing that the strict inequality $|\log(1 + x)| < \frac{3}{2} |x|$
fails without the hypothesis $x \ne 0$. -/
theorem not_abs_log_one_add_lt_at_zero :
    |(0 : ℝ)| < 1 / 2 ∧ ¬ (|Real.log (1 + (0 : ℝ))| < 3 / 2 * |(0 : ℝ)|) := by
  norm_num

/-- If $C > 0$, $\beta > 0$, and $\exp((2m - 1)/(2C)) \le \beta \le \exp((2m + 1)/(2C))$, then
$|C \log \beta - m| \le 1 / 2$. -/
theorem abs_mul_log_sub_int_le_half_of_exp_bounds {C β : ℝ} {m : ℤ} (hC : 0 < C) (hβ : 0 < β)
    (hlo : Real.exp ((2 * (m : ℝ) - 1) / (2 * C)) ≤ β)
    (hhi : β ≤ Real.exp ((2 * (m : ℝ) + 1) / (2 * C))) :
    |C * Real.log β - (m : ℝ)| ≤ 1 / 2 := by
  have h1 : (2 * (m : ℝ) - 1) / (2 * C) ≤ Real.log β := by
    simpa using Real.log_le_log (Real.exp_pos _) hlo
  have h2 : Real.log β ≤ (2 * (m : ℝ) + 1) / (2 * C) := by
    simpa using Real.log_le_log hβ hhi
  have h2C : 0 < 2 * C := by positivity
  have h1' : 2 * (m : ℝ) - 1 ≤ Real.log β * (2 * C) := (div_le_iff₀ h2C).mp h1
  have h2' : Real.log β * (2 * C) ≤ 2 * (m : ℝ) + 1 := (le_div_iff₀ h2C).mp h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LogBounds

/-! ### 3. Nearest-Integer Distance and Smart's Shortest-Distance Lower Bound -/

section SmartShortestDistance

/-- Distance from a real number $t$ to its nearest integer `round t`. -/
@[expose] noncomputable def nearestIntDist (t : ℝ) : ℝ :=
  |t - round t|

/-- Definitional expansion of `nearestIntDist`. -/
lemma nearestIntDist_def (t : ℝ) : nearestIntDist t = |t - round t| := rfl

/-- `nearestIntDist` is always nonnegative. -/
lemma nearestIntDist_nonneg (t : ℝ) : 0 ≤ nearestIntDist t :=
  abs_nonneg _

/-- `nearestIntDist` is at most $1 / 2$. -/
lemma nearestIntDist_le_half (t : ℝ) : nearestIntDist t ≤ 1 / 2 :=
  abs_sub_round t

/-- `nearestIntDist t` is at most $|t - m|$ for every integer $m \in \mathbb{Z}$. -/
lemma nearestIntDist_le_abs_sub_intCast (t : ℝ) (m : ℤ) : nearestIntDist t ≤ |t - m| := by
  have hhalf : |t - round t| ≤ 1 / 2 := abs_sub_round t
  rcases lt_trichotomy m (round t) with hlt | rfl | hgt
  · have hm : (m : ℝ) ≤ (round t : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have ht : (round t : ℝ) - 1 / 2 ≤ t := by linarith [(abs_le.mp hhalf).1]
    have hdiff : 1 / 2 ≤ t - (m : ℝ) := by linarith
    exact hhalf.trans (hdiff.trans (le_abs_self _))
  · exact le_rfl
  · have hm : (round t : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    have ht : t ≤ (round t : ℝ) + 1 / 2 := by linarith [(abs_le.mp hhalf).2]
    have hdiff : 1 / 2 ≤ (m : ℝ) - t := by linarith
    rw [abs_sub_comm]
    exact hhalf.trans (hdiff.trans (le_abs_self _))

/-- Smart's inhomogeneous factor $\lambda_0$ for a coordinate vector $z : \mathrm{Fin}\,k \to
\mathbb{R}$: equals `nearestIntDist (z i₀)` at the largest index $i_0$ with $z_{i_0} \notin
\mathbb{Z}$ when $z \notin \mathbb{Z}^k$, and $1$ when $z \in \mathbb{Z}^k$. -/
noncomputable def smartInhomogFactor {k : ℕ} (z : Fin k → ℝ) : ℝ := by
  classical
  exact if h : ∃ i, z i ∉ Set.range (Int.cast : ℤ → ℝ) then
    nearestIntDist (z ((Finset.univ.filter (fun i ↦ z i ∉ Set.range (Int.cast : ℤ → ℝ))).max'
      (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)))
  else 1

/-- When every coordinate of $z$ is an integer, `smartInhomogFactor z = 1`. -/
lemma smartInhomogFactor_of_forall_int {k : ℕ} {z : Fin k → ℝ} (hz : ∀ i, ∃ m : ℤ, z i = m) :
    smartInhomogFactor z = 1 := by
  classical
  have hnot : ¬ ∃ i, z i ∉ Set.range (Int.cast : ℤ → ℝ) := by
    push Not
    intro i
    obtain ⟨m, hm⟩ := hz i
    exact ⟨m, hm.symm⟩
  simp only [smartInhomogFactor]
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- When $i_0$ is the largest index where $z_{i_0} \notin \mathbb{Z}$, `smartInhomogFactor z`
equals `nearestIntDist (z i₀)`. -/
lemma smartInhomogFactor_of_max {k : ℕ} {z : Fin k → ℝ} (i₀ : Fin k)
    (hi₀ : z i₀ ∉ Set.range (Int.cast : ℤ → ℝ)) (hmax : ∀ j, i₀ < j → ∃ m : ℤ, z j = m) :
    smartInhomogFactor z = nearestIntDist (z i₀) := by
  classical
  have hex : ∃ i, z i ∉ Set.range (Int.cast : ℤ → ℝ) := ⟨i₀, hi₀⟩
  simp only [smartInhomogFactor]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr 2
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun j hj ↦ ?_
    by_contra! hlt
    obtain ⟨m, hm⟩ := hmax j hlt
    exact (Finset.mem_filter.mp hj).2 ⟨m, hm.symm⟩
  · exact Finset.le_max' _ i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩)

/-- `smartInhomogFactor z` is always strictly positive. -/
lemma smartInhomogFactor_pos {k : ℕ} (z : Fin k → ℝ) : 0 < smartInhomogFactor z := by
  classical
  unfold smartInhomogFactor
  split_ifs with h
  · set s := Finset.univ.filter (fun i ↦ z i ∉ Set.range (Int.cast : ℤ → ℝ))
    have hs : s.Nonempty := let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hmem : z (s.max' hs) ∉ Set.range (Int.cast : ℤ → ℝ) :=
      (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    have hne : z (s.max' hs) - round (z (s.max' hs)) ≠ 0 := by
      intro heq
      exact hmem ⟨round (z (s.max' hs)), (sub_eq_zero.mp heq).symm⟩
    exact abs_pos.mpr hne
  · exact zero_lt_one

/-- `smartInhomogFactor z` is at most $1$. -/
lemma smartInhomogFactor_le_one {k : ℕ} (z : Fin k → ℝ) : smartInhomogFactor z ≤ 1 := by
  classical
  unfold smartInhomogFactor
  split_ifs
  · exact (nearestIntDist_le_half _).trans (by norm_num)
  · exact le_rfl

/-- Smart's Gram–Schmidt lower bound on the distance from a target vector $y = \sum_{i=0}^{k-1}
z_i b_i$ to any distinct lattice point $w = \sum_{i=0}^{k-1} m_i b_i \ne y$:
$\lambda_0 \|b_0\| / c_1 \le \|w - y\|$, where $\lambda_0 = \mathrm{smartInhomogFactor}(z)$ and
$c_1 = \sup_j (\|b_0\| / \|b_j^*\|)$. -/
theorem smart_shortest_dist_lower_bound {k : ℕ} (hk : 0 < k)
    {b : Fin k → EuclideanSpace ℝ (Fin k)} (hb : LinearIndependent ℝ b)
    {y : EuclideanSpace ℝ (Fin k)} {z : Fin k → ℝ} (hz : ∑ i, z i • b i = y)
    (m : Fin k → ℤ) (hw : ∑ i, m i • b i ≠ y) :
    smartInhomogFactor z * ‖b ⟨0, hk⟩‖ /
        (⨆ j, ‖b ⟨0, hk⟩‖ / ‖InnerProductSpace.gramSchmidt ℝ b j‖) ≤
      ‖(∑ i, m i • b i) - y‖ := by
  classical
  let d : Fin k → ℝ := fun i ↦ (m i : ℝ) - z i
  have hdiff : (∑ i, m i • b i) - y = ∑ i, d i • b i := by
    rw [← hz, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [d]
    rw [← Int.cast_smul_eq_zsmul ℝ (m i), sub_smul]
  have hd_ne : ∃ i, d i ≠ 0 := by
    by_contra! hall
    apply hw
    rw [← sub_eq_zero, hdiff]
    simp [hall]
  let supp := Finset.univ.filter (fun i ↦ d i ≠ 0)
  have hsupp : supp.Nonempty :=
    let ⟨i, hi⟩ := hd_ne; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j₀ := supp.max' hsupp
  have hj₀_ne : d j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp)).2
  have hj₀_max : ∀ i : Fin k, j₀ < i → d i = 0 := by
    intro i hi
    by_contra hne
    exact not_lt_of_ge (Finset.le_max' supp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)) hi
  let bStar := InnerProductSpace.gramSchmidt ℝ b
  have hgs := InnerProductSpace.isGramSchmidtDecomposition_gramSchmidt b
  have hinner_b : ∀ i : Fin k, i ≤ j₀ →
      inner ℝ (b i) (bStar j₀) = if i = j₀ then ‖bStar j₀‖ ^ 2 else 0 := by
    intro i hij
    rw [hgs.2 i, inner_add_left, sum_inner]
    have hsum_zero :
        ∑ l ∈ Finset.Iio i,
          inner ℝ (InnerProductSpace.gramSchmidtCoeff b i l • bStar l) (bStar j₀) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlj : l ≠ j₀ := ((Finset.mem_Iio.mp hl).trans_le hij).ne
      rw [real_inner_smul_left, hgs.1 hlj, mul_zero]
    rw [hsum_zero, add_zero]
    split_ifs with heq
    · subst heq; exact real_inner_self_eq_norm_sq _
    · exact hgs.1 heq
  have hinner_diff : inner ℝ ((∑ i, m i • b i) - y) (bStar j₀) = d j₀ * ‖bStar j₀‖ ^ 2 := by
    rw [hdiff, sum_inner]
    have hterm : ∀ i ∈ Finset.univ,
        inner ℝ (d i • b i) (bStar j₀) = if i = j₀ then d j₀ * ‖bStar j₀‖ ^ 2 else 0 := by
      intro i _
      rw [real_inner_smul_left]
      rcases lt_trichotomy i j₀ with hlt | heq | hgt
      · rw [hinner_b i hlt.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), mul_zero]
      · subst heq
        rw [hinner_b j₀ le_rfl]
        simp only [↓reduceIte]
      · rw [hj₀_max i hgt, zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne')]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ j₀]
    simp
  have hbStar_ne : bStar j₀ ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero j₀ hb
  have hbStar_pos : 0 < ‖bStar j₀‖ := norm_pos_iff.mpr hbStar_ne
  have hcs : |d j₀| * ‖bStar j₀‖ ≤ ‖(∑ i, m i • b i) - y‖ := by
    have h1 := abs_real_inner_le_norm ((∑ i, m i • b i) - y) (bStar j₀)
    rw [hinner_diff, abs_mul, abs_of_nonneg (sq_nonneg ‖bStar j₀‖), sq, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hbStar_pos
  have hlam_le : smartInhomogFactor z ≤ |d j₀| := by
    by_cases hall : ∀ i, ∃ n : ℤ, z i = n
    · rw [smartInhomogFactor_of_forall_int hall]
      obtain ⟨n₀, hn₀⟩ := hall j₀
      have hne_int : m j₀ ≠ n₀ := by
        intro heq
        apply hj₀_ne
        dsimp [d]
        rw [heq, hn₀, sub_self]
      have hge1 : (1 : ℝ) ≤ |(m j₀ : ℝ) - (n₀ : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_int)
      simpa [d, hn₀] using hge1
    · push Not at hall
      let s := Finset.univ.filter (fun i ↦ z i ∉ Set.range (Int.cast : ℤ → ℝ))
      have hs : s.Nonempty :=
        let ⟨i, hi⟩ := hall
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun ⟨n, hn⟩ ↦ hi n hn.symm⟩⟩
      let i₀ := s.max' hs
      have hi₀ : z i₀ ∉ Set.range (Int.cast : ℤ → ℝ) :=
        (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
      have hmax : ∀ j, i₀ < j → ∃ n : ℤ, z j = n := by
        intro j hj
        by_contra! hnot
        have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun ⟨n, hn⟩ ↦ hnot n hn.symm⟩
        exact not_lt_of_ge (Finset.le_max' s j hmem) hj
      rw [smartInhomogFactor_of_max i₀ hi₀ hmax]
      have hi₀_le : i₀ ≤ j₀ := by
        by_contra! hlt
        have hd0 := hj₀_max i₀ hlt
        exact hi₀ ⟨m i₀, sub_eq_zero.mp hd0⟩
      rcases eq_or_lt_of_le hi₀_le with heq | hlt
      · dsimp [d]
        rw [← heq, abs_sub_comm]
        exact nearestIntDist_le_abs_sub_intCast (z i₀) (m i₀)
      · obtain ⟨n₀, hn₀⟩ := hmax j₀ hlt
        have hne_int : m j₀ ≠ n₀ := by
          intro heq
          apply hj₀_ne
          dsimp [d]
          rw [heq, hn₀, sub_self]
        have hge1 : (1 : ℝ) ≤ |(m j₀ : ℝ) - (n₀ : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_int)
        have hle_half : nearestIntDist (z i₀) ≤ 1 :=
          (nearestIntDist_le_half _).trans (by norm_num)
        exact hle_half.trans (by simpa [d, hn₀] using hge1)
  let c₁ := ⨆ j, ‖b ⟨0, hk⟩‖ / ‖bStar j‖
  have hle_c₁ : ‖b ⟨0, hk⟩‖ / ‖bStar j₀‖ ≤ c₁ :=
    le_ciSup (f := fun j ↦ ‖b ⟨0, hk⟩‖ / ‖bStar j‖) (Set.finite_range _).bddAbove j₀
  have hb0_pos : 0 < ‖b ⟨0, hk⟩‖ := norm_pos_iff.mpr (hb.ne_zero ⟨0, hk⟩)
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (div_pos hb0_pos hbStar_pos) hle_c₁
  have hnorm_le : ‖b ⟨0, hk⟩‖ / c₁ ≤ ‖bStar j₀‖ :=
    (div_le_iff₀ hc₁_pos).mpr ((div_le_iff₀ hbStar_pos).mp hle_c₁ |>.trans_eq (mul_comm _ _))
  have hlam_nonneg : 0 ≤ smartInhomogFactor z := (smartInhomogFactor_pos z).le
  calc smartInhomogFactor z * ‖b ⟨0, hk⟩‖ / c₁
    _ = smartInhomogFactor z * (‖b ⟨0, hk⟩‖ / c₁) := mul_div_assoc _ _ _
    _ ≤ |d j₀| * ‖bStar j₀‖ := mul_le_mul hlam_le hnorm_le (by positivity) (abs_nonneg _)
    _ ≤ ‖(∑ i, m i • b i) - y‖ := hcs

end SmartShortestDistance

/-! ### 4. Smart's Square Approximation Lattice and Exponent Reduction -/

section SmartSquareLattice

/-- The $i$-th generator column of Smart's $k \times k$ integer approximation matrix for
$m : \mathrm{Fin}\,k \to \mathbb{Z}$: entries are $\delta_{j,i}$ for $j < k - 1$ and $m_i$ at
row $k - 1$. -/
@[expose] noncomputable def smartSquareLatticeGen {k : ℕ} (m : Fin k → ℤ) (i : Fin k) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j : Fin k ↦ if j.1 < k - 1 then (if j = i then (1 : ℝ) else 0) else (m i : ℝ))

/-- Definitional expansion of `smartSquareLatticeGen`. -/
lemma smartSquareLatticeGen_def {k : ℕ} (m : Fin k → ℤ) (i : Fin k) :
    smartSquareLatticeGen m i =
      WithLp.toLp 2
        (fun j : Fin k ↦ if j.1 < k - 1 then (if j = i then (1 : ℝ) else 0) else (m i : ℝ)) :=
  rfl

/-- Leading coordinates ($j < k - 1$) of `smartSquareLatticeGen m i`. -/
@[simp]
lemma smartSquareLatticeGen_ofLp_lt {k : ℕ} (m : Fin k → ℤ) (i j : Fin k) (hj : j.1 < k - 1) :
    (smartSquareLatticeGen m i).ofLp j = if j = i then (1 : ℝ) else 0 := by
  simp [smartSquareLatticeGen, hj]

/-- Last coordinate ($j = k - 1$) of `smartSquareLatticeGen m i`. -/
@[simp]
lemma smartSquareLatticeGen_ofLp_last {k : ℕ} (hk : 0 < k) (m : Fin k → ℤ) (i : Fin k) :
    (smartSquareLatticeGen m i).ofLp ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = (m i : ℝ) := by
  simp [smartSquareLatticeGen]

/-- Target vector $y = (0, \dots, 0, -m_0) \in \mathbb{R}^k$ for Smart's $k \times k$
approximation lattice. -/
@[expose] noncomputable def smartSquareTargetVec {k : ℕ} (m₀ : ℤ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j : Fin k ↦ if j.1 < k - 1 then (0 : ℝ) else -(m₀ : ℝ))

/-- Definitional expansion of `smartSquareTargetVec`. -/
lemma smartSquareTargetVec_def {k : ℕ} (m₀ : ℤ) :
    (smartSquareTargetVec m₀ : EuclideanSpace ℝ (Fin k)) =
      WithLp.toLp 2 (fun j : Fin k ↦ if j.1 < k - 1 then (0 : ℝ) else -(m₀ : ℝ)) := rfl

/-- Leading coordinates ($j < k - 1$) of `smartSquareTargetVec m₀` vanish. -/
@[simp]
lemma smartSquareTargetVec_ofLp_lt {k : ℕ} (m₀ : ℤ) (j : Fin k) (hj : j.1 < k - 1) :
    (smartSquareTargetVec m₀ : EuclideanSpace ℝ (Fin k)).ofLp j = 0 := by
  simp [smartSquareTargetVec, hj]

/-- Last coordinate ($j = k - 1$) of `smartSquareTargetVec m₀` equals $-m_0$. -/
@[simp]
lemma smartSquareTargetVec_ofLp_last {k : ℕ} (hk : 0 < k) (m₀ : ℤ) :
    (smartSquareTargetVec m₀ : EuclideanSpace ℝ (Fin k)).ofLp
      ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = -(m₀ : ℝ) := by
  simp [smartSquareTargetVec]

/-- Every integer linear combination of `smartSquareLatticeGen m` lies in its $\mathbb{Z}$-span. -/
lemma sum_smul_smartSquareLatticeGen_mem_span {k : ℕ} (m : Fin k → ℤ) (x : Fin k → ℤ) :
    (∑ i : Fin k, x i • smartSquareLatticeGen m i) ∈
      Submodule.span ℤ (Set.range (smartSquareLatticeGen m)) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma sum_smul_smartSquareLatticeGen_sub_ofLp_lt {k : ℕ} (m : Fin k → ℤ) (m₀ : ℤ)
    (x : Fin k → ℤ) (j : Fin k) (hj : j.1 < k - 1) :
    ((∑ i : Fin k, x i • smartSquareLatticeGen m i) - smartSquareTargetVec m₀).ofLp j =
      (x j : ℝ) := by
  simp [WithLp.ofLp_sum, Finset.sum_apply, hj]

private lemma sum_smul_smartSquareLatticeGen_sub_ofLp_last {k : ℕ} (hk : 0 < k) (m : Fin k → ℤ)
    (m₀ : ℤ) (x : Fin k → ℤ) :
    ((∑ i : Fin k, x i • smartSquareLatticeGen m i) - smartSquareTargetVec m₀).ofLp
        ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ =
      (m₀ : ℝ) + ∑ i : Fin k, (x i : ℝ) * (m i : ℝ) := by
  simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smartSquareTargetVec_ofLp_last hk, sub_neg_eq_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_eq_mul, smartSquareLatticeGen_ofLp_last hk]

/-- Exact squared Euclidean distance in Smart's $k \times k$ approximation lattice:
$\|\sum_{i=0}^{k-1} x_i a_i - y\|^2 =
\sum_{i=0}^{k-2} x_i^2 + (m_0 + \sum_{i=0}^{k-1} x_i m_i)^2$. -/
theorem norm_sum_smul_smartSquareLatticeGen_sub_sq {k : ℕ} (hk : 0 < k) (m : Fin k → ℤ)
    (m₀ : ℤ) (x : Fin k → ℤ) :
    ‖(∑ i : Fin k, x i • smartSquareLatticeGen m i) - smartSquareTargetVec m₀‖ ^ 2 =
      (∑ i : Fin (k - 1), (x (Fin.castLE (Nat.sub_le k 1) i) : ℝ) ^ 2) +
        ((m₀ : ℝ) + ∑ i : Fin k, (x i : ℝ) * (m i : ℝ)) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i.castSucc : Fin (n + 1)).1 < n + 1 - 1 := by simp
    rw [sum_smul_smartSquareLatticeGen_sub_ofLp_lt m m₀ x i.castSucc hi,
      Real.norm_eq_abs, sq_abs]
    rfl
  · have hlast : (Fin.last n : Fin (n + 1)) = ⟨n + 1 - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
      ext; simp
    rw [hlast, sum_smul_smartSquareLatticeGen_sub_ofLp_last hk m m₀ x, Real.norm_eq_abs, sq_abs]

/-- General Baker–Smart exponent reduction on the $k \times k$ approximation lattice for any
integer approximations $m_0, m_i \in \mathbb{Z}$ with coordinate error at most $E \ge 0$. -/
theorem smart_inhomogeneous_reduction_of_approx {k : ℕ} (hk : 0 < k)
    {m : Fin k → ℤ} {m₀ : ℤ} {η : Fin k → ℝ} {η₀ C c₃ c₄ H δ E : ℝ}
    {X : Fin k → ℝ} {x : Fin k → ℤ}
    (hC : 0 < C) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hδ : 0 < δ) (hE : 0 ≤ E)
    (hx : ∀ i : Fin k, |(x i : ℝ)| ≤ X i)
    (hlin : |η₀ + ∑ i : Fin k, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (hm₀ : |C * η₀ - (m₀ : ℝ)| ≤ E)
    (hm : ∀ i : Fin k, |C * η i - (m i : ℝ)| ≤ E)
    (hTS : (E * (1 + ∑ i : Fin k, X i)) ^ 2 +
        (∑ i : Fin (k - 1), X (Fin.castLE (Nat.sub_le k 1) i) ^ 2) < δ ^ 2)
    (hdist : ∀ w ∈ Submodule.span ℤ (Set.range (smartSquareLatticeGen m)),
      w ≠ smartSquareTargetVec m₀ → δ ≤ ‖w - smartSquareTargetVec m₀‖) :
    ((∀ i : Fin (k - 1), x (Fin.castLE (Nat.sub_le k 1) i) = 0) ∧
        x ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ *
          m ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = -m₀) ∨
      H ≤ (1 / c₄) * (Real.log (C * c₃) -
        Real.log (Real.sqrt (δ ^ 2 - ∑ i : Fin (k - 1), X (Fin.castLE (Nat.sub_le k 1) i) ^ 2) -
          E * (1 + ∑ i : Fin k, X i))) := by
  let w := ∑ i : Fin k, x i • smartSquareLatticeGen m i
  let y : EuclideanSpace ℝ (Fin k) := smartSquareTargetVec m₀
  by_cases hwy : w = y
  · left
    have hfront : ∀ i : Fin (k - 1), x (Fin.castLE (Nat.sub_le k 1) i) = 0 := by
      intro i
      have hi : (Fin.castLE (Nat.sub_le k 1) i : Fin k).1 < k - 1 := i.2
      have hcoord : (w - y).ofLp (Fin.castLE (Nat.sub_le k 1) i) = 0 := by rw [hwy, sub_self]; rfl
      rw [sum_smul_smartSquareLatticeGen_sub_ofLp_lt m m₀ x _ hi] at hcoord
      exact Int.cast_eq_zero.mp hcoord
    refine ⟨hfront, ?_⟩
    have hcoord : (w - y).ofLp ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = 0 := by
      rw [hwy, sub_self]; rfl
    rw [sum_smul_smartSquareLatticeGen_sub_ofLp_last hk m m₀ x] at hcoord
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Fin.sum_univ_castSucc] at hcoord
    have hsum0 : ∑ i : Fin n, (x i.castSucc : ℝ) * (m i.castSucc : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi0 := hfront i
      have hcast : i.castSucc = Fin.castLE (Nat.sub_le (n + 1) 1) i := by ext; rfl
      rw [hcast, hi0, Int.cast_zero, zero_mul]
    rw [hsum0, zero_add] at hcoord
    have hlast : (Fin.last n : Fin (n + 1)) = ⟨n + 1 - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
      ext; simp
    rw [hlast] at hcoord
    exact_mod_cast (show (x ⟨n + 1 - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) *
      (m ⟨n + 1 - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) = -(m₀ : ℝ) by linarith)
  · right
    set S := ∑ i : Fin (k - 1), X (Fin.castLE (Nat.sub_le k 1) i) ^ 2
    set E' := E * (1 + ∑ i : Fin k, X i)
    let A := (m₀ : ℝ) + ∑ i : Fin k, (x i : ℝ) * (m i : ℝ)
    let B := η₀ + ∑ i : Fin k, (x i : ℝ) * η i
    have hδ_le : δ ≤ ‖w - y‖ := hdist w (sum_smul_smartSquareLatticeGen_mem_span m x) hwy
    have hsum_le_S : ∑ i : Fin (k - 1), (x (Fin.castLE (Nat.sub_le k 1) i) : ℝ) ^ 2 ≤ S := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set j := Fin.castLE (Nat.sub_le k 1) i
      rw [← sq_abs (x j : ℝ)]
      exact sq_le_sq' (by linarith [abs_nonneg (x j : ℝ), hx j]) (hx j)
    have hsq_le : δ ^ 2 - S ≤ A ^ 2 := by
      have h1 : δ ^ 2 ≤ ‖w - y‖ ^ 2 := by gcongr
      rw [norm_sum_smul_smartSquareLatticeGen_sub_sq hk m m₀ x] at h1
      dsimp [A]; linarith
    have hsqrt_le : Real.sqrt (δ ^ 2 - S) ≤ |A| :=
      (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq_eq_abs A)
    have herr : |A - C * B| ≤ E' := by
      have hrew : A - C * B =
          ((m₀ : ℝ) - C * η₀) + ∑ i : Fin k, (x i : ℝ) * ((m i : ℝ) - C * η i) := by
        dsimp [A, B]; rw [mul_add, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrew]
      calc |((m₀ : ℝ) - C * η₀) + ∑ i : Fin k, (x i : ℝ) * ((m i : ℝ) - C * η i)|
        _ ≤ |(m₀ : ℝ) - C * η₀| + |∑ i : Fin k, (x i : ℝ) * ((m i : ℝ) - C * η i)| :=
          abs_add_le _ _
        _ ≤ E + ∑ i : Fin k, |(x i : ℝ) * ((m i : ℝ) - C * η i)| := by
          gcongr
          · rw [abs_sub_comm]; exact hm₀
          · exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ E + ∑ i : Fin k, X i * E := by
          gcongr with i _
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hx i) (hm i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
        _ = E' := by
          dsimp [E']; rw [← Finset.sum_mul, mul_add, mul_one, mul_comm (∑ i : Fin k, X i) E]
    have habs_le : |A| ≤ C * c₃ * Real.exp (-c₄ * H) + E' := by
      calc |A| = |C * B + (A - C * B)| := by ring_nf
        _ ≤ |C * B| + |A - C * B| := abs_add_le _ _
        _ = C * |B| + |A - C * B| := by rw [abs_mul, abs_of_pos hC]
        _ ≤ C * (c₃ * Real.exp (-c₄ * H)) + E' := by gcongr
        _ = C * c₃ * Real.exp (-c₄ * H) + E' := by ring
    have hX_nonneg : 0 ≤ ∑ i : Fin k, X i :=
      Finset.sum_nonneg fun i _ ↦ (abs_nonneg _).trans (hx i)
    have hE'_nonneg : 0 ≤ E' := mul_nonneg hE (by linarith)
    have hE'_lt_sqrt : E' < Real.sqrt (δ ^ 2 - S) := by
      rw [← Real.sqrt_sq hE'_nonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg E') (by linarith)
    have hpos : 0 < Real.sqrt (δ ^ 2 - S) - E' := sub_pos.mpr hE'_lt_sqrt
    have hlog_le : Real.log (Real.sqrt (δ ^ 2 - S) - E') ≤
        Real.log (C * c₃ * Real.exp (-c₄ * H)) :=
      Real.log_le_log hpos (by linarith)
    have hCc₃_pos : 0 < C * c₃ := mul_pos hC hc₃
    rw [Real.log_mul hCc₃_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_le
    rw [one_div_mul_eq_div, le_div_iff₀ hc₄]
    linarith

/-- Smart's inhomogeneous approximation-lattice reduction (nearest-integer rounding,
$T = (1 + \sum_{i=0}^{k-1} X_i) / 2$). -/
theorem smart_inhomogeneous_reduction {k : ℕ} (hk : 0 < k)
    {η : Fin k → ℝ} {η₀ C c₃ c₄ H δ : ℝ} {X : Fin k → ℝ} {x : Fin k → ℤ}
    (hC : 0 < C) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hδ : 0 < δ)
    (hx : ∀ i : Fin k, |(x i : ℝ)| ≤ X i)
    (hlin : |η₀ + ∑ i : Fin k, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (hTS : ((1 + ∑ i : Fin k, X i) / 2) ^ 2 +
        (∑ i : Fin (k - 1), X (Fin.castLE (Nat.sub_le k 1) i) ^ 2) < δ ^ 2)
    (hdist : ∀ w ∈ Submodule.span ℤ
        (Set.range (smartSquareLatticeGen (fun i ↦ round (C * η i)))),
      w ≠ smartSquareTargetVec (round (C * η₀)) →
        δ ≤ ‖w - smartSquareTargetVec (round (C * η₀))‖) :
    ((∀ i : Fin (k - 1), x (Fin.castLE (Nat.sub_le k 1) i) = 0) ∧
        x ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ *
          round (C * η ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) = -round (C * η₀)) ∨
      H ≤ (1 / c₄) * (Real.log (C * c₃) -
        Real.log (Real.sqrt (δ ^ 2 - ∑ i : Fin (k - 1), X (Fin.castLE (Nat.sub_le k 1) i) ^ 2) -
          (1 + ∑ i : Fin k, X i) / 2)) := by
  have heq : (1 / 2 : ℝ) * (1 + ∑ i : Fin k, X i) = (1 + ∑ i : Fin k, X i) / 2 := by ring
  have hred := smart_inhomogeneous_reduction_of_approx hk hC hc₃ hc₄ hδ (by norm_num)
    hx hlin (abs_sub_round _) (fun i ↦ abs_sub_round _) (by rwa [heq]) hdist
  simpa only [heq] using hred

/-- Smart's inhomogeneous approximation-lattice reduction (floor rounding $m_i = \lfloor C \eta_i
\rfloor$, where the rounding threshold uses $2 T = 1 + \sum_{i=0}^{k-1} X_i$). -/
theorem smart_inhomogeneous_reduction_floor {k : ℕ} (hk : 0 < k)
    {η : Fin k → ℝ} {η₀ C c₃ c₄ H δ : ℝ} {X : Fin k → ℝ} {x : Fin k → ℤ}
    (hC : 0 < C) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hδ : 0 < δ)
    (hx : ∀ i : Fin k, |(x i : ℝ)| ≤ X i)
    (hlin : |η₀ + ∑ i : Fin k, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (hTS : (1 + ∑ i : Fin k, X i) ^ 2 +
        (∑ i : Fin (k - 1), X (Fin.castLE (Nat.sub_le k 1) i) ^ 2) < δ ^ 2)
    (hdist : ∀ w ∈ Submodule.span ℤ
        (Set.range (smartSquareLatticeGen (fun i ↦ ⌊C * η i⌋))),
      w ≠ smartSquareTargetVec ⌊C * η₀⌋ →
        δ ≤ ‖w - smartSquareTargetVec ⌊C * η₀⌋‖) :
    ((∀ i : Fin (k - 1), x (Fin.castLE (Nat.sub_le k 1) i) = 0) ∧
        x ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ *
          ⌊C * η ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩⌋ = -⌊C * η₀⌋) ∨
      H ≤ (1 / c₄) * (Real.log (C * c₃) -
        Real.log (Real.sqrt (δ ^ 2 - ∑ i : Fin (k - 1), X (Fin.castLE (Nat.sub_le k 1) i) ^ 2) -
          (1 + ∑ i : Fin k, X i))) := by
  have hfloor : ∀ z : ℝ, |z - (⌊z⌋ : ℝ)| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le z))]; linarith [Int.lt_floor_add_one z]
  have hred := smart_inhomogeneous_reduction_of_approx hk hC hc₃ hc₄ hδ zero_le_one
    hx hlin (hfloor _) (fun i ↦ hfloor _) (by simpa using hTS) hdist
  simpa using hred

/-- Counterexample showing that pairing floor rounding $\lfloor C \eta_i \rfloor$ in Smart's
approximation lattice with the half-threshold $T = (1 + \sum_{i=1}^k X_i) / 2$ fails. With
$k = 1$, $\eta_0 = -111/10 + \sqrt{2} \cdot 10^{-6}$, $\eta_1 = 111/20$, $C = c_3 = c_4 = 1$,
$H = 10$, $X_1 = x_1 = 2$, and $\delta = 2$, the pair $(\eta_0, \eta_1)$ is $\mathbb{Q}$-linearly
independent, $\delta^2 = 4 > 9/4 = T^2 + S$, every lattice point satisfies $\|w - y\| \ge \delta$,
and $|\eta_0 + x_1 \eta_1| \le c_3 e^{-c_4 H}$, yet both disjuncts of the reduction conclusion
fail. -/
theorem counterexample_smart_inhomogeneous_reduction_floor_threshold :
    let η₀ : ℝ := -(111 / 10 : ℝ) + Real.sqrt 2 / 10 ^ 6
    let η : Fin 1 → ℝ := fun _ ↦ (111 / 20 : ℝ)
    let C : ℝ := 1
    let c₃ : ℝ := 1
    let c₄ : ℝ := 1
    let H : ℝ := 10
    let δ : ℝ := 2
    let X : Fin 1 → ℝ := fun _ ↦ 2
    let x : Fin 1 → ℤ := fun _ ↦ 2
    let S : ℝ := ∑ i : Fin 0, X (Fin.castLE (Nat.sub_le 1 1) i) ^ 2
    let T : ℝ := (1 + ∑ i : Fin 1, X i) / 2
    LinearIndependent ℚ ![η₀, η 0] ∧
      (∀ i : Fin 1, |(x i : ℝ)| ≤ X i) ∧
      |η₀ + ∑ i : Fin 1, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H) ∧
      T ^ 2 + S < δ ^ 2 ∧
      (∀ w ∈ Submodule.span ℤ (Set.range (smartSquareLatticeGen (fun i ↦ ⌊C * η i⌋))),
        δ ≤ ‖w - smartSquareTargetVec ⌊C * η₀⌋‖) ∧
      x 0 * ⌊C * η 0⌋ ≠ -⌊C * η₀⌋ ∧
      ¬ (H ≤ (1 / c₄) * (Real.log (C * c₃) - Real.log (Real.sqrt (δ ^ 2 - S) - T))) := by
  dsimp only
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hfl_eta : ⌊(1 : ℝ) * (111 / 20 : ℝ)⌋ = 5 :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfl_eta0 : ⌊(1 : ℝ) * (-(111 / 10 : ℝ) + Real.sqrt 2 / 10 ^ 6)⌋ = -12 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [linearIndependent_fin2]
    refine ⟨by norm_num, fun a ha ↦ ?_⟩
    have hrat : Real.sqrt 2 = (((a * (111 / 20) + 111 / 10) * 10 ^ 6 : ℚ) : ℝ) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Rat.smul_def] at ha
      push_cast
      linarith
    exact irrational_sqrt_two.ne_rat ((a * (111 / 20) + 111 / 10) * 10 ^ 6) hrat
  · intro i; norm_num
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_ofNat]
    have hsum : -(111 / 10 : ℝ) + Real.sqrt 2 / 10 ^ 6 + 2 * (111 / 20) = Real.sqrt 2 / 10 ^ 6 := by
      ring
    rw [hsum, abs_of_pos (by positivity)]
    have hpow : ((2 / 3 : ℝ) ^ 30) ≤ Real.exp (-10) := by
      have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) h1 30
      rwa [← Real.exp_nat_mul, show (30 : ℕ) * (-(1 / 3 : ℝ)) = -10 by norm_num] at h2
    have hnum : Real.sqrt 2 / 10 ^ 6 ≤ (2 / 3 : ℝ) ^ 30 := by
      have h30 : (2 / 10 ^ 6 : ℝ) ≤ (2 / 3 : ℝ) ^ 30 := by norm_num
      linarith
    simpa using le_trans hnum hpow
  · simp; norm_num
  · intro w hw
    have hrange : Set.range (smartSquareLatticeGen (fun _ : Fin 1 ↦ ⌊(1 : ℝ) * (111 / 20 : ℝ)⌋)) =
        {smartSquareLatticeGen (fun _ : Fin 1 ↦ ⌊(1 : ℝ) * (111 / 20 : ℝ)⌋) 0} := by
      ext v; simp [Fin.exists_fin_one, eq_comm]
    rw [hrange, Submodule.mem_span_singleton] at hw
    obtain ⟨m, rfl⟩ := hw
    set v : EuclideanSpace ℝ (Fin 1) :=
      m • smartSquareLatticeGen (fun _ : Fin 1 ↦ ⌊(1 : ℝ) * (111 / 20 : ℝ)⌋) 0 -
        smartSquareTargetVec ⌊(1 : ℝ) * (-(111 / 10 : ℝ) + Real.sqrt 2 / 10 ^ 6)⌋
    have hcoord : |v.ofLp 0| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have heval : v.ofLp 0 = ((5 * m - 12 : ℤ) : ℝ) := by
      simp only [v, PiLp.sub_apply, PiLp.smul_apply, zsmul_eq_mul, smartSquareLatticeGen,
        smartSquareTargetVec, Fin.val_zero, Nat.sub_self, ↓reduceIte, hfl_eta, hfl_eta0]
      push_cast; ring
    rw [heval] at hcoord
    have hge2 : (2 : ℤ) ≤ |5 * m - 12| := by
      rcases le_or_gt m 2 with hm | hm
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hge2_r : (2 : ℝ) ≤ |((5 * m - 12 : ℤ) : ℝ)| := by exact_mod_cast hge2
    exact le_trans hge2_r hcoord
  · rw [hfl_eta, hfl_eta0]; decide
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, one_div, inv_one, mul_one, one_mul, Real.log_one, zero_sub]
    have harg : Real.sqrt ((2 : ℝ) ^ 2) - (1 + 2) / 2 = (2 : ℝ)⁻¹ := by
      rw [Real.sqrt_sq (by norm_num)]; norm_num
    rw [harg, Real.log_inv, neg_neg]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

end SmartSquareLattice

end Papers.arxiv_2602_20387
