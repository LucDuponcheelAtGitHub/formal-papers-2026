module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2606_30118.Defs

/-!
# Static-Value Threshold Functional Analysis

This module formalizes the analytic and calculus estimates for static observed-value threshold
policies in `arXiv:2606.30118v2`:

1. **Static-value competitive-ratio functional and stationary ratio map**:
   - `staticValueA` ($a(x) = 1 - e^{-x}$), `staticValueB` ($b_r(x)$), `staticValueCRFun`
     ($F_r(z, x) = (z a(x) + b_r(x)) / (z + 1)$), and `staticValueStationaryY`
     ($h_r(x) = 1 - r + r (e^x - x - 1) / x^2$).
   - Endpoint evaluation at $x = 0$ (`staticValueA_zero`, `staticValueB_zero`,
     `staticValueCRFun_zero`) and asymptotic limits as $x \to \infty$
     (`tendsto_staticValueA_atTop`, `tendsto_staticValueB_atTop`,
     `tendsto_staticValueCRFun_atTop`).
2. **Monotonicity, minimax upper bound, and strict separation**:
   - Monotonicity of $h_r$ on $(0, \infty)$ (`monotoneOn_staticValueStationaryY`).
   - Maximization of $z_0 a(x) + b_r(x)$ and $F_r(z_0, x)$ at $x = r$ for $z_0 = h_r(r)$
     (`staticValueNumerator_le_at_self`, `staticValueCRFun_le_at_stationary`), together with the
     upper bound $F_r(z_0, x) \le Q(r)$ (`staticValueCRFun_stationary_le_staticValueUpperBound`,
     `staticValueCRFun_le_staticValueUpperBound`) and endpoint specializations
     (`one_div_add_one_le_staticValueUpperBound`,
     `staticValueCRFun_limit_atTop_le_staticValueUpperBound`).
   - Strict separation $Q(r_{\widetilde{\gamma}, S}) < R_q(\widetilde{\gamma}, S)$ for $S \ge 2$
     and $g \in (0, 1)$ (`staticValueRatioRate_bounds`,
     `staticValueUpperBound_lt_canonicalThresholdBound`,
     `exists_staticValueCRFun_lt_canonicalThresholdBound`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_30118.staticValueA`, `Papers.arxiv_2606_30118.staticValueB`,
  `Papers.arxiv_2606_30118.staticValueCRFun`,
  `Papers.arxiv_2606_30118.staticValueStationaryY`.
- `Papers.arxiv_2606_30118.tendsto_staticValueA_atTop`,
  `Papers.arxiv_2606_30118.tendsto_staticValueB_atTop`,
  `Papers.arxiv_2606_30118.tendsto_staticValueCRFun_atTop`.
- `Papers.arxiv_2606_30118.monotoneOn_staticValueStationaryY`,
  `Papers.arxiv_2606_30118.staticValueNumerator_le_at_self`,
  `Papers.arxiv_2606_30118.staticValueCRFun_le_at_stationary`,
  `Papers.arxiv_2606_30118.staticValueCRFun_stationary_le_staticValueUpperBound`,
  `Papers.arxiv_2606_30118.staticValueCRFun_le_staticValueUpperBound`,
  `Papers.arxiv_2606_30118.one_div_add_one_le_staticValueUpperBound`,
  `Papers.arxiv_2606_30118.staticValueCRFun_limit_atTop_le_staticValueUpperBound`.
- `Papers.arxiv_2606_30118.staticValueRatioRate_bounds`,
  `Papers.arxiv_2606_30118.staticValueUpperBound_lt_canonicalThresholdBound`,
  `Papers.arxiv_2606_30118.exists_staticValueCRFun_lt_canonicalThresholdBound`.

## Source correspondence

- `comparision_value_quantile.tex` (Appendix A.1, Proposition 10): analytic functional
  definitions, endpoint evaluations and limits, stationary ratio monotonicity, minimax upper
  bound $F_r(z_0, x) \le Q(r)$, and strict domination $Q(r) < R_q(\widetilde{\gamma}, S)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_30118

open Filter Set
open scoped Topology

/-! ### Static-value functionals, endpoints, and asymptotics -/

/-- Common-value acceptance factor $a(x) = 1 - e^{-x}$ in the static-value threshold analysis. -/
noncomputable def staticValueA (x : ℝ) : ℝ :=
  1 - Real.exp (-x)

theorem staticValueA_def (x : ℝ) : staticValueA x = 1 - Real.exp (-x) := by
  rfl

@[simp]
theorem staticValueA_zero : staticValueA 0 = 0 := by
  simp [staticValueA_def]

/-- Rare-value contribution factor $b_r(x) = r \frac{1 - e^{-x}}{x} + (1 - r) e^{-x}$ for
$x \ne 0$ with continuous extension $b_r(0) = 1$. -/
noncomputable def staticValueB (r x : ℝ) : ℝ :=
  if x = 0 then 1 else r * ((1 - Real.exp (-x)) / x) + (1 - r) * Real.exp (-x)

theorem staticValueB_def (r x : ℝ) :
    staticValueB r x =
      if x = 0 then 1 else r * ((1 - Real.exp (-x)) / x) + (1 - r) * Real.exp (-x) := by
  rfl

@[simp]
theorem staticValueB_zero (r : ℝ) : staticValueB r 0 = 1 := by
  simp [staticValueB_def]

/-- Evaluation of `staticValueB` away from $x = 0$. -/
theorem staticValueB_of_ne_zero (r : ℝ) {x : ℝ} (hx : x ≠ 0) :
    staticValueB r x = r * ((1 - Real.exp (-x)) / x) + (1 - r) * Real.exp (-x) := by
  simp [staticValueB_def, hx]

/-- Asymptotic competitive-ratio upper-bound functional
$F_r(z, x) = \frac{z a(x) + b_r(x)}{z + 1}$ for static observed-value threshold policies. -/
noncomputable def staticValueCRFun (r z x : ℝ) : ℝ :=
  (z * staticValueA x + staticValueB r x) / (z + 1)

theorem staticValueCRFun_def (r z x : ℝ) :
    staticValueCRFun r z x = (z * staticValueA x + staticValueB r x) / (z + 1) := by
  rfl

@[simp]
theorem staticValueCRFun_zero (r z : ℝ) :
    staticValueCRFun r z 0 = 1 / (z + 1) := by
  simp [staticValueCRFun_def]

/-- Asymptotic limit $\lim_{x \to \infty} a(x) = 1$ for the common-value acceptance factor. -/
theorem tendsto_staticValueA_atTop : Tendsto staticValueA atTop (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hsub : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hexp
  exact hsub.congr fun x ↦ (staticValueA_def x).symm

/-- Asymptotic limit $\lim_{x \to \infty} b_r(x) = 0$ for the rare-value contribution factor. -/
theorem tendsto_staticValueB_atTop (r : ℝ) : Tendsto (staticValueB r) atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hnum : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hexp
  have hquot : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using hnum.mul tendsto_inv_atTop_zero
  have hsum :
      Tendsto (fun x : ℝ ↦ r * ((1 - Real.exp (-x)) / x) + (1 - r) * Real.exp (-x))
        atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hquot.const_mul r).add (hexp.const_mul (1 - r))
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [staticValueB_of_ne_zero r (ne_of_gt hx)]

/-- Asymptotic limit $\lim_{x \to \infty} F_r(z, x) = \frac{z}{z + 1}$ for $z \ne -1$. -/
theorem tendsto_staticValueCRFun_atTop (r z : ℝ) (hz : z ≠ -1) :
    Tendsto (staticValueCRFun r z) atTop (𝓝 (z / (z + 1))) := by
  have hnum : Tendsto (fun x : ℝ ↦ z * staticValueA x + staticValueB r x) atTop (𝓝 z) := by
    simpa only [mul_one, add_zero] using
      (tendsto_staticValueA_atTop.const_mul z).add (tendsto_staticValueB_atTop r)
  have hz1 : z + 1 ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  have hdiv :
      Tendsto (fun x : ℝ ↦ (z * staticValueA x + staticValueB r x) / (z + 1))
        atTop (𝓝 (z / (z + 1))) :=
    hnum.div tendsto_const_nhds hz1
  exact hdiv.congr fun x ↦ (staticValueCRFun_def r z x).symm

/-! ### Stationary ratio function, monotonicity, and minimax upper bound -/

/-- Stationary ratio function $h_r(x) = 1 - r + r \frac{e^x - x - 1}{x^2}$ governing the
derivative $\frac{\partial}{\partial x}(z a(x) + b_r(x)) = e^{-x}(z - h_r(x))$ for $x > 0$. -/
noncomputable def staticValueStationaryY (r x : ℝ) : ℝ :=
  1 - r + r * ((Real.exp x - x - 1) / x ^ 2)

theorem staticValueStationaryY_def (r x : ℝ) :
    staticValueStationaryY r x = 1 - r + r * ((Real.exp x - x - 1) / x ^ 2) := by
  rfl

/-- Closed-form expression $z_0(r) = h_r(r) = \frac{e^r - 1 - r^2}{r}$ at $x = r \ne 0$. -/
theorem staticValueStationaryY_self {r : ℝ} (hr : r ≠ 0) :
    staticValueStationaryY r r = (Real.exp r - 1 - r ^ 2) / r := by
  rw [staticValueStationaryY_def]
  field_simp
  ring

/-- For $r \in (0, 2)$, the stationary parameter $z_0(r) = h_r(r)$ is strictly positive. -/
theorem staticValueStationaryY_self_pos {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    0 < staticValueStationaryY r r := by
  rw [staticValueStationaryY_self (ne_of_gt hr0)]
  refine div_pos ?_ hr0
  have hquad := Real.quadratic_le_exp_of_nonneg (le_of_lt hr0)
  have hpos : 0 < r * (1 - r / 2) := mul_pos hr0 (by linarith)
  linarith

/-- Nonnegativity of $\phi(x) = e^x(x - 2) + x + 2$ for all $x \ge 0$. -/
private theorem exp_mul_sub_two_add_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x * (x - 2) + x + 2 := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp t * (t - 2) + t + 2
  have hderiv : ∀ t : ℝ, HasDerivAt φ (Real.exp t * (t - 1) + 1) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp u * (u - 2))
        (Real.exp t * (t - 2) + Real.exp t * 1) t :=
      (Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).sub_const 2)
    have h2 : HasDerivAt φ (Real.exp t * (t - 2) + Real.exp t * 1 + 1 + 0) t :=
      (h1.add (hasDerivAt_id t)).add (hasDerivAt_const t 2)
    exact h2.congr_deriv (by ring)
  have hderiv_nonneg : ∀ t : ℝ, 0 ≤ Real.exp t * (t - 1) + 1 := by
    intro t
    have hmul :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (le_of_lt (Real.exp_pos t))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hmono : Monotone φ := monotone_of_hasDerivAt_nonneg hderiv hderiv_nonneg
  have h0 : φ 0 = 0 := by simp [φ]
  have hle := hmono hx
  rwa [h0] at hle

/-- For $r \ge 0$, the stationary ratio function $h_r(x)$ is monotone non-decreasing on
$(0, \infty)$. -/
theorem monotoneOn_staticValueStationaryY {r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (staticValueStationaryY r) (Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ (Real.exp x - x - 1) / x ^ 2
  let g' : ℝ → ℝ := fun x ↦ x * (Real.exp x * (x - 2) + x + 2) / (x ^ 2) ^ 2
  have hcont : ContinuousOn g (Ioi (0 : ℝ)) := by
    refine ContinuousOn.div ?_ (continuousOn_pow 2) (fun x hx ↦ pow_ne_zero 2 (ne_of_gt hx))
    exact (Real.continuous_exp.continuousOn.sub continuousOn_id).sub continuousOn_const
  have hderiv : ∀ x ∈ interior (Ioi (0 : ℝ)),
      HasDerivWithinAt g (g' x) (interior (Ioi (0 : ℝ))) x := by
    rw [interior_Ioi]
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hu : HasDerivAt (fun t : ℝ ↦ Real.exp t - t - 1) (Real.exp x - 1) x := by
      simpa using ((Real.hasDerivAt_exp x).sub (hasDerivAt_id x)).sub_const 1
    have hv : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hq := hu.div hv (pow_ne_zero 2 hx_ne)
    exact (hq.congr_deriv (by dsimp only [g']; ring)).hasDerivWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Ioi (0 : ℝ)), 0 ≤ g' x := by
    rw [interior_Ioi]
    intro x hx
    exact div_nonneg
      (mul_nonneg (le_of_lt hx) (exp_mul_sub_two_add_nonneg (le_of_lt hx)))
      (sq_nonneg _)
  have hmono_g : MonotoneOn g (Ioi (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hcont hderiv hderiv_nonneg
  intro x hx y hy hxy
  have hmul := mul_le_mul_of_nonneg_left (hmono_g hx hy hxy) hr
  dsimp only [staticValueStationaryY, g] at hmul ⊢
  linarith

/-- Derivative formula $\frac{d}{dx}(z a(x) + b_r(x)) = e^{-x}(z - h_r(x))$ for $x \ne 0$. -/
private theorem hasDerivAt_staticValueNumerator (r z : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦
        z * (1 - Real.exp (-t)) + r * ((1 - Real.exp (-t)) / t) + (1 - r) * Real.exp (-t))
      (Real.exp (-x) * (z - staticValueStationaryY r x)) x := by
  have hexp_neg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have h1_sub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
    simpa using hexp_neg.const_sub (1 : ℝ)
  have hquot :
      HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) / t)
        ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x :=
    h1_sub.div (hasDerivAt_id x) hx
  have hsum := ((h1_sub.const_mul z).add (hquot.const_mul r)).add (hexp_neg.const_mul (1 - r))
  refine hsum.congr_deriv ?_
  rw [staticValueStationaryY_def]
  have hexp_prod : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp
  linear_combination r * hexp_prod

/-- Hyperbolic-sine square inequality $r^2 e^r \le (e^r - 1)^2$ for all $r \ge 0$. -/
private theorem sq_mul_exp_le_exp_sub_one_sq {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * Real.exp r ≤ (Real.exp r - 1) ^ 2 := by
  let f : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp (-u) - 2 * u
  have hderiv : ∀ u : ℝ, HasDerivAt f (Real.exp u + Real.exp (-u) - 2) u := by
    intro u
    have hneg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t - Real.exp (-t))
        (Real.exp u - (-Real.exp (-u))) u :=
      (Real.hasDerivAt_exp u).sub hneg
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) u :=
      (hasDerivAt_id u).const_mul 2
    exact (h1.sub h2).congr_deriv (by ring)
  have hderiv_nonneg : ∀ u : ℝ, 0 ≤ Real.exp u + Real.exp (-u) - 2 := by
    intro u
    have hprod : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsq : Real.exp u + Real.exp (-u) - 2 = Real.exp (-u) * (Real.exp u - 1) ^ 2 := by
      linear_combination (2 - Real.exp u) * hprod
    rw [hsq]
    exact mul_nonneg (le_of_lt (Real.exp_pos (-u))) (sq_nonneg _)
  have hmono : Monotone f := monotone_of_hasDerivAt_nonneg hderiv hderiv_nonneg
  have h0 : f 0 = 0 := by simp [f]
  have hle : 0 ≤ f (r / 2) := by
    rw [← h0]
    exact hmono (div_nonneg hr zero_le_two)
  have hhalf : r ≤ Real.exp (r / 2) - Real.exp (-(r / 2)) := by
    dsimp only [f] at hle
    linarith
  have hmul := mul_le_mul_of_nonneg_right hhalf (le_of_lt (Real.exp_pos (r / 2)))
  have hexp_simpl :
      (Real.exp (r / 2) - Real.exp (-(r / 2))) * Real.exp (r / 2) = Real.exp r - 1 := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, add_halves, Real.exp_zero]
  rw [hexp_simpl] at hmul
  have hsq_le : (r * Real.exp (r / 2)) ^ 2 ≤ (Real.exp r - 1) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hr (le_of_lt (Real.exp_pos (r / 2)))) hmul 2
  have hlhs_eq : (r * Real.exp (r / 2)) ^ 2 = r ^ 2 * Real.exp r := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1
    congr 1
    ring
  rwa [hlhs_eq] at hsq_le

/-- For $r > 0$ and $z = h_r(r)$, the numerator $z a(x) + b_r(x)$ is maximized over all
$x \ge 0$ at $x = r$. -/
theorem staticValueNumerator_le_at_self {r : ℝ} (hr0 : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    staticValueStationaryY r r * staticValueA x + staticValueB r x ≤
      staticValueStationaryY r r * staticValueA r + staticValueB r r := by
  let z := staticValueStationaryY r r
  let N : ℝ → ℝ := fun t ↦
    z * (1 - Real.exp (-t)) + r * ((1 - Real.exp (-t)) / t) + (1 - r) * Real.exp (-t)
  have hN_eq : ∀ {t : ℝ}, t ≠ 0 → z * staticValueA t + staticValueB r t = N t := by
    intro t ht
    simp [staticValueA_def, staticValueB_def, ht, N, add_assoc]
  have hN_cont : ContinuousOn N (Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ 1 - Real.exp (-t)) (Ioi (0 : ℝ)) :=
      continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn
    refine ((continuousOn_const.mul h1).add
      (continuousOn_const.mul (h1.div continuousOn_id fun t ht ↦ ne_of_gt ht))).add
      (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn)
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [staticValueA_zero, mul_zero, staticValueB_zero, zero_add, hN_eq (ne_of_gt hr0)]
    dsimp only [N, z]
    rw [staticValueStationaryY_self (ne_of_gt hr0)]
    have hr_ne : r ≠ 0 := ne_of_gt hr0
    have hexp_prod : Real.exp r * Real.exp (-r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hdiff :
        ((Real.exp r - 1 - r ^ 2) / r) * (1 - Real.exp (-r)) +
          r * ((1 - Real.exp (-r)) / r) + (1 - r) * Real.exp (-r) - 1 =
          Real.exp (-r) * ((Real.exp r - 1) ^ 2 - r ^ 2 * Real.exp r) / r := by
      field_simp
      linear_combination -(Real.exp r - 1 - r ^ 2) * hexp_prod
    have h1 : 0 ≤ (Real.exp r - 1) ^ 2 - r ^ 2 * Real.exp r :=
      sub_nonneg.mpr (sq_mul_exp_le_exp_sub_one_sq (le_of_lt hr0))
    have hquot_nonneg :
        0 ≤ Real.exp (-r) * ((Real.exp r - 1) ^ 2 - r ^ 2 * Real.exp r) / r :=
      div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos (-r))) h1) (le_of_lt hr0)
    linarith
  · rw [hN_eq (ne_of_gt hxpos), hN_eq (ne_of_gt hr0)]
    let N' : ℝ → ℝ := fun t ↦ Real.exp (-t) * (z - staticValueStationaryY r t)
    rcases le_total x r with hle | hge
    · have hmono : MonotoneOn N (Ioc (0 : ℝ) r) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := N') (convex_Ioc 0 r)
          (hN_cont.mono Ioc_subset_Ioi_self) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Ioc] at ht
          exact (hasDerivAt_staticValueNumerator r z (ne_of_gt ht.1)).hasDerivWithinAt
        · rw [interior_Ioc] at ht
          exact mul_nonneg (le_of_lt (Real.exp_pos (-t)))
            (sub_nonneg.mpr
              (monotoneOn_staticValueStationaryY (le_of_lt hr0) ht.1 hr0 (le_of_lt ht.2)))
      exact hmono ⟨hxpos, hle⟩ ⟨hr0, le_rfl⟩ hle
    · have hanti : AntitoneOn N (Ici r) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := N') (convex_Ici r)
          (hN_cont.mono (Ici_subset_Ioi.mpr hr0)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Ici] at ht
          exact (hasDerivAt_staticValueNumerator r z
            (ne_of_gt (lt_trans hr0 ht))).hasDerivWithinAt
        · rw [interior_Ici] at ht
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos (-t)))
            (sub_nonpos.mpr
              (monotoneOn_staticValueStationaryY (le_of_lt hr0) hr0 (lt_trans hr0 ht)
                (le_of_lt ht)))
      exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hge) hge

/-- For $r \in (0, 1]$ and $z = h_r(r)$, the static-value competitive-ratio functional
$F_r(z, x)$ is maximized over all $x \ge 0$ at $x = r$. -/
theorem staticValueCRFun_le_at_stationary {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {x : ℝ}
    (hx : 0 ≤ x) :
    staticValueCRFun r (staticValueStationaryY r r) x ≤
      staticValueCRFun r (staticValueStationaryY r r) r := by
  have hz_pos : 0 < staticValueStationaryY r r + 1 :=
    add_pos (staticValueStationaryY_self_pos hr0 (lt_of_le_of_lt hr1 one_lt_two)) zero_lt_one
  rw [staticValueCRFun_def, staticValueCRFun_def]
  exact div_le_div_of_nonneg_right (staticValueNumerator_le_at_self hr0 hx) (le_of_lt hz_pos)

/-- For $r \in (0, 1]$, at $z_0 = h_r(r)$ and $x = r$, the static-value competitive-ratio
functional satisfies $F_r(z_0, r) \le Q(r) = \mathrm{staticValueUpperBound}\ r$. -/
theorem staticValueCRFun_stationary_le_staticValueUpperBound {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    staticValueCRFun r (staticValueStationaryY r r) r ≤ staticValueUpperBound r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  have hz0_pos : 0 < staticValueStationaryY r r :=
    staticValueStationaryY_self_pos hr0 (lt_of_le_of_lt hr1 one_lt_two)
  have hz0_add_pos : 0 < staticValueStationaryY r r + 1 := add_pos hz0_pos zero_lt_one
  have hexp_prod : Real.exp (-r) * Real.exp r = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hd1_pos : 0 < Real.exp r - 1 + r - r ^ 2 := by
    have : (Real.exp r - 1 - r ^ 2) / r + 1 = (Real.exp r - 1 + r - r ^ 2) / r := by
      field_simp
      ring
    have hdiv_pos : 0 < (Real.exp r - 1 + r - r ^ 2) / r := by
      rw [← this, ← staticValueStationaryY_self hr_ne]
      exact hz0_add_pos
    exact (div_pos_iff_of_pos_right hr0).mp hdiv_pos
  have hQ_eq : staticValueUpperBound r = (Real.exp r - 1) / (Real.exp r - 1 + r) := by
    rw [staticValueUpperBound_def]
    have h1 : 1 - Real.exp (-r) = (Real.exp r - 1) * Real.exp (-r) := by
      linear_combination -hexp_prod
    have h2 : 1 - (1 - r) * Real.exp (-r) = (Real.exp r - 1 + r) * Real.exp (-r) := by
      linear_combination -hexp_prod
    rw [h1, h2, mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos (-r)))]
  have hF_eq :
      staticValueCRFun r (staticValueStationaryY r r) r =
        ((Real.exp r - 1 - r ^ 2) * (Real.exp r - 1) + r * (Real.exp r - 1) + r * (1 - r)) /
          ((Real.exp r - 1 + r - r ^ 2) * Real.exp r) := by
    rw [staticValueCRFun_def, staticValueA_def, staticValueB_of_ne_zero r hr_ne,
      staticValueStationaryY_self hr_ne]
    have h1 : 1 - Real.exp (-r) = (Real.exp r - 1) * Real.exp (-r) := by
      linear_combination -hexp_prod
    have hnum :
        (Real.exp r - 1 - r ^ 2) / r * (1 - Real.exp (-r)) +
          (r * ((1 - Real.exp (-r)) / r) + (1 - r) * Real.exp (-r)) =
          (((Real.exp r - 1 - r ^ 2) * (Real.exp r - 1) +
            r * (Real.exp r - 1) + r * (1 - r)) / r) * Real.exp (-r) := by
      rw [h1]
      field_simp
      ring
    have hden : (Real.exp r - 1 - r ^ 2) / r + 1 = (Real.exp r - 1 + r - r ^ 2) / r := by
      field_simp
      ring
    have hcancel : ∀ A B : ℝ, B ≠ 0 →
        (A / r * Real.exp (-r)) / (B / r) = A / (B * Real.exp r) := by
      intro A B hB
      have hExp : Real.exp r ≠ 0 := ne_of_gt (Real.exp_pos r)
      field_simp
      linear_combination A * hexp_prod
    rw [hnum, hden, hcancel _ _ (ne_of_gt hd1_pos)]
  have hd2_pos : 0 < Real.exp r - 1 + r := by
    have := Real.add_one_le_exp r
    linarith
  rw [hF_eq, hQ_eq, div_le_div_iff₀ (mul_pos hd1_pos (Real.exp_pos r)) hd2_pos]
  have hid :
      (Real.exp r - 1) * ((Real.exp r - 1 + r - r ^ 2) * Real.exp r) -
        ((Real.exp r - 1 - r ^ 2) * (Real.exp r - 1) + r * (Real.exp r - 1) + r * (1 - r)) *
          (Real.exp r - 1 + r) =
        (1 - r) * ((Real.exp r - 1) ^ 2 - r ^ 2 * Real.exp r) := by
    ring
  have hnonneg : 0 ≤ (1 - r) * ((Real.exp r - 1) ^ 2 - r ^ 2 * Real.exp r) :=
    mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr (sq_mul_exp_le_exp_sub_one_sq (le_of_lt hr0)))
  linarith

/-- For $r \in (0, 1]$ and every $x \ge 0$, at $z_0 = h_r(r)$ we have
$F_r(z_0, x) \le Q(r) = \mathrm{staticValueUpperBound}\ r$. -/
theorem staticValueCRFun_le_staticValueUpperBound {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {x : ℝ}
    (hx : 0 ≤ x) :
    staticValueCRFun r (staticValueStationaryY r r) x ≤ staticValueUpperBound r :=
  le_trans (staticValueCRFun_le_at_stationary hr0 hr1 hx)
    (staticValueCRFun_stationary_le_staticValueUpperBound hr0 hr1)

/-- For $r \in (0, 1]$, the $x = 0$ endpoint value $1 / (z_0 + 1)$ at $z_0 = h_r(r)$ is bounded
above by $Q(r) = \mathrm{staticValueUpperBound}\ r$. -/
theorem one_div_add_one_le_staticValueUpperBound {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 / (staticValueStationaryY r r + 1) ≤ staticValueUpperBound r := by
  rw [← staticValueCRFun_zero r (staticValueStationaryY r r)]
  exact staticValueCRFun_le_staticValueUpperBound hr0 hr1 le_rfl

/-- For $r \in (0, 1]$, the $x \to \infty$ limiting value $z_0 / (z_0 + 1)$ at $z_0 = h_r(r)$
is bounded above by $Q(r) = \mathrm{staticValueUpperBound}\ r$. -/
theorem staticValueCRFun_limit_atTop_le_staticValueUpperBound {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    staticValueStationaryY r r / (staticValueStationaryY r r + 1) ≤
      staticValueUpperBound r := by
  have hz0_pos : 0 < staticValueStationaryY r r :=
    staticValueStationaryY_self_pos hr0 (lt_of_le_of_lt hr1 one_lt_two)
  have hz0_ne : staticValueStationaryY r r ≠ -1 := by linarith
  have htend := tendsto_staticValueCRFun_atTop r (staticValueStationaryY r r) hz0_ne
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact staticValueCRFun_le_staticValueUpperBound hr0 hr1 hx

/-! ### Strict separation from the single-quantile threshold bound -/

/-- For $S \ge 2$ and $g \in (0, 1)$, the ratio rate $r_{\widetilde{\gamma}, S} =
\frac{1 - g}{1 - g^S}$ satisfies $1 / S < r_{\widetilde{\gamma}, S} < 1$. -/
theorem staticValueRatioRate_bounds {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {S : ℕ} (hS : 2 ≤ S) :
    (S : ℝ)⁻¹ < staticValueRatioRate g S ∧ staticValueRatioRate g S < 1 := by
  have h1_sub_ne : 1 - g ≠ 0 := ne_of_gt (sub_pos.mpr hg1)
  have hsum_all : ∀ k : ℕ, 1 - g ^ k = (1 - g) * ∑ s ∈ Finset.range k, g ^ s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
      ring
  have hr_eq : staticValueRatioRate g S = (∑ s ∈ Finset.range S, g ^ s)⁻¹ := by
    rw [staticValueRatioRate_def, hsum_all S]
    field_simp
  rcases Nat.exists_eq_add_of_le' hS with ⟨S', rfl⟩
  have hsum_gt1 : 1 < ∑ s ∈ Finset.range (S' + 2), g ^ s := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pow_zero, pow_one]
    have hrest : 0 ≤ ∑ k ∈ Finset.range S', g ^ (k + 1 + 1) :=
      Finset.sum_nonneg fun k _ ↦ pow_nonneg (le_of_lt hg0) _
    linarith
  have hsum_ltS : ∑ s ∈ Finset.range (S' + 2), g ^ s < ((S' + 2 : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pow_zero, pow_one, Nat.cast_add, Nat.cast_ofNat]
    have hrest : ∑ k ∈ Finset.range S', g ^ (k + 1 + 1) ≤ (S' : ℝ) := by
      calc
        ∑ k ∈ Finset.range S', g ^ (k + 1 + 1)
          ≤ ∑ _k ∈ Finset.range S', (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ pow_le_one₀ (le_of_lt hg0) (le_of_lt hg1)
        _ = (S' : ℝ) := by simp
    linarith
  rw [hr_eq]
  exact ⟨(inv_lt_inv₀ (by linarith) (lt_trans zero_lt_one hsum_gt1)).mpr hsum_ltS,
    inv_lt_one_of_one_lt₀ hsum_gt1⟩

/-- Strict convexity chord inequality $e^r < 1 + (e - 1) r$ for all $r \in (0, 1)$. -/
private theorem exp_lt_one_add_exp_one_sub_one_mul {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.exp r < 1 + (Real.exp 1 - 1) * r := by
  have hconv :=
    strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one
      (sub_pos.mpr hr1) hr0 (sub_add_cancel 1 r)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

/-- Auxiliary exponential inequality $(1 - (1 - r) e^{-r}) e^{-1} < r e^{-r}$ for
$r \in (0, 1)$. -/
private theorem one_sub_mul_exp_neg_mul_exp_neg_one_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - (1 - r) * Real.exp (-r)) * Real.exp (-1) < r * Real.exp (-r) := by
  have hchord := exp_lt_one_add_exp_one_sub_one_mul hr0 hr1
  have hlt1 : Real.exp r - (1 - r) < r * Real.exp 1 := by linarith
  have hpos : 0 < Real.exp (-r) * Real.exp (-1) :=
    mul_pos (Real.exp_pos (-r)) (Real.exp_pos (-1))
  have hmul := mul_lt_mul_of_pos_right hlt1 hpos
  have hexp_r : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlhs :
      (Real.exp r - (1 - r)) * (Real.exp (-r) * Real.exp (-1)) =
        (1 - (1 - r) * Real.exp (-r)) * Real.exp (-1) := by
    linear_combination Real.exp (-1) * hexp_r
  have hrhs :
      (r * Real.exp 1) * (Real.exp (-r) * Real.exp (-1)) = r * Real.exp (-r) := by
    linear_combination r * Real.exp (-r) * hexp_1
  rwa [hlhs, hrhs] at hmul

/-- Strict separation inequality $Q(r_{\widetilde{\gamma}, S}) < R_q(\widetilde{\gamma}, S)$
between the static-value upper bound and the single-quantile threshold bound for $S \ge 2$ and
$g \in (0, 1)$. -/
theorem staticValueUpperBound_lt_canonicalThresholdBound {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    {S : ℕ} (hS : 2 ≤ S) :
    staticValueUpperBound (staticValueRatioRate g S) < canonicalThresholdBound g S := by
  let r := staticValueRatioRate g S
  have hr_bounds := staticValueRatioRate_bounds hg0 hg1 hS
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_two hS
  have hSr_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hr0 : 0 < r := lt_trans (inv_pos.mpr hSr_pos) hr_bounds.1
  have hr1 : r < 1 := hr_bounds.2
  have hSr_gt1 : 1 < (S : ℝ) * r := by
    have := (inv_lt_iff_one_lt_mul₀ hSr_pos).mp hr_bounds.1
    linarith
  have hexp_Sr_lt : Real.exp (-(S : ℝ) * r) < Real.exp (-1) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hQ_denom_pos : 0 < 1 - (1 - r) * Real.exp (-r) := by
    have hexp_le1 : Real.exp (-r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hr0))
    have hprod_lt1 : (1 - r) * Real.exp (-r) < 1 := by
      calc
        (1 - r) * Real.exp (-r) ≤ (1 - r) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (sub_nonneg.mpr (le_of_lt hr1))
        _ = 1 - r := mul_one _
        _ < 1 := sub_lt_self 1 hr0
    exact sub_pos.mpr hprod_lt1
  have hstep1 :
      (1 - (1 - r) * Real.exp (-r)) * Real.exp (-(S : ℝ) * r) < r * Real.exp (-r) :=
    lt_trans (mul_lt_mul_of_pos_left hexp_Sr_lt hQ_denom_pos)
      (one_sub_mul_exp_neg_mul_exp_neg_one_lt hr0 hr1)
  have hstep2 := mul_lt_mul_of_pos_left hstep1 (pow_pos hg0 S)
  have hr_gS : r * g ^ S = g + r - 1 := by
    have hgS_lt1 : g ^ S < 1 := pow_lt_one₀ (le_of_lt hg0) hg1 (Nat.ne_of_gt hS_pos)
    have hne : 1 - g ^ S ≠ 0 := ne_of_gt (sub_pos.mpr hgS_lt1)
    have hr_def : r = (1 - g) / (1 - g ^ S) := staticValueRatioRate_def g S
    have hmul : r * (1 - g ^ S) = 1 - g := by rw [hr_def, div_mul_cancel₀ _ hne]
    linarith
  have hReq_denom_pos : 0 < 1 - g * Real.exp (-r) := by
    have hexp_le1 : Real.exp (-r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hr0))
    have : g * Real.exp (-r) < 1 :=
      lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hexp_le1 (le_of_lt hg0)) hg1
    exact sub_pos.mpr this
  have hnum_pos : 0 < 1 - Real.exp (-r) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr0))
  rw [staticValueUpperBound_def, canonicalThresholdBound_of_ne_one (ne_of_lt hg1) S]
  change (1 - Real.exp (-r)) / (1 - (1 - r) * Real.exp (-r)) <
    (1 - g ^ S * Real.exp (-(S : ℝ) * r)) * (1 - Real.exp (-r)) /
      (1 - g * Real.exp (-r))
  rw [div_lt_div_iff₀ hQ_denom_pos hReq_denom_pos]
  let E_Sr := Real.exp (-(S : ℝ) * r)
  let E_r := Real.exp (-r)
  have hcross :
      (1 - g * E_r) < (1 - g ^ S * E_Sr) * (1 - (1 - r) * E_r) := by
    have hid :
        (1 - g ^ S * E_Sr) * (1 - (1 - r) * E_r) - (1 - g * E_r) =
          (g + r - 1 - r * g ^ S) * E_r +
            (g ^ S * (r * E_r) - g ^ S * ((1 - (1 - r) * E_r) * E_Sr)) := by
      ring
    have hzero : g + r - 1 - r * g ^ S = 0 := by linarith
    rw [hzero, zero_mul, zero_add] at hid
    have hstep2' : g ^ S * ((1 - (1 - r) * E_r) * E_Sr) < g ^ S * (r * E_r) := hstep2
    linarith
  nlinarith

/-- Complete strict separation theorem between static-value and single-quantile threshold
policies: for any $S \ge 2$ and common decay factor $g \in (0, 1)$, there exists an instance
parameter $z > 0$ such that for all scaled tie-breaking rates $x \ge 0$,
$F_{r_{g, S}}(z, x) \le Q(r_{g, S}) < R_q(g, S)$. -/
theorem exists_staticValueCRFun_lt_canonicalThresholdBound {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    {S : ℕ} (hS : 2 ≤ S) :
    ∃ z > 0, ∀ x ≥ 0,
      staticValueCRFun (staticValueRatioRate g S) z x ≤
        staticValueUpperBound (staticValueRatioRate g S) ∧
        staticValueUpperBound (staticValueRatioRate g S) < canonicalThresholdBound g S := by
  let r := staticValueRatioRate g S
  have hr_bounds := staticValueRatioRate_bounds hg0 hg1 hS
  have hr0 : 0 < r :=
    lt_trans (inv_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hS))) hr_bounds.1
  have hr1 : r < 1 := hr_bounds.2
  refine ⟨staticValueStationaryY r r,
    staticValueStationaryY_self_pos hr0 (lt_trans hr1 one_lt_two), fun x hx ↦ ?_⟩
  exact ⟨staticValueCRFun_le_staticValueUpperBound hr0 (le_of_lt hr1) hx,
    staticValueUpperBound_lt_canonicalThresholdBound hg0 hg1 hS⟩

end Papers.arxiv_2606_30118
