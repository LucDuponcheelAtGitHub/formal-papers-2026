module

/- Source paper attribution (adapted work):
   Adapted from: Yufei Bai, "The irrationality measure of arctan(1/2) is at most 8.585166",
   arXiv:2608.19782 (v1), https://arxiv.org/abs/2608.19782v1. Copyright (c) 2026 Yufei Bai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2608_19782.IntegralAsymptotics
public import Papers.arxiv_2608_19782.LinearFormIntegrality
public import Papers.arxiv_2608_19782.PrimeFactorSet
public import Papers.arxiv_2608_19782.ResidueAsymptotics
public import TauCeti.NumberTheory.DiophantineApproximation.Exponent

/-!
# Irrationality Exponent Upper Bound for $\arctan(1/2)$

This module combines the integer linear-form representations from `LinearFormIntegrality`, the
prime-factor logarithmic asymptotic from `PrimeFactorSet`, and the saddle-point test-integral and
residue asymptotics from `IntegralAsymptotics` and `ResidueAsymptotics` to establish the main
irrationality-exponent bound for $\arctan(1/2)$ from lines 15 and 385--392 of Yufei Bai,
*The irrationality measure of $\arctan(1/2)$ is at most $8.585166$* (`arXiv:2608.19782v1`).

## Main declarations

- `Papers.arxiv_2608_19782.approxDenomExponent`, `Papers.arxiv_2608_19782.approxErrorExponent`:
  exact exponential growth rate $L_1$ of $|b'_n|$ and decay rate $L_2$ of
  $|a'_n + b'_n \arctan(1/2)|$.
- `Papers.arxiv_2608_19782.tendsto_log_linearFormScale_div`,
  `Papers.arxiv_2608_19782.tendsto_log_abs_scaledApproxCoeffB_div`,
  `Papers.arxiv_2608_19782.tendsto_log_abs_scaledLinearForm_div`:
  logarithmic asymptotics of the scaling factor, integer coefficients $b'_n$, and integer linear
  forms $a'_n + b'_n \arctan(1/2)$.
- `Papers.arxiv_2608_19782.irrationalityExponent_le_of_linear_forms`:
  general upper bound $\mu(\alpha) \le 1 + L_1 / L_2$ from integer linear forms $a_n + b_n \alpha$
  with $\frac{1}{n}\log|b_n| \to L_1 > 0$ and $\frac{1}{n}\log|a_n + b_n\alpha| \to -L_2 < 0$.
- `Papers.arxiv_2608_19782.irrationalityMeasure_arctan_half_le_exact`,
  `Papers.arxiv_2608_19782.irrationalityExponent_bound_enclosure`,
  `Papers.arxiv_2608_19782.irrationalityMeasure_arctan_half_le`,
  `Papers.arxiv_2608_19782.printed_bound_lt_exact_exponent`:
  exact irrationality-exponent bound
  $\mu(\arctan(1/2)) \le 1 + L_1 / L_2 = 8.58516631\dots < 8.585167$ and verification that the
  printed $6$-decimal truncation $8.585166$ lies strictly below $1 + L_1 / L_2$.

## Source correspondence

- `main.tex`, lines 15 and 385--392, Main result:
  `approxDenomExponent`, `approxErrorExponent`, `tendsto_log_linearFormScale_div`,
  `tendsto_log_abs_scaledApproxCoeffB_div`, `tendsto_log_abs_scaledLinearForm_div`,
  `irrationalityExponent_le_of_linear_forms`, `irrationalityMeasure_arctan_half_le_exact`,
  `irrationalityExponent_bound_enclosure`, `irrationalityMeasure_arctan_half_le`.

## Formalization Notes

- Numerical rounding discrepancy (`arXiv:2608.19782v1`, lines 15, 368, 370, 390, and 391):
  with the exact saddle extrema `saddleExtremum2` ($N_2 = 0.00544267318\dots$) and
  `saddleExtremum3` ($N_3 = 2621724.542431\dots$), the linear-form growth and decay exponents
  evaluate to $L_1 = 17.66406364\dots$ (rather than the displayed $17.664067\dots$) and
  $L_2 = 2.32876418\dots$, giving $1 + L_1 / L_2 = 8.5851663125\dots \in (8.5851662, 8.5851667)$
  (`irrationalityExponent_bound_enclosure`). The preprint displays $8.585166$ by truncating at
  $6$ decimal places rather than rounding up, so $8.585166 < 1 + L_1 / L_2$
  (`printed_bound_lt_exact_exponent`), while $\mu(\arctan(1/2)) \le 8.585167$
  (`irrationalityMeasure_arctan_half_le`) and the exact symbolic bound
  $\mu(\arctan(1/2)) \le 1 + L_1 / L_2$ (`irrationalityMeasure_arctan_half_le_exact`) hold
  unconditionally.
- Absolute value in $\log |b'_n|$ (`arXiv:2608.19782v1`, line 390): since $b'_n$ alternates
  sign (for example $b'_1 < 0$ from $A_0(1) = -293248 / 17$),
  `tendsto_log_abs_scaledApproxCoeffB_div` states the limit for
  $\frac{1}{n} \log |b'_n|$ rather than relying on `Real.log` totalization on negative reals.
-/

public section

namespace Papers.arxiv_2608_19782

open Filter

/-! ### Exact growth and decay exponents $L_1$ and $L_2$ and certified enclosures -/

/-- Exact exponential growth rate $L_1 = \log N_3 - 3\log 2 + \log 5 + 4 - \phi$ of the scaled
integer denominators $b'_n$. -/
@[expose]
noncomputable def approxDenomExponent : ℝ :=
  Real.log saddleExtremum3 - 3 * Real.log 2 + Real.log 5 + (4 - phiAsympConst)

theorem approxDenomExponent_def :
    approxDenomExponent =
      Real.log saddleExtremum3 - 3 * Real.log 2 + Real.log 5 + (4 - phiAsympConst) := rfl

/-- Exact exponential decay rate $L_2 = -(\log N_2 - 3\log 2 + \log 5 + 4 - \phi)$ of the scaled
integer linear forms $a'_n + b'_n \arctan(1/2)$. -/
@[expose]
noncomputable def approxErrorExponent : ℝ :=
  -(Real.log saddleExtremum2 - 3 * Real.log 2 + Real.log 5 + (4 - phiAsympConst))

theorem approxErrorExponent_def :
    approxErrorExponent =
      -(Real.log saddleExtremum2 - 3 * Real.log 2 + Real.log 5 + (4 - phiAsympConst)) := rfl

/-- Certified $7$-decimal rational enclosure $17.6640636 < L_1 < 17.6640637$. -/
theorem approxDenomExponent_bounds :
    (176640636 / 10000000 : ℝ) < approxDenomExponent ∧
      approxDenomExponent < 176640637 / 10000000 := by
  obtain ⟨h3_lo, h3_hi⟩ := log_saddleExtremum3_bounds
  obtain ⟨h2_lo, h2_hi⟩ := log_two_bounds
  obtain ⟨h5_lo, h5_hi⟩ := log_five_bounds
  obtain ⟨hp_lo, hp_hi⟩ := phiAsympConst_bounds
  rw [approxDenomExponent_def]
  exact ⟨by linarith, by linarith⟩

theorem approxDenomExponent_pos : 0 < approxDenomExponent :=
  (by norm_num : (0 : ℝ) < 176640636 / 10000000).trans approxDenomExponent_bounds.1

/-- Certified $7$-decimal rational enclosure $2.3287641 < L_2 < 2.3287642$. -/
theorem approxErrorExponent_bounds :
    (23287641 / 10000000 : ℝ) < approxErrorExponent ∧
      approxErrorExponent < 23287642 / 10000000 := by
  obtain ⟨h2n_lo, h2n_hi⟩ := log_saddleExtremum2_bounds
  obtain ⟨h2_lo, h2_hi⟩ := log_two_bounds
  obtain ⟨h5_lo, h5_hi⟩ := log_five_bounds
  obtain ⟨hp_lo, hp_hi⟩ := phiAsympConst_bounds
  rw [approxErrorExponent_def]
  exact ⟨by linarith, by linarith⟩

theorem approxErrorExponent_pos : 0 < approxErrorExponent :=
  (by norm_num : (0 : ℝ) < 23287641 / 10000000).trans approxErrorExponent_bounds.1

/-- Certified rational enclosure $8.5851662 < 1 + L_1 / L_2 < 8.5851667$ for the exact
irrationality-exponent upper bound $1 + L_1 / L_2 = 8.5851663125\dots$. -/
theorem irrationalityExponent_bound_enclosure :
    (85851662 / 10000000 : ℝ) < 1 + approxDenomExponent / approxErrorExponent ∧
      1 + approxDenomExponent / approxErrorExponent < 85851667 / 10000000 := by
  obtain ⟨hL1_lo, hL1_hi⟩ := approxDenomExponent_bounds
  obtain ⟨hL2_lo, hL2_hi⟩ := approxErrorExponent_bounds
  have hL2_pos := approxErrorExponent_pos
  constructor
  · rw [show (85851662 / 10000000 : ℝ) = 1 + 75851662 / 10000000 by norm_num,
      add_lt_add_iff_left, div_lt_div_iff₀ (by norm_num) hL2_pos]
    nlinarith
  · rw [show (85851667 / 10000000 : ℝ) = 1 + 75851667 / 10000000 by norm_num,
      add_lt_add_iff_left, div_lt_div_iff₀ hL2_pos (by norm_num)]
    linarith

/-- The $6$-decimal truncation $8.585166$ printed in `arXiv:2608.19782v1` lies strictly below the
exact saddle-point bound $1 + L_1 / L_2 = 8.58516631\dots$. -/
theorem printed_bound_lt_exact_exponent :
    (8585166 / 1000000 : ℝ) < 1 + approxDenomExponent / approxErrorExponent :=
  (by norm_num : (8585166 / 1000000 : ℝ) < 85851662 / 10000000).trans
    irrationalityExponent_bound_enclosure.1

/-! ### Logarithmic asymptotics of the scaled integer linear forms -/

/-- Logarithmic asymptotic of the scaling factor $2^{-3n+1} 5^n 17^2 L_n$:
$\lim_{n \to \infty} \frac{\log(2^{-3n+1} 5^n 17^2 L_n)}{n} =
-3\log 2 + \log 5 + 4 - \phi$. -/
theorem tendsto_log_linearFormScale_div :
    Tendsto (fun n : ℕ ↦ Real.log (linearFormScale n : ℝ) / (n : ℝ))
      atTop (nhds (-3 * Real.log 2 + Real.log 5 + (4 - phiAsympConst))) := by
  have hconst : Tendsto (fun n : ℕ ↦ (Real.log 2 + 2 * Real.log 17) / (n : ℝ))
      atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hsum := ((tendsto_const_nhds (x := -3 * Real.log 2 + Real.log 5)).add
    tendsto_log_reducedLcm_div).add hconst
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2z : (0 : ℝ) < (2 : ℝ) ^ (-3 * (n : ℤ) + 1) := zpow_pos (by norm_num) _
  have h5p : (0 : ℝ) < (5 : ℝ) ^ n := pow_pos (by norm_num) _
  have hL : (0 : ℝ) < (reducedLcm n : ℝ) := Nat.cast_pos.mpr (reducedLcm_pos n)
  have hcast : ((linearFormScale n : ℚ) : ℝ) =
      ((2 : ℝ) ^ (-3 * (n : ℤ) + 1) * (5 : ℝ) ^ n * 17 ^ 2) * (reducedLcm n : ℝ) := by
    rw [linearFormScale_def]; push_cast; rfl
  rw [hcast, Real.log_mul (by positivity) hL.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul h2z.ne' h5p.ne',
    Real.log_zpow, Real.log_pow, Real.log_pow]
  push_cast
  field_simp [hn_pos.ne']
  ring

/-- Logarithmic asymptotic of the integer denominators $b'_n$:
$\lim_{n \to \infty} \frac{\log |b'_n|}{n} = L_1$. -/
theorem tendsto_log_abs_scaledApproxCoeffB_div :
    Tendsto (fun n : ℕ ↦ Real.log |(scaledApproxCoeffB n : ℝ)| / (n : ℝ))
      atTop (nhds approxDenomExponent) := by
  have hsum := tendsto_log_linearFormScale_div.add tendsto_log_abs_arctanCoeffB_div
  have hlim : -3 * Real.log 2 + Real.log 5 + (4 - phiAsympConst) + Real.log saddleExtremum3 =
      approxDenomExponent := by rw [approxDenomExponent_def]; ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_arctanCoeffB_ne_zero, eventually_ge_atTop 1] with n hb hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (linearFormScale n : ℝ) := Rat.cast_pos.mpr (linearFormScale_pos n)
  have hb_ne : (arctanCoeffB n : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
  have hcast : (scaledApproxCoeffB n : ℝ) = (linearFormScale n : ℝ) * (arctanCoeffB n : ℝ) := by
    exact_mod_cast scaledApproxCoeffB_spec n
  rw [hcast, abs_mul, abs_of_pos hs_pos, Real.log_mul hs_pos.ne' (abs_ne_zero.mpr hb_ne), add_div]

/-- Logarithmic asymptotic of the integer linear forms $a'_n + b'_n \arctan(1/2)$:
$\lim_{n \to \infty} \frac{\log |a'_n + b'_n \arctan(1/2)|}{n} = -L_2$. -/
theorem tendsto_log_abs_scaledLinearForm_div :
    Tendsto (fun n : ℕ ↦
        Real.log |(scaledApproxConstA n : ℝ) + (scaledApproxCoeffB n : ℝ) * Real.arctan (1 / 2)| /
          (n : ℝ))
      atTop (nhds (-approxErrorExponent)) := by
  have hsum := tendsto_log_linearFormScale_div.add tendsto_log_abs_realTestIntegral_div
  have hlim : -3 * Real.log 2 + Real.log 5 + (4 - phiAsympConst) + Real.log saddleExtremum2 =
      -approxErrorExponent := by rw [approxErrorExponent_def]; ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_realTestIntegral_ne_zero, eventually_ge_atTop 1] with n hI hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (linearFormScale n : ℝ) := Rat.cast_pos.mpr (linearFormScale_pos n)
  rw [← linearFormScale_mul_realTestIntegral_eq n, abs_mul, abs_of_pos hs_pos,
    Real.log_mul hs_pos.ne' (abs_ne_zero.mpr hI), add_div]

/-! ### General linear-form irrationality exponent bound and main theorem -/

/-- General upper bound $\mu(\alpha) \le 1 + L_1 / L_2$ from integer linear forms
$a_n + b_n \alpha$ satisfying $\frac{1}{n}\log|b_n| \to L_1 > 0$ and
$\frac{1}{n}\log|a_n + b_n\alpha| \to -L_2 < 0$. -/
theorem irrationalityExponent_le_of_linear_forms
    {α L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (a b : ℕ → ℤ)
    (hb_lim : Tendsto (fun n : ℕ ↦ Real.log |(b n : ℝ)| / (n : ℝ)) atTop (nhds L₁))
    (he_lim : Tendsto (fun n : ℕ ↦ Real.log |(a n : ℝ) + (b n : ℝ) * α| / (n : ℝ))
      atTop (nhds (-L₂))) :
    TauCeti.irrationalityExponent α ≤ ENNReal.ofReal (1 + L₁ / L₂) := by
  rw [TauCeti.irrationalityExponent_le_iff]
  intro p hp
  rcases le_or_gt p (1 + L₁ / L₂) with hp_le | hp_gt
  · exact ENNReal.ofReal_le_ofReal hp_le
  exfalso
  have hpL2 : L₁ + L₂ < p * L₂ := by
    have h1 := (div_lt_iff₀ hL₂).mp (show L₁ / L₂ < p - 1 by linarith)
    linarith
  have hp_pos : 0 < p := by
    have : 0 < 1 + L₁ / L₂ := by positivity
    linarith
  have hp1_pos : 0 < p - 1 := by
    have : 0 < L₁ / L₂ := by positivity
    linarith
  let ε : ℝ := min (min (L₁ / 2) (L₂ / 2)) ((p * L₂ - (L₁ + L₂)) / (2 * (p + 2)))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))
  have hε_le_half₁ : ε ≤ L₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_half : ε ≤ L₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_gap : (p + 2) * ε < p * L₂ - (L₁ + L₂) := by
    have h1 : ε ≤ (p * L₂ - (L₁ + L₂)) / (2 * (p + 2)) := min_le_right _ _
    have hp2 : 0 < p + 2 := by linarith
    have h2 : ε * (2 * (p + 2)) ≤ p * L₂ - (L₁ + L₂) := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hL2_sub_pos : 0 < L₂ - ε := by linarith
  have hb_ev : ∀ᶠ n : ℕ in atTop,
      b n ≠ 0 ∧ |(b n : ℝ)| ≤ Real.exp ((L₁ + ε) * (n : ℝ)) := by
    filter_upwards [hb_lim.eventually (Metric.ball_mem_nhds L₁ hε_pos), eventually_ge_atTop 1] with
      n hbn hn1
    rw [Real.dist_eq, abs_lt] at hbn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log |(b n : ℝ)| := by
      have hpos_div : 0 < Real.log |(b n : ℝ)| / (n : ℝ) := by linarith [hbn.1]
      exact (div_pos_iff_of_pos_right hn_pos).mp hpos_div
    have hb_gt1 : 1 < |(b n : ℝ)| := by
      by_contra! hle
      have : Real.log |(b n : ℝ)| ≤ 0 := Real.log_nonpos (abs_nonneg _) hle
      linarith
    have hb_ne : b n ≠ 0 := by
      intro h0; rw [h0, Int.cast_zero, abs_zero] at hb_gt1; linarith
    have hlog_hi : Real.log |(b n : ℝ)| ≤ (L₁ + ε) * (n : ℝ) :=
      (div_le_iff₀ hn_pos).mp (by linarith [hbn.2])
    exact ⟨hb_ne, (Real.log_le_iff_le_exp (by positivity)).mp hlog_hi⟩
  have he_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(L₂ + ε) * (n : ℝ)) ≤ |(a n : ℝ) + (b n : ℝ) * α| ∧
        |(a n : ℝ) + (b n : ℝ) * α| ≤ Real.exp (-(L₂ - ε) * (n : ℝ)) := by
    filter_upwards [he_lim.eventually (Metric.ball_mem_nhds (-L₂) hε_pos), eventually_ge_atTop 1]
      with n hen hn1
    rw [Real.dist_eq, abs_lt] at hen
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have he_ne : |(a n : ℝ) + (b n : ℝ) * α| ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero, zero_div] at hen
      linarith
    have he_pos : 0 < |(a n : ℝ) + (b n : ℝ) * α| := lt_of_le_of_ne (abs_nonneg _) he_ne.symm
    have hlog_lo : -(L₂ + ε) * (n : ℝ) ≤ Real.log |(a n : ℝ) + (b n : ℝ) * α| := by
      have h1 : -(L₂ + ε) ≤ Real.log |(a n : ℝ) + (b n : ℝ) * α| / (n : ℝ) := by linarith
      exact (le_div_iff₀ hn_pos).mp h1
    have hlog_hi : Real.log |(a n : ℝ) + (b n : ℝ) * α| ≤ -(L₂ - ε) * (n : ℝ) := by
      have h1 : Real.log |(a n : ℝ) + (b n : ℝ) * α| / (n : ℝ) ≤ -(L₂ - ε) := by linarith
      exact (div_le_iff₀ hn_pos).mp h1
    exact ⟨(Real.le_log_iff_exp_le he_pos).mp hlog_lo,
      (Real.log_le_iff_le_exp he_pos).mp hlog_hi⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hb_ev.and he_ev)
  obtain ⟨C, hC_pos, hLiouv⟩ := hp.exists_pos
  let θ₁ : ℝ := (L₁ + ε) / (L₂ - ε)
  let θ₂ : ℝ := (L₁ + L₂ + 2 * ε) / (L₂ - ε)
  have hθ₁_lt : θ₁ < p - 1 := by
    rw [div_lt_iff₀ hL2_sub_pos]; nlinarith
  have hθ₂_lt : θ₂ < p := by
    rw [div_lt_iff₀ hL2_sub_pos]; nlinarith
  let K₁ : ℝ := 2 * C * (4 * Real.exp (L₂ - ε)) ^ θ₁
  let K₂ : ℝ := C * (4 * Real.exp (L₂ - ε)) ^ θ₂
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  have hv1 : ∀ᶠ v : ℕ in atTop, Real.exp ((L₂ - ε) * (N₀ : ℝ)) ≤ 4 * (v : ℝ) :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually_ge_atTop
      (Real.exp ((L₂ - ε) * (N₀ : ℝ))))
  have hv2 : ∀ᶠ v : ℕ in atTop, K₁ < (v : ℝ) ^ ((p - 1) - θ₁) :=
    (((tendsto_rpow_atTop (by linarith : 0 < (p - 1) - θ₁)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop K₁)
  have hv3 : ∀ᶠ v : ℕ in atTop, K₂ < (v : ℝ) ^ (p - θ₂) :=
    (((tendsto_rpow_atTop (by linarith : 0 < p - θ₂)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop K₂)
  obtain ⟨v, ⟨hv_N₀, hv_K₁, hv_K₂⟩, hv_pos, u, huv_ne, huv_lt⟩ :=
    ((hv1.and (hv2.and hv3)).and_frequently hLiouv).exists
  have hv_rpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv_pos
  have hex_n : ∃ n : ℕ, 4 * (v : ℝ) < Real.exp ((L₂ - ε) * (n : ℝ)) := by
    obtain ⟨n, hn⟩ :=
      (((Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hL2_sub_pos)).eventually_gt_atTop
          (4 * (v : ℝ))).exists)
    exact ⟨n, hn⟩
  classical
  let n : ℕ := Nat.find hex_n
  have hn_gt : 4 * (v : ℝ) < Real.exp ((L₂ - ε) * (n : ℝ)) := Nat.find_spec hex_n
  have hn_ge_N₀ : N₀ ≤ n := by
    by_contra! hlt
    have hn_lt : Real.exp ((L₂ - ε) * (n : ℝ)) ≤ Real.exp ((L₂ - ε) * (N₀ : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlt.le) hL2_sub_pos.le)
    linarith
  have hn_pos_nat : 1 ≤ n := by
    by_contra! h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero, mul_zero, Real.exp_zero] at hn_gt
    have hv1_le : (1 : ℝ) ≤ v := by exact_mod_cast hv_pos
    linarith
  have hn_prev : Real.exp ((L₂ - ε) * ((n - 1 : ℕ) : ℝ)) ≤ 4 * (v : ℝ) := by
    by_contra! hlt
    exact Nat.find_min hex_n (by omega : n - 1 < n) hlt
  have hn_upper : Real.exp ((L₂ - ε) * (n : ℝ)) ≤ 4 * (v : ℝ) * Real.exp (L₂ - ε) := by
    have hsplit : (L₂ - ε) * (n : ℝ) = (L₂ - ε) * ((n - 1 : ℕ) : ℝ) + (L₂ - ε) := by
      rw [Nat.cast_sub hn_pos_nat, Nat.cast_one]; ring
    rw [hsplit, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hn_prev (Real.exp_pos _).le
  obtain ⟨⟨hb_ne, hb_hi⟩, he_lo, he_hi⟩ := hN₀ n hn_ge_N₀
  have h1 : |(a n : ℝ) + (b n : ℝ) * α| * (v : ℝ) < 1 / 4 := by
    have hmul : Real.exp (-(L₂ - ε) * (n : ℝ)) * (v : ℝ) < 1 / 4 := by
      rw [neg_mul, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)]
      linarith
    exact (mul_le_mul_of_nonneg_right he_hi hv_rpos.le).trans_lt hmul
  have hv_err : |(v : ℝ) * α - (u : ℝ)| < C / (v : ℝ) ^ (p - 1) := by
    have hdiff : |(v : ℝ) * α - (u : ℝ)| = |α - (u : ℝ) / (v : ℝ)| * (v : ℝ) := by
      rw [show (v : ℝ) * α - (u : ℝ) = (α - (u : ℝ) / (v : ℝ)) * (v : ℝ) by
            field_simp [hv_rpos.ne'],
          abs_mul, abs_of_pos hv_rpos]
    rw [hdiff, Real.rpow_sub hv_rpos, Real.rpow_one, div_div_eq_mul_div, ← div_mul_eq_mul_div]
    exact mul_lt_mul_of_pos_right huv_lt hv_rpos
  have hpow_θ₁ : Real.exp ((L₁ + ε) * (n : ℝ)) ≤ (4 * (v : ℝ) * Real.exp (L₂ - ε)) ^ θ₁ := by
    have h1' : Real.exp ((L₁ + ε) * (n : ℝ)) = (Real.exp ((L₂ - ε) * (n : ℝ))) ^ θ₁ := by
      rw [← Real.exp_mul]; congr 1
      dsimp [θ₁]; field_simp [hL2_sub_pos.ne']
    rw [h1']
    exact Real.rpow_le_rpow (Real.exp_pos _).le hn_upper (by positivity)
  have h2 : |(b n : ℝ)| * |(v : ℝ) * α - (u : ℝ)| < 1 / 2 := by
    calc |(b n : ℝ)| * |(v : ℝ) * α - (u : ℝ)|
        ≤ Real.exp ((L₁ + ε) * (n : ℝ)) * (C / (v : ℝ) ^ (p - 1)) :=
          mul_le_mul hb_hi hv_err.le (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ (4 * (v : ℝ) * Real.exp (L₂ - ε)) ^ θ₁ * (C / (v : ℝ) ^ (p - 1)) :=
          mul_le_mul_of_nonneg_right hpow_θ₁ (by positivity)
      _ = (K₁ / 2) * ((v : ℝ) ^ θ₁ / (v : ℝ) ^ (p - 1)) := by
          dsimp [K₁]
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
            Real.mul_rpow (by norm_num) hv_rpos.le,
            Real.mul_rpow (by norm_num) (Real.exp_pos _).le]
          ring
      _ < 1 / 2 := by
          rw [← Real.rpow_sub hv_rpos, show θ₁ - (p - 1) = -((p - 1) - θ₁) by ring,
            Real.rpow_neg hv_rpos.le]
          have hmul : K₁ * ((v : ℝ) ^ ((p - 1) - θ₁))⁻¹ < 1 := by
            rw [mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hv_rpos _)]
            linarith
          linarith
  let Δ : ℤ := a n * (v : ℤ) + b n * u
  have hΔ_id : (Δ : ℝ) = ((a n : ℝ) + (b n : ℝ) * α) * (v : ℝ) -
      (b n : ℝ) * ((v : ℝ) * α - (u : ℝ)) := by
    dsimp [Δ]; push_cast; ring
  have hΔ_lt : |(Δ : ℝ)| < 1 := by
    rw [hΔ_id]
    calc |((a n : ℝ) + (b n : ℝ) * α) * (v : ℝ) - (b n : ℝ) * ((v : ℝ) * α - (u : ℝ))|
        ≤ |((a n : ℝ) + (b n : ℝ) * α) * (v : ℝ)| + |(b n : ℝ) * ((v : ℝ) * α - (u : ℝ))| :=
          abs_sub _ _
      _ = |(a n : ℝ) + (b n : ℝ) * α| * (v : ℝ) + |(b n : ℝ)| * |(v : ℝ) * α - (u : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hv_rpos]
      _ < 1 / 4 + 1 / 2 := add_lt_add h1 h2
      _ < 1 := by norm_num
  have hΔ_zero : Δ = 0 := by
    have habs : |(Δ : ℝ)| < ((1 : ℤ) : ℝ) := by simpa using hΔ_lt
    have habs_z : |Δ| < 1 := by exact_mod_cast habs
    have hbounds := abs_lt.mp habs_z
    omega
  have hb_r_ne : (b n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
  have hratio_eq : |α - (u : ℝ) / (v : ℝ)| =
      |(a n : ℝ) + (b n : ℝ) * α| / |(b n : ℝ)| := by
    have hΔ_r : (a n : ℝ) * (v : ℝ) + (b n : ℝ) * (u : ℝ) = 0 := by exact_mod_cast hΔ_zero
    have hrel : (b n : ℝ) * (v : ℝ) * (α - (u : ℝ) / (v : ℝ)) =
        ((a n : ℝ) + (b n : ℝ) * α) * (v : ℝ) := by
      have hv_div : (v : ℝ) * (α - (u : ℝ) / (v : ℝ)) = (v : ℝ) * α - (u : ℝ) := by
        rw [mul_sub, mul_div_cancel₀ _ hv_rpos.ne']
      calc (b n : ℝ) * (v : ℝ) * (α - (u : ℝ) / (v : ℝ))
          = (b n : ℝ) * ((v : ℝ) * (α - (u : ℝ) / (v : ℝ))) := by ring
        _ = (b n : ℝ) * ((v : ℝ) * α - (u : ℝ)) := by rw [hv_div]
        _ = ((a n : ℝ) + (b n : ℝ) * α) * (v : ℝ) -
              ((a n : ℝ) * (v : ℝ) + (b n : ℝ) * (u : ℝ)) := by ring
        _ = ((a n : ℝ) + (b n : ℝ) * α) * (v : ℝ) := by rw [hΔ_r, sub_zero]
    calc |α - (u : ℝ) / (v : ℝ)|
        = |(b n : ℝ) * (v : ℝ) * (α - (u : ℝ) / (v : ℝ))| / (|(b n : ℝ)| * (v : ℝ)) := by
          rw [abs_mul, abs_mul, abs_of_pos hv_rpos, mul_div_cancel_left₀ _ (by positivity)]
      _ = |((a n : ℝ) + (b n : ℝ) * α) * (v : ℝ)| / (|(b n : ℝ)| * (v : ℝ)) := by rw [hrel]
      _ = |(a n : ℝ) + (b n : ℝ) * α| / |(b n : ℝ)| := by
          rw [abs_mul, abs_of_pos hv_rpos, mul_div_mul_right _ _ hv_rpos.ne']
  have hpow_θ₂ : Real.exp ((L₁ + L₂ + 2 * ε) * (n : ℝ)) ≤
      (4 * (v : ℝ) * Real.exp (L₂ - ε)) ^ θ₂ := by
    have h1' : Real.exp ((L₁ + L₂ + 2 * ε) * (n : ℝ)) =
        (Real.exp ((L₂ - ε) * (n : ℝ))) ^ θ₂ := by
      rw [← Real.exp_mul]; congr 1
      dsimp [θ₂]; field_simp [hL2_sub_pos.ne']
    rw [h1']
    exact Real.rpow_le_rpow (Real.exp_pos _).le hn_upper (by positivity)
  have hlow_approx : C / (v : ℝ) ^ p ≤ |(a n : ℝ) + (b n : ℝ) * α| / |(b n : ℝ)| := by
    have hnum_lo : Real.exp (-(L₁ + L₂ + 2 * ε) * (n : ℝ)) ≤
        |(a n : ℝ) + (b n : ℝ) * α| / |(b n : ℝ)| := by
      rw [le_div_iff₀ (abs_pos.mpr hb_r_ne)]
      calc Real.exp (-(L₁ + L₂ + 2 * ε) * (n : ℝ)) * |(b n : ℝ)|
          ≤ Real.exp (-(L₁ + L₂ + 2 * ε) * (n : ℝ)) * Real.exp ((L₁ + ε) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hb_hi (Real.exp_pos _).le
        _ = Real.exp (-(L₂ + ε) * (n : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ |(a n : ℝ) + (b n : ℝ) * α| := he_lo
    have hK₂_in : C / (v : ℝ) ^ p < ((4 * (v : ℝ) * Real.exp (L₂ - ε)) ^ θ₂)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) (by positivity)]
      calc (4 * (v : ℝ) * Real.exp (L₂ - ε)) ^ θ₂
          = (K₂ / C) * (v : ℝ) ^ θ₂ := by
            dsimp [K₂]
            rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
              Real.mul_rpow (by norm_num) hv_rpos.le,
              Real.mul_rpow (by norm_num) (Real.exp_pos _).le]
            field_simp [hC_pos.ne']
        _ < ((v : ℝ) ^ (p - θ₂) / C) * (v : ℝ) ^ θ₂ :=
            mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right hC_pos).mpr hv_K₂)
              (Real.rpow_pos_of_pos hv_rpos _)
        _ = (v : ℝ) ^ p / C := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hv_rpos, sub_add_cancel]
        _ = (C / (v : ℝ) ^ p)⁻¹ := by rw [inv_div]
    exact (hK₂_in.trans_le (by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hpow_θ₂)).le.trans hnum_lo
  linarith [hratio_eq ▸ huv_lt]

/-- **Exact main theorem** (`main.tex`, lines 385--392): the irrationality exponent of
$\arctan(1/2)$ satisfies
$\mu(\arctan(1/2)) \le 1 + L_1 / L_2 = 8.58516631\dots$. -/
theorem irrationalityMeasure_arctan_half_le_exact :
    TauCeti.irrationalityExponent (Real.arctan (1 / 2)) ≤
      ENNReal.ofReal (1 + approxDenomExponent / approxErrorExponent) :=
  irrationalityExponent_le_of_linear_forms approxDenomExponent_pos approxErrorExponent_pos
    scaledApproxConstA scaledApproxCoeffB
    tendsto_log_abs_scaledApproxCoeffB_div tendsto_log_abs_scaledLinearForm_div

/-- **Main theorem** (`main.tex`, lines 15 and 385--392): the irrationality exponent of
$\arctan(1/2)$ is at most $8.585167$ (and in fact strictly below $8.5851667$ via
`irrationalityExponent_bound_enclosure`). -/
theorem irrationalityMeasure_arctan_half_le :
    TauCeti.irrationalityExponent (Real.arctan (1 / 2)) ≤ ENNReal.ofReal (8585167 / 1000000) :=
  irrationalityMeasure_arctan_half_le_exact.trans
    (ENNReal.ofReal_le_ofReal (irrationalityExponent_bound_enclosure.2.le.trans (by norm_num)))

end Papers.arxiv_2608_19782
