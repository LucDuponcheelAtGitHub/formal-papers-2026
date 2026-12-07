module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_19552.MacMahonMellin

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy Integral, Unconditional Growth, and Saddle-Point Asymptotics of MacMahon Powers

Formalizes the second half of Appendix D (`\label{ap-McMahon}`, `DTgrowthpap_v1.tex:3708–3768`) of
`arXiv:2605.19552v3` (*Large Order Enumerative Geometry, Black Holes and Black Rings*):

1. **Cauchy Fourier Coefficient Integral (`\eqref{3711}`)**:
   - `macMahonCircleSeries`, `macMahonCircleSeries_ofReal`,
     `macMahonPowerCoeff_eq_cauchy_integral`, and `cauchy_orientation_sign_at_zero`.
2. **Unconditional Asymptotics for `χ ≥ 1` under Standard Lean Axioms**:
   - Global upper bound `log ω_χ(n) ≤ 3 (χ ζ(3) n² / 4)^{1/3}` (`log_macMahonPowerCoeff_le`).
   - Exact logarithmic asymptotic `(log ω_χ(n)) / n^{2/3} → 3 (χ ζ(3) / 4)^{1/3}` as `n → ∞`
     (`log_macMahonPowerCoeff_div_rpow_tendsto`).
3. **Saddle-Point Gaussian Integrals, Erratum 5 (`\eqref{assMcMpos}`), and `\eqref{assMcMneg}`**:
   - `erratum_macMahonPosAsymp_factor_two`: single real saddle at
     `t_* = (2 χ ζ(3) / n)^{1/3}` yields
     prefactor `1 / √(12π χ)` (`macMahonPosAsympRepaired`, matching Wright 1931 and
     Meinardus 1954),
     half of `macMahonPosAsympPrinted` (`2 / √(12π χ)` in `\eqref{assMcMpos}`).
   - `macMahonNeg_two_saddles_eq`: conjugate saddle pair `t_± = (2 |χ| ζ(3) / n)^{1/3} e^{± iπ/3}`
     for `χ < 0` yields `macMahonNegAsymp` (`\eqref{assMcMneg}`).

## Source correspondence

- `DTgrowthpap_v1.tex` (`arXiv:2605.19552v3`), Appendix D: `\eqref{3711}`–`\eqref{assMcMneg}`.
-/

public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter MeasureTheory Set
open scoped PowerSeries Real Topology

section CauchyIntegral

/-- Complex analytic power of the MacMahon function
`M(e^{-z})^χ = ∑_{n = 0}^∞ ω_χ(n) e^{-n z}` on the right half-plane `Re z > 0`. -/
@[expose] noncomputable def macMahonCircleSeries (chi : ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (macMahonPowerCoeff chi n : ℂ) * Complex.exp (-(n : ℂ) * z)

/-- On `(0, ∞)`, `macMahonCircleSeries χ (t : ℂ)` agrees with `exp(-χ f(t))`. -/
theorem macMahonCircleSeries_ofReal (chi : ℤ) {t : ℝ} (ht : 0 < t) :
    macMahonCircleSeries chi (t : ℂ) = (Real.exp (-(chi : ℝ) * macMahonLogF t) : ℂ) := by
  rw [macMahonCircleSeries]
  have h := Complex.hasSum_ofReal.mpr (hasSum_macMahonPowerCoeff_mul_exp chi ht).1
  rw [← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  push_cast; rfl

/-- **Cauchy Fourier integral for `ω_χ(n)` (`\eqref{3711}`, `DTgrowthpap_v1.tex:3711`)**:
for every `χ ∈ ℤ`, `n ∈ ℕ`, and `ε > 0`,
`ω_χ(n) = (2π)⁻¹ ∫_{-π}^π M(e^{-ε - iθ})^χ e^{n (ε + iθ)} dθ`. -/
theorem macMahonPowerCoeff_eq_cauchy_integral (chi : ℤ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (macMahonPowerCoeff chi n : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in (-Real.pi)..Real.pi,
          macMahonCircleSeries chi ((ε : ℂ) + (θ : ℂ) * Complex.I) *
            Complex.exp ((n : ℂ) * ((ε : ℂ) + (θ : ℂ) * Complex.I)) := by
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  let H : ℕ → ℝ → ℂ := fun m θ ↦
    (macMahonPowerCoeff chi m : ℂ) *
      Complex.exp (-((m : ℂ) * ((ε : ℂ) + (θ : ℂ) * Complex.I))) *
      Complex.exp ((n : ℂ) * ((ε : ℂ) + (θ : ℂ) * Complex.I))
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hH_norm : ∀ m θ, ‖H m θ‖ =
      |(macMahonPowerCoeff chi m : ℝ) * Real.exp (-(m : ℝ) * ε)| * Real.exp ((n : ℝ) * ε) :=
    fun m θ ↦ by
      dsimp [H]
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_exp, Complex.norm_exp, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hre1 : (-((m : ℂ) * ((ε : ℂ) + (θ : ℂ) * Complex.I))).re = -(m : ℝ) * ε := by
        simp [Complex.mul_re]
      have hre2 : ((n : ℂ) * ((ε : ℂ) + (θ : ℂ) * Complex.I)).re = (n : ℝ) * ε := by
        simp [Complex.mul_re]
      rw [hre1, hre2]
  have hH_int : ∀ m : ℕ, Integrable (H m) μ := fun m ↦
    (by fun_prop : Continuous (H m)).integrableOn_Ioc
  have hH_sum_norm : Summable fun m : ℕ ↦ ∫ θ, ‖H m θ‖ ∂μ := by
    have heq : ∀ m : ℕ, (∫ θ, ‖H m θ‖ ∂μ) =
        (2 * Real.pi * Real.exp ((n : ℝ) * ε)) *
          |(macMahonPowerCoeff chi m : ℝ) * Real.exp (-(m : ℝ) * ε)| := fun m ↦ by
      dsimp [μ]
      simp_rw [hH_norm m]
      rw [← intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_const, smul_eq_mul]
      ring
    simp_rw [heq]
    exact (hasSum_macMahonPowerCoeff_mul_exp chi hε).2.mul_left _
  have htsum_mul : ∀ θ : ℝ,
      macMahonCircleSeries chi ((ε : ℂ) + (θ : ℂ) * Complex.I) *
        Complex.exp ((n : ℂ) * ((ε : ℂ) + (θ : ℂ) * Complex.I)) = ∑' m : ℕ, H m θ := fun θ ↦ by
    rw [macMahonCircleSeries, ← tsum_mul_right]
    exact tsum_congr fun m ↦ by dsimp [H]; rw [neg_mul]
  rw [intervalIntegral.integral_of_le hpi_le]
  simp_rw [htsum_mul]
  change (macMahonPowerCoeff chi n : ℂ) = (1 / (2 * (Real.pi : ℂ))) * ∫ θ, (∑' m : ℕ, H m θ) ∂μ
  rw [← integral_tsum_of_summable_integral_norm hH_int hH_sum_norm]
  have hterm : ∀ m : ℕ, (∫ θ, H m θ ∂μ) =
      if m = n then 2 * (Real.pi : ℂ) * (macMahonPowerCoeff chi n : ℂ) else 0 := fun m ↦ by
    dsimp [μ]
    rw [← intervalIntegral.integral_of_le hpi_le]
    have hH_simp : ∀ θ : ℝ, H m θ =
        ((macMahonPowerCoeff chi m : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * (ε : ℂ))) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := fun θ ↦ by
      dsimp [H]
      rw [mul_assoc, ← Complex.exp_add, mul_assoc (macMahonPowerCoeff chi m : ℂ),
        ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hH_simp]
    split_ifs with hmn
    · subst hmn
      simp only [sub_self, zero_mul, Int.cast_zero, Complex.exp_zero, mul_one,
        intervalIntegral.integral_const, Complex.real_smul]
      push_cast; ring
    · set k : ℤ := (n : ℤ) - (m : ℤ)
      have hk0 : (k : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
      have hint0 : ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
        let F : ℝ → ℂ := fun θ ↦
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) / ((k : ℂ) * Complex.I)
        have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
            HasDerivAt F (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
          have hd : HasDerivAt (fun x : ℝ ↦ (k : ℂ) * (x : ℂ) * Complex.I)
              ((k : ℂ) * Complex.I) θ := by
            have h0 := (((hasDerivAt_id θ).ofReal_comp).const_mul (k : ℂ)).mul_const Complex.I
            exact h0.congr_deriv (by simp)
          exact ((Complex.hasDerivAt_exp _).comp θ hd).div_const ((k : ℂ) * Complex.I)
            |>.congr_deriv (mul_div_cancel_right₀ _ hk0)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun θ : ℝ ↦
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).intervalIntegrable _ _)]
        dsimp [F]
        have hp1 : Complex.exp ((k : ℂ) * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) ^ k := by
          rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
        have hp2 : Complex.exp ((k : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) = (-1 : ℂ) ^ k := by
          rw [Complex.ofReal_neg, show (k : ℂ) * -(Real.pi : ℂ) * Complex.I =
            (k : ℂ) * -((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_int_mul, Complex.exp_neg,
            Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [hp1, hp2, sub_self]
      rw [intervalIntegral.integral_const_mul, hint0, mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq]
  have h2pi : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [h2pi]

/-- **Contour orientation sign check at `(χ, n) = (0, 0)` (`\eqref{3711}`,
`DTgrowthpap_v1.tex:3711`)**: parametrizing `t = ε + iθ` (`dt = i dθ`) on `θ ∈ [-π, π]`,
`+(2πi)⁻¹ ∫_{-π}^π i dθ = +1 = ω_0(0)`, whereas `-(2πi)⁻¹ ∫_{-π}^π i dθ = -1 ≠ ω_0(0)` because
`q = e^{-t}` reverses circle orientation in addition to `dq = -e^{-t} dt`. -/
theorem cauchy_orientation_sign_at_zero :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ _θ in (-Real.pi)..Real.pi, Complex.I) =
      (macMahonPowerCoeff 0 0 : ℂ) ∧
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ _θ in (-Real.pi)..Real.pi, Complex.I) ≠
      (macMahonPowerCoeff 0 0 : ℂ) := by
  have h2pi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint : (∫ _θ in (-Real.pi)..Real.pi, Complex.I) = 2 * (Real.pi : ℂ) * Complex.I := by
    rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  rw [hint, macMahonPowerCoeff_zero, Int.cast_one]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  refine ⟨by field_simp [h2pi, hI], ?_⟩
  have hlhs : -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (2 * (Real.pi : ℂ) * Complex.I) = -1 := by
    field_simp [h2pi, hI]
  rw [hlhs]
  norm_num

end CauchyIntegral

/-! ### 4. Unconditional Leading Asymptotics of `ω_χ(n)` for `χ ≥ 1` -/

section UnconditionalPosAsymptotics

private lemma cube_rpow_identities {c z nr : ℝ} (hc : 0 < c) (hz : 0 < z) (hnr : 0 < nr) :
    let t := (2 * c * z / nr) ^ (1 / 3 : ℝ)
    let K := (c * z / 4) ^ (1 / 3 : ℝ) * nr ^ (2 / 3 : ℝ)
    0 < t ∧ 0 < K ∧ c * z / t ^ 2 = K ∧ nr * t = 2 * K ∧
      3 * K = 3 * (c * z * nr ^ 2 / 4) ^ (1 / 3 : ℝ) := by
  intro t K
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hK_pos : 0 < K :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hnr _)
  have ht_cube : t ^ 3 = 2 * c * z / nr := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * c * z / nr)]
    norm_num
  have hK_cube : K ^ 3 = (c * z / 4) * nr ^ 2 := by
    dsimp [K]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : 0 ≤ c * z / 4), ← Real.rpow_mul hnr.le]
    norm_num
  have hid1 : c * z / t ^ 2 = K := by
    refine (pow_left_inj₀ (by positivity) hK_pos.le (by decide : 3 ≠ 0)).mp ?_
    rw [div_pow, ← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, ht_cube, hK_cube]
    field_simp [hc.ne', hz.ne', hnr.ne']; ring
  have hid2 : nr * t = 2 * K := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp ?_
    rw [mul_pow, mul_pow, ht_cube, hK_cube]
    field_simp [hnr.ne']; ring
  have hid3 : 3 * K = 3 * (c * z * nr ^ 2 / 4) ^ (1 / 3 : ℝ) := by
    congr 1
    refine (pow_left_inj₀ hK_pos.le (Real.rpow_nonneg (by positivity) _) (by decide : 3 ≠ 0)).mp ?_
    rw [hK_cube, ← Real.rpow_natCast ((c * z * nr ^ 2 / 4) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity : 0 ≤ c * z * nr ^ 2 / 4)]
    norm_num; ring
  exact ⟨ht_pos, hK_pos, hid1, hid2, hid3⟩

/-- **Global non-asymptotic upper bound on `log ω_χ(n)`** (`1 ≤ χ`, `1 ≤ n`):
`log ω_χ(n) ≤ 3 (χ ζ(3) n² / 4)^{1/3}`. -/
theorem log_macMahonPowerCoeff_le {chi : ℤ} (hchi : 1 ≤ chi) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (macMahonPowerCoeff chi n : ℝ) ≤
      3 * ((chi : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) := by
  have hc_pos : 0 < (chi : ℝ) := by exact_mod_cast hchi
  have hnr_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨ht_pos, _, hid1, hid2, hid3⟩ := cube_rpow_identities hc_pos aperyZeta3_pos hnr_pos
  set t : ℝ := (2 * (chi : ℝ) * aperyZeta3 / (n : ℝ)) ^ (1 / 3 : ℝ)
  have hhs := (hasSum_macMahonPowerCoeff_mul_exp chi ht_pos).1
  have hnn : ∀ m : ℕ, 0 ≤ (macMahonPowerCoeff chi m : ℝ) * Real.exp (-(m : ℝ) * t) := fun m ↦
    mul_nonneg (by exact_mod_cast (abs_macMahonPowerCoeff_le_natAbs chi m).1 (by omega))
      (Real.exp_pos _).le
  have hterm_le : (macMahonPowerCoeff chi n : ℝ) * Real.exp (-(n : ℝ) * t) ≤
      Real.exp (-(chi : ℝ) * macMahonLogF t) := by
    rw [← hhs.tsum_eq]
    exact hhs.summable.le_tsum n fun m _ ↦ hnn m
  have hexp_le : Real.exp (-(chi : ℝ) * macMahonLogF t) ≤
      Real.exp ((chi : ℝ) * (aperyZeta3 / t ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hub := neg_macMahonLogF_le_aperyZeta3_div_sq ht_pos
    have := mul_le_mul_of_nonneg_left hub hc_pos.le
    linarith
  have hom_pos : 0 < (macMahonPowerCoeff chi n : ℝ) := by
    exact_mod_cast (macMahonPowerCoeff_mono_and_one_le hchi).2 n
  have hom_le : (macMahonPowerCoeff chi n : ℝ) ≤
      Real.exp ((chi : ℝ) * aperyZeta3 / t ^ 2 + (n : ℝ) * t) := by
    have hmul := mul_le_mul_of_nonneg_right (hterm_le.trans hexp_le) (Real.exp_pos ((n : ℝ) * t)).le
    rwa [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one,
      ← Real.exp_add, ← mul_div_assoc] at hmul
  have hlog := Real.log_le_log hom_pos hom_le
  rw [Real.log_exp] at hlog
  linarith [hid1, hid2, hid3]

private lemma tendsto_linear_floor_mul_exp_neg_rpow {ε a : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (ha : 0 < a) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    Tendsto (fun N : ℕ ↦
        (c₁ * (Nat.floor ((1 + 2 * ε) * (N : ℝ)) : ℝ) + c₂) *
          Real.exp (-a * (N : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0) := by
  have hsq_exp : ∀ k : ℕ, Tendsto (fun N : ℕ ↦
      ((N : ℝ) ^ (2 / 3 : ℝ)) ^ k * Real.exp (-a * (N : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0) := fun k ↦ by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have hscale : Tendsto (fun N : ℕ ↦ a * (N : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop ha
    have hcomp := (h0.comp hscale).const_mul (a ^ (-(k : ℤ)))
    rw [mul_zero] at hcomp
    refine hcomp.congr' (Eventually.of_forall fun N ↦ ?_)
    dsimp only [Function.comp_def]
    rw [mul_pow, zpow_neg, zpow_natCast, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero k ha.ne'), one_mul, neg_mul]
  have hdom := ((hsq_exp 2).const_mul (2 * c₁)).add ((hsq_exp 0).const_mul c₂)
  rw [mul_zero, mul_zero, add_zero] at hdom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM_le : (Nat.floor ((1 + 2 * ε) * (N : ℝ)) : ℝ) ≤ 2 * (N : ℝ) := by
    have hf := Nat.floor_le (by positivity : 0 ≤ (1 + 2 * ε) * (N : ℝ))
    exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hN_le_sq : (N : ℝ) ≤ ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) ≤ 2 / 3 * 2)
  have hlin : c₁ * (Nat.floor ((1 + 2 * ε) * (N : ℝ)) : ℝ) + c₂ ≤
      (2 * c₁) * ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 + c₂ * 1 := by
    have h1 := mul_le_mul_of_nonneg_left
      (hM_le.trans (mul_le_mul_of_nonneg_left hN_le_sq zero_le_two)) hc₁
    have h1_eq : c₁ * (2 * ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2) =
        (2 * c₁) * ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by ring
    linarith
  simpa [pow_zero, add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le

private lemma log_macMahonPowerCoeff_window_lower {chi : ℤ} (hchi : 1 ≤ chi)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    let K : ℕ → ℝ := fun N ↦ ((chi : ℝ) * aperyZeta3 / 4) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)
    let M : ℕ → ℕ := fun N ↦ Nat.floor ((1 + 2 * ε) * (N : ℝ))
    ∀ᶠ N : ℕ in atTop,
      (1 - 2 * ε ^ 3 + 2 * (1 - ε) ^ 3) * K N ≤
        Real.log (macMahonPowerCoeff chi (M N) : ℝ) := by
  intro K M
  have hc_pos : 0 < (chi : ℝ) := by exact_mod_cast hchi
  set A₀ : ℝ := ((chi : ℝ) * aperyZeta3 / 4) ^ (1 / 3 : ℝ)
  have hA₀_pos : 0 < A₀ := Real.rpow_pos_of_pos (div_pos (mul_pos hc_pos aperyZeta3_pos)
    (by norm_num)) _
  let t : ℕ → ℝ := fun N ↦ (2 * (chi : ℝ) * aperyZeta3 / (N : ℝ)) ^ (1 / 3 : ℝ)
  have ht_lim : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun N : ℕ ↦ 2 * (chi : ℝ) * aperyZeta3 / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hc := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp h0
      rw [Real.zero_rpow (by norm_num)] at hc
      exact hc.congr fun _ ↦ rfl
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      have hz_pos := aperyZeta3_pos
      exact mem_Ioi.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hf_ratio : Tendsto (fun N : ℕ ↦ (-macMahonLogF (t N)) / (aperyZeta3 / (t N) ^ 2))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact (div_pos aperyZeta3_pos (sq_pos_of_pos hu)).ne')).mp
      neg_macMahonLogF_isEquivalent_nhdsGT_zero |>.comp ht_lim
  have hf_low : ∀ᶠ N : ℕ in atTop, (1 - ε ^ 3) * K N ≤ -(chi : ℝ) * macMahonLogF (t N) := by
    have hlt1 : 1 - ε ^ 3 < 1 := by nlinarith [pow_pos hε0 3]
    filter_upwards [eventually_ge_atTop (1 : ℕ), hf_ratio.eventually (Ioi_mem_nhds hlt1)]
      with N hN hrat
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    obtain ⟨ht_pos, _, hid1, _, _⟩ := cube_rpow_identities hc_pos aperyZeta3_pos hN_pos
    have hden_pos : 0 < aperyZeta3 / (t N) ^ 2 := div_pos aperyZeta3_pos (sq_pos_of_pos ht_pos)
    have h1 := (lt_div_iff₀ hden_pos).mp hrat
    have h2 := mul_le_mul_of_nonneg_left h1.le hc_pos.le
    calc (1 - ε ^ 3) * K N
        = (1 - ε ^ 3) * ((chi : ℝ) * (aperyZeta3 / (t N) ^ 2)) := by
            rw [← mul_div_assoc, hid1]
      _ ≤ -(chi : ℝ) * macMahonLogF (t N) := by linarith
  have hdec1 : Tendsto (fun N : ℕ ↦
      ((M N : ℝ) + 2) * Real.exp (-(ε ^ 2 - ε ^ 3) * K N)) atTop (𝓝 0) := by
    have ha : 0 < (ε ^ 2 - ε ^ 3) * A₀ :=
      mul_pos (by have := mul_pos (sq_pos_of_pos hε0) (by linarith : 0 < 1 - ε); linarith) hA₀_pos
    refine (tendsto_linear_floor_mul_exp_neg_rpow hε0 hε1 ha zero_le_one zero_le_two).congr
      fun N ↦ ?_
    have hK_eq : K N = A₀ * (N : ℝ) ^ (2 / 3 : ℝ) := rfl
    dsimp only [M]; rw [one_mul, hK_eq]; congr 2; ring
  have hdec2 : Tendsto (fun N : ℕ ↦
      (2 * ((M N : ℝ) + 1)) * Real.exp (-(ε ^ 3) * K N)) atTop (𝓝 0) := by
    have ha : 0 < ε ^ 3 * A₀ := mul_pos (pow_pos hε0 3) hA₀_pos
    refine (tendsto_linear_floor_mul_exp_neg_rpow hε0 hε1 ha zero_le_two zero_le_two).congr
      fun N ↦ ?_
    have hK_eq : K N = A₀ * (N : ℝ) ^ (2 / 3 : ℝ) := rfl
    dsimp only [M]; rw [hK_eq]
    rw [show 2 * (Nat.floor ((1 + 2 * ε) * (N : ℝ)) : ℝ) + 2 =
        2 * ((Nat.floor ((1 + 2 * ε) * (N : ℝ)) : ℝ) + 1) by ring,
      show -(ε ^ 3 * A₀) * (N : ℝ) ^ (2 / 3 : ℝ) = -(ε ^ 3) * (A₀ * (N : ℝ) ^ (2 / 3 : ℝ)) by
        ring]
  filter_upwards [eventually_ge_atTop (1 : ℕ), hf_low,
    hdec1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hdec2.eventually (Iio_mem_nhds zero_lt_one)] with N hN hfl hsmall1 hsmall2
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨ht_pos0, hK_pos, hid10, hid20, _⟩ := cube_rpow_identities hc_pos aperyZeta3_pos hN_pos
  have ht_pos : 0 < t N := ht_pos0
  have hid1 : (chi : ℝ) * aperyZeta3 / (t N) ^ 2 = K N := hid10
  have hid2 : (N : ℝ) * t N = 2 * K N := hid20
  have hhs := (hasSum_macMahonPowerCoeff_mul_exp chi ht_pos).1
  have hsplit := (hhs.summable.sum_add_tsum_nat_add (M N + 1)).symm
  rw [hhs.tsum_eq] at hsplit
  -- Right tail `m ≥ M N + 1`
  have hrt : (∑' k : ℕ, (macMahonPowerCoeff chi (k + (M N + 1)) : ℝ) *
        Real.exp (-((k + (M N + 1) : ℕ) : ℝ) * t N)) ≤
      Real.exp ((1 - ε ^ 2) * K N) := by
    set s : ℝ := (1 - ε / 2) * t N
    have hs_pos : 0 < s := mul_pos (by linarith) ht_pos
    have hhs_s := (hasSum_macMahonPowerCoeff_mul_exp chi hs_pos).1
    have hMN_gt : (1 + 2 * ε) * (N : ℝ) < ((M N + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hterm_s : ∀ k : ℕ,
        (macMahonPowerCoeff chi (k + (M N + 1)) : ℝ) *
          Real.exp (-((k + (M N + 1) : ℕ) : ℝ) * t N) ≤
        Real.exp (-(ε + 2 * ε ^ 2) * K N) *
          ((macMahonPowerCoeff chi (k + (M N + 1)) : ℝ) *
            Real.exp (-((k + (M N + 1) : ℕ) : ℝ) * s)) := fun k ↦ by
      have hom_nn : 0 ≤ (macMahonPowerCoeff chi (k + (M N + 1)) : ℝ) := by
        exact_mod_cast (abs_macMahonPowerCoeff_le_natAbs chi _).1 (by omega)
      rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hom_nn
      have hge : (1 + 2 * ε) * (N : ℝ) ≤ ((k + (M N + 1) : ℕ) : ℝ) := by
        have : ((M N + 1 : ℕ) : ℝ) ≤ ((k + (M N + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_left _ _
        linarith
      have hdiff : t N - s = (ε / 2) * t N := by dsimp [s]; ring
      have hprod_ge : (1 + 2 * ε) * (N : ℝ) * ((ε / 2) * t N) ≤
          ((k + (M N + 1) : ℕ) : ℝ) * (t N - s) := by
        rw [hdiff]; exact mul_le_mul_of_nonneg_right hge (by positivity)
      have hlhs_eq : (1 + 2 * ε) * (N : ℝ) * ((ε / 2) * t N) = (ε + 2 * ε ^ 2) * K N := by
        calc (1 + 2 * ε) * (N : ℝ) * ((ε / 2) * t N)
            = (1 + 2 * ε) * (ε / 2) * ((N : ℝ) * t N) := by ring
          _ = (ε + 2 * ε ^ 2) * K N := by rw [hid2]; ring
      linarith
    have hshift_sum : Summable fun k : ℕ ↦
        (macMahonPowerCoeff chi (k + (M N + 1)) : ℝ) *
          Real.exp (-((k + (M N + 1) : ℕ) : ℝ) * s) :=
      (summable_nat_add_iff (M N + 1)).mpr hhs_s.summable
    have hshift_le : (∑' k : ℕ, (macMahonPowerCoeff chi (k + (M N + 1)) : ℝ) *
          Real.exp (-((k + (M N + 1) : ℕ) : ℝ) * s)) ≤
        Real.exp (-(chi : ℝ) * macMahonLogF s) := by
      have hsp := hhs_s.summable.sum_add_tsum_nat_add (M N + 1)
      rw [hhs_s.tsum_eq] at hsp
      have hfin_nn : 0 ≤ ∑ i ∈ Finset.range (M N + 1),
          (macMahonPowerCoeff chi i : ℝ) * Real.exp (-(i : ℝ) * s) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg
          (by exact_mod_cast (abs_macMahonPowerCoeff_le_natAbs chi i).1 (by omega))
          (Real.exp_pos _).le
      linarith
    have hs_ub : -(chi : ℝ) * macMahonLogF s ≤ (1 / (1 - ε / 2) ^ 2) * K N := by
      have hub := mul_le_mul_of_nonneg_left (neg_macMahonLogF_le_aperyZeta3_div_sq hs_pos) hc_pos.le
      have heq_s : (chi : ℝ) * (aperyZeta3 / s ^ 2) = (1 / (1 - ε / 2) ^ 2) * K N := by
        dsimp only [s]; rw [mul_pow, ← hid1]; field_simp [(by linarith : 1 - ε / 2 ≠ 0), ht_pos.ne']
      linarith
    have halg : 1 / (1 - ε / 2) ^ 2 ≤ 1 + ε + ε ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
      have hid : (1 + ε + ε ^ 2) * (1 - ε / 2) ^ 2 - 1 =
          (ε ^ 2 / 4) * ((1 - 3 * ε) + ε ^ 2) := by ring
      have hnn : 0 ≤ (ε ^ 2 / 4) * ((1 - 3 * ε) + ε ^ 2) :=
        mul_nonneg (by positivity) (by linarith [sq_nonneg ε])
      linarith
    calc ∑' k : ℕ, (macMahonPowerCoeff chi (k + (M N + 1)) : ℝ) *
            Real.exp (-((k + (M N + 1) : ℕ) : ℝ) * t N)
        ≤ ∑' k : ℕ, Real.exp (-(ε + 2 * ε ^ 2) * K N) *
            ((macMahonPowerCoeff chi (k + (M N + 1)) : ℝ) *
              Real.exp (-((k + (M N + 1) : ℕ) : ℝ) * s)) :=
          ((summable_nat_add_iff (M N + 1)).mpr hhs.summable).tsum_le_tsum hterm_s
            (hshift_sum.mul_left _)
      _ = Real.exp (-(ε + 2 * ε ^ 2) * K N) *
            ∑' k : ℕ, (macMahonPowerCoeff chi (k + (M N + 1)) : ℝ) *
              Real.exp (-((k + (M N + 1) : ℕ) : ℝ) * s) := tsum_mul_left
      _ ≤ Real.exp (-(ε + 2 * ε ^ 2) * K N) * Real.exp ((1 / (1 - ε / 2) ^ 2) * K N) :=
          mul_le_mul_of_nonneg_left (hshift_le.trans (Real.exp_le_exp.mpr hs_ub))
            (Real.exp_pos _).le
      _ ≤ Real.exp ((1 - ε ^ 2) * K N) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hmul_k := mul_le_mul_of_nonneg_right halg hK_pos.le
          linarith
  -- Left tail `m < (1 - ε)^3 N`
  let P_left : ℕ → Prop := fun m ↦ (m : ℝ) < (1 - ε) ^ 3 * (N : ℝ)
  have hlt_term : ∀ m ∈ (Finset.range (M N + 1)).filter P_left,
      (macMahonPowerCoeff chi m : ℝ) * Real.exp (-(m : ℝ) * t N) ≤
        Real.exp ((1 - ε ^ 2) * K N) := fun m hm ↦ by
    have hm_lt : (m : ℝ) < (1 - ε) ^ 3 * (N : ℝ) := (Finset.mem_filter.mp hm).2
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [macMahonPowerCoeff_zero, Int.cast_one, Nat.cast_zero, neg_zero, zero_mul,
        Real.exp_zero, one_mul]
      have hε2 : ε ^ 2 ≤ 1 := by
        simpa using sq_le_sq' (by linarith : -1 ≤ ε) (by linarith : ε ≤ 1)
      exact Real.one_le_exp (mul_nonneg (by linarith) hK_pos.le)
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hub_m := log_macMahonPowerCoeff_le hchi hm1
      set x : ℝ := ((m : ℝ) / (N : ℝ)) ^ (1 / 3 : ℝ)
      have hx_nn : 0 ≤ x := Real.rpow_nonneg (by positivity) _
      have hx3 : x ^ 3 = (m : ℝ) / (N : ℝ) := by
        dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hx_lt : x < 1 - ε := by
        by_contra hge; push Not at hge
        have hpow : (1 - ε) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) hge 3
        rw [hx3, le_div_iff₀ hN_pos] at hpow; linarith
      have hub_x : 3 * ((chi : ℝ) * aperyZeta3 * (m : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) =
          3 * K N * x ^ 2 := by
        have hz_pos := aperyZeta3_pos
        have hpos1 : 0 ≤ 3 * ((chi : ℝ) * aperyZeta3 * (m : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) := by
          positivity
        have hpos2 : 0 ≤ 3 * K N * x ^ 2 := by positivity
        refine (pow_left_inj₀ hpos1 hpos2 (by decide : 3 ≠ 0)).mp ?_
        have hK3 : (K N) ^ 3 = ((chi : ℝ) * aperyZeta3 / 4) * (N : ℝ) ^ 2 := by
          dsimp [K, A₀]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul hN_pos.le]
          norm_num
        rw [mul_pow, mul_pow, mul_pow,
          ← Real.rpow_natCast (((chi : ℝ) * aperyZeta3 * (m : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul (by positivity : 0 ≤ (chi : ℝ) * aperyZeta3 * (m : ℝ) ^ 2 / 4),
          ← pow_mul x 2 3, show 2 * 3 = 3 * 2 by decide, pow_mul x 3 2, hx3, hK3]
        norm_num; field_simp [hN_pos.ne']
      have hmt_x : (m : ℝ) * t N = 2 * K N * x ^ 3 := by
        rw [hx3]
        calc (m : ℝ) * t N = ((m : ℝ) / (N : ℝ)) * ((N : ℝ) * t N) := by
              field_simp [hN_pos.ne']
          _ = 2 * K N * ((m : ℝ) / (N : ℝ)) := by rw [hid2]; ring
      have hom_pos : 0 < (macMahonPowerCoeff chi m : ℝ) := by
        exact_mod_cast (macMahonPowerCoeff_mono_and_one_le hchi).2 m
      rw [← Real.exp_log hom_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hpoly : 3 * x ^ 2 - 2 * x ^ 3 ≤ 1 - ε ^ 2 := by
        have hid_p : 3 * x ^ 2 - 2 * x ^ 3 = 1 - (1 - x) ^ 2 * (2 * x + 1) := by ring
        have hsq : ε ^ 2 ≤ (1 - x) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        have h2x : (1 - x) ^ 2 * 1 ≤ (1 - x) ^ 2 * (2 * x + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        rw [mul_one] at h2x
        linarith [hid_p, hsq.trans h2x]
      calc Real.log (macMahonPowerCoeff chi m : ℝ) + -(m : ℝ) * t N
          ≤ 3 * K N * x ^ 2 - 2 * K N * x ^ 3 := by linarith [hub_m, hub_x, hmt_x]
        _ = (3 * x ^ 2 - 2 * x ^ 3) * K N := by ring
        _ ≤ (1 - ε ^ 2) * K N := mul_le_mul_of_nonneg_right hpoly hK_pos.le
  have hlt_sum : (∑ m ∈ (Finset.range (M N + 1)).filter P_left,
        (macMahonPowerCoeff chi m : ℝ) * Real.exp (-(m : ℝ) * t N)) ≤
      ((M N : ℝ) + 1) * Real.exp ((1 - ε ^ 2) * K N) := by
    calc _ ≤ ∑ _m ∈ (Finset.range (M N + 1)).filter P_left, Real.exp ((1 - ε ^ 2) * K N) :=
          Finset.sum_le_sum hlt_term
      _ = (((Finset.range (M N + 1)).filter P_left).card : ℝ) *
            Real.exp ((1 - ε ^ 2) * K N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M N : ℝ) + 1) * Real.exp ((1 - ε ^ 2) * K N) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hcard : ((Finset.range (M N + 1)).filter P_left).card ≤ M N + 1 :=
            (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
          exact_mod_cast hcard
  -- Middle window `(1 - ε)^3 N ≤ m ≤ M N`
  have hf_split := Finset.sum_filter_add_sum_filter_not (Finset.range (M N + 1)) P_left
    (fun m ↦ (macMahonPowerCoeff chi m : ℝ) * Real.exp (-(m : ℝ) * t N))
  have htails_le : ((M N : ℝ) + 2) * Real.exp ((1 - ε ^ 2) * K N) ≤
      (1 / 2 : ℝ) * Real.exp ((1 - ε ^ 3) * K N) := by
    have hmul := mul_lt_mul_of_pos_right hsmall1 (Real.exp_pos ((1 - ε ^ 3) * K N))
    rw [mul_assoc, ← Real.exp_add,
      show -(ε ^ 2 - ε ^ 3) * K N + (1 - ε ^ 3) * K N = (1 - ε ^ 2) * K N by ring] at hmul
    exact hmul.le
  have hmid_ge : (1 / 2 : ℝ) * Real.exp ((1 - ε ^ 3) * K N) ≤
      ∑ m ∈ (Finset.range (M N + 1)).filter (fun m ↦ ¬P_left m),
        (macMahonPowerCoeff chi m : ℝ) * Real.exp (-(m : ℝ) * t N) := by
    have htot : Real.exp ((1 - ε ^ 3) * K N) ≤ Real.exp (-(chi : ℝ) * macMahonLogF (t N)) :=
      Real.exp_le_exp.mpr hfl
    have hsum_tails : ((M N : ℝ) + 1) * Real.exp ((1 - ε ^ 2) * K N) +
        Real.exp ((1 - ε ^ 2) * K N) =
        ((M N : ℝ) + 2) * Real.exp ((1 - ε ^ 2) * K N) := by ring
    linarith [hsplit, hf_split, hlt_sum, hrt, hsum_tails, htails_le]
  have hmid_le : (∑ m ∈ (Finset.range (M N + 1)).filter (fun m ↦ ¬P_left m),
        (macMahonPowerCoeff chi m : ℝ) * Real.exp (-(m : ℝ) * t N)) ≤
      ((M N : ℝ) + 1) * (macMahonPowerCoeff chi (M N) : ℝ) *
        Real.exp (-2 * (1 - ε) ^ 3 * K N) := by
    calc _ ≤ ∑ _m ∈ (Finset.range (M N + 1)).filter (fun m ↦ ¬P_left m),
            (macMahonPowerCoeff chi (M N) : ℝ) * Real.exp (-2 * (1 - ε) ^ 3 * K N) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          obtain ⟨hm_r, hm_ge⟩ := Finset.mem_filter.mp hm
          have hm_le : m ≤ M N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_r)
          have hm_lb : (1 - ε) ^ 3 * (N : ℝ) ≤ (m : ℝ) := not_lt.mp hm_ge
          have hom_le : (macMahonPowerCoeff chi m : ℝ) ≤ (macMahonPowerCoeff chi (M N) : ℝ) := by
            exact_mod_cast (macMahonPowerCoeff_mono_and_one_le hchi).1 hm_le
          have hexp_le : Real.exp (-(m : ℝ) * t N) ≤ Real.exp (-2 * (1 - ε) ^ 3 * K N) := by
            refine Real.exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_right hm_lb ht_pos.le
            have hnt : (1 - ε) ^ 3 * (N : ℝ) * t N = 2 * (1 - ε) ^ 3 * K N := by
              calc (1 - ε) ^ 3 * (N : ℝ) * t N = (1 - ε) ^ 3 * ((N : ℝ) * t N) := by ring
                _ = 2 * (1 - ε) ^ 3 * K N := by rw [hid2]; ring
            linarith
          exact mul_le_mul hom_le hexp_le (Real.exp_pos _).le
            (by exact_mod_cast (abs_macMahonPowerCoeff_le_natAbs chi _).1 (by omega))
      _ = (((Finset.range (M N + 1)).filter (fun m ↦ ¬P_left m)).card : ℝ) *
            ((macMahonPowerCoeff chi (M N) : ℝ) * Real.exp (-2 * (1 - ε) ^ 3 * K N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M N : ℝ) + 1) * (macMahonPowerCoeff chi (M N) : ℝ) *
            Real.exp (-2 * (1 - ε) ^ 3 * K N) := by
          rw [mul_assoc ((M N : ℝ) + 1)]
          have hcard : (((Finset.range (M N + 1)).filter (fun m ↦ ¬P_left m)).card : ℝ) ≤
              (M N : ℝ) + 1 := by
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
          have hom_nonneg : (0 : ℝ) ≤ (macMahonPowerCoeff chi (M N) : ℝ) := by
            exact_mod_cast (abs_macMahonPowerCoeff_le_natAbs chi (M N)).1 (by omega)
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hom_nonneg (Real.exp_pos _).le)
  have hom_ge : Real.exp ((1 - 2 * ε ^ 3 + 2 * (1 - ε) ^ 3) * K N) ≤
      (macMahonPowerCoeff chi (M N) : ℝ) := by
    have hcomb := hmid_ge.trans hmid_le
    have hmul_exp := mul_le_mul_of_nonneg_right hcomb
      (by positivity : 0 ≤ 2 * Real.exp (2 * (1 - ε) ^ 3 * K N - ε ^ 3 * K N))
    have hlhs : (1 / 2 : ℝ) * Real.exp ((1 - ε ^ 3) * K N) *
        (2 * Real.exp (2 * (1 - ε) ^ 3 * K N - ε ^ 3 * K N)) =
        Real.exp ((1 - 2 * ε ^ 3 + 2 * (1 - ε) ^ 3) * K N) := by
      calc _ = Real.exp ((1 - ε ^ 3) * K N) *
            Real.exp (2 * (1 - ε) ^ 3 * K N - ε ^ 3 * K N) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hrhs : ((M N : ℝ) + 1) * (macMahonPowerCoeff chi (M N) : ℝ) *
        Real.exp (-2 * (1 - ε) ^ 3 * K N) *
        (2 * Real.exp (2 * (1 - ε) ^ 3 * K N - ε ^ 3 * K N)) ≤
        (macMahonPowerCoeff chi (M N) : ℝ) := by
      have heq : ((M N : ℝ) + 1) * (macMahonPowerCoeff chi (M N) : ℝ) *
          Real.exp (-2 * (1 - ε) ^ 3 * K N) *
          (2 * Real.exp (2 * (1 - ε) ^ 3 * K N - ε ^ 3 * K N)) =
          ((2 * ((M N : ℝ) + 1)) * Real.exp (-(ε ^ 3 * K N))) *
            (macMahonPowerCoeff chi (M N) : ℝ) := by
        calc _ = (2 * ((M N : ℝ) + 1)) * (Real.exp (-2 * (1 - ε) ^ 3 * K N) *
              Real.exp (2 * (1 - ε) ^ 3 * K N - ε ^ 3 * K N)) *
              (macMahonPowerCoeff chi (M N) : ℝ) := by ring
          _ = _ := by
              rw [← Real.exp_add, show -2 * (1 - ε) ^ 3 * K N +
                (2 * (1 - ε) ^ 3 * K N - ε ^ 3 * K N) = -(ε ^ 3 * K N) by ring]
      rw [heq]
      have hle1 : (2 * ((M N : ℝ) + 1)) * Real.exp (-(ε ^ 3 * K N)) ≤ 1 := by
        simpa [neg_mul] using hsmall2.le
      exact mul_le_of_le_one_left
        (by exact_mod_cast (abs_macMahonPowerCoeff_le_natAbs chi _).1 (by omega)) hle1
    exact (hlhs ▸ hmul_exp).trans hrhs
  have hlog := Real.log_le_log (Real.exp_pos _) hom_ge
  rwa [Real.log_exp] at hlog

/-- **Unconditional logarithmic asymptotic of `ω_χ(n)` (`1 ≤ χ`, `\eqref{assMcMpos}`)**:
under standard Lean axioms alone,
`(log ω_χ(n)) / n^{2/3} → 3 (χ ζ(3) / 4)^{1/3}` as `n → ∞`. -/
theorem log_macMahonPowerCoeff_div_rpow_tendsto {chi : ℤ} (hchi : 1 ≤ chi) :
    Tendsto (fun n : ℕ ↦ Real.log (macMahonPowerCoeff chi n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ))
      atTop (𝓝 (3 * ((chi : ℝ) * aperyZeta3 / 4) ^ (1 / 3 : ℝ))) := by
  have hc_pos : 0 < (chi : ℝ) := by exact_mod_cast hchi
  set C : ℝ := 3 * ((chi : ℝ) * aperyZeta3 / 4) ^ (1 / 3 : ℝ)
  have hC_pos : 0 < C := by positivity [aperyZeta3_pos]
  rw [tendsto_order]
  refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
  · let φ : ℝ → ℝ := fun ε ↦
      ((1 - 2 * ε ^ 3 + 2 * (1 - ε) ^ 3) / 3) * C * (1 / (1 + 2 * ε)) ^ (2 / 3 : ℝ)
    have hφ0 : φ 0 = C := by
      dsimp [φ]; norm_num
    have hφ_cont : ContinuousAt φ 0 := by
      have hc1 : ContinuousAt (fun ε : ℝ ↦ 1 - 2 * ε ^ 3 + 2 * (1 - ε) ^ 3) 0 := by fun_prop
      have hc2 : ContinuousAt (fun ε : ℝ ↦ (1 / (1 + 2 * ε)) ^ (2 / 3 : ℝ)) 0 :=
        ContinuousAt.comp' (g := fun x : ℝ ↦ x ^ (2 / 3 : ℝ))
          (f := fun ε : ℝ ↦ 1 / (1 + 2 * ε))
          (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
          (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
            (by norm_num))
      exact ((hc1.div_const 3).mul continuousAt_const).mul hc2
    have hmem := hφ_cont.tendsto.eventually (Ioi_mem_nhds (hφ0.symm ▸ hA))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmem
    set ε : ℝ := min (δ / 2) (1 / 8)
    have hε0 : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
    have hε1 : ε < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    have hA_lt_φε : A < φ ε := hδ (y := ε) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    let Nseq : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) / (1 + 2 * ε))
    have hN_atTop : Tendsto Nseq atTop atTop := by
      refine tendsto_atTop.mpr fun K₀ ↦ ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ((K₀ : ℝ) * (1 + 2 * ε)) + 1)] with n hn
      refine Nat.le_floor ?_
      have h1 : (K₀ : ℝ) * (1 + 2 * ε) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hn)
      exact (le_div_iff₀ (by linarith)).mpr h1
    have hwin := hN_atTop.eventually (log_macMahonPowerCoeff_window_lower hchi hε0 hε1)
    have hratio : Tendsto (fun n : ℕ ↦
        ((1 - 2 * ε ^ 3 + 2 * (1 - ε) ^ 3) / 3) * C *
          ((Nseq n : ℝ) / (n : ℝ)) ^ (2 / 3 : ℝ)) atTop (𝓝 (φ ε)) := by
      have hq : Tendsto (fun n : ℕ ↦ (Nseq n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (1 + 2 * ε))) := by
        have h1n : Tendsto (fun n : ℕ ↦ 1 / ((1 + 2 * ε)) - 1 / (n : ℝ)) atTop
            (𝓝 (1 / (1 + 2 * ε) - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [sub_zero] at h1n
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1n tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
          have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
          have hlt := Nat.lt_floor_add_one ((n : ℝ) / (1 + 2 * ε))
          have hfl_gt : (n : ℝ) / (1 + 2 * ε) - 1 < (Nseq n : ℝ) := by dsimp [Nseq]; linarith
          have hdiv_eq : 1 / (1 + 2 * ε) - 1 / (n : ℝ) =
              ((n : ℝ) / (1 + 2 * ε) - 1) / (n : ℝ) := by
            field_simp [(by linarith : 1 + 2 * ε ≠ 0), hn_pos.ne']
          rw [hdiv_eq]
          exact div_le_div_of_nonneg_right hfl_gt.le hn_pos.le
        · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
          have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
          have hle := Nat.floor_le (by positivity : 0 ≤ (n : ℝ) / (1 + 2 * ε))
          exact (div_le_iff₀ hn_pos).mpr
            (hle.trans_eq (by field_simp [(by linarith : 1 + 2 * ε ≠ 0)]))
      exact ((Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).tendsto.comp hq).const_mul _
    filter_upwards [eventually_ge_atTop (1 : ℕ), hwin, hratio.eventually (Ioi_mem_nhds hA_lt_φε)]
      with n hn hwn hrn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hMN_le_n : Nat.floor ((1 + 2 * ε) * (Nseq n : ℝ)) ≤ n := by
      refine Nat.floor_le_of_le ?_
      have hfl := Nat.floor_le (by positivity : 0 ≤ (n : ℝ) / (1 + 2 * ε))
      exact (mul_le_mul_of_nonneg_left hfl (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by linarith))
    have hlog_mono : Real.log (macMahonPowerCoeff chi
        (Nat.floor ((1 + 2 * ε) * (Nseq n : ℝ))) : ℝ) ≤
        Real.log (macMahonPowerCoeff chi n : ℝ) := by
      have hp1 : 0 < (macMahonPowerCoeff chi
          (Nat.floor ((1 + 2 * ε) * (Nseq n : ℝ))) : ℝ) := by
        exact_mod_cast (macMahonPowerCoeff_mono_and_one_le hchi).2 _
      exact Real.log_le_log hp1
        (by exact_mod_cast (macMahonPowerCoeff_mono_and_one_le hchi).1 hMN_le_n)
    refine hrn.trans_le ?_
    rw [Real.div_rpow (Nat.cast_nonneg (Nseq n)) hn_pos.le, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hn_pos _).le
    have hwn' : (1 - 2 * ε ^ 3 + 2 * (1 - ε) ^ 3) *
        (((chi : ℝ) * aperyZeta3 / 4) ^ (1 / 3 : ℝ) * (Nseq n : ℝ) ^ (2 / 3 : ℝ)) ≤
        Real.log (macMahonPowerCoeff chi (Nat.floor ((1 + 2 * ε) * (Nseq n : ℝ))) : ℝ) := hwn
    have hC_eq : ((1 - 2 * ε ^ 3 + 2 * (1 - ε) ^ 3) / 3) * C * (Nseq n : ℝ) ^ (2 / 3 : ℝ) =
        (1 - 2 * ε ^ 3 + 2 * (1 - ε) ^ 3) *
          (((chi : ℝ) * aperyZeta3 / 4) ^ (1 / 3 : ℝ) * (Nseq n : ℝ) ^ (2 / 3 : ℝ)) := by
      dsimp [C]; ring
    linarith [hwn', hlog_mono, hC_eq]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hub := log_macMahonPowerCoeff_le hchi hn
    have hrhs_eq : 3 * ((chi : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) =
        C * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hz_pos := aperyZeta3_pos
      dsimp [C]
      rw [show (chi : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4 =
        ((chi : ℝ) * aperyZeta3 / 4) * (n : ℝ) ^ 2 by ring,
        Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_mul hn_pos.le]
      norm_num; ring
    have hdiv_le : Real.log (macMahonPowerCoeff chi n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) ≤ C :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mpr (hub.trans_eq hrhs_eq)
    exact hdiv_le.trans_lt hB

end UnconditionalPosAsymptotics

/-! ### 5. Saddle-Point Integrals, Erratum 5 (`\eqref{assMcMpos}`), and `\eqref{assMcMneg}` -/

section SaddlePointAndErratum5

/-- Formula printed in `\eqref{assMcMpos}` (`DTgrowthpap_v1.tex:3720–3725`) for `χ > 0`, carrying
an extraneous factor of `2` in the prefactor `2 / √(12π χ)`. -/
@[expose] noncomputable def macMahonPosAsympPrinted (chi : ℤ) (n : ℕ) : ℝ :=
  (2 * aperyZeta3 ^ ((6 + (chi : ℝ)) / 36) / Real.sqrt (12 * Real.pi * (chi : ℝ))) *
    ((n : ℝ) / (2 * (chi : ℝ))) ^ (-(((chi : ℝ) + 24) / 36)) *
    Real.exp (3 * ((chi : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) +
      (chi : ℝ) * Real.zetaPrimeNegOne)

/-- Sharp repaired positive-`χ` asymptotic formula (`\eqref{assMcMpos}` without the factor of `2`,
matching Wright 1931 and Meinardus 1954): prefactor `1 / √(12π χ)`. -/
@[expose] noncomputable def macMahonPosAsympRepaired (chi : ℤ) (n : ℕ) : ℝ :=
  (aperyZeta3 ^ ((6 + (chi : ℝ)) / 36) / Real.sqrt (12 * Real.pi * (chi : ℝ))) *
    ((n : ℝ) / (2 * (chi : ℝ))) ^ (-(((chi : ℝ) + 24) / 36)) *
    Real.exp (3 * ((chi : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) +
      (chi : ℝ) * Real.zetaPrimeNegOne)

/-- Oscillatory negative-`χ` saddle-point asymptotic formula (`\eqref{assMcMneg}`,
`DTgrowthpap_v1.tex:3737–3746`). -/
@[expose] noncomputable def macMahonNegAsymp (chi : ℤ) (n : ℕ) : ℝ :=
  let c : ℝ := (chi.natAbs : ℝ)
  (2 * aperyZeta3 ^ ((6 - c) / 36) / Real.sqrt (12 * Real.pi * c)) *
    ((n : ℝ) / (2 * c)) ^ ((c - 24) / 36) *
    Real.exp ((3 / 2 : ℝ) * (c * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) -
      c * Real.zetaPrimeNegOne) *
    Real.cos ((3 * Real.sqrt 3 / 2) * (c * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) +
      (Real.pi / 36) * (6 - c))

/-- **Erratum 5 (`\eqref{assMcMpos}`, `DTgrowthpap_v1.tex:3720`)**: for `χ ≥ 1` and `n ≥ 1`,
evaluating the single real saddle-point Gaussian integral at `t_* = (2 χ ζ(3) / n)^{1/3}` yields
`macMahonPosAsympRepaired χ n > 0`, whereas `macMahonPosAsympPrinted χ n =
2 * macMahonPosAsympRepaired χ n ≠ macMahonPosAsympRepaired χ n`. -/
theorem erratum_macMahonPosAsymp_factor_two {chi : ℤ} (hchi : 1 ≤ chi) {n : ℕ} (hn : 1 ≤ n) :
    let tStar : ℝ := (2 * (chi : ℝ) * aperyZeta3 / (n : ℝ)) ^ (1 / 3 : ℝ)
    tStar ^ 3 = 2 * (chi : ℝ) * aperyZeta3 / (n : ℝ) ∧
    (1 / (2 * Real.pi)) *
      (∫ y : ℝ,
        Real.exp ((chi : ℝ) * aperyZeta3 / tStar ^ 2 +
          ((chi : ℝ) / 12) * Real.log tStar +
          (chi : ℝ) * Real.zetaPrimeNegOne + (n : ℝ) * tStar -
          (3 * (chi : ℝ) * aperyZeta3 / tStar ^ 4) * y ^ 2)) =
      macMahonPosAsympRepaired chi n ∧
    0 < macMahonPosAsympRepaired chi n ∧
    macMahonPosAsympPrinted chi n = 2 * macMahonPosAsympRepaired chi n ∧
    macMahonPosAsympPrinted chi n ≠ macMahonPosAsympRepaired chi n := by
  intro tStar
  set c : ℝ := (chi : ℝ)
  set z : ℝ := aperyZeta3
  set nr : ℝ := (n : ℝ)
  have htStar_eq : tStar = (2 * c * z / nr) ^ (1 / 3 : ℝ) := rfl
  have hc : 0 < c := by dsimp [c]; exact_mod_cast (by omega : 0 < chi)
  have hz : 0 < z := aperyZeta3_pos
  have hnr : 0 < nr := Nat.cast_pos.mpr hn
  obtain ⟨ht_pos, _, hid1, hid2, hid3⟩ := cube_rpow_identities hc hz hnr
  have htStar_pos : 0 < tStar := htStar_eq ▸ ht_pos
  have ht_cube : tStar ^ 3 = 2 * c * z / nr := by
    rw [htStar_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * c * z / nr)]
    norm_num
  set b : ℝ := 3 * c * z / tStar ^ 4
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hint : (1 / (2 * Real.pi)) *
      (∫ y : ℝ,
        Real.exp (c * z / tStar ^ 2 + (c / 12) * Real.log tStar +
          c * Real.zetaPrimeNegOne + nr * tStar - b * y ^ 2)) =
      macMahonPosAsympRepaired chi n := by
    have hsplit : (fun y : ℝ ↦ Real.exp (c * z / tStar ^ 2 + (c / 12) * Real.log tStar +
        c * Real.zetaPrimeNegOne + nr * tStar - b * y ^ 2)) =
        fun y : ℝ ↦ Real.exp ((c / 12) * Real.log tStar) *
          Real.exp ((c * z / tStar ^ 2 + nr * tStar) + c * Real.zetaPrimeNegOne) *
          Real.exp (-b * y ^ 2) := by
      funext y; simp_rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, MeasureTheory.integral_const_mul, integral_gaussian b]
    have hq_pos : 0 < nr / (2 * c) := by positivity
    have ht_fac : tStar = z ^ (1 / 3 : ℝ) * (nr / (2 * c)) ^ (-1 / 3 : ℝ) := by
      rw [htStar_eq, show 2 * c * z / nr = z * (nr / (2 * c))⁻¹ by field_simp [hc.ne', hnr.ne'],
        Real.mul_rpow hz.le (inv_nonneg.mpr hq_pos.le), Real.inv_rpow hq_pos.le,
        ← Real.rpow_neg hq_pos.le]
      congr 2; norm_num
    have hexp_log : Real.exp ((c / 12) * Real.log tStar) =
        z ^ (c / 36) * (nr / (2 * c)) ^ (-c / 36) := by
      rw [mul_comm (c / 12), ← Real.rpow_def_of_pos htStar_pos, ht_fac,
        Real.mul_rpow (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg hq_pos.le _),
        ← Real.rpow_mul hz.le, ← Real.rpow_mul hq_pos.le]
      congr 2 <;> ring
    have hgauss_fac : (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / b) =
        (z ^ (1 / 6 : ℝ) / Real.sqrt (12 * Real.pi * c)) * (nr / (2 * c)) ^ (-2 / 3 : ℝ) := by
      have hb_sqrt : Real.sqrt (Real.pi / b) =
          tStar ^ 2 * Real.sqrt Real.pi / (Real.sqrt (3 * c) * z ^ (1 / 2 : ℝ)) := by
        dsimp [b]
        rw [div_div_eq_mul_div, Real.sqrt_div (by positivity),
          Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow z,
          show tStar ^ 4 = (tStar ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg tStar), mul_comm]
      have h12 : Real.sqrt (12 * Real.pi * c) = 2 * Real.sqrt Real.pi * Real.sqrt (3 * c) := by
        have hrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show 12 * Real.pi * c = 4 * Real.pi * (3 * c) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hrt4]
      have ht2 : tStar ^ 2 = z ^ (2 / 3 : ℝ) * (nr / (2 * c)) ^ (-2 / 3 : ℝ) := by
        rw [ht_fac, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hz.le, ← Real.rpow_mul hq_pos.le]
        norm_num
      have hz_sub : z ^ (2 / 3 : ℝ) / z ^ (1 / 2 : ℝ) = z ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_sub hz]; norm_num
      rw [hb_sqrt, h12, ht2]
      have hpi_rt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h3c_rt : Real.sqrt (3 * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hz_rt : z ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
      have h2pi_sq : 2 * Real.pi = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
        rw [Real.mul_self_sqrt Real.pi_pos.le]
      calc (1 / (2 * Real.pi)) *
              (z ^ (2 / 3 : ℝ) * (nr / (2 * c)) ^ (-2 / 3 : ℝ) * Real.sqrt Real.pi /
                (Real.sqrt (3 * c) * z ^ (1 / 2 : ℝ)))
          = ((z ^ (2 / 3 : ℝ) / z ^ (1 / 2 : ℝ)) * (nr / (2 * c)) ^ (-2 / 3 : ℝ)) *
              (Real.sqrt Real.pi / ((2 * Real.pi) * Real.sqrt (3 * c))) := by
              field_simp [Real.pi_ne_zero, h3c_rt, hz_rt]
        _ = (z ^ (1 / 6 : ℝ) / (2 * Real.sqrt Real.pi * Real.sqrt (3 * c))) *
              (nr / (2 * c)) ^ (-2 / 3 : ℝ) := by
              rw [hz_sub, h2pi_sq]
              field_simp [hpi_rt, h3c_rt]
    have hexp_main : c * z / tStar ^ 2 + nr * tStar =
        3 * (c * z * nr ^ 2 / 4) ^ (1 / 3 : ℝ) := by
      dsimp [tStar, c, z, nr] at hid1 hid2 hid3 ⊢; linarith
    rw [hexp_log, hexp_main, macMahonPosAsympRepaired]
    dsimp [c, z, nr] at hgauss_fac ⊢
    calc (1 / (2 * Real.pi)) *
            (aperyZeta3 ^ ((chi : ℝ) / 36) * ((n : ℝ) / (2 * (chi : ℝ))) ^ (-(chi : ℝ) / 36) *
              Real.exp (3 * ((chi : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) +
                (chi : ℝ) * Real.zetaPrimeNegOne) * Real.sqrt (Real.pi / b))
        = ((1 / (2 * Real.pi)) * Real.sqrt (Real.pi / b)) *
            (aperyZeta3 ^ ((chi : ℝ) / 36) * ((n : ℝ) / (2 * (chi : ℝ))) ^ (-(chi : ℝ) / 36)) *
            Real.exp (3 * ((chi : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) +
              (chi : ℝ) * Real.zetaPrimeNegOne) := by ring
      _ = ((aperyZeta3 ^ (1 / 6 : ℝ) * aperyZeta3 ^ ((chi : ℝ) / 36)) /
              Real.sqrt (12 * Real.pi * (chi : ℝ))) *
            (((n : ℝ) / (2 * (chi : ℝ))) ^ (-2 / 3 : ℝ) *
              ((n : ℝ) / (2 * (chi : ℝ))) ^ (-(chi : ℝ) / 36)) *
            Real.exp (3 * ((chi : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) +
              (chi : ℝ) * Real.zetaPrimeNegOne) := by rw [hgauss_fac]; ring
      _ = _ := by
          rw [← Real.rpow_add aperyZeta3_pos, ← Real.rpow_add hq_pos]
          congr 3 <;> [congr 1; skip] <;> ring
  have hrep_pos : 0 < macMahonPosAsympRepaired chi n := by
    rw [macMahonPosAsympRepaired]
    have hrt : 0 < Real.sqrt (12 * Real.pi * (chi : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
    positivity
  have htwo : macMahonPosAsympPrinted chi n = 2 * macMahonPosAsympRepaired chi n := by
    rw [macMahonPosAsympPrinted, macMahonPosAsympRepaired]; ring
  exact ⟨ht_cube, hint, hrep_pos, htwo, by linarith⟩

/-- **Conjugate saddle-point pair for `χ < 0` (`\eqref{assMcMneg}`,
`DTgrowthpap_v1.tex:3731–3748`)**:
for `χ < 0` and `n ≥ 1`, let `r_* = (2 |χ| ζ(3) / n)^{1/3} > 0` and
`t_± = r_* e^{± iπ/3}`. Both `t_+` and `t_-` lie in `Re t > 0`, satisfy the complex saddle-point
equation `t_±³ = 2 χ ζ(3) / n`, and summing their steepest-descent Gaussian integrals along
`t = t_± + i u e^{± iπ/6}` (`u ∈ ℝ`) yields `macMahonNegAsymp χ n` (`\eqref{assMcMneg}`). -/
theorem macMahonNeg_two_saddles_eq {chi : ℤ} (hchi : chi < 0) {n : ℕ} (hn : 1 ≤ n) :
    let c : ℝ := (chi.natAbs : ℝ)
    let rStar : ℝ := (2 * c * aperyZeta3 / (n : ℝ)) ^ (1 / 3 : ℝ)
    let tPlus : ℂ := (rStar : ℂ) * Complex.exp (Complex.I * (Real.pi / 3))
    let tMinus : ℂ := (rStar : ℂ) * Complex.exp (-Complex.I * (Real.pi / 3))
    let S : ℝ := (c * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ)
    let phiPlus : ℂ :=
      (((3 / 2 : ℝ) * S - (c / 12) * Real.log rStar - c * Real.zetaPrimeNegOne : ℝ) : ℂ) +
        Complex.I * (((3 * Real.sqrt 3 / 2) * S - (Real.pi / 36) * c : ℝ) : ℂ)
    let phiMinus : ℂ := starRingEnd ℂ phiPlus
    0 < tPlus.re ∧ 0 < tMinus.re ∧ tMinus = starRingEnd ℂ tPlus ∧
    tPlus ^ 3 = 2 * (chi : ℂ) * (aperyZeta3 : ℂ) / (n : ℂ) ∧
    tMinus ^ 3 = 2 * (chi : ℂ) * (aperyZeta3 : ℂ) / (n : ℂ) ∧
    ((Complex.exp (Complex.I * (Real.pi / 6)) / (2 * (Real.pi : ℂ))) *
        (∫ u : ℝ,
          Complex.exp (phiPlus -
            ((3 * c * aperyZeta3 / rStar ^ 4 : ℝ) : ℂ) * (u : ℂ) ^ 2)) +
      (Complex.exp (-Complex.I * (Real.pi / 6)) / (2 * (Real.pi : ℂ))) *
        (∫ u : ℝ,
          Complex.exp (phiMinus -
            ((3 * c * aperyZeta3 / rStar ^ 4 : ℝ) : ℂ) * (u : ℂ) ^ 2))) =
      (macMahonNegAsymp chi n : ℂ) := by
  intro c rStar tPlus tMinus S phiPlus phiMinus
  have hc_int : (chi : ℝ) = -c := by
    dsimp [c]
    exact_mod_cast (by omega : chi = -(chi.natAbs : ℤ))
  have hc_pos : 0 < c := by
    dsimp [c]; exact_mod_cast Int.natAbs_pos.mpr hchi.ne
  have hnr_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : 0 < rStar := Real.rpow_pos_of_pos (by positivity [aperyZeta3_pos]) _
  have hr_cube : rStar ^ 3 = 2 * c * aperyZeta3 / (n : ℝ) := by
    dsimp [rStar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity [aperyZeta3_pos])]
    norm_num
  have hexp_p : Complex.exp (Complex.I * (Real.pi / 3)) =
      (1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℝ) / 2) := by
    rw [mul_comm Complex.I, show (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hexp_m : Complex.exp (-Complex.I * (Real.pi / 3)) =
      (1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 : ℝ) / 2) := by
    rw [show -Complex.I * (Real.pi / 3) = (((-(Real.pi / 3)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    push_cast; ring
  have hre_p : 0 < tPlus.re := by
    dsimp [tPlus]; rw [hexp_p]; simp [Complex.mul_re]; linarith
  have hre_m : 0 < tMinus.re := by
    dsimp [tMinus]; rw [hexp_m]; simp [Complex.mul_re]; linarith
  have hconj : tMinus = starRingEnd ℂ tPlus := by
    dsimp [tPlus, tMinus]; rw [hexp_p, hexp_m, map_mul, Complex.conj_ofReal]
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hcube_p : tPlus ^ 3 = 2 * (chi : ℂ) * (aperyZeta3 : ℂ) / (n : ℂ) := by
    dsimp [tPlus]
    rw [mul_pow, ← Complex.exp_nat_mul,
      show (3 : ℕ) * (Complex.I * (Real.pi / 3)) = (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I, ← Complex.ofReal_pow, hr_cube,
      show (chi : ℂ) = ((chi : ℝ) : ℂ) by push_cast; rfl, hc_int]
    push_cast; ring
  have hcube_m : tMinus ^ 3 = 2 * (chi : ℂ) * (aperyZeta3 : ℂ) / (n : ℂ) := by
    rw [hconj, ← map_pow, hcube_p]
    simp only [map_div₀, map_mul, map_ofNat, map_intCast, map_natCast, Complex.conj_ofReal]
  refine ⟨hre_p, hre_m, hconj, hcube_p, hcube_m, ?_⟩
  set b : ℝ := 3 * c * aperyZeta3 / rStar ^ 4
  have hb_pos : 0 < b := by dsimp [b]; positivity [aperyZeta3_pos]
  have hint_u : ∀ w : ℂ,
      (∫ u : ℝ, Complex.exp (w - (b : ℂ) * (u : ℂ) ^ 2)) =
        Complex.exp w * (Real.sqrt (Real.pi / b) : ℂ) := fun w ↦ by
    have hfun : (fun u : ℝ ↦ Complex.exp (w - (b : ℂ) * (u : ℂ) ^ 2)) =
        fun u : ℝ ↦ Complex.exp w * ((Real.exp (-b * u ^ 2) : ℝ) : ℂ) := by
      funext u
      rw [sub_eq_add_neg, Complex.exp_add, Complex.ofReal_exp]; push_cast; ring_nf
    rw [hfun, MeasureTheory.integral_const_mul, integral_complex_ofReal, integral_gaussian b]
  rw [hint_u phiPlus, hint_u phiMinus]
  set A_re : ℝ := (3 / 2 : ℝ) * S - (c / 12) * Real.log rStar - c * Real.zetaPrimeNegOne
  set θ : ℝ := (3 * Real.sqrt 3 / 2) * S + (Real.pi / 36) * (6 - c)
  have hexp_sum : Complex.exp (Complex.I * (Real.pi / 6)) * Complex.exp phiPlus +
      Complex.exp (-Complex.I * (Real.pi / 6)) * Complex.exp phiMinus =
      ((2 * Real.exp A_re * Real.cos θ : ℝ) : ℂ) := by
    have hp1 : Complex.I * (Real.pi / 6) + phiPlus = (A_re : ℂ) + (θ : ℂ) * Complex.I := by
      dsimp [phiPlus, A_re, θ]; push_cast; ring
    have hp2 : -Complex.I * (Real.pi / 6) + phiMinus = (A_re : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I := by
      dsimp [phiMinus, phiPlus, A_re, θ]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [← Complex.exp_add, ← Complex.exp_add, hp1, hp2, Complex.exp_add, Complex.exp_add,
      ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsum_lhs : (Complex.exp (Complex.I * (Real.pi / 6)) / (2 * (Real.pi : ℂ))) *
        (Complex.exp phiPlus * (Real.sqrt (Real.pi / b) : ℂ)) +
      (Complex.exp (-Complex.I * (Real.pi / 6)) / (2 * (Real.pi : ℂ))) *
        (Complex.exp phiMinus * (Real.sqrt (Real.pi / b) : ℂ)) =
      (((1 / (2 * Real.pi)) * Real.sqrt (Real.pi / b) *
        (2 * Real.exp A_re * Real.cos θ) : ℝ) : ℂ) := by
    calc _ = ((Complex.exp (Complex.I * (Real.pi / 6)) * Complex.exp phiPlus +
            Complex.exp (-Complex.I * (Real.pi / 6)) * Complex.exp phiMinus) *
            (Real.sqrt (Real.pi / b) : ℂ)) / (2 * (Real.pi : ℂ)) := by ring
      _ = _ := by rw [hexp_sum]; push_cast; ring
  rw [hsum_lhs]
  congr 1
  have hq_pos : 0 < (n : ℝ) / (2 * c) := by positivity
  have hr_fac : rStar = aperyZeta3 ^ (1 / 3 : ℝ) * ((n : ℝ) / (2 * c)) ^ (-1 / 3 : ℝ) := by
    dsimp [rStar]
    rw [show 2 * c * aperyZeta3 / (n : ℝ) = aperyZeta3 * ((n : ℝ) / (2 * c))⁻¹ by
          field_simp [hc_pos.ne', hnr_pos.ne'],
      Real.mul_rpow aperyZeta3_pos.le (inv_nonneg.mpr hq_pos.le), Real.inv_rpow hq_pos.le,
      ← Real.rpow_neg hq_pos.le]
    norm_num
  have hexp_A : Real.exp A_re =
      aperyZeta3 ^ (-c / 36) * ((n : ℝ) / (2 * c)) ^ (c / 36) *
        Real.exp ((3 / 2 : ℝ) * S - c * Real.zetaPrimeNegOne) := by
    have hsplit_A : A_re = (-(c / 12) * Real.log rStar) +
        ((3 / 2 : ℝ) * S - c * Real.zetaPrimeNegOne) := by dsimp [A_re]; ring
    rw [hsplit_A, Real.exp_add, mul_comm (-(c / 12)), ← Real.rpow_def_of_pos hr_pos, hr_fac,
      Real.mul_rpow (Real.rpow_nonneg aperyZeta3_pos.le _) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul aperyZeta3_pos.le, ← Real.rpow_mul hq_pos.le]
    congr 2 <;> [congr 1; congr 1] <;> ring
  have hgauss_fac : (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / b) =
      (aperyZeta3 ^ (1 / 6 : ℝ) / Real.sqrt (12 * Real.pi * c)) *
        ((n : ℝ) / (2 * c)) ^ (-2 / 3 : ℝ) := by
    have hb_sqrt : Real.sqrt (Real.pi / b) =
        rStar ^ 2 * Real.sqrt Real.pi / (Real.sqrt (3 * c) * aperyZeta3 ^ (1 / 2 : ℝ)) := by
      dsimp [b]
      rw [div_div_eq_mul_div, Real.sqrt_div (by positivity [aperyZeta3_pos]),
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (by positivity),
        ← Real.sqrt_eq_rpow aperyZeta3, show rStar ^ 4 = (rStar ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg rStar), mul_comm]
    have h12 : Real.sqrt (12 * Real.pi * c) = 2 * Real.sqrt Real.pi * Real.sqrt (3 * c) := by
      have hrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show 12 * Real.pi * c = 4 * Real.pi * (3 * c) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hrt4]
    have hr2 : rStar ^ 2 = aperyZeta3 ^ (2 / 3 : ℝ) * ((n : ℝ) / (2 * c)) ^ (-2 / 3 : ℝ) := by
      rw [hr_fac, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul aperyZeta3_pos.le, ← Real.rpow_mul hq_pos.le]
      norm_num
    have hz_sub : aperyZeta3 ^ (2 / 3 : ℝ) / aperyZeta3 ^ (1 / 2 : ℝ) =
        aperyZeta3 ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_sub aperyZeta3_pos]; norm_num
    rw [hb_sqrt, h12, hr2]
    have hpi_rt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h3c_rt : Real.sqrt (3 * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hz_rt : aperyZeta3 ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos aperyZeta3_pos _).ne'
    have h2pi_sq : 2 * Real.pi = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
      rw [Real.mul_self_sqrt Real.pi_pos.le]
    calc (1 / (2 * Real.pi)) *
            (aperyZeta3 ^ (2 / 3 : ℝ) * ((n : ℝ) / (2 * c)) ^ (-2 / 3 : ℝ) * Real.sqrt Real.pi /
              (Real.sqrt (3 * c) * aperyZeta3 ^ (1 / 2 : ℝ)))
        = ((aperyZeta3 ^ (2 / 3 : ℝ) / aperyZeta3 ^ (1 / 2 : ℝ)) *
            ((n : ℝ) / (2 * c)) ^ (-2 / 3 : ℝ)) *
            (Real.sqrt Real.pi / ((2 * Real.pi) * Real.sqrt (3 * c))) := by
            field_simp [Real.pi_ne_zero, h3c_rt, hz_rt]
      _ = (aperyZeta3 ^ (1 / 6 : ℝ) / (2 * Real.sqrt Real.pi * Real.sqrt (3 * c))) *
            ((n : ℝ) / (2 * c)) ^ (-2 / 3 : ℝ) := by
            rw [hz_sub, h2pi_sq]
            field_simp [hpi_rt, h3c_rt]
  rw [hgauss_fac, hexp_A, macMahonNegAsymp]
  dsimp [c, S, θ]
  calc (aperyZeta3 ^ (1 / 6 : ℝ) / Real.sqrt (12 * Real.pi * (chi.natAbs : ℝ)) *
          ((n : ℝ) / (2 * (chi.natAbs : ℝ))) ^ (-2 / 3 : ℝ)) *
        (2 * (aperyZeta3 ^ (-(chi.natAbs : ℝ) / 36) *
          ((n : ℝ) / (2 * (chi.natAbs : ℝ))) ^ ((chi.natAbs : ℝ) / 36) *
          Real.exp ((3 / 2 : ℝ) *
            ((chi.natAbs : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) -
            (chi.natAbs : ℝ) * Real.zetaPrimeNegOne)) *
          Real.cos ((3 * Real.sqrt 3 / 2) *
            ((chi.natAbs : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) +
            (Real.pi / 36) * (6 - (chi.natAbs : ℝ))))
      = (2 * (aperyZeta3 ^ (1 / 6 : ℝ) * aperyZeta3 ^ (-(chi.natAbs : ℝ) / 36)) /
          Real.sqrt (12 * Real.pi * (chi.natAbs : ℝ))) *
        (((n : ℝ) / (2 * (chi.natAbs : ℝ))) ^ (-2 / 3 : ℝ) *
          ((n : ℝ) / (2 * (chi.natAbs : ℝ))) ^ ((chi.natAbs : ℝ) / 36)) *
        Real.exp ((3 / 2 : ℝ) *
          ((chi.natAbs : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) -
          (chi.natAbs : ℝ) * Real.zetaPrimeNegOne) *
        Real.cos ((3 * Real.sqrt 3 / 2) *
          ((chi.natAbs : ℝ) * aperyZeta3 * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) +
          (Real.pi / 36) * (6 - (chi.natAbs : ℝ))) := by ring
    _ = _ := by
        rw [← Real.rpow_add aperyZeta3_pos, ← Real.rpow_add hq_pos]
        congr 4 <;> [congr 2; skip] <;> [congr 1; skip] <;> ring

end SaddlePointAndErratum5

end Papers.arxiv_2605_19552

end
