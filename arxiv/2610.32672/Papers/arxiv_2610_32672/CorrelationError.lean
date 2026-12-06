module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.MixedError
public import Papers.arxiv_2610_32672.SingularSeriesMellin
public import Papers.arxiv_2610_32672.Unsmoothing

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Localized Smoothed Prime-Pair Correlation Asymptotics (§6.2--§6.3)

Formalization of `Proposition \ref{prop:localized}` (`(6.4)`) and
`Proposition \ref{prop:localized-RH}` (`(6.7)`) in Section 6 (`\label{sec:mixed}`) of SeungJu Lee,
*The Hardy--Littlewood asymptotic for prime pairs of fixed even difference from a uniform
zeta-ratios conjecture* (`arXiv:2610.32672`):

- `Papers.«arxiv-2610.32672».shiftedCorrelation_asymptotic`: `(6.6)` for `J_W(x)`.
- `Papers.«arxiv-2610.32672».shiftedCorrelation_asymptotic_of_RH`: `(6.9)` for `J_W(x)` under RH.
- `Papers.«arxiv-2610.32672».localized_vonMangoldt_correlation_asymptotic`:
  `Proposition \ref{prop:localized}` (`(6.4)`).
- `Papers.«arxiv-2610.32672».localized_vonMangoldt_correlation_asymptotic_of_RH`:
  `Proposition \ref{prop:localized-RH}` (`(6.7)`).

(`Lemma \ref{lem:mixed}`, equations `(6.1)`--`(6.2)`, is proved in
`Papers.«arxiv-2610.32672».MixedError`.)

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 6.2
  (`Proposition \ref{prop:localized}`, `(6.4)`--`(6.6)`) and Section 6.3
  (`Proposition \ref{prop:localized-RH}`, `(6.7)`--`(6.9)`).

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval

namespace Papers.arxiv_2610_32672

/-! ### Helper Bounds for Moment Lower Bound and Weight Replacement -/

private lemma norm_sq_sub_two_mul_le_norm_sq_add (q w : ℂ) :
    ‖q‖ ^ 2 - 2 * ‖q‖ * ‖w‖ ≤ ‖q + w‖ ^ 2 := by
  have htri : ‖q‖ ≤ ‖q + w‖ + ‖w‖ := by
    simpa using norm_add_le (q + w) (-w)
  rcases le_or_gt ‖w‖ ‖q‖ with hwq | hwq
  · have hsub : 0 ≤ ‖q‖ - ‖w‖ := sub_nonneg.mpr hwq
    have hsq : (‖q‖ - ‖w‖) ^ 2 ≤ ‖q + w‖ ^ 2 :=
      pow_le_pow_left₀ hsub (by linarith) 2
    nlinarith [sq_nonneg ‖w‖]
  · nlinarith [norm_nonneg q, norm_nonneg (q + w)]

private lemma integrableOn_timeWeight_mul_norm_sq_dirichletPoly {h : ℕ}
    {W : ℝ → ℝ} (_hW : IsSmoothCompactWeight h W)
    {g : ℝ → ℝ} (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h)
    (x : ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ g (t / T) * ‖dirichletPoly W x t‖ ^ 2) (Set.Ioi 0) := by
  let S := Finset.Icc 1 (Nat.floor (2 * x))
  let B_P : ℝ := ∑ n ∈ S, |Λ n| * |W ((n : ℝ) / x)|
  have hBP_nn : 0 ≤ B_P := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hP_bd : ∀ t : ℝ, ‖dirichletPoly W x t‖ ^ 2 ≤ B_P ^ 2 := fun t ↦ by
    have h1 : ‖dirichletPoly W x t‖ ≤ B_P := by
      rw [dirichletPoly_def]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hcpow : ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [show ((n : ℂ)) = (((n : ℝ) : ℂ)) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hre : (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = -(1 / 2 : ℝ) := by simp
        rw [hre]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc |Λ n| * ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ * |W ((n : ℝ) / x)|
          ≤ |Λ n| * 1 * |W ((n : ℝ) / x)| := by gcongr
        _ = |Λ n| * |W ((n : ℝ) / x)| := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hg_cont : Continuous g := by
    rcases hg with rfl | rfl
    · exact (timeWeightPlus_contDiff h).continuous
    · exact (timeWeightMinus_contDiff h).continuous
  have hg_rapid : ∀ N : ℕ, ∃ C > 0, ∀ t : ℝ, |t| ^ N * |g t| ≤ C := by
    rcases hg with rfl | rfl
    · exact timeWeightPlus_rapid_decay h
    · exact timeWeightMinus_rapid_decay h
  obtain ⟨C0, _, hC0⟩ := hg_rapid 0
  obtain ⟨C2, _, hC2⟩ := hg_rapid 2
  have hg_int : Integrable g := by
    refine (integrable_inv_one_add_sq.const_mul (C0 + C2)).mono hg_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have h0 := hC0 t; simp only [pow_zero, one_mul] at h0
    have h2 := hC2 t; rw [sq_abs] at h2
    have h1t : (1 + t ^ 2) * |g t| ≤ C0 + C2 := by linarith
    exact ((le_div_iff₀' (by positivity : (0 : ℝ) < 1 + t ^ 2)).mpr h1t).trans_eq (by ring)
  have hg_scaled : IntegrableOn (fun t : ℝ ↦ B_P ^ 2 * |g (t / T)|) (Set.Ioi 0) := by
    have h1 : Integrable (fun t : ℝ ↦ g (t / T)) := by
      simpa [div_eq_inv_mul, mul_comm] using hg_int.comp_mul_left' (inv_ne_zero hT.ne')
    exact (h1.norm.const_mul (B_P ^ 2)).integrableOn
  have hP_cont : Continuous (dirichletPoly W x) := by
    rw [show dirichletPoly W x = fun t : ℝ ↦ ∑ n ∈ S,
        (Λ n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (W ((n : ℝ) / x) : ℂ) by
      ext t; exact dirichletPoly_def W x t]
    have hcont_sum : ∀ U : Finset ℕ, (∀ n ∈ U, 1 ≤ n) → Continuous (fun t : ℝ ↦ ∑ n ∈ U,
        (Λ n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (W ((n : ℝ) / x) : ℂ)) := by
      intro U hU
      induction U using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert n s hn ih =>
          simp only [Finset.sum_insert hn]
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
            have := hU n (Finset.mem_insert_self n s); omega)
          exact ((continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn_ne))).mul
            continuous_const).add (ih fun m hm ↦ hU m (Finset.mem_insert_of_mem hm))
    exact hcont_sum S fun n hn ↦ (Finset.mem_Icc.mp hn).1
  have hcont : Continuous (fun t : ℝ ↦ g (t / T) * ‖dirichletPoly W x t‖ ^ 2) :=
    (hg_cont.comp (continuous_id.div_const T)).mul (hP_cont.norm.pow 2)
  refine hg_scaled.mono' hcont.aestronglyMeasurable.restrict ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖dirichletPoly W x t‖)]
  exact (mul_le_mul_of_nonneg_left (hP_bd t) (abs_nonneg _)).trans_eq (mul_comm _ _)

private lemma zeroResidueZ_eq_zero_of_RH (hRH : RiemannHypothesis)
    (W : ℝ → ℝ) (x t : ℝ) :
    zeroResidueZ W x t = 0 := by
  rw [zeroResidueZ_def]
  have hempty : IsEmpty {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1} := by
    refine ⟨fun ⟨ρ, hzeta, hgt, hlt⟩ ↦ ?_⟩
    have htriv : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, heq⟩
      have hre := congrArg Complex.re heq
      simp only [neg_mul, neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, im_ofNat,
        add_im, natCast_im, one_im] at hre
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [sigma0_eq] at hgt
      linarith
    have hne1 : ρ ≠ 1 := fun h1 ↦ by
      have hre := congrArg Complex.re h1
      simp only [one_re] at hre
      linarith
    have hhalf := hRH ρ hzeta htriv hne1
    rw [sigma0_eq] at hgt
    linarith
  exact tsum_empty

private lemma weightedMoment_lower_bound {W : ℝ → ℝ} {x T : ℝ} {g : ℝ → ℝ}
    (hg_nn : ∀ u, 0 ≤ g u)
    (hP_eq : ∀ t : ℝ, dirichletPoly W x t =
      contourRemainderQ W x t + poleResidueR W x t - zeroResidueZ W x t)
    (hP : IntegrableOn (fun t : ℝ ↦ g (t / T) * ‖dirichletPoly W x t‖ ^ 2) (Set.Ioi 0))
    (hQ_int : IntegrableOn (fun t : ℝ ↦ g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) (Set.Ioi 0))
    (hR_int : IntegrableOn (fun t : ℝ ↦ |g (t / T)| * ‖contourRemainderQ W x t‖ *
      ‖poleResidueR W x t‖) (Set.Ioi 0))
    (hZ_int : IntegrableOn (fun t : ℝ ↦ |g (t / T)| * ‖contourRemainderQ W x t‖ *
      ‖zeroResidueZ W x t‖) (Set.Ioi 0)) :
    (∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) -
      2 * (∫ t in Set.Ioi (0 : ℝ),
        |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖) -
      2 * (∫ t in Set.Ioi (0 : ℝ),
        |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖zeroResidueZ W x t‖) ≤
    ∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖dirichletPoly W x t‖ ^ 2 := by
  have hlin : (∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) -
      2 * (∫ t in Set.Ioi (0 : ℝ),
        |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖) -
      2 * (∫ t in Set.Ioi (0 : ℝ),
        |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖zeroResidueZ W x t‖) =
      ∫ t in Set.Ioi (0 : ℝ),
        (g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 -
          2 * (|g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖) -
          2 * (|g (t / T)| * ‖contourRemainderQ W x t‖ * ‖zeroResidueZ W x t‖)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    have hsub1 : (∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) -
        (∫ t in Set.Ioi (0 : ℝ),
          2 * (|g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖)) =
        ∫ t in Set.Ioi (0 : ℝ),
          (g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 -
            2 * (|g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖)) :=
      (MeasureTheory.integral_sub hQ_int (hR_int.const_mul 2)).symm
    rw [hsub1]
    exact (MeasureTheory.integral_sub (hQ_int.sub (hR_int.const_mul 2))
      (hZ_int.const_mul 2)).symm
  rw [hlin]
  refine MeasureTheory.setIntegral_mono_on
    ((hQ_int.sub (hR_int.const_mul 2)).sub (hZ_int.const_mul 2)) hP measurableSet_Ioi
    fun t _ ↦ ?_
  have h1 := norm_sq_sub_two_mul_le_norm_sq_add (contourRemainderQ W x t)
    (poleResidueR W x t - zeroResidueZ W x t)
  have h2 : contourRemainderQ W x t + (poleResidueR W x t - zeroResidueZ W x t) =
      dirichletPoly W x t := by linear_combination -(hP_eq t)
  rw [h2] at h1
  have htri : ‖poleResidueR W x t - zeroResidueZ W x t‖ ≤
      ‖poleResidueR W x t‖ + ‖zeroResidueZ W x t‖ := norm_sub_le _ _
  have hpt : ‖contourRemainderQ W x t‖ ^ 2 -
      2 * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖ -
      2 * ‖contourRemainderQ W x t‖ * ‖zeroResidueZ W x t‖ ≤
      ‖dirichletPoly W x t‖ ^ 2 := by
    nlinarith [norm_nonneg (contourRemainderQ W x t)]
  have hg_abs : |g (t / T)| = g (t / T) := abs_of_nonneg (hg_nn _)
  rw [hg_abs]
  nlinarith [hg_nn (t / T)]

/-! ### Asymptotics for `J_W(x)` (`(6.6)` and `(6.9)`) -/

/-- **Equation `(6.6)`**: under `ZetaRatiosHypothesis ϑ ν`,
`J_W(x) = 𝔖(h) K_{W, a} + O_{h, W, ε}(x^{-Δ(ϑ) + ε})` for `0 < ε < Δ(ϑ)`. -/
theorem shiftedCorrelation_asymptotic {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ) (hϑ_hi : ϑ < thetaStar)
    (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4) (hrat : ZetaRatiosHypothesis ϑ ν)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < delta ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |shiftedCorrelation h W x - singularSeries h * shiftWeightedIntegral h W| ≤
        C * x ^ (-delta ϑ + ε) := by
  have hε_lt_78 : ε < 7 / 8 - ϑ := hε_hi.trans (delta_lt_seven_eighths_sub hϑ_hi)
  obtain ⟨X_sep, hX_sep2, hsep⟩ := weightedMoment_eq_diagonal_add_sub_shifted hh hW
  obtain ⟨C_Q, x_Q, hC_Q, hx_Q, hQ⟩ := contourRemainder_weighted_mean_sq_evaluated
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW hε_lo hε_lt_78
  obtain ⟨C_Zp, x_Zp, hC_Zp, hx_Zp, hZp⟩ := mixedZero_integral_le
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW (Or.inl rfl) hε_lo
  obtain ⟨C_Zm, x_Zm, hC_Zm, hx_Zm, hZm⟩ := mixedZero_integral_le
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW (Or.inr rfl) hε_lo
  obtain ⟨C_Rp, x_Rp, hC_Rp, hx_Rp, hRp⟩ := mixedPole_integral_le
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW (Or.inl rfl)
  obtain ⟨C_Rm, x_Rm, hC_Rm, hx_Rm, hRm⟩ := mixedPole_integral_le
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW (Or.inr rfl)
  let C_Z : ℝ := max C_Zp C_Zm
  let C_R : ℝ := max C_Rp C_Rm
  let X₀ : ℝ := max X_sep (max x_Q (max x_Zp (max x_Zm (max x_Rp x_Rm))))
  have hX₀_ge2 : 2 ≤ X₀ := (le_max_left _ _).trans' hX_sep2
  let C : ℝ := (C_Q + 2 * C_R + 2 * C_Z) / (2 * Real.pi)
  have hC_pos : 0 < C := by
    have : 0 < C_Q := hC_Q
    have : 0 < C_R := lt_of_lt_of_le hC_Rp (le_max_left _ _)
    have : 0 < C_Z := lt_of_lt_of_le hC_Zp (le_max_left _ _)
    dsimp only [C]; positivity
  refine ⟨C, X₀, hC_pos, hX₀_ge2, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀_ge2.trans hx
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  let T : ℝ := 2 * Real.pi * x
  have hT_pos : 0 < T := by positivity
  have hx_sep : X_sep ≤ x := (le_max_left _ _).trans hx
  have hx_Q' : x_Q ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_Zp' : x_Zp ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_Zm' : x_Zm ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hx
  have hx_Rp' : x_Rp ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hx
  have hx_Rm' : x_Rm ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hx
  obtain ⟨hI_plus, hI_minus⟩ := hsep x hx_sep
  obtain ⟨hint_Qp, hint_Qm, hbd_Qp, hbd_Qm⟩ := hQ x hx_Q'
  obtain ⟨hint_Zp, hbd_Zp⟩ := hZp x hx_Zp'
  obtain ⟨hint_Zm, hbd_Zm⟩ := hZm x hx_Zm'
  obtain ⟨hint_Rp, hbd_Rp⟩ := hRp x hx_Rp'
  obtain ⟨hint_Rm, hbd_Rm⟩ := hRm x hx_Rm'
  have hint_Pp := integrableOn_timeWeight_mul_norm_sq_dirichletPoly hW (Or.inl rfl) x hT_pos
  have hint_Pm := integrableOn_timeWeight_mul_norm_sq_dirichletPoly hW (Or.inr rfl) x hT_pos
  have hP_eq : ∀ t : ℝ, dirichletPoly W x t =
      contourRemainderQ W x t + poleResidueR W x t - zeroResidueZ W x t :=
    fun t ↦ dirichletPoly_eq_contourRemainder_add_pole_sub_zero hϑ_lo hϑ_hi hν_lo hν_hi
      hrat hh hW hx_pos t
  have hlow_p := weightedMoment_lower_bound (timeWeightPlus_nonneg h) hP_eq hint_Pp hint_Qp
    hint_Rp hint_Zp
  have hlow_m := weightedMoment_lower_bound (timeWeightMinus_nonneg h) hP_eq hint_Pm hint_Qm
    hint_Rm hint_Zm
  rw [← weightedMomentPlus_def, hI_plus] at hlow_p
  rw [← weightedMomentMinus_def, hI_minus] at hlow_m
  have hQp_lo := (abs_le.mp hbd_Qp).1
  have hQm_lo := (abs_le.mp hbd_Qm).1
  set E : ℝ := x ^ (1 - delta ϑ + ε)
  have hT_err : |T * (shiftedCorrelation h W x - singularSeries h * shiftWeightedIntegral h W)| ≤
      C_Q * x ^ (ϑ + 1 / 8 + ε) + 2 * C_R * x ^ (-(23 / 16 : ℝ)) + 2 * C_Z * E := by
    have hRp' : ∫ t in Set.Ioi (0 : ℝ),
        |timeWeightPlus h (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖ ≤
        C_R * x ^ (-(23 / 16 : ℝ)) :=
      hbd_Rp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _))
    have hRm' : ∫ t in Set.Ioi (0 : ℝ),
        |timeWeightMinus h (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖ ≤
        C_R * x ^ (-(23 / 16 : ℝ)) :=
      hbd_Rm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _))
    have hZp' : ∫ t in Set.Ioi (0 : ℝ),
        |timeWeightPlus h (t / T)| * ‖contourRemainderQ W x t‖ * ‖zeroResidueZ W x t‖ ≤
        C_Z * E :=
      hbd_Zp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _))
    have hZm' : ∫ t in Set.Ioi (0 : ℝ),
        |timeWeightMinus h (t / T)| * ‖contourRemainderQ W x t‖ * ‖zeroResidueZ W x t‖ ≤
        C_Z * E :=
      hbd_Zm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _))
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · dsimp only [T] at hQp_lo hlow_p ⊢
      linarith
    · dsimp only [T] at hQm_lo hlow_m ⊢
      linarith
  have hexp_1 : ϑ + 1 / 8 + ε ≤ 1 - delta ϑ + ε := by
    have := delta_lt_seven_eighths_sub hϑ_hi
    linarith
  have hexp_2 : -(23 / 16 : ℝ) ≤ 1 - delta ϑ + ε := by
    have h1 := delta_lt_seven_eighths_sub hϑ_hi
    linarith
  have hpow_1 : x ^ (ϑ + 1 / 8 + ε) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hx1 hexp_1
  have hpow_2 : x ^ (-(23 / 16 : ℝ)) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hx1 hexp_2
  have hC_R_nn : 0 ≤ C_R := (hC_Rp.trans_le (le_max_left _ _)).le
  have hC_Z_nn : 0 ≤ C_Z := (hC_Zp.trans_le (le_max_left _ _)).le
  have hT_err2 : |T * (shiftedCorrelation h W x - singularSeries h * shiftWeightedIntegral h W)| ≤
      (C_Q + 2 * C_R + 2 * C_Z) * E := by
    have ht1 : C_Q * x ^ (ϑ + 1 / 8 + ε) ≤ C_Q * E :=
      mul_le_mul_of_nonneg_left hpow_1 hC_Q.le
    have ht2 : 2 * C_R * x ^ (-(23 / 16 : ℝ)) ≤ 2 * C_R * E :=
      mul_le_mul_of_nonneg_left hpow_2 (by positivity)
    have hadd : C_Q * x ^ (ϑ + 1 / 8 + ε) + 2 * C_R * x ^ (-(23 / 16 : ℝ)) + 2 * C_Z * E ≤
        C_Q * E + 2 * C_R * E + 2 * C_Z * E :=
      add_le_add (add_le_add ht1 ht2) le_rfl
    exact (hT_err.trans hadd).trans_eq (by ring)
  rw [abs_mul, abs_of_pos hT_pos, ← le_div_iff₀' hT_pos] at hT_err2
  have hdiv_eq : (C_Q + 2 * C_R + 2 * C_Z) * E / T =
      C * x ^ (-delta ϑ + ε) := by
    have hpow_div : E / x = x ^ (-delta ϑ + ε) := by
      dsimp only [E]
      rw [show 1 - delta ϑ + ε = (-delta ϑ + ε) + 1 by ring, Real.rpow_add hx_pos,
        Real.rpow_one, mul_div_cancel_right₀ _ hx_pos.ne']
    dsimp only [C, T]
    calc (C_Q + 2 * C_R + 2 * C_Z) * E / (2 * Real.pi * x)
        = ((C_Q + 2 * C_R + 2 * C_Z) / (2 * Real.pi)) * (E / x) := by ring
      _ = ((C_Q + 2 * C_R + 2 * C_Z) / (2 * Real.pi)) * x ^ (-delta ϑ + ε) := by rw [hpow_div]
  exact hT_err2.trans_eq hdiv_eq

/-- **Equation `(6.9)`**: assuming `ZetaRatiosHypothesis ϑ ν` and `RiemannHypothesis`,
`J_W(x) = 𝔖(h) K_{W, a} + O_{h, W, ε}(x^{ϑ - 7/8 + ε})` for `0 < ε < 7/8 - ϑ`. -/
theorem shiftedCorrelation_asymptotic_of_RH {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) (hRH : RiemannHypothesis)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |shiftedCorrelation h W x - singularSeries h * shiftWeightedIntegral h W| ≤
        C * x ^ (ϑ - 7 / 8 + ε) := by
  obtain ⟨X_sep, hX_sep2, hsep⟩ := weightedMoment_eq_diagonal_add_sub_shifted hh hW
  obtain ⟨C_Q, x_Q, hC_Q, hx_Q, hQ⟩ := contourRemainder_weighted_mean_sq_evaluated
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW hε_lo hε_hi
  obtain ⟨C_Rp, x_Rp, hC_Rp, hx_Rp, hRp⟩ := mixedPole_integral_le
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW (Or.inl rfl)
  obtain ⟨C_Rm, x_Rm, hC_Rm, hx_Rm, hRm⟩ := mixedPole_integral_le
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW (Or.inr rfl)
  let C_R : ℝ := max C_Rp C_Rm
  let X₀ : ℝ := max X_sep (max x_Q (max x_Rp x_Rm))
  have hX₀_ge2 : 2 ≤ X₀ := (le_max_left _ _).trans' hX_sep2
  let C : ℝ := (C_Q + 2 * C_R) / (2 * Real.pi)
  have hC_pos : 0 < C := by
    have : 0 < C_Q := hC_Q
    have : 0 < C_R := lt_of_lt_of_le hC_Rp (le_max_left _ _)
    dsimp only [C]; positivity
  refine ⟨C, X₀, hC_pos, hX₀_ge2, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀_ge2.trans hx
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  let T : ℝ := 2 * Real.pi * x
  have hT_pos : 0 < T := by positivity
  have hx_sep : X_sep ≤ x := (le_max_left _ _).trans hx
  have hx_Q' : x_Q ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_Rp' : x_Rp ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_Rm' : x_Rm ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  obtain ⟨hI_plus, hI_minus⟩ := hsep x hx_sep
  obtain ⟨hint_Qp, hint_Qm, hbd_Qp, hbd_Qm⟩ := hQ x hx_Q'
  obtain ⟨hint_Rp, hbd_Rp⟩ := hRp x hx_Rp'
  obtain ⟨hint_Rm, hbd_Rm⟩ := hRm x hx_Rm'
  have hint_Pp := integrableOn_timeWeight_mul_norm_sq_dirichletPoly hW (Or.inl rfl) x hT_pos
  have hint_Pm := integrableOn_timeWeight_mul_norm_sq_dirichletPoly hW (Or.inr rfl) x hT_pos
  have hlower_RH : ∀ g : ℝ → ℝ, (∀ u, 0 ≤ g u) →
      IntegrableOn (fun t : ℝ ↦ g (t / T) * ‖dirichletPoly W x t‖ ^ 2) (Set.Ioi 0) →
      IntegrableOn (fun t : ℝ ↦ g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) (Set.Ioi 0) →
      IntegrableOn (fun t : ℝ ↦ |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖)
        (Set.Ioi 0) →
      (∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) -
        2 * (∫ t in Set.Ioi (0 : ℝ),
          |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖) ≤
      ∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖dirichletPoly W x t‖ ^ 2 := by
    intro g hg_nn hP hQ_int hR_int
    have hlin : (∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) -
        2 * (∫ t in Set.Ioi (0 : ℝ),
          |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖) =
        ∫ t in Set.Ioi (0 : ℝ),
          (g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 -
            2 * (|g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖)) := by
      rw [← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_sub hQ_int (hR_int.const_mul 2)]
    rw [hlin]
    refine MeasureTheory.setIntegral_mono_on (hQ_int.sub (hR_int.const_mul 2)) hP measurableSet_Ioi
      fun t _ ↦ ?_
    have hP_eq := dirichletPoly_eq_contourRemainder_add_pole_sub_zero hϑ_lo hϑ_hi hν_lo hν_hi
      hrat hh hW hx_pos t
    rw [zeroResidueZ_eq_zero_of_RH hRH W x t, sub_zero] at hP_eq
    have h1 := norm_sq_sub_two_mul_le_norm_sq_add (contourRemainderQ W x t) (poleResidueR W x t)
    rw [← hP_eq] at h1
    have hg_abs : |g (t / T)| = g (t / T) := abs_of_nonneg (hg_nn _)
    rw [hg_abs]
    nlinarith [hg_nn (t / T)]
  have hlow_p := hlower_RH (timeWeightPlus h) (timeWeightPlus_nonneg h) hint_Pp hint_Qp hint_Rp
  have hlow_m := hlower_RH (timeWeightMinus h) (timeWeightMinus_nonneg h) hint_Pm hint_Qm hint_Rm
  rw [← weightedMomentPlus_def, hI_plus] at hlow_p
  rw [← weightedMomentMinus_def, hI_minus] at hlow_m
  have hQp_lo := (abs_le.mp hbd_Qp).1
  have hQm_lo := (abs_le.mp hbd_Qm).1
  have hT_err : |T * (shiftedCorrelation h W x - singularSeries h * shiftWeightedIntegral h W)| ≤
      C_Q * x ^ (ϑ + 1 / 8 + ε) + 2 * C_R * x ^ (-(23 / 16 : ℝ)) := by
    have hRp' : ∫ t in Set.Ioi (0 : ℝ),
        |timeWeightPlus h (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖ ≤
        C_R * x ^ (-(23 / 16 : ℝ)) :=
      hbd_Rp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _))
    have hRm' : ∫ t in Set.Ioi (0 : ℝ),
        |timeWeightMinus h (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖ ≤
        C_R * x ^ (-(23 / 16 : ℝ)) :=
      hbd_Rm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _))
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · dsimp only [T] at hQp_lo hlow_p ⊢
      linarith
    · dsimp only [T] at hQm_lo hlow_m ⊢
      linarith
  have hpow_2 : x ^ (-(23 / 16 : ℝ)) ≤ x ^ (ϑ + 1 / 8 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hC_R_nn : 0 ≤ C_R := (hC_Rp.trans_le (le_max_left _ _)).le
  have hT_err2 : |T * (shiftedCorrelation h W x - singularSeries h * shiftWeightedIntegral h W)| ≤
      (C_Q + 2 * C_R) * x ^ (ϑ + 1 / 8 + ε) := by
    calc |T * (shiftedCorrelation h W x - singularSeries h * shiftWeightedIntegral h W)|
        ≤ C_Q * x ^ (ϑ + 1 / 8 + ε) + 2 * C_R * x ^ (-(23 / 16 : ℝ)) := hT_err
      _ ≤ C_Q * x ^ (ϑ + 1 / 8 + ε) + 2 * C_R * x ^ (ϑ + 1 / 8 + ε) := by gcongr
      _ = (C_Q + 2 * C_R) * x ^ (ϑ + 1 / 8 + ε) := by ring
  rw [abs_mul, abs_of_pos hT_pos, ← le_div_iff₀' hT_pos] at hT_err2
  have hdiv_eq : (C_Q + 2 * C_R) * x ^ (ϑ + 1 / 8 + ε) / T =
      C * x ^ (ϑ - 7 / 8 + ε) := by
    have hpow_div : x ^ (ϑ + 1 / 8 + ε) / x = x ^ (ϑ - 7 / 8 + ε) := by
      rw [show ϑ + 1 / 8 + ε = (ϑ - 7 / 8 + ε) + 1 by ring, Real.rpow_add hx_pos,
        Real.rpow_one, mul_div_cancel_right₀ _ hx_pos.ne']
    dsimp only [C, T]
    calc (C_Q + 2 * C_R) * x ^ (ϑ + 1 / 8 + ε) / (2 * Real.pi * x)
        = ((C_Q + 2 * C_R) / (2 * Real.pi)) * (x ^ (ϑ + 1 / 8 + ε) / x) := by ring
      _ = ((C_Q + 2 * C_R) / (2 * Real.pi)) * x ^ (ϑ - 7 / 8 + ε) := by rw [hpow_div]
  exact hT_err2.trans_eq hdiv_eq

/-! ### Weight Replacement and Substitution `W = V / √a` -/

private lemma abs_shiftedCorrelation_sub_sum_le {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |shiftedCorrelation h W x -
        ∑ n ∈ Finset.Icc 1 (Nat.floor (kappa h * x)),
          (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 *
            shiftWeightA h ((n : ℝ) / x)| ≤
        C * x ^ (-(1 / 2 : ℝ)) := by
  have hW_supp : ∀ u : ℝ, W u ≠ 0 → u ∈ Set.Ioo 1 (kappa h) :=
    fun u hu ↦ hW.2.2 (subset_tsupport W (Function.mem_support.mpr hu))
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
  have hkappa_lt2 : kappa h < 2 := by
    rw [kappa_def]
    have : 1 / (25 * (h : ℝ)) ≤ 1 / 25 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  obtain ⟨M₀_W, hM₀_W⟩ := hW.2.1.exists_bound_of_continuous hW.1.continuous
  let MW : ℝ := max M₀_W 1
  have hMW_pos : 0 < MW := by dsimp only [MW]; positivity
  have hMW : ∀ u : ℝ, ‖W u‖ ≤ MW := fun u ↦ (hM₀_W u).trans (le_max_left _ _)
  obtain ⟨M₀_W', hM₀_W'⟩ :=
    hW.2.1.deriv.exists_bound_of_continuous (hW.1.continuous_deriv (by simp))
  let MW' : ℝ := max M₀_W' 1
  have hMW'_pos : 0 < MW' := by dsimp only [MW']; positivity
  have hMW' : ∀ u : ℝ, ‖deriv W u‖ ≤ MW' := fun u ↦ (hM₀_W' u).trans (le_max_left _ _)
  have hH_comp : HasCompactSupport fourierKernelH := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 4 : ℝ))
      (b := 1 / 4)) fun v hv ↦ ?_
    rw [Set.mem_Icc]
    by_contra hnot
    have hgt : 1 / 4 < |v| := by
      rcases lt_or_ge v (-(1 / 4 : ℝ)) with hlt | hge
      · rw [abs_of_neg (by linarith)]; linarith
      · have hv_gt : 1 / 4 < v := by_contra fun hle ↦ hnot ⟨hge, not_lt.mp hle⟩
        rw [abs_of_pos (by linarith)]; exact hv_gt
    exact hv (fourierKernelH_eq_zero hgt)
  obtain ⟨M₀_H, hM₀_H⟩ := hH_comp.exists_bound_of_continuous fourierKernelH_contDiff.continuous
  let MH : ℝ := max M₀_H 1
  have hMH_pos : 0 < MH := by dsimp only [MH]; positivity
  have hMH : ∀ v : ℝ, ‖fourierKernelH v‖ ≤ MH := fun v ↦ (hM₀_H v).trans (le_max_left _ _)
  obtain ⟨M₀_H', hM₀_H'⟩ :=
    hH_comp.deriv.exists_bound_of_continuous
      (fourierKernelH_contDiff.continuous_deriv (by simp))
  let MH' : ℝ := max M₀_H' 1
  have hMH'_pos : 0 < MH' := by dsimp only [MH']; positivity
  have hMH' : ∀ v : ℝ, ‖deriv fourierKernelH v‖ ≤ MH' := fun v ↦ (hM₀_H' v).trans (le_max_left _ _)
  have hW_lip : ∀ u v : ℝ, |W u - W v| ≤ MW' * |u - v| := fun u v ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hW.1.differentiable (by simp)).differentiableAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using hMW' z)
      (Set.mem_univ v) (Set.mem_univ u)
    simpa [Real.norm_eq_abs] using h
  have hH_lip : ∀ u v : ℝ, |fourierKernelH u - fourierKernelH v| ≤ MH' * |u - v| := fun u v ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (fourierKernelH_contDiff.differentiable (by simp)).differentiableAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using hMH' z)
      (Set.mem_univ v) (Set.mem_univ u)
    simpa [Real.norm_eq_abs] using h
  let K_term : ℝ := (1 / 2 : ℝ) * (MW ^ 2 * MH * ((h : ℝ) / 2) +
    MW * MH * MW' * (h : ℝ) + MW ^ 2 * MH' * ((h : ℝ) ^ 2 / 2))
  let C : ℝ := 2 * K_term * (4 * ((h : ℝ) + 2) * 16) + 1
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  let S₁ := Finset.Icc 1 (Nat.floor (2 * x))
  let S₂ := Finset.Icc 1 (Nat.floor (kappa h * x))
  have hS₂_sub : S₂ ⊆ S₁ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (by nlinarith))
  have hsum₂_eq :
      (∑ n ∈ S₂, (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 *
        shiftWeightA h ((n : ℝ) / x)) =
      ∑ n ∈ S₁, (1 / 2 : ℝ) * ((Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 *
        fourierKernelH ((h : ℝ) * x / (n : ℝ) - (h : ℝ))) := by
    rw [← Finset.sum_subset hS₂_sub fun n hn hnot ↦ ?_]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [shiftWeightA_def]
      have hdiv : (h : ℝ) / ((n : ℝ) / x) = (h : ℝ) * x / (n : ℝ) := by field_simp [hx_pos.ne']
      rw [hdiv]; ring
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hgt : kappa h * x < (n : ℝ) := by
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (not_lt.mp hle)⟩)
      have hW0 : W ((n : ℝ) / x) = 0 := by
        by_contra hne
        exact absurd ((div_lt_iff₀ hx_pos).mp (hW_supp _ hne).2) (not_lt.mpr hgt.le)
      simp [hW0]
  rw [shiftedCorrelation_def, hsum₂_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ n ∈ S₁,
      ‖(1 / 2 : ℝ) * ((Λ n * Λ (n + h) / Real.sqrt ((n : ℝ) * ((n : ℝ) + (h : ℝ)))) *
          W ((n : ℝ) / x) * W (((n : ℝ) + (h : ℝ)) / x) *
          fourierKernelH (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ))) -
        (1 / 2 : ℝ) * ((Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 *
          fourierKernelH ((h : ℝ) * x / (n : ℝ) - (h : ℝ)))‖ ≤
      (Λ n * Λ (n + h)) * (K_term / x ^ 2) := by
    intro n hn
    rw [Real.norm_eq_abs]
    by_cases hW0 : W ((n : ℝ) / x) = 0
    · simp only [hW0, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hnx_gt1 : 1 < (n : ℝ) / x := (hW_supp _ hW0).1
      have hx_lt_n : x < (n : ℝ) := (one_lt_div hx_pos).mp hnx_gt1
      have hLam_nn : 0 ≤ Λ n * Λ (n + h) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
      let s_rt : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) + (h : ℝ)))
      have hs_ge_n : (n : ℝ) ≤ s_rt := by
        rw [← Real.sqrt_sq hn_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hs_pos : 0 < s_rt := hn_pos.trans_le hs_ge_n
      have h1_diff : |1 / s_rt - 1 / (n : ℝ)| ≤ ((h : ℝ) / 2) / x ^ 2 := by
        have hsq_eq : s_rt ^ 2 - (n : ℝ) ^ 2 = (n : ℝ) * (h : ℝ) := by
          dsimp only [s_rt]
          rw [Real.sq_sqrt (by positivity)]
          ring
        have hident : 1 / (n : ℝ) - 1 / s_rt =
            (n : ℝ) * (h : ℝ) / ((n : ℝ) * s_rt * (s_rt + (n : ℝ))) := by
          have hsum_pos : 0 < s_rt + (n : ℝ) := by linarith
          field_simp [hn_pos.ne', hs_pos.ne', hsum_pos.ne']
          linarith
        have hnn_diff : 0 ≤ 1 / (n : ℝ) - 1 / s_rt := by
          rw [hident]; positivity
        rw [abs_sub_comm, abs_of_nonneg hnn_diff, hident]
        have hden : 2 * x ^ 2 * (n : ℝ) ≤ (n : ℝ) * s_rt * (s_rt + (n : ℝ)) := by
          have : x ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_lt_n.le 2
          nlinarith
        have hnum_div : (n : ℝ) * (h : ℝ) / ((n : ℝ) * s_rt * (s_rt + (n : ℝ))) ≤
            (n : ℝ) * (h : ℝ) / (2 * x ^ 2 * (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have hcancel : (n : ℝ) * (h : ℝ) / (2 * x ^ 2 * (n : ℝ)) = ((h : ℝ) / 2) / x ^ 2 := by
          field_simp [hn_pos.ne', hx_pos.ne']
        exact hnum_div.trans_eq hcancel
      have h2_diff : |W (((n : ℝ) + (h : ℝ)) / x) - W ((n : ℝ) / x)| ≤ MW' * (h : ℝ) / x := by
        have hsub : ((n : ℝ) + (h : ℝ)) / x - (n : ℝ) / x = (h : ℝ) / x := by
          field_simp [hx_pos.ne']; ring
        calc |W (((n : ℝ) + (h : ℝ)) / x) - W ((n : ℝ) / x)|
            ≤ MW' * |((n : ℝ) + (h : ℝ)) / x - (n : ℝ) / x| := hW_lip _ _
          _ = MW' * ((h : ℝ) / x) := by rw [hsub, abs_of_pos (by positivity)]
          _ = MW' * (h : ℝ) / x := by ring
      have h3_diff : |fourierKernelH (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ)) -
          fourierKernelH ((h : ℝ) * x / (n : ℝ) - (h : ℝ))| ≤ MH' * ((h : ℝ) ^ 2 / 2) / x := by
        let y : ℝ := (h : ℝ) / (n : ℝ)
        have hy_pos : 0 < y := by positivity
        have hlog_ub : Real.log (1 + y) ≤ y := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + y)]
        have hlog_lb : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
          have hint1 : IntervalIntegrable (fun t : ℝ ↦ 1 - t) volume 0 y :=
            (continuous_const.sub continuous_id).intervalIntegrable 0 y
          have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 + t)⁻¹) volume 0 y :=
            ContinuousOn.intervalIntegrable_of_Icc hy_pos.le
              (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by linarith [ht.1])
          have hmono := intervalIntegral.integral_mono_on hy_pos.le hint1 hint2 fun t ht ↦ by
            rw [inv_eq_one_div, le_div_iff₀ (by linarith [ht.1])]
            nlinarith [sq_nonneg t]
          have hL : (∫ t in (0 : ℝ)..y, 1 - t) = y - y ^ 2 / 2 := by
            have hsub : (∫ t in (0 : ℝ)..y, (1 : ℝ) - t) =
                (∫ _ in (0 : ℝ)..y, (1 : ℝ)) - ∫ t in (0 : ℝ)..y, t :=
              intervalIntegral.integral_sub intervalIntegrable_const
                (continuous_id.intervalIntegrable 0 y)
            rw [hsub, intervalIntegral.integral_const, integral_id]
            simp
          have hR : (∫ t in (0 : ℝ)..y, (1 + t)⁻¹) = Real.log (1 + y) := by
            have h := integral_inv_of_pos (a := (1 : ℝ)) (b := 1 + y) (by norm_num) (by linarith)
            rw [div_one] at h
            simpa [intervalIntegral.integral_comp_add_left (fun t : ℝ ↦ t⁻¹) 1] using h
          linarith
        have harg_diff : |(x * Real.log (1 + y) - (h : ℝ)) - ((h : ℝ) * x / (n : ℝ) - (h : ℝ))| ≤
            ((h : ℝ) ^ 2 / 2) / x := by
          have heq : (x * Real.log (1 + y) - (h : ℝ)) - ((h : ℝ) * x / (n : ℝ) - (h : ℝ)) =
              -(x * (y - Real.log (1 + y))) := by
            dsimp only [y]; field_simp [hn_pos.ne']; ring
          rw [heq, abs_neg, abs_of_nonneg (mul_nonneg hx_pos.le (sub_nonneg.mpr hlog_ub))]
          calc x * (y - Real.log (1 + y))
              ≤ x * (y ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
            _ = (h : ℝ) ^ 2 / 2 * (x / (n : ℝ) ^ 2) := by dsimp only [y]; ring
            _ ≤ (h : ℝ) ^ 2 / 2 * (1 / x) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hx_pos]
                nlinarith
            _ = ((h : ℝ) ^ 2 / 2) / x := by ring
        calc |fourierKernelH (x * Real.log (1 + y) - (h : ℝ)) -
              fourierKernelH ((h : ℝ) * x / (n : ℝ) - (h : ℝ))|
            ≤ MH' * |(x * Real.log (1 + y) - (h : ℝ)) - ((h : ℝ) * x / (n : ℝ) - (h : ℝ))| :=
              hH_lip _ _
          _ ≤ MH' * (((h : ℝ) ^ 2 / 2) / x) := mul_le_mul_of_nonneg_left harg_diff hMH'_pos.le
          _ = MH' * ((h : ℝ) ^ 2 / 2) / x := by ring
      let w₁ := W ((n : ℝ) / x)
      let w₂ := W (((n : ℝ) + (h : ℝ)) / x)
      let H₁ := fourierKernelH (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ))
      let H₂ := fourierKernelH ((h : ℝ) * x / (n : ℝ) - (h : ℝ))
      have hfactor : (1 / 2 : ℝ) * ((Λ n * Λ (n + h) / s_rt) * w₁ * w₂ * H₁) -
          (1 / 2 : ℝ) * ((Λ n * Λ (n + h) / (n : ℝ)) * w₁ ^ 2 * H₂) =
          (Λ n * Λ (n + h)) * ((1 / 2 : ℝ) * ((1 / s_rt - 1 / (n : ℝ)) * (w₁ * w₂ * H₁) +
            (1 / (n : ℝ)) * (w₁ * (w₂ - w₁) * H₁) +
            (1 / (n : ℝ)) * (w₁ ^ 2 * (H₁ - H₂)))) := by ring
      rw [hfactor, abs_mul, abs_of_nonneg hLam_nn]
      refine mul_le_mul_of_nonneg_left ?_ hLam_nn
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hinv_n : |1 / (n : ℝ)| ≤ 1 / x := by
        rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le hx_pos hx_lt_n.le
      have hp1 : |(1 / s_rt - 1 / (n : ℝ)) * (w₁ * w₂ * H₁)| ≤
          MW ^ 2 * MH * ((h : ℝ) / 2) / x ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |1 / s_rt - 1 / (n : ℝ)| * (|w₁| * |w₂| * |H₁|)
            ≤ (((h : ℝ) / 2) / x ^ 2) * (MW * MW * MH) := by
              gcongr
              · exact hMW _
              · exact hMW _
              · exact hMH _
          _ = MW ^ 2 * MH * ((h : ℝ) / 2) / x ^ 2 := by ring
      have hp2 : |(1 / (n : ℝ)) * (w₁ * (w₂ - w₁) * H₁)| ≤
          MW * MH * MW' * (h : ℝ) / x ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |1 / (n : ℝ)| * (|w₁| * |w₂ - w₁| * |H₁|)
            ≤ (1 / x) * (MW * (MW' * (h : ℝ) / x) * MH) := by
              gcongr
              · exact hMW _
              · exact hMH _
          _ = MW * MH * MW' * (h : ℝ) / x ^ 2 := by ring
      have hp3 : |(1 / (n : ℝ)) * (w₁ ^ 2 * (H₁ - H₂))| ≤
          MW ^ 2 * MH' * ((h : ℝ) ^ 2 / 2) / x ^ 2 := by
        rw [abs_mul, abs_mul, abs_pow]
        calc |1 / (n : ℝ)| * (|w₁| ^ 2 * |H₁ - H₂|)
            ≤ (1 / x) * (MW ^ 2 * (MH' * ((h : ℝ) ^ 2 / 2) / x)) := by
              gcongr
              exact hMW _
          _ = MW ^ 2 * MH' * ((h : ℝ) ^ 2 / 2) / x ^ 2 := by ring
      have htri3 : |(1 / s_rt - 1 / (n : ℝ)) * (w₁ * w₂ * H₁) +
          (1 / (n : ℝ)) * (w₁ * (w₂ - w₁) * H₁) +
          (1 / (n : ℝ)) * (w₁ ^ 2 * (H₁ - H₂))| ≤
          |(1 / s_rt - 1 / (n : ℝ)) * (w₁ * w₂ * H₁)| +
          |(1 / (n : ℝ)) * (w₁ * (w₂ - w₁) * H₁)| +
          |(1 / (n : ℝ)) * (w₁ ^ 2 * (H₁ - H₂))| := by
        linarith [abs_add_le ((1 / s_rt - 1 / (n : ℝ)) * (w₁ * w₂ * H₁) +
            (1 / (n : ℝ)) * (w₁ * (w₂ - w₁) * H₁)) ((1 / (n : ℝ)) * (w₁ ^ 2 * (H₁ - H₂))),
          abs_add_le ((1 / s_rt - 1 / (n : ℝ)) * (w₁ * w₂ * H₁))
            ((1 / (n : ℝ)) * (w₁ * (w₂ - w₁) * H₁))]
      calc (1 / 2 : ℝ) * |(1 / s_rt - 1 / (n : ℝ)) * (w₁ * w₂ * H₁) +
            (1 / (n : ℝ)) * (w₁ * (w₂ - w₁) * H₁) +
            (1 / (n : ℝ)) * (w₁ ^ 2 * (H₁ - H₂))|
          ≤ (1 / 2 : ℝ) * (MW ^ 2 * MH * ((h : ℝ) / 2) / x ^ 2 +
            MW * MH * MW' * (h : ℝ) / x ^ 2 +
            MW ^ 2 * MH' * ((h : ℝ) ^ 2 / 2) / x ^ 2) := by linarith
        _ = K_term / x ^ 2 := by dsimp only [K_term]; ring
  have hlog_bd : ∀ n ∈ S₁, Λ n * Λ (n + h) ≤ 4 * ((h : ℝ) + 2) * (Real.log x) ^ 2 := by
    intro n hn
    have hn_le : (n : ℝ) ≤ 2 * x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hlog_n : Real.log n ≤ 2 * Real.log x := by
      calc Real.log n ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hn_le
        _ ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    have hlog_nh : Real.log (n + h) ≤ 2 * ((h : ℝ) + 2) * Real.log x := by
      have hnh_le : (n : ℝ) + (h : ℝ) ≤ ((h : ℝ) + 2) * x := by nlinarith
      have hpow_le : ((h : ℝ) + 2) * x ≤ x ^ (h + 2) := by
        have h1 : (h : ℝ) + 2 ≤ 2 ^ (h + 1) := by
          have hpow2 : ∀ m : ℕ, m + 2 ≤ 2 ^ (m + 1) := fun m ↦ by
            induction m with
            | zero => norm_num
            | succ k ih =>
                rw [pow_succ']
                have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
                omega
          exact_mod_cast hpow2 h
        have h2 : (2 : ℝ) ^ (h + 1) ≤ x ^ (h + 1) := pow_le_pow_left₀ (by norm_num) hx (h + 1)
        calc ((h : ℝ) + 2) * x ≤ x ^ (h + 1) * x :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hx_pos.le
          _ = x ^ (h + 2) := (pow_succ x (h + 1)).symm
      calc Real.log (n + h)
          ≤ Real.log (x ^ (h + 2)) := by
            have hcast : (n : ℝ) + (h : ℝ) ≤ x ^ (h + 2) := by linarith
            exact Real.log_le_log (by positivity) hcast
        _ = ((h + 2 : ℕ) : ℝ) * Real.log x := Real.log_pow x (h + 2)
        _ ≤ 2 * ((h : ℝ) + 2) * Real.log x := by push_cast; nlinarith [Real.log_nonneg hx1]
    have hnh1 : (1 : ℝ) ≤ (n : ℝ) + (h : ℝ) := by linarith
    calc Λ n * Λ (n + h)
        ≤ Real.log n * Real.log (n + h) := by
          have h1 : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
          have h2 : Λ (n + h) ≤ Real.log (n + h) := by
            simpa using ArithmeticFunction.vonMangoldt_le_log (n := n + h)
          exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg hn1)
      _ ≤ (2 * Real.log x) * (2 * ((h : ℝ) + 2) * Real.log x) :=
          mul_le_mul hlog_n hlog_nh (Real.log_nonneg hnh1)
            (mul_nonneg zero_le_two (Real.log_nonneg hx1))
      _ = 4 * ((h : ℝ) + 2) * (Real.log x) ^ 2 := by ring
  have hlog_sq_le : (Real.log x) ^ 2 ≤ 16 * x ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_rpow_div hx_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
    have h2 : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by linarith
    calc (Real.log x) ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg hx1) h2 2
      _ = 16 * (x ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 16 * x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hcard : (S₁.card : ℝ) ≤ 2 * x := by
    have : S₁.card ≤ Nat.floor (2 * x) := by simp [S₁]
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
  have hK_nn : 0 ≤ K_term := by dsimp only [K_term]; positivity
  calc ‖∑ n ∈ S₁, ((1 / 2 : ℝ) * ((Λ n * Λ (n + h) / Real.sqrt ((n : ℝ) * ((n : ℝ) + (h : ℝ)))) *
            W ((n : ℝ) / x) * W (((n : ℝ) + (h : ℝ)) / x) *
            fourierKernelH (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ))) -
          (1 / 2 : ℝ) * ((Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 *
            fourierKernelH ((h : ℝ) * x / (n : ℝ) - (h : ℝ))))‖
      ≤ ∑ n ∈ S₁, (Λ n * Λ (n + h)) * (K_term / x ^ 2) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
    _ ≤ ∑ _n ∈ S₁, (4 * ((h : ℝ) + 2) * (16 * x ^ (1 / 2 : ℝ))) * (K_term / x ^ 2) := by
        refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (hlog_bd n hn).trans (mul_le_mul_of_nonneg_left hlog_sq_le (by positivity))
    _ = (S₁.card : ℝ) * ((4 * ((h : ℝ) + 2) * (16 * x ^ (1 / 2 : ℝ))) * (K_term / x ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * x) * ((4 * ((h : ℝ) + 2) * (16 * x ^ (1 / 2 : ℝ))) * (K_term / x ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * K_term * (4 * ((h : ℝ) + 2) * 16)) * x ^ (-(1 / 2 : ℝ)) := by
        have hpow_comb : x * (x ^ (1 / 2 : ℝ) / x ^ 2) = x ^ (-(1 / 2 : ℝ)) := by
          have : x ^ (1 / 2 : ℝ) / x ^ 2 = x ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_sub hx_pos]; norm_num
          rw [this, show x * x ^ (-(3 / 2 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(3 / 2 : ℝ)) by
            rw [Real.rpow_one], ← Real.rpow_add hx_pos]
          norm_num
        calc (2 * x) * ((4 * ((h : ℝ) + 2) * (16 * x ^ (1 / 2 : ℝ))) * (K_term / x ^ 2))
            = (2 * K_term * (4 * ((h : ℝ) + 2) * 16)) * (x * (x ^ (1 / 2 : ℝ) / x ^ 2)) := by ring
          _ = (2 * K_term * (4 * ((h : ℝ) + 2) * 16)) * x ^ (-(1 / 2 : ℝ)) := by rw [hpow_comb]
    _ ≤ C * x ^ (-(1 / 2 : ℝ)) := by
        dsimp only [C]
        gcongr
        linarith

private lemma exists_divided_weight {h : ℕ} (hh : 1 ≤ h)
    {V : ℝ → ℝ} (hV : IsSmoothCompactWeight h V) :
    ∃ W : ℝ → ℝ, IsSmoothCompactWeight h W ∧
      ∀ u : ℝ, W u ^ 2 * shiftWeightA h u = V u ^ 2 := by
  let U : Set ℝ := Set.Ioo 1 (kappa h)
  let W : ℝ → ℝ := fun u ↦ if u ∈ U then V u / Real.sqrt (shiftWeightA h u) else 0
  have hU_open : IsOpen U := isOpen_Ioo
  have hU_sub_Ioi : U ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ zero_lt_one.trans hu.1
  have hV_zero_out : ∀ u : ℝ, u ∉ U → V u = 0 := fun u hu ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hu (hV.2.2 hmem)
  have ha_pos_on : ∀ u ∈ U, 0 < shiftWeightA h u := fun _ hu ↦ shiftWeightA_pos hh hu
  have ha_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) (shiftWeightA h) U :=
    (shiftWeightA_contDiffOn h).mono hU_sub_Ioi
  have hsqrt_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ Real.sqrt (shiftWeightA h u)) U :=
    ContDiffOn.sqrt ha_contDiffOn fun u hu ↦ (ha_pos_on u hu).ne'
  have hdiv_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u ↦ V u / Real.sqrt (shiftWeightA h u)) U :=
    hV.1.contDiffOn.div hsqrt_contDiffOn fun u hu ↦ (Real.sqrt_pos.mpr (ha_pos_on u hu)).ne'
  have hW_contDiff : ContDiff ℝ (⊤ : ℕ∞) W := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ U
    · exact (hdiv_contDiffOn.contDiffAt (hU_open.mem_nhds hu)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hu) fun v hv ↦ by
          simp only [W, hv, ↓reduceIte])
    · have hu_not_tsupp : u ∉ tsupport V := fun hmem ↦ hu (hV.2.2 hmem)
      have hopen_c : IsOpen (tsupport V)ᶜ := (isClosed_tsupport V).isOpen_compl
      have hev : W =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hu_not_tsupp] with v hv
        have hV0 : V v = 0 := image_eq_zero_of_notMem_tsupport hv
        dsimp only [W]
        split_ifs <;> simp [hV0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hsupp_sub : Function.support W ⊆ Function.support V := by
    intro u hu
    rw [Function.mem_support] at hu ⊢
    intro hV0
    apply hu
    dsimp only [W]
    split_ifs <;> simp [hV0]
  have hW_comp : HasCompactSupport W := hV.2.1.mono' (hsupp_sub.trans (subset_tsupport V))
  have hW_tsupp : tsupport W ⊆ U := (closure_mono hsupp_sub).trans hV.2.2
  refine ⟨W, ⟨hW_contDiff, hW_comp, hW_tsupp⟩, fun u ↦ ?_⟩
  dsimp only [W]
  split_ifs with hu
  · have ha_pos : 0 < shiftWeightA h u := ha_pos_on u hu
    rw [div_pow, Real.sq_sqrt ha_pos.le, div_mul_cancel₀ _ ha_pos.ne']
  · simp [hV_zero_out u hu]

/-! ### Main Propositions (`Proposition \ref{prop:localized}` and `\ref{prop:localized-RH}`) -/

/-- **`Proposition \ref{prop:localized}`, `(6.4)`**: under `ZetaRatiosHypothesis ϑ ν`, for every
real `V ∈ C_c^∞((1, κ_h))` and `0 < ε < Δ(ϑ)`,
`∑_{n ≥ 1} (Λ(n) Λ(n + h) / n) V(n / x)^2 =
  𝔖(h) ∫_0^∞ V(u)^2 du / u + O_{h, V, ε}(x^{-Δ(ϑ) + ε})`. -/
theorem localized_vonMangoldt_correlation_asymptotic {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {V : ℝ → ℝ} (hV : IsSmoothCompactWeight h V)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < delta ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedVonMangoldtSum h V x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u| ≤
        C * x ^ (-delta ϑ + ε) := by
  obtain ⟨W, hW, hW_eq⟩ := exists_divided_weight hh hV
  obtain ⟨C₁, x₁, hC₁, hx₁, hJ⟩ :=
    shiftedCorrelation_asymptotic hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW hε_lo hε_hi
  obtain ⟨C₂, hC₂, hrep⟩ := abs_shiftedCorrelation_sub_sum_le hh hW
  have hint_eq : shiftWeightedIntegral h W = ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u := by
    rw [shiftWeightedIntegral_def]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [hW_eq u]
  refine ⟨C₁ + C₂, x₁, by positivity, hx₁, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hx₁.trans hx
  have hx1 : 1 ≤ x := by linarith
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 (Nat.floor (kappa h * x)),
        (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 *
          shiftWeightA h ((n : ℝ) / x)) =
      smoothedVonMangoldtSum h V x := by
    rw [smoothedVonMangoldtSum_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, hW_eq ((n : ℝ) / x)]
  have hJ' := hJ x hx
  rw [hint_eq] at hJ'
  have hrep' := hrep x hx2
  rw [hsum_eq] at hrep'
  have hexp_le : -(1 / 2 : ℝ) ≤ -delta ϑ + ε := by
    have hlt := delta_lt_seven_eighths_sub hϑ_hi
    linarith
  have hpow_le : x ^ (-(1 / 2 : ℝ)) ≤ x ^ (-delta ϑ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
  have htri : |smoothedVonMangoldtSum h V x -
      singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u| ≤
      |shiftedCorrelation h W x - smoothedVonMangoldtSum h V x| +
        |shiftedCorrelation h W x - singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u| := by
    have : smoothedVonMangoldtSum h V x -
        singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u =
        -(shiftedCorrelation h W x - smoothedVonMangoldtSum h V x) +
          (shiftedCorrelation h W x - singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u) := by
      ring
    rw [this]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hterm_le : C₂ * x ^ (-(1 / 2 : ℝ)) ≤ C₂ * x ^ (-delta ϑ + ε) :=
    mul_le_mul_of_nonneg_left hpow_le hC₂.le
  calc |smoothedVonMangoldtSum h V x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u|
      ≤ |shiftedCorrelation h W x - smoothedVonMangoldtSum h V x| +
          |shiftedCorrelation h W x - singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u| :=
        htri
    _ ≤ C₂ * x ^ (-(1 / 2 : ℝ)) + C₁ * x ^ (-delta ϑ + ε) := add_le_add hrep' hJ'
    _ ≤ C₂ * x ^ (-delta ϑ + ε) + C₁ * x ^ (-delta ϑ + ε) := by linarith
    _ = (C₁ + C₂) * x ^ (-delta ϑ + ε) := by ring

/-- **`Proposition \ref{prop:localized-RH}`, `(6.7)`**: assuming `ZetaRatiosHypothesis ϑ ν` and
`RiemannHypothesis`, for every real `V ∈ C_c^∞((1, κ_h))` and `0 < ε < 7 / 8 - ϑ`,
`∑_{n ≥ 1} (Λ(n) Λ(n + h) / n) V(n / x)^2 =
  𝔖(h) ∫_0^∞ V(u)^2 du / u + O_{h, V, ε}(x^{ϑ - 7/8 + ε})`. -/
theorem localized_vonMangoldt_correlation_asymptotic_of_RH {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) (hRH : RiemannHypothesis)
    {h : ℕ} (hh : 1 ≤ h) {V : ℝ → ℝ} (hV : IsSmoothCompactWeight h V)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedVonMangoldtSum h V x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u| ≤
        C * x ^ (ϑ - 7 / 8 + ε) := by
  obtain ⟨W, hW, hW_eq⟩ := exists_divided_weight hh hV
  obtain ⟨C₁, x₁, hC₁, hx₁, hJ⟩ :=
    shiftedCorrelation_asymptotic_of_RH hϑ_lo hϑ_hi hν_lo hν_hi hrat hRH hh hW hε_lo hε_hi
  obtain ⟨C₂, hC₂, hrep⟩ := abs_shiftedCorrelation_sub_sum_le hh hW
  have hint_eq : shiftWeightedIntegral h W = ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u := by
    rw [shiftWeightedIntegral_def]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [hW_eq u]
  refine ⟨C₁ + C₂, x₁, by positivity, hx₁, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hx₁.trans hx
  have hx1 : 1 ≤ x := by linarith
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 (Nat.floor (kappa h * x)),
        (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 *
          shiftWeightA h ((n : ℝ) / x)) =
      smoothedVonMangoldtSum h V x := by
    rw [smoothedVonMangoldtSum_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, hW_eq ((n : ℝ) / x)]
  have hJ' := hJ x hx
  rw [hint_eq] at hJ'
  have hrep' := hrep x hx2
  rw [hsum_eq] at hrep'
  have hpow_le : x ^ (-(1 / 2 : ℝ)) ≤ x ^ (ϑ - 7 / 8 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have htri : |smoothedVonMangoldtSum h V x -
      singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u| ≤
      |shiftedCorrelation h W x - smoothedVonMangoldtSum h V x| +
        |shiftedCorrelation h W x - singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u| := by
    have : smoothedVonMangoldtSum h V x -
        singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u =
        -(shiftedCorrelation h W x - smoothedVonMangoldtSum h V x) +
          (shiftedCorrelation h W x - singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u) := by
      ring
    rw [this]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hterm_le : C₂ * x ^ (-(1 / 2 : ℝ)) ≤ C₂ * x ^ (ϑ - 7 / 8 + ε) :=
    mul_le_mul_of_nonneg_left hpow_le hC₂.le
  calc |smoothedVonMangoldtSum h V x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u|
      ≤ |shiftedCorrelation h W x - smoothedVonMangoldtSum h V x| +
          |shiftedCorrelation h W x - singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u| :=
        htri
    _ ≤ C₂ * x ^ (-(1 / 2 : ℝ)) + C₁ * x ^ (ϑ - 7 / 8 + ε) := add_le_add hrep' hJ'
    _ ≤ C₂ * x ^ (ϑ - 7 / 8 + ε) + C₁ * x ^ (ϑ - 7 / 8 + ε) := by linarith
    _ = (C₁ + C₂) * x ^ (ϑ - 7 / 8 + ε) := by ring

end Papers.arxiv_2610_32672
