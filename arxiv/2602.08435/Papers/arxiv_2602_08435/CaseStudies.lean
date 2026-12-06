module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Tebaldi, Roberto Zanasi, "An
   Approach for the Qualitative Graphical Representation of the Describing Function in Nonlinear
   Systems Stability Analysis", arXiv:2602.08435 (v1), https://arxiv.org/abs/2602.08435v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08435.QualitativeRepresentation
public import Papers.arxiv_2602_08435.StateSpaceAndNyquist
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Case Studies: Coupled Nonlinear-Linear Limit-Cycle Analyses

This module formalizes the complete coupled nonlinear-linear limit-cycle analyses of Section V-A
(First Case Study, Fig. 5–7) and Section V-B (Second Case Study, Fig. 8–10) of Davide Tebaldi
and Roberto Zanasi, *"An Approach for the Qualitative Graphical Representation of the Describing
Function in Nonlinear Systems Stability Analysis"* (`arXiv:2602.08435v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_08435.isSelfSustaining_caseStudy1Transfer_iff_of_pos` and
  `Papers.arxiv_2602_08435.isSelfSustaining_caseStudy2Transfer_iff_of_pos`: General harmonic
  balance reductions for the linear plants $G_1(k, s)$ and $G_2(k, s)$.
* `Papers.arxiv_2602_08435.caseStudy1Nonlinearity`,
  `Papers.arxiv_2602_08435.caseStudy1Profile`,
  `Papers.arxiv_2602_08435.caseStudy1QualitativeDF`, and
  `Papers.arxiv_2602_08435.caseStudy1ExactDF`: First Case Study piecewise nonlinearity, vertex
  evaluations, left limit at the jump $x = 20$, integral describing function identity, qualitative
  and exact describing functions, monotonicity and derivative bounds, and limit-cycle analyses for
  working conditions (a) $k = 1$, (b) $k = 5/2$, and (c) $k = 6$.
* `Papers.arxiv_2602_08435.caseStudy2Nonlinearity`,
  `Papers.arxiv_2602_08435.caseStudy2Profile`,
  `Papers.arxiv_2602_08435.caseStudy2QualitativeDF`, and
  `Papers.arxiv_2602_08435.caseStudy2ExactDF`: Second Case Study piecewise nonlinearity, vertex
  evaluations, integral describing function identity, qualitative and exact describing functions,
  monotonicity and derivative bounds, and limit-cycle analyses for working conditions (1) $k = 5$,
  (2) $k = 30$, and (3) $k = 15$.

## Source correspondence

* Section V-A (First Case Study, Fig. 5–7): `caseStudy1Nonlinearity`,
  `caseStudy1Nonlinearity_exactDF_eq`, `describingFunction_caseStudy1Nonlinearity`,
  `caseStudy1Profile`, `caseStudy1QualitativeDF`, `caseStudy1ExactDF`,
  `not_isSelfSustaining_caseStudy1QualitativeDF_case_a`,
  `not_isSelfSustaining_caseStudy1ExactDF_case_a`,
  `isSelfSustaining_caseStudy1QualitativeDF_case_b_unstable`,
  `isSelfSustaining_caseStudy1QualitativeDF_case_b_stable`,
  `exists_isSelfSustaining_caseStudy1ExactDF_case_b`,
  `exists_unique_isSelfSustaining_caseStudy1ExactDF_case_b`,
  `isSelfSustaining_caseStudy1QualitativeDF_case_c`,
  `isSelfSustaining_caseStudy1QualitativeDF_case_c_iff`,
  `exists_isSelfSustaining_caseStudy1ExactDF_case_c`,
  `exists_unique_isSelfSustaining_caseStudy1ExactDF_case_c_Ioo_two_seven`.
* Section V-B (Second Case Study, Fig. 8–10): `caseStudy2Nonlinearity`,
  `caseStudy2Nonlinearity_exactDF_eq`, `describingFunction_caseStudy2Nonlinearity`,
  `caseStudy2Profile`, `caseStudy2QualitativeDF`, `caseStudy2ExactDF`,
  `not_isSelfSustaining_caseStudy2QualitativeDF_case_1`,
  `not_isSelfSustaining_caseStudy2ExactDF_case_1`,
  `isSelfSustaining_caseStudy2QualitativeDF_case_2`,
  `exists_isSelfSustaining_caseStudy2ExactDF_case_2`,
  `isSelfSustaining_caseStudy2QualitativeDF_case_3_inner_stable`,
  `isSelfSustaining_caseStudy2QualitativeDF_case_3_middle_unstable`,
  `isSelfSustaining_caseStudy2QualitativeDF_case_3_outer_stable`,
  `isSelfSustaining_caseStudy2QualitativeDF_case_3_iff`,
  `exists_three_isSelfSustaining_caseStudy2ExactDF_case_3`,
  `exists_unique_isSelfSustaining_caseStudy2ExactDF_case_3_inner_stable`.
-/

public section

namespace Papers.arxiv_2602_08435

open Filter Topology

/-! ### 1. General Self-Sustaining Reductions and Analytic Helper Lemmas -/

private theorem deadZoneDF_neg_slope (m X₁ X : ℝ) :
    deadZoneDF (-m) X₁ X = -deadZoneDF m X₁ X := by
  rw [deadZoneDF_def, deadZoneDF_def]; split_ifs <;> ring

private theorem relayDF_neg_amp (Y₁ X₁ X : ℝ) :
    relayDF (-Y₁) X₁ X = -relayDF Y₁ X₁ X := by
  rw [relayDF_def, relayDF_def]; split_ifs <;> ring

private theorem hasDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ c / y) (-c / x ^ 2) x := by
  convert (hasDerivAt_const x c).div (hasDerivAt_id' x) hx using 1; ring

private theorem arcsin_one_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]

private theorem le_arcsin_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ≤ Real.arcsin x := by
  have hderiv : ∀ c ∈ Set.Ioo (0 : ℝ) x,
      HasDerivAt Real.arcsin (1 / Real.sqrt (1 - c ^ 2)) c :=
    fun c hc ↦ Real.hasDerivAt_arcsin (by linarith [hc.1]) (by linarith [hc.2])
  obtain ⟨c, hc, hMVT⟩ := exists_hasDerivAt_eq_slope Real.arcsin
    (fun t ↦ 1 / Real.sqrt (1 - t ^ 2)) hx0 Real.continuous_arcsin.continuousOn hderiv
  rw [Real.arcsin_zero, sub_zero, sub_zero] at hMVT
  have hsqrt_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hc.1, hc.2])
  have hsqrt_le : Real.sqrt (1 - c ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hc.1])
  have hslope_ge : 1 ≤ 1 / Real.sqrt (1 - c ^ 2) := (one_le_div hsqrt_pos).mpr hsqrt_le
  have hprod : (1 / Real.sqrt (1 - c ^ 2)) * x = Real.arcsin x := by
    rw [hMVT, div_mul_cancel₀ _ hx0.ne']
  nlinarith

private theorem arcsin_sub_arcsin_le {a b M : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (hM : 0 < M) (hsq : M ^ 2 ≤ 1 - b ^ 2) :
    Real.arcsin b - Real.arcsin a ≤ (b - a) / M := by
  have hderiv : ∀ c ∈ Set.Ioo a b, HasDerivAt Real.arcsin (1 / Real.sqrt (1 - c ^ 2)) c :=
    fun c hc ↦ Real.hasDerivAt_arcsin (by linarith [hc.1]) (by linarith [hc.2])
  obtain ⟨c, hc, hMVT⟩ := exists_hasDerivAt_eq_slope Real.arcsin
    (fun t ↦ 1 / Real.sqrt (1 - t ^ 2)) hab Real.continuous_arcsin.continuousOn hderiv
  have hsqrt_ge : M ≤ Real.sqrt (1 - c ^ 2) :=
    (Real.le_sqrt hM.le (by nlinarith [hc.1, hc.2])).mpr (by nlinarith [hc.1, hc.2])
  have hslope_le : 1 / Real.sqrt (1 - c ^ 2) ≤ 1 / M := one_div_le_one_div_of_le hM hsqrt_ge
  have hdiff : Real.arcsin b - Real.arcsin a = (1 / Real.sqrt (1 - c ^ 2)) * (b - a) := by
    rw [hMVT, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  have hmul : (1 / Real.sqrt (1 - c ^ 2)) * (b - a) ≤ (1 / M) * (b - a) :=
    mul_le_mul_of_nonneg_right hslope_le (sub_nonneg.mpr hab.le)
  linarith [show (1 / M) * (b - a) = (b - a) / M by ring]

private theorem exists_root_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b y : ℝ}
    (hab : a < b) (h : (f a < y ∧ y < f b) ∨ (f b < y ∧ y < f a)) :
    ∃ x ∈ Set.Ioo a b, f x = y := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun e ↦ ha.ne (e ▸ hfx),
      lt_of_le_of_ne hx.2 fun e ↦ hb.ne' (e ▸ hfx)⟩, hfx⟩
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun e ↦ ha.ne' (e ▸ hfx),
      lt_of_le_of_ne hx.2 fun e ↦ hb.ne (e ▸ hfx)⟩, hfx⟩

private theorem exists_root_Ioi {f : ℝ → ℝ} (hf : Continuous f) {a y L : ℝ}
    (hlim : Tendsto f atTop (nhds L)) (hLy : L < y) (hya : y < f a) :
    ∃ x > a, f x = y := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hLy))
  let B := max (a + 1) M
  have haB : a < B := lt_of_lt_of_le (by linarith) (le_max_left (a + 1) M)
  obtain ⟨x, hx, hfx⟩ := exists_root_Ioo hf haB (Or.inr ⟨hM B (le_max_right (a + 1) M), hya⟩)
  exact ⟨x, hx.1, hfx⟩

/-- For any real-valued $F : \mathbb{R} \to \mathbb{R}$, $k > 0$, and $\omega > 0$,
$F(X)\,G_1(k, j\omega) = -1$ holds iff $\omega = \sqrt{2}$ and $F(X) = 1 / k$. -/
theorem isSelfSustaining_caseStudy1Transfer_iff_of_pos {F : ℝ → ℝ} {k ω X : ℝ}
    (hk : 0 < k) (hω : 0 < ω) :
    IsSelfSustaining F (caseStudy1Transfer k) ω X ↔
      ω = caseStudy1Freq ∧ F X = caseStudy1GainMargin k := by
  by_cases hF : 0 < F X
  · exact isSelfSustaining_caseStudy1Transfer_iff hF hk hω
  · constructor
    · intro h
      rw [isSelfSustaining_iff] at h
      have hF_ne : F X ≠ 0 := fun h0 ↦ by rw [h0] at h; norm_num at h
      have him : (caseStudy1Transfer k (Complex.I * (ω : ℂ))).im = 0 := by
        have h1 := congrArg Complex.im h
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.neg_im, Complex.one_im, neg_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hF_ne
      have hω_eq := (caseStudy1Transfer_jw_im_eq_zero_iff hk.ne' hω).mp him
      rw [hω_eq, caseStudy1Transfer_at_caseStudy1Freq] at h
      have hre : F X * (-k) = -1 := by simpa using congrArg Complex.re h
      have hFX_eq : F X = 1 / k := (eq_div_iff hk.ne').mpr (by linarith)
      exact False.elim (hF (hFX_eq ▸ div_pos one_pos hk))
    · rintro ⟨_, hFX⟩
      rw [hFX, caseStudy1GainMargin_apply] at hF
      exact False.elim (hF (div_pos one_pos hk))

/-- For any real-valued $F : \mathbb{R} \to \mathbb{R}$, $k > 0$, and $\omega > 0$,
$F(X)\,G_2(k, j\omega) = -1$ holds iff $\omega = \sqrt{3}$ and $F(X) = 12 / k$. -/
theorem isSelfSustaining_caseStudy2Transfer_iff_of_pos {F : ℝ → ℝ} {k ω X : ℝ}
    (hk : 0 < k) (hω : 0 < ω) :
    IsSelfSustaining F (caseStudy2Transfer k) ω X ↔
      ω = caseStudy2Freq ∧ F X = caseStudy2GainMargin k := by
  by_cases hF : 0 < F X
  · exact isSelfSustaining_caseStudy2Transfer_iff hF hk hω
  · constructor
    · intro h
      rw [isSelfSustaining_iff] at h
      have hF_ne : F X ≠ 0 := fun h0 ↦ by rw [h0] at h; norm_num at h
      have him : (caseStudy2Transfer k (Complex.I * (ω : ℂ))).im = 0 := by
        have h1 := congrArg Complex.im h
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.neg_im, Complex.one_im, neg_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hF_ne
      have hω_eq := (caseStudy2Transfer_jw_im_eq_zero_iff hk.ne' hω).mp him
      rw [hω_eq, caseStudy2Transfer_at_caseStudy2Freq] at h
      have hre : F X * (-(k / 12)) = -1 := by simpa using congrArg Complex.re h
      have hFX_eq : F X = 12 / k := (eq_div_iff hk.ne').mpr (by linarith)
      exact False.elim (hF (hFX_eq ▸ div_pos (by norm_num) hk))
    · rintro ⟨_, hFX⟩
      rw [hFX, caseStudy2GainMargin_apply] at hF
      exact False.elim (hF (div_pos (by norm_num) hk))

/-! ### 2. First Case Study: Piecewise Nonlinearity, Describing Functions, and Limit Cycles -/

/-- Piecewise-affine static nonlinearity of the First Case Study, with thresholds
$\mathbf{X} = [2, 7, 20]$, initial slope $m_0 = 0$, slope changes
$\delta\mathbf{m} = [9/10, 5/24 - 9/10, 0]$, and jump amplitudes $\mathbf{Y} = [0, 0, -3]$. -/
noncomputable def caseStudy1Nonlinearity : PiecewiseNonlinearity 3 where
  X := ![2, 7, 20]
  hX_pos := by intro j; fin_cases j <;> norm_num
  hX_mono := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  m₀ := 0
  δm := ![9 / 10, 5 / 24 - 9 / 10, 0]
  Y := ![0, 0, -3]

/-- Breakpoint-slope-jump profile for the First Case Study nonlinearity:
$\overline{\mathbf{X}} = [0, 2, 7, 20]$, $\mathbf{m} = [0, 9/10, 5/24, 5/24]$, and
$\overline{\mathbf{Y}}_d = [0, 0, -3]$. -/
noncomputable def caseStudy1Profile : QualitativeProfile 3 where
  xBar := ![2, 7, 20]
  hX_pos := by intro j; fin_cases j <;> norm_num
  hX_mono := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  m₀ := 0
  m := ![9 / 10, 5 / 24, 5 / 24]
  yJump := ![0, 0, -3]

/-- The qualitative describing function $\tilde{F}(X)$ of the First Case Study. -/
noncomputable def caseStudy1QualitativeDF (X : ℝ) : ℝ :=
  qualitativeDF caseStudy1Profile rationalPhiKernel X

theorem caseStudy1QualitativeDF_def (X : ℝ) :
    caseStudy1QualitativeDF X = qualitativeDF caseStudy1Profile rationalPhiKernel X := by rfl

/-- The exact describing function $F(X)$ of the First Case Study nonlinearity:
$F(X) = F_d(9/10, 2, X) + F_d(5/24 - 9/10, 7, X) + F_r(-3, 20, X)$. -/
noncomputable def caseStudy1ExactDF (X : ℝ) : ℝ :=
  deadZoneDF (9 / 10) 2 X + deadZoneDF (5 / 24 - 9 / 10) 7 X + relayDF (-3) 20 X

theorem caseStudy1ExactDF_def (X : ℝ) :
    caseStudy1ExactDF X =
      deadZoneDF (9 / 10) 2 X + deadZoneDF (5 / 24 - 9 / 10) 7 X + relayDF (-3) 20 X := by rfl

/-- Closed-form identity linking `caseStudy1Nonlinearity.exactDF` to `caseStudy1ExactDF`. -/
theorem caseStudy1Nonlinearity_exactDF_eq (X : ℝ) :
    caseStudy1Nonlinearity.exactDF X = caseStudy1ExactDF X := by
  rw [PiecewiseNonlinearity.exactDF_def, caseStudy1ExactDF_def]
  simp only [caseStudy1Nonlinearity, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, deadZoneDF_zero_left, relayDF_zero_left]
  ring

/-- For $X > 0$, the integral describing function of `caseStudy1Nonlinearity.eval` equals
`caseStudy1ExactDF X`. -/
theorem describingFunction_caseStudy1Nonlinearity {X : ℝ} (hX : 0 < X) :
    describingFunction caseStudy1Nonlinearity.eval X = caseStudy1ExactDF X :=
  (caseStudy1Nonlinearity.describingFunction_eval hX).trans (caseStudy1Nonlinearity_exactDF_eq X)

private theorem caseStudy1Nonlinearity_eval_eq (x : ℝ) :
    caseStudy1Nonlinearity.eval x =
      deadZoneNonlinearity (9 / 10) 2 x + deadZoneNonlinearity (5 / 24 - 9 / 10) 7 x +
        relayNonlinearity (-3) 20 x := by
  rw [PiecewiseNonlinearity.eval_def]
  simp only [caseStudy1Nonlinearity, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, deadZoneNonlinearity_zero_left, relayNonlinearity_zero_left]
  ring

/-- Vertex evaluation of the First Case Study nonlinearity at $x = 2$: $y(2) = 0$. -/
theorem caseStudy1Nonlinearity_eval_two : caseStudy1Nonlinearity.eval 2 = 0 := by
  rw [caseStudy1Nonlinearity_eval_eq,
    deadZoneNonlinearity_of_abs_le (9 / 10) (by norm_num : |(2 : ℝ)| ≤ 2),
    deadZoneNonlinearity_of_abs_le (5 / 24 - 9 / 10) (by norm_num : |(2 : ℝ)| ≤ 7),
    relayNonlinearity_of_abs_lt (-3) (by norm_num : |(2 : ℝ)| < 20)]
  ring

/-- Vertex evaluation of the First Case Study nonlinearity at $x = 7$: $y(7) = 9/2$. -/
theorem caseStudy1Nonlinearity_eval_seven : caseStudy1Nonlinearity.eval 7 = 9 / 2 := by
  rw [caseStudy1Nonlinearity_eval_eq,
    deadZoneNonlinearity_of_ge (9 / 10) (by norm_num) (by norm_num),
    deadZoneNonlinearity_of_abs_le (5 / 24 - 9 / 10) (by norm_num : |(7 : ℝ)| ≤ 7),
    relayNonlinearity_of_abs_lt (-3) (by norm_num : |(7 : ℝ)| < 20)]
  norm_num

/-- Vertex evaluation of the First Case Study nonlinearity at $x = 20$: $y(20) = 101/24$. -/
theorem caseStudy1Nonlinearity_eval_twenty : caseStudy1Nonlinearity.eval 20 = 101 / 24 := by
  rw [caseStudy1Nonlinearity_eval_eq,
    deadZoneNonlinearity_of_ge (9 / 10) (by norm_num) (by norm_num),
    deadZoneNonlinearity_of_ge (5 / 24 - 9 / 10) (by norm_num) (by norm_num),
    relayNonlinearity_of_ge (-3) (by norm_num)]
  norm_num

/-- Vertex evaluation of the First Case Study nonlinearity at $x = 25$: $y(25) = 21/4$. -/
theorem caseStudy1Nonlinearity_eval_twenty_five : caseStudy1Nonlinearity.eval 25 = 21 / 4 := by
  rw [caseStudy1Nonlinearity_eval_eq,
    deadZoneNonlinearity_of_ge (9 / 10) (by norm_num) (by norm_num),
    deadZoneNonlinearity_of_ge (5 / 24 - 9 / 10) (by norm_num) (by norm_num),
    relayNonlinearity_of_ge (-3) (by norm_num)]
  norm_num

/-- Left-hand limit of the First Case Study nonlinearity at the discontinuity $x = 20$:
$\lim_{x \to 20^-} y(x) = 173/24$. -/
theorem tendsto_caseStudy1Nonlinearity_eval_nhdsLT_twenty :
    Tendsto caseStudy1Nonlinearity.eval (nhdsWithin 20 (Set.Iio 20)) (nhds (173 / 24)) := by
  have hlin : Tendsto (fun x : ℝ ↦ (5 / 24) * x + 73 / 24)
      (nhdsWithin 20 (Set.Iio 20)) (nhds (173 / 24)) := by
    have hcont : Continuous (fun x : ℝ ↦ (5 / 24 : ℝ) * x + 73 / 24) :=
      (continuous_const.mul continuous_id).add continuous_const
    have hval : (5 / 24 : ℝ) * 20 + 73 / 24 = 173 / 24 := by norm_num
    rw [← hval]
    exact (hcont.tendsto 20).mono_left nhdsWithin_le_nhds
  refine hlin.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (7 : ℝ) < 20)] with x hx
  rw [caseStudy1Nonlinearity_eval_eq,
    deadZoneNonlinearity_of_ge (9 / 10) (by norm_num) (by linarith [hx.1]),
    deadZoneNonlinearity_of_ge (5 / 24 - 9 / 10) (by norm_num) hx.1.le,
    relayNonlinearity_of_abs_lt (-3) (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)]
  ring

theorem continuous_caseStudy1QualitativeDF : Continuous caseStudy1QualitativeDF :=
  continuous_qualitativeDF caseStudy1Profile isQualitativePhiKernel_rationalPhiKernel

theorem continuous_caseStudy1ExactDF : Continuous caseStudy1ExactDF :=
  ((continuous_deadZoneDF (9 / 10) (by norm_num)).add
    (continuous_deadZoneDF (5 / 24 - 9 / 10) (by norm_num))).add
    (continuous_relayDF (-3) (by norm_num))

/-- On $(-\infty, 2]$, `caseStudy1QualitativeDF` vanishes. -/
theorem caseStudy1QualitativeDF_of_le_two {X : ℝ} (hX : X ≤ 2) : caseStudy1QualitativeDF X = 0 :=
  qualitativeDF_of_le_first caseStudy1Profile rationalPhiKernel (by decide)
    (by simpa [caseStudy1Profile] using hX)

theorem caseStudy1QualitativeDF_two : caseStudy1QualitativeDF 2 = 0 :=
  caseStudy1QualitativeDF_of_le_two le_rfl

/-- On $[2, 7]$, $\tilde{F}(X) = \frac{9}{10}\left(1 - \frac{2}{X}\right)$. -/
theorem caseStudy1QualitativeDF_of_mem_Icc_two_seven {X : ℝ} (h2 : 2 ≤ X) (h7 : X ≤ 7) :
    caseStudy1QualitativeDF X = (9 / 10) * (1 - 2 / X) := by
  rw [caseStudy1QualitativeDF_def,
    qualitativeDF_eq_branch_on_Icc caseStudy1Profile isQualitativePhiKernel_rationalPhiKernel
      (j := 0) (by decide) (by simpa [caseStudy1Profile] using h2)
      (by simpa [caseStudy1Profile] using h7),
    qualitativeBranch_succ_of_lt caseStudy1Profile rationalPhiKernel (by decide) X,
    qualitativeBranch_zero]
  simp only [caseStudy1Profile, Fin.mk_zero, Matrix.cons_val_zero]
  rw [rationalPhiKernel_of_ge_one (by linarith : 1 ≤ X / 2), one_div_div]; ring

/-- Junction value at $X_2 = 7$: $\tilde{F}(7) = \frac{9}{14}$. -/
theorem caseStudy1QualitativeDF_seven : caseStudy1QualitativeDF 7 = 9 / 14 := by
  rw [caseStudy1QualitativeDF_of_mem_Icc_two_seven (by norm_num) le_rfl]; norm_num

/-- On $[7, 20]$, $\tilde{F}(X) = \frac{9}{14} + \left(\frac{5}{24} - \frac{9}{14}\right)
\left(1 - \frac{7}{X}\right)$. -/
theorem caseStudy1QualitativeDF_of_mem_Icc_seven_twenty {X : ℝ} (h7 : 7 ≤ X) (h20 : X ≤ 20) :
    caseStudy1QualitativeDF X = 9 / 14 + (5 / 24 - 9 / 14) * (1 - 7 / X) := by
  rw [caseStudy1QualitativeDF_def,
    qualitativeDF_eq_branch_on_Icc caseStudy1Profile isQualitativePhiKernel_rationalPhiKernel
      (j := 1) (by decide) (by simpa [caseStudy1Profile] using h7)
      (by simpa [caseStudy1Profile] using h20),
    qualitativeBranch_succ_of_lt caseStudy1Profile rationalPhiKernel (by decide) X]
  have hF1_7 : qualitativeBranch caseStudy1Profile rationalPhiKernel 1 7 = 9 / 14 := by
    rw [qualitativeBranch_succ_of_lt caseStudy1Profile rationalPhiKernel (by decide) 7,
      qualitativeBranch_zero]
    simp only [caseStudy1Profile, Fin.mk_zero, Matrix.cons_val_zero]
    rw [rationalPhiKernel_of_ge_one (by norm_num)]; norm_num
  have hX1 : caseStudy1Profile.xBar ⟨1, by decide⟩ = 7 := rfl
  have hm1 : caseStudy1Profile.m ⟨1, by decide⟩ = 5 / 24 := rfl
  have hY1 : caseStudy1Profile.yJump ⟨1, by decide⟩ = 0 := rfl
  rw [hX1, hm1, hY1, hF1_7, rationalPhiKernel_of_ge_one (by linarith : 1 ≤ X / 7), one_div_div]
  ring

/-- Junction value at $X_3 = 20$: $\tilde{F}(20) = \frac{173}{480}$. -/
theorem caseStudy1QualitativeDF_twenty : caseStudy1QualitativeDF 20 = 173 / 480 := by
  rw [caseStudy1QualitativeDF_of_mem_Icc_seven_twenty (by norm_num) le_rfl]; norm_num

/-- On $(20, \infty)$, $\tilde{F}(X) = \frac{173}{480} +
\left(\frac{5}{24} - \frac{173}{480}\right)\left(1 - \frac{20}{X}\right) - 3\,\tilde{\Psi}(X, 20)$.
-/
theorem caseStudy1QualitativeDF_of_gt_twenty {X : ℝ} (h20 : 20 < X) :
    caseStudy1QualitativeDF X =
      173 / 480 + (5 / 24 - 173 / 480) * (1 - 20 / X) - 3 * qualitativePsiKernel X 20 := by
  rw [caseStudy1QualitativeDF_def,
    qualitativeDF_of_gt_last caseStudy1Profile rationalPhiKernel (by decide)
      (by simpa [caseStudy1Profile] using h20),
    qualitativeBranch_succ_of_lt caseStudy1Profile rationalPhiKernel (by decide) X]
  have hF2_20 : qualitativeBranch caseStudy1Profile rationalPhiKernel 2 20 = 173 / 480 := by
    rw [← qualitativeDF_eq_branch_on_Icc caseStudy1Profile isQualitativePhiKernel_rationalPhiKernel
      (j := 1) (by decide) (by norm_num [caseStudy1Profile]) (by norm_num [caseStudy1Profile])]
    exact caseStudy1QualitativeDF_twenty
  have hX2 : caseStudy1Profile.xBar ⟨2, by decide⟩ = 20 := rfl
  have hm2 : caseStudy1Profile.m ⟨2, by decide⟩ = 5 / 24 := rfl
  have hY2 : caseStudy1Profile.yJump ⟨2, by decide⟩ = -3 := rfl
  rw [hX2, hm2, hY2, hF2_20, rationalPhiKernel_of_ge_one (by linarith : 1 ≤ X / 20), one_div_div]
  ring

/-- Asymptotic limit $\lim_{X \to \infty} \tilde{F}(X) = \frac{5}{24}$ in Case Study 1. -/
theorem tendsto_caseStudy1QualitativeDF_atTop :
    Tendsto caseStudy1QualitativeDF atTop (nhds (5 / 24)) := by
  have h := tendsto_qualitativeDF_atTop caseStudy1Profile
    isQualitativePhiKernel_rationalPhiKernel (by decide)
  rwa [show caseStudy1Profile.m ⟨3 - 1, by decide⟩ = 5 / 24 from rfl] at h

/-- Asymptotic limit $\lim_{X \to \infty} F(X) = \frac{5}{24}$ in Case Study 1. -/
theorem tendsto_caseStudy1ExactDF_atTop : Tendsto caseStudy1ExactDF atTop (nhds (5 / 24)) := by
  rw [funext caseStudy1ExactDF_def]
  have hsum := ((tendsto_deadZoneDF_atTop (9 / 10) (X₁ := 2) (by norm_num)).add
    (tendsto_deadZoneDF_atTop (5 / 24 - 9 / 10) (X₁ := 7) (by norm_num))).add
    (tendsto_relayDF_atTop (-3) 20)
  rwa [show (9 / 10 : ℝ) + (5 / 24 - 9 / 10) + 0 = 5 / 24 by ring] at hsum

/-- Global upper bound $\tilde{F}(X) \le \frac{9}{14} < 1$ in Case Study 1. -/
theorem caseStudy1QualitativeDF_le_nine_div_fourteen (X : ℝ) :
    caseStudy1QualitativeDF X ≤ 9 / 14 := by
  rcases le_or_gt X 2 with h2 | h2
  · rw [caseStudy1QualitativeDF_of_le_two h2]; norm_num
  · rcases le_or_gt X 7 with h7 | h7
    · rw [caseStudy1QualitativeDF_of_mem_Icc_two_seven h2.le h7]
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by linarith) h7]
    · rcases le_or_gt X 20 with h20 | h20
      · rw [caseStudy1QualitativeDF_of_mem_Icc_seven_twenty h7.le h20]
        have hdiv : 7 / X ≤ 1 := (div_le_one (by linarith)).mpr h7.le
        nlinarith
      · rw [caseStudy1QualitativeDF_of_gt_twenty h20]
        have hdiv : 20 / X ≤ 1 := (div_le_one (by linarith)).mpr h20.le
        have hpsi : 0 ≤ qualitativePsiKernel X 20 := by
          rw [qualitativePsiKernel_def]
          exact relayDF_nonneg zero_le_one (by norm_num) X
        nlinarith

theorem caseStudy1QualitativeDF_lt_one (X : ℝ) : caseStudy1QualitativeDF X < 1 :=
  lt_of_le_of_lt (caseStudy1QualitativeDF_le_nine_div_fourteen X) (by norm_num)

/-- Global upper bound $F(X) < \frac{9}{10} < 1$ on the exact describing function in Case Study 1.
-/
theorem caseStudy1ExactDF_lt_nine_div_ten (X : ℝ) : caseStudy1ExactDF X < 9 / 10 := by
  rw [caseStudy1ExactDF_def]
  have h1 : deadZoneDF (9 / 10) 2 X < 9 / 10 := deadZoneDF_lt_slope (by norm_num) (by norm_num) X
  have h2 : deadZoneDF (5 / 24 - 9 / 10) 7 X = -deadZoneDF (83 / 120) 7 X := by
    have hm : (5 / 24 - 9 / 10 : ℝ) = -(83 / 120) := by norm_num
    rw [hm, deadZoneDF_neg_slope]
  rw [h2, relayDF_neg_amp 3 20 X]
  linarith [deadZoneDF_nonneg (m := 83 / 120) (X₁ := 7) (by norm_num) (by norm_num) X,
    relayDF_nonneg (Y₁ := 3) (X₁ := 20) (by norm_num) (by norm_num) X]

theorem caseStudy1ExactDF_lt_one (X : ℝ) : caseStudy1ExactDF X < 1 :=
  lt_trans (caseStudy1ExactDF_lt_nine_div_ten X) (by norm_num)

/-- First Case Study, Working Condition (a) ($k = 1$, $\bar{K}^a = 1$): no qualitative limit cycle.
-/
theorem not_isSelfSustaining_caseStudy1QualitativeDF_case_a {ω X : ℝ} (hω : 0 < ω) :
    ¬ IsSelfSustaining caseStudy1QualitativeDF (caseStudy1Transfer 1) ω X := by
  rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos zero_lt_one hω, caseStudy1GainMargin_one]
  exact fun ⟨_, hFX⟩ ↦ (caseStudy1QualitativeDF_lt_one X).ne hFX

/-- First Case Study, Working Condition (a) ($k = 1$, $\bar{K}^a = 1$): no exact limit cycle. -/
theorem not_isSelfSustaining_caseStudy1ExactDF_case_a {ω X : ℝ} (hω : 0 < ω) :
    ¬ IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer 1) ω X := by
  rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos zero_lt_one hω, caseStudy1GainMargin_one]
  exact fun ⟨_, hFX⟩ ↦ (caseStudy1ExactDF_lt_one X).ne hFX

/-- Positive derivative $\tilde{F}'(X) = \frac{9}{5 X^2} > 0$ on $(2, 7)$ in Case Study 1. -/
theorem hasDerivAt_caseStudy1QualitativeDF_on_Ioo_two_seven {X : ℝ} (h2 : 2 < X) (h7 : X < 7) :
    HasDerivAt caseStudy1QualitativeDF (9 / (5 * X ^ 2)) X := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (9 / 10) * (1 - 2 / y)) (9 / (5 * X ^ 2)) X := by
    convert ((hasDerivAt_const X (1 : ℝ)).sub
      (hasDerivAt_const_div 2 (by linarith : X ≠ 0))).const_mul (9 / 10) using 1
    ring
  apply h1.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h2 h7] with y hy
  exact caseStudy1QualitativeDF_of_mem_Icc_two_seven hy.1.le hy.2.le

/-- Negative derivative $\tilde{F}'(X) = -\frac{73}{24 X^2} < 0$ on $(7, 20)$ in Case Study 1. -/
theorem hasDerivAt_caseStudy1QualitativeDF_on_Ioo_seven_twenty {X : ℝ}
    (h7 : 7 < X) (h20 : X < 20) :
    HasDerivAt caseStudy1QualitativeDF (-73 / (24 * X ^ 2)) X := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 9 / 14 + (5 / 24 - 9 / 14) * (1 - 7 / y))
      (-73 / (24 * X ^ 2)) X := by
    convert (hasDerivAt_const X (9 / 14 : ℝ)).add
      (((hasDerivAt_const X (1 : ℝ)).sub
        (hasDerivAt_const_div 7 (by linarith : X ≠ 0))).const_mul (5 / 24 - 9 / 14)) using 1
    ring
  apply h1.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h7 h20] with y hy
  exact caseStudy1QualitativeDF_of_mem_Icc_seven_twenty hy.1.le hy.2.le

/-- Strict monotonicity of `caseStudy1QualitativeDF` on $[2, 7]$. -/
theorem strictMonoOn_caseStudy1QualitativeDF_Icc_two_seven :
    StrictMonoOn caseStudy1QualitativeDF (Set.Icc 2 7) := by
  intro a ha b hb hab
  rw [caseStudy1QualitativeDF_of_mem_Icc_two_seven ha.1 ha.2,
    caseStudy1QualitativeDF_of_mem_Icc_two_seven hb.1 hb.2]
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by linarith [ha.1]) hab]

/-- Strict antitonicity of `caseStudy1QualitativeDF` on $[7, 20]$. -/
theorem strictAntiOn_caseStudy1QualitativeDF_Icc_seven_twenty :
    StrictAntiOn caseStudy1QualitativeDF (Set.Icc 7 20) := by
  intro a ha b hb hab
  rw [caseStudy1QualitativeDF_of_mem_Icc_seven_twenty ha.1 ha.2,
    caseStudy1QualitativeDF_of_mem_Icc_seven_twenty hb.1 hb.2]
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 7) (by linarith [ha.1]) hab]

/-- First Case Study, Working Condition (b) ($k = 5/2$, $\bar{K}^b = 2/5$): ascending-branch
unstable limit-cycle intersection $X_1^b = 18/5 \in (2, 7)$ at $\bar\omega = \sqrt{2}$. -/
theorem isSelfSustaining_caseStudy1QualitativeDF_case_b_unstable :
    (18 / 5 : ℝ) ∈ Set.Ioo 2 7 ∧
      IsSelfSustaining caseStudy1QualitativeDF (caseStudy1Transfer (5 / 2))
        caseStudy1Freq (18 / 5) ∧
      IsUnstableLimitCycleIntersection caseStudy1QualitativeDF
        (caseStudy1GainMargin (5 / 2)) (18 / 5) := by
  have hval : caseStudy1QualitativeDF (18 / 5) = 2 / 5 := by
    rw [caseStudy1QualitativeDF_of_mem_Icc_two_seven (by norm_num) (by norm_num)]; norm_num
  have hderiv : deriv caseStudy1QualitativeDF (18 / 5) = 5 / 36 := by
    rw [(hasDerivAt_caseStudy1QualitativeDF_on_Ioo_two_seven
      (X := 18 / 5) (by norm_num) (by norm_num)).deriv]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos]
    exact ⟨rfl, hval.trans caseStudy1GainMargin_two_point_five.symm⟩
  · rw [isUnstableLimitCycleIntersection_iff, caseStudy1GainMargin_two_point_five, hval, hderiv]
    exact ⟨by norm_num, rfl, by norm_num⟩

/-- First Case Study, Working Condition (b) ($k = 5/2$, $\bar{K}^b = 2/5$): descending-branch
stable limit-cycle intersection $X_2^b = 365/23 \in (7, 20)$ at $\bar\omega = \sqrt{2}$. -/
theorem isSelfSustaining_caseStudy1QualitativeDF_case_b_stable :
    (365 / 23 : ℝ) ∈ Set.Ioo 7 20 ∧
      IsSelfSustaining caseStudy1QualitativeDF (caseStudy1Transfer (5 / 2))
        caseStudy1Freq (365 / 23) ∧
      IsStableLimitCycleIntersection caseStudy1QualitativeDF
        (caseStudy1GainMargin (5 / 2)) (365 / 23) := by
  have hval : caseStudy1QualitativeDF (365 / 23) = 2 / 5 := by
    rw [caseStudy1QualitativeDF_of_mem_Icc_seven_twenty (by norm_num) (by norm_num)]; norm_num
  have hderiv : deriv caseStudy1QualitativeDF (365 / 23) = -38617 / 3197400 := by
    rw [(hasDerivAt_caseStudy1QualitativeDF_on_Ioo_seven_twenty
      (X := 365 / 23) (by norm_num) (by norm_num)).deriv]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos]
    exact ⟨rfl, hval.trans caseStudy1GainMargin_two_point_five.symm⟩
  · rw [isStableLimitCycleIntersection_iff, caseStudy1GainMargin_two_point_five, hval, hderiv]
    exact ⟨by norm_num, rfl, by norm_num⟩

/-- For $X \le 7$, the First Case Study exact describing function reduces to the single dead-zone
term $F_d(9/10, 2, X)$. -/
theorem caseStudy1ExactDF_eq_deadZone_of_le_seven {X : ℝ} (hX : X ≤ 7) :
    caseStudy1ExactDF X = deadZoneDF (9 / 10) 2 X := by
  rw [caseStudy1ExactDF_def, deadZoneDF_of_le (5 / 24 - 9 / 10) (by norm_num) hX,
    relayDF_of_le (-3) (by linarith)]
  ring

/-- On $(2, 7)$, the First Case Study exact describing function has strictly positive derivative.
-/
theorem deriv_caseStudy1ExactDF_pos_on_Ioo_two_seven {X : ℝ} (h2 : 2 < X) (h7 : X < 7) :
    0 < deriv caseStudy1ExactDF X := by
  have heq : caseStudy1ExactDF =ᶠ[nhds X] deadZoneDF (9 / 10) 2 := by
    filter_upwards [Iio_mem_nhds h7] with y (hy : y < 7)
    exact caseStudy1ExactDF_eq_deadZone_of_le_seven hy.le
  rw [heq.deriv_eq]
  exact deriv_deadZoneDF_pos (by norm_num) (by norm_num) h2

/-- Strict monotonicity of `caseStudy1ExactDF` on $[2, 7]$. -/
theorem strictMonoOn_caseStudy1ExactDF_Icc_two_seven :
    StrictMonoOn caseStudy1ExactDF (Set.Icc 2 7) := by
  intro a ha b hb hab
  rw [caseStudy1ExactDF_eq_deadZone_of_le_seven ha.2,
    caseStudy1ExactDF_eq_deadZone_of_le_seven hb.2]
  exact strictMonoOn_deadZoneDF (m := 9 / 10) (X₁ := 2) (by norm_num) (by norm_num)
    (Set.mem_Ici.mpr ha.1) (Set.mem_Ici.mpr hb.1) hab

theorem caseStudy1ExactDF_two : caseStudy1ExactDF 2 = 0 := by
  rw [caseStudy1ExactDF_eq_deadZone_of_le_seven (by norm_num),
    deadZoneDF_self (9 / 10) (by norm_num)]

/-- At $X = 7$, the First Case Study exact describing function exceeds $\frac{2}{5}$. -/
theorem caseStudy1ExactDF_seven_gt_two_fifths : 2 / 5 < caseStudy1ExactDF 7 := by
  rw [caseStudy1ExactDF_eq_deadZone_of_le_seven le_rfl,
    deadZoneDF_of_ge (9 / 10) (by norm_num), phiKernel_def]
  have hdiv : 1 / ((7 : ℝ) / 2) = 2 / 7 := by norm_num
  rw [hdiv]
  have harcsin : Real.arcsin (2 / 7) < Real.pi / 6 := by
    rw [← arcsin_one_half]
    exact Real.arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt (1 - (2 / 7 : ℝ) ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsum : Real.arcsin (2 / 7) + (2 / 7) * Real.sqrt (1 - (2 / 7 : ℝ) ^ 2) <
      Real.pi / 6 + 2 / 7 := by linarith
  have hmul : (2 / Real.pi) *
      (Real.arcsin (2 / 7) + (2 / 7) * Real.sqrt (1 - (2 / 7 : ℝ) ^ 2)) < 1 / 3 + 4 / 21 := by
    calc (2 / Real.pi) * (Real.arcsin (2 / 7) + (2 / 7) * Real.sqrt (1 - (2 / 7 : ℝ) ^ 2))
      _ < (2 / Real.pi) * (Real.pi / 6 + 2 / 7) := mul_lt_mul_of_pos_left hsum (by positivity)
      _ = 1 / 3 + 4 / (7 * Real.pi) := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp; ring
      _ < 1 / 3 + 4 / 21 := by gcongr; linarith
  linarith

/-- At $X = 20$, the First Case Study exact describing function is strictly below $\frac{2}{5}$.
-/
theorem caseStudy1ExactDF_twenty_lt_two_fifths : caseStudy1ExactDF 20 < 2 / 5 := by
  rw [caseStudy1ExactDF_def, deadZoneDF_of_ge (9 / 10) (by norm_num),
    deadZoneDF_of_ge (5 / 24 - 9 / 10) (by norm_num), relayDF_self (-3) 20,
    phiKernel_def, phiKernel_def]
  have hdiv1 : 1 / ((20 : ℝ) / 2) = 1 / 10 := by norm_num
  have hdiv2 : 1 / ((20 : ℝ) / 7) = 7 / 20 := by norm_num
  rw [hdiv1, hdiv2]
  have harcsin_1_10 : (1 / 10 : ℝ) ≤ Real.arcsin (1 / 10) :=
    le_arcsin_of_mem_Ioo (by norm_num) (by norm_num)
  have harcsin_1_5 : Real.arcsin (1 / 5) ≤ 200 / 979 := by
    have h := arcsin_sub_arcsin_le (a := 0) (b := 1 / 5) (M := 979 / 1000)
      le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.arcsin_zero, sub_zero] at h
    linarith [show (1 / 5 - 0 : ℝ) / (979 / 1000) = 200 / 979 by norm_num]
  have harcsin_step : Real.arcsin (7 / 20) - Real.arcsin (1 / 5) ≤ 30 / 187 := by
    have h := arcsin_sub_arcsin_le (a := 1 / 5) (b := 7 / 20) (M := 187 / 200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith [show (7 / 20 - 1 / 5 : ℝ) / (187 / 200) = 30 / 187 by norm_num]
  have harcsin_7_20 : Real.arcsin (7 / 20) ≤ 200 / 979 + 30 / 187 := by linarith
  have hsqrt_1_10 : (994 / 1000 : ℝ) ≤ Real.sqrt (1 - (1 / 10 : ℝ) ^ 2) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsqrt_7_20 : Real.sqrt (1 - (7 / 20 : ℝ) ^ 2) ≤ 937 / 1000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h_alg :
      9 / 10 * (1 - 2 / Real.pi * (Real.arcsin (1 / 10) +
        1 / 10 * Real.sqrt (1 - (1 / 10 : ℝ) ^ 2))) +
        (5 / 24 - 9 / 10) * (1 - 2 / Real.pi * (Real.arcsin (7 / 20) +
          7 / 20 * Real.sqrt (1 - (7 / 20 : ℝ) ^ 2))) + 0 =
      5 / 24 + (1 / Real.pi) *
        ((83 / 60) * (Real.arcsin (7 / 20) + 7 / 20 * Real.sqrt (1 - (7 / 20 : ℝ) ^ 2)) -
          (9 / 5) * (Real.arcsin (1 / 10) + 1 / 10 * Real.sqrt (1 - (1 / 10 : ℝ) ^ 2))) := by
    field_simp; ring
  rw [h_alg]
  have h_inner :
      (83 / 60) * (Real.arcsin (7 / 20) + 7 / 20 * Real.sqrt (1 - (7 / 20 : ℝ) ^ 2)) -
        (9 / 5) * (Real.arcsin (1 / 10) + 1 / 10 * Real.sqrt (1 - (1 / 10 : ℝ) ^ 2)) <
      3 / 5 := by linarith
  have h_quot :
      (1 / Real.pi) *
        ((83 / 60) * (Real.arcsin (7 / 20) + 7 / 20 * Real.sqrt (1 - (7 / 20 : ℝ) ^ 2)) -
          (9 / 5) * (Real.arcsin (1 / 10) + 1 / 10 * Real.sqrt (1 - (1 / 10 : ℝ) ^ 2))) <
      (3 / 5) / 3.14 := by
    calc (1 / Real.pi) *
          ((83 / 60) * (Real.arcsin (7 / 20) + 7 / 20 * Real.sqrt (1 - (7 / 20 : ℝ) ^ 2)) -
            (9 / 5) * (Real.arcsin (1 / 10) + 1 / 10 * Real.sqrt (1 - (1 / 10 : ℝ) ^ 2)))
      _ < (1 / Real.pi) * (3 / 5) := mul_lt_mul_of_pos_left h_inner (by positivity)
      _ = (3 / 5) / Real.pi := by ring
      _ < (3 / 5) / 3.14 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
  linarith

/-- First Case Study, Working Condition (b) ($k = 5/2$, $\bar{K}^b = 2/5$): the exact describing
function $F(X)$ has both $X_1^b \in (2, 7)$ and $X_2^b > 7$ solving
$F(X)\,G_1(5/2, j\bar\omega) = -1$. -/
theorem exists_isSelfSustaining_caseStudy1ExactDF_case_b :
    (∃ X₁ ∈ Set.Ioo (2 : ℝ) 7,
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₁) ∧
    (∃ X₂ > (7 : ℝ),
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₂) := by
  have h7 : 2 / 5 < caseStudy1ExactDF 7 := caseStudy1ExactDF_seven_gt_two_fifths
  constructor
  · obtain ⟨X₁, hX₁, hFX₁⟩ := exists_root_Ioo continuous_caseStudy1ExactDF
      (by norm_num : (2 : ℝ) < 7) (Or.inl ⟨by rw [caseStudy1ExactDF_two]; norm_num, h7⟩)
    refine ⟨X₁, hX₁, ?_⟩
    rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos]
    exact ⟨rfl, hFX₁.trans caseStudy1GainMargin_two_point_five.symm⟩
  · obtain ⟨X₂, hX₂, hFX₂⟩ := exists_root_Ioi continuous_caseStudy1ExactDF
      tendsto_caseStudy1ExactDF_atTop (by norm_num) h7
    refine ⟨X₂, hX₂, ?_⟩
    rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos]
    exact ⟨rfl, hFX₂.trans caseStudy1GainMargin_two_point_five.symm⟩

private theorem caseStudy1ExactDF_inj_on_Ioo_two_seven {k X₁ Y : ℝ} (hk : 0 < k)
    (hX₁ : X₁ ∈ Set.Ioo (2 : ℝ) 7) (hY : Y ∈ Set.Ioo (2 : ℝ) 7)
    (hSS₁ : IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer k) caseStudy1Freq X₁)
    (hSSY : IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer k) caseStudy1Freq Y) :
    Y = X₁ := by
  rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos hk caseStudy1Freq_pos] at hSS₁ hSSY
  exact strictMonoOn_caseStudy1ExactDF_Icc_two_seven.injOn
    ⟨hY.1.le, hY.2.le⟩ ⟨hX₁.1.le, hX₁.2.le⟩ (hSSY.2.trans hSS₁.2.symm)

/-- First Case Study, Working Condition (b) ($k = 5/2$, $\bar{K}^b = 2/5$): the exact describing
function $F(X)$ has a unique ascending-branch self-sustaining solution $X_1^b \in (2, 7)$ (which
is unstable) and a descending-branch self-sustaining solution $X_2^b \in (7, 20)$. -/
theorem exists_unique_isSelfSustaining_caseStudy1ExactDF_case_b :
    (∃! X₁, X₁ ∈ Set.Ioo (2 : ℝ) 7 ∧
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₁) ∧
    (∀ X₁ ∈ Set.Ioo (2 : ℝ) 7,
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₁ →
        IsUnstableLimitCycleIntersection caseStudy1ExactDF
          (caseStudy1GainMargin (5 / 2)) X₁) ∧
    (∃ X₂ ∈ Set.Ioo (7 : ℝ) 20,
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₂) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X₁, hX₁, hSS₁⟩ := exists_isSelfSustaining_caseStudy1ExactDF_case_b.1
    exact ⟨X₁, ⟨hX₁, hSS₁⟩, fun Y ⟨hY, hSSY⟩ ↦
      caseStudy1ExactDF_inj_on_Ioo_two_seven (by norm_num) hX₁ hY hSS₁ hSSY⟩
  · intro X₁ hX₁ hSS₁
    rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos] at hSS₁
    rw [isUnstableLimitCycleIntersection_iff]
    exact ⟨by linarith [hX₁.1], hSS₁.2, deriv_caseStudy1ExactDF_pos_on_Ioo_two_seven hX₁.1 hX₁.2⟩
  · obtain ⟨X₂, hX₂, hFX₂⟩ := exists_root_Ioo continuous_caseStudy1ExactDF
      (by norm_num : (7 : ℝ) < 20)
      (Or.inr ⟨caseStudy1ExactDF_twenty_lt_two_fifths, caseStudy1ExactDF_seven_gt_two_fifths⟩)
    refine ⟨X₂, hX₂, ?_⟩
    rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos]
    exact ⟨rfl, hFX₂.trans caseStudy1GainMargin_two_point_five.symm⟩

/-- For all $X \ge 7$, the First Case Study qualitative describing function stays strictly above
$\frac{1}{6}$. -/
theorem caseStudy1QualitativeDF_gt_one_sixth_of_ge_seven {X : ℝ} (h7 : 7 ≤ X) :
    1 / 6 < caseStudy1QualitativeDF X := by
  rcases le_or_gt X 20 with h20 | h20
  · rw [caseStudy1QualitativeDF_of_mem_Icc_seven_twenty h7 h20]
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 7) (by linarith) h20]
  · rw [caseStudy1QualitativeDF_of_gt_twenty h20, qualitativePsiKernel_of_ge h20.le, psiKernel_def]
    have hX_pos : 0 < X := by linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsqrt_le : Real.sqrt (1 - (20 / X) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (20 / X)])
    have hpsi_lt :
        3 * (4 / (Real.pi * X) * Real.sqrt (1 - (20 / X) ^ 2)) < 12 / (3.14 * X) := by
      calc 3 * (4 / (Real.pi * X) * Real.sqrt (1 - (20 / X) ^ 2))
        _ ≤ 3 * (4 / (Real.pi * X) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (by norm_num)
        _ = 12 / (Real.pi * X) := by ring
        _ < 12 / (3.14 * X) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity)
            (mul_lt_mul_of_pos_right hpi_gt hX_pos)
    have h_alg : 173 / 480 + (5 / 24 - 173 / 480) * (1 - 20 / X) = 5 / 24 + (73 / 24) / X := by
      ring
    have h_comb : (73 / 24) / X - 12 / (3.14 * X) = (-2939 / 3768) / X := by
      field_simp; ring
    have h_inv : 1 / X < 1 / 20 := one_div_lt_one_div_of_lt (by norm_num) h20
    have h_tail : (-2939 / 3768) / 20 < (-2939 / 3768) / X := by
      have h1 : (-2939 / 3768 : ℝ) / X = (-2939 / 3768) * (1 / X) := by ring
      have h2 : (-2939 / 3768 : ℝ) / 20 = (-2939 / 3768) * (1 / 20) := by ring
      rw [h1, h2]
      nlinarith
    linarith

/-- First Case Study, Working Condition (c) ($k = 6$, $\bar{K}^c = 1/6$): ascending-branch unstable
intersection $X_1^c = 27/11 \in (2, 7)$ at $\bar\omega = \sqrt{2}$, with $\tilde{F}(X) > 1/6$ on
$[7, 20]$. -/
theorem isSelfSustaining_caseStudy1QualitativeDF_case_c :
    (27 / 11 : ℝ) ∈ Set.Ioo 2 7 ∧
      IsSelfSustaining caseStudy1QualitativeDF (caseStudy1Transfer 6)
        caseStudy1Freq (27 / 11) ∧
      IsUnstableLimitCycleIntersection caseStudy1QualitativeDF
        (caseStudy1GainMargin 6) (27 / 11) ∧
      (∀ X ∈ Set.Icc (7 : ℝ) 20, 1 / 6 < caseStudy1QualitativeDF X) := by
  have hval : caseStudy1QualitativeDF (27 / 11) = 1 / 6 := by
    rw [caseStudy1QualitativeDF_of_mem_Icc_two_seven (by norm_num) (by norm_num)]; norm_num
  have hderiv : deriv caseStudy1QualitativeDF (27 / 11) = 121 / 405 := by
    rw [(hasDerivAt_caseStudy1QualitativeDF_on_Ioo_two_seven
      (X := 27 / 11) (by norm_num) (by norm_num)).deriv]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos]
    exact ⟨rfl, hval.trans caseStudy1GainMargin_six.symm⟩
  · rw [isUnstableLimitCycleIntersection_iff, caseStudy1GainMargin_six, hval, hderiv]
    exact ⟨by norm_num, rfl, by norm_num⟩
  · rintro X ⟨h7, _⟩
    exact caseStudy1QualitativeDF_gt_one_sixth_of_ge_seven h7

/-- Complete characterization of qualitative limit cycles for First Case Study, Working Condition
(c) ($k = 6$, $\bar{K}^c = 1/6$): $X = 27/11$ is the unique self-sustaining amplitude. -/
theorem isSelfSustaining_caseStudy1QualitativeDF_case_c_iff (X : ℝ) :
    IsSelfSustaining caseStudy1QualitativeDF (caseStudy1Transfer 6) caseStudy1Freq X ↔
      X = 27 / 11 := by
  constructor
  · intro hSS
    rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos,
      caseStudy1GainMargin_six] at hSS
    rcases le_or_gt X 2 with h2 | h2
    · rw [caseStudy1QualitativeDF_of_le_two h2] at hSS; norm_num at hSS
    · rcases lt_or_ge X 7 with h7 | h7
      · have hval := hSS.2
        rw [caseStudy1QualitativeDF_of_mem_Icc_two_seven h2.le h7.le] at hval
        have hX_ne : X ≠ 0 := by linarith
        field_simp at hval
        linarith
      · linarith [caseStudy1QualitativeDF_gt_one_sixth_of_ge_seven h7, hSS.2]
  · rintro rfl
    exact isSelfSustaining_caseStudy1QualitativeDF_case_c.2.1

/-- First Case Study, Working Condition (c) ($k = 6$, $\bar{K}^c = 1/6$): the exact describing
function $F(X)$ has a solution $X_1^c \in (2, 7)$ solving $F(X_1^c)\,G_1(6, j\bar\omega) = -1$. -/
theorem exists_isSelfSustaining_caseStudy1ExactDF_case_c :
    ∃ X₁ ∈ Set.Ioo (2 : ℝ) 7,
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer 6) caseStudy1Freq X₁ := by
  have h7 : 1 / 6 < caseStudy1ExactDF 7 :=
    lt_trans (by norm_num : (1 / 6 : ℝ) < 2 / 5) caseStudy1ExactDF_seven_gt_two_fifths
  obtain ⟨X₁, hX₁, hFX₁⟩ := exists_root_Ioo continuous_caseStudy1ExactDF (by norm_num : (2 : ℝ) < 7)
    (Or.inl ⟨by rw [caseStudy1ExactDF_two]; norm_num, h7⟩)
  refine ⟨X₁, hX₁, ?_⟩
  rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos]
  exact ⟨rfl, hFX₁.trans caseStudy1GainMargin_six.symm⟩

/-- First Case Study, Working Condition (c) ($k = 6$, $\bar{K}^c = 1/6$): the exact describing
function $F(X)$ has a unique self-sustaining solution $X_1^c \in (2, 7)$, and it is an unstable
limit-cycle intersection. -/
theorem exists_unique_isSelfSustaining_caseStudy1ExactDF_case_c_Ioo_two_seven :
    (∃! X₁, X₁ ∈ Set.Ioo (2 : ℝ) 7 ∧
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer 6) caseStudy1Freq X₁) ∧
    (∀ X₁ ∈ Set.Ioo (2 : ℝ) 7,
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer 6) caseStudy1Freq X₁ →
        IsUnstableLimitCycleIntersection caseStudy1ExactDF (caseStudy1GainMargin 6) X₁) := by
  constructor
  · obtain ⟨X₁, hX₁, hSS₁⟩ := exists_isSelfSustaining_caseStudy1ExactDF_case_c
    exact ⟨X₁, ⟨hX₁, hSS₁⟩, fun Y ⟨hY, hSSY⟩ ↦
      caseStudy1ExactDF_inj_on_Ioo_two_seven (by norm_num) hX₁ hY hSS₁ hSSY⟩
  · intro X₁ hX₁ hSS₁
    rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos] at hSS₁
    rw [isUnstableLimitCycleIntersection_iff]
    exact ⟨by linarith [hX₁.1], hSS₁.2, deriv_caseStudy1ExactDF_pos_on_Ioo_two_seven hX₁.1 hX₁.2⟩

/-! ### 3. Second Case Study: Piecewise Nonlinearity, Describing Functions, and Limit Cycles -/

/-- Piecewise-affine static nonlinearity of the Second Case Study, with thresholds
$\mathbf{X} = [3, 6, 10]$, initial slope $m_0 = 1$, slope changes
$\delta\mathbf{m} = [-1, 7/4, -7/4]$, and zero jumps $\mathbf{Y} = [0, 0, 0]$. -/
noncomputable def caseStudy2Nonlinearity : PiecewiseNonlinearity 3 where
  X := ![3, 6, 10]
  hX_pos := by intro j; fin_cases j <;> norm_num
  hX_mono := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  m₀ := 1
  δm := ![-1, 7 / 4, -7 / 4]
  Y := ![0, 0, 0]

/-- Breakpoint-slope-jump profile for the Second Case Study nonlinearity:
$\overline{\mathbf{X}} = [0, 3, 6, 10]$, $\mathbf{m} = [1, 0, 7/4, 0]$, and
$\overline{\mathbf{Y}}_d = [0, 0, 0]$. -/
noncomputable def caseStudy2Profile : QualitativeProfile 3 where
  xBar := ![3, 6, 10]
  hX_pos := by intro j; fin_cases j <;> norm_num
  hX_mono := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  m₀ := 1
  m := ![0, 7 / 4, 0]
  yJump := ![0, 0, 0]

/-- The qualitative describing function $\tilde{F}(X)$ of the Second Case Study. -/
noncomputable def caseStudy2QualitativeDF (X : ℝ) : ℝ :=
  qualitativeDF caseStudy2Profile rationalPhiKernel X

theorem caseStudy2QualitativeDF_def (X : ℝ) :
    caseStudy2QualitativeDF X = qualitativeDF caseStudy2Profile rationalPhiKernel X := by rfl

/-- The exact describing function $F(X)$ of the Second Case Study nonlinearity:
$F(X) = 1 + F_d(-1, 3, X) + F_d(7/4, 6, X) + F_d(-7/4, 10, X)$. -/
noncomputable def caseStudy2ExactDF (X : ℝ) : ℝ :=
  1 + deadZoneDF (-1) 3 X + deadZoneDF (7 / 4) 6 X + deadZoneDF (-7 / 4) 10 X

theorem caseStudy2ExactDF_def (X : ℝ) :
    caseStudy2ExactDF X =
      1 + deadZoneDF (-1) 3 X + deadZoneDF (7 / 4) 6 X + deadZoneDF (-7 / 4) 10 X := by rfl

/-- Closed-form identity linking `caseStudy2Nonlinearity.exactDF` to `caseStudy2ExactDF`. -/
theorem caseStudy2Nonlinearity_exactDF_eq (X : ℝ) :
    caseStudy2Nonlinearity.exactDF X = caseStudy2ExactDF X := by
  rw [PiecewiseNonlinearity.exactDF_def, caseStudy2ExactDF_def]
  simp only [caseStudy2Nonlinearity, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, relayDF_zero_left]
  ring

/-- For $X > 0$, the integral describing function of `caseStudy2Nonlinearity.eval` equals
`caseStudy2ExactDF X`. -/
theorem describingFunction_caseStudy2Nonlinearity {X : ℝ} (hX : 0 < X) :
    describingFunction caseStudy2Nonlinearity.eval X = caseStudy2ExactDF X :=
  (caseStudy2Nonlinearity.describingFunction_eval hX).trans (caseStudy2Nonlinearity_exactDF_eq X)

private theorem caseStudy2Nonlinearity_eval_eq (x : ℝ) :
    caseStudy2Nonlinearity.eval x =
      x + deadZoneNonlinearity (-1) 3 x + deadZoneNonlinearity (7 / 4) 6 x +
        deadZoneNonlinearity (-7 / 4) 10 x := by
  rw [PiecewiseNonlinearity.eval_def]
  simp only [caseStudy2Nonlinearity, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, relayNonlinearity_zero_left]
  ring

/-- Vertex evaluation of the Second Case Study nonlinearity at $x = 3$: $y(3) = 3$. -/
theorem caseStudy2Nonlinearity_eval_three : caseStudy2Nonlinearity.eval 3 = 3 := by
  rw [caseStudy2Nonlinearity_eval_eq,
    deadZoneNonlinearity_of_abs_le (-1) (by norm_num : |(3 : ℝ)| ≤ 3),
    deadZoneNonlinearity_of_abs_le (7 / 4) (by norm_num : |(3 : ℝ)| ≤ 6),
    deadZoneNonlinearity_of_abs_le (-7 / 4) (by norm_num : |(3 : ℝ)| ≤ 10)]
  ring

/-- Vertex evaluation of the Second Case Study nonlinearity at $x = 6$: $y(6) = 3$. -/
theorem caseStudy2Nonlinearity_eval_six : caseStudy2Nonlinearity.eval 6 = 3 := by
  rw [caseStudy2Nonlinearity_eval_eq,
    deadZoneNonlinearity_of_ge (-1) (by norm_num) (by norm_num),
    deadZoneNonlinearity_of_abs_le (7 / 4) (by norm_num : |(6 : ℝ)| ≤ 6),
    deadZoneNonlinearity_of_abs_le (-7 / 4) (by norm_num : |(6 : ℝ)| ≤ 10)]
  norm_num

/-- Vertex evaluation of the Second Case Study nonlinearity at $x = 10$: $y(10) = 10$. -/
theorem caseStudy2Nonlinearity_eval_ten : caseStudy2Nonlinearity.eval 10 = 10 := by
  rw [caseStudy2Nonlinearity_eval_eq,
    deadZoneNonlinearity_of_ge (-1) (by norm_num) (by norm_num),
    deadZoneNonlinearity_of_ge (7 / 4) (by norm_num) (by norm_num),
    deadZoneNonlinearity_of_abs_le (-7 / 4) (by norm_num : |(10 : ℝ)| ≤ 10)]
  norm_num

/-- Vertex evaluation of the Second Case Study nonlinearity at $x = 19$: $y(19) = 10$. -/
theorem caseStudy2Nonlinearity_eval_nineteen : caseStudy2Nonlinearity.eval 19 = 10 := by
  rw [caseStudy2Nonlinearity_eval_eq,
    deadZoneNonlinearity_of_ge (-1) (by norm_num) (by norm_num),
    deadZoneNonlinearity_of_ge (7 / 4) (by norm_num) (by norm_num),
    deadZoneNonlinearity_of_ge (-7 / 4) (by norm_num) (by norm_num)]
  norm_num

theorem continuous_caseStudy2QualitativeDF : Continuous caseStudy2QualitativeDF :=
  continuous_qualitativeDF caseStudy2Profile isQualitativePhiKernel_rationalPhiKernel

theorem continuous_caseStudy2ExactDF : Continuous caseStudy2ExactDF :=
  ((continuous_const.add (continuous_deadZoneDF (-1) (by norm_num))).add
    (continuous_deadZoneDF (7 / 4) (by norm_num))).add
    (continuous_deadZoneDF (-7 / 4) (by norm_num))

/-- On $(-\infty, 3]$, `caseStudy2QualitativeDF` equals $1$. -/
theorem caseStudy2QualitativeDF_of_le_three {X : ℝ} (hX : X ≤ 3) :
    caseStudy2QualitativeDF X = 1 :=
  qualitativeDF_of_le_first caseStudy2Profile rationalPhiKernel (by decide)
    (by simpa [caseStudy2Profile] using hX)

theorem caseStudy2QualitativeDF_three : caseStudy2QualitativeDF 3 = 1 :=
  caseStudy2QualitativeDF_of_le_three le_rfl

/-- On $[3, 6]$, $\tilde{F}(X) = \frac{3}{X}$. -/
theorem caseStudy2QualitativeDF_of_mem_Icc_three_six {X : ℝ} (h3 : 3 ≤ X) (h6 : X ≤ 6) :
    caseStudy2QualitativeDF X = 3 / X := by
  rw [caseStudy2QualitativeDF_def,
    qualitativeDF_eq_branch_on_Icc caseStudy2Profile isQualitativePhiKernel_rationalPhiKernel
      (j := 0) (by decide) (by simpa [caseStudy2Profile] using h3)
      (by simpa [caseStudy2Profile] using h6),
    qualitativeBranch_succ_of_lt caseStudy2Profile rationalPhiKernel (by decide) X,
    qualitativeBranch_zero]
  simp only [caseStudy2Profile, Fin.mk_zero, Matrix.cons_val_zero]
  rw [rationalPhiKernel_of_ge_one (by linarith : 1 ≤ X / 3), one_div_div]; ring

/-- Junction value at $X_2 = 6$: $\tilde{F}(6) = \frac{1}{2}$. -/
theorem caseStudy2QualitativeDF_six : caseStudy2QualitativeDF 6 = 1 / 2 := by
  rw [caseStudy2QualitativeDF_of_mem_Icc_three_six (by norm_num) le_rfl]; norm_num

/-- On $[6, 10]$, $\tilde{F}(X) = \frac{7}{4} - \frac{15}{2 X}$. -/
theorem caseStudy2QualitativeDF_of_mem_Icc_six_ten {X : ℝ} (h6 : 6 ≤ X) (h10 : X ≤ 10) :
    caseStudy2QualitativeDF X = 7 / 4 - 15 / (2 * X) := by
  rw [caseStudy2QualitativeDF_def,
    qualitativeDF_eq_branch_on_Icc caseStudy2Profile isQualitativePhiKernel_rationalPhiKernel
      (j := 1) (by decide) (by simpa [caseStudy2Profile] using h6)
      (by simpa [caseStudy2Profile] using h10),
    qualitativeBranch_succ_of_lt caseStudy2Profile rationalPhiKernel (by decide) X]
  have hF1_6 : qualitativeBranch caseStudy2Profile rationalPhiKernel 1 6 = 1 / 2 := by
    rw [qualitativeBranch_succ_of_lt caseStudy2Profile rationalPhiKernel (by decide) 6,
      qualitativeBranch_zero]
    simp only [caseStudy2Profile, Fin.mk_zero, Matrix.cons_val_zero]
    rw [rationalPhiKernel_of_ge_one (by norm_num)]; norm_num
  have hX1 : caseStudy2Profile.xBar ⟨1, by decide⟩ = 6 := by simp [caseStudy2Profile]
  have hm1 : caseStudy2Profile.m ⟨1, by decide⟩ = 7 / 4 := by simp [caseStudy2Profile]
  have hY1 : caseStudy2Profile.yJump ⟨1, by decide⟩ = 0 := by simp [caseStudy2Profile]
  rw [hX1, hm1, hY1, hF1_6, rationalPhiKernel_of_ge_one (by linarith : 1 ≤ X / 6), one_div_div]
  ring

/-- Junction value at $X_3 = 10$: $\tilde{F}(10) = 1$. -/
theorem caseStudy2QualitativeDF_ten : caseStudy2QualitativeDF 10 = 1 := by
  rw [caseStudy2QualitativeDF_of_mem_Icc_six_ten (by norm_num) le_rfl]; norm_num

/-- On $[10, \infty)$, $\tilde{F}(X) = \frac{10}{X}$. -/
theorem caseStudy2QualitativeDF_of_ge_ten {X : ℝ} (h10 : 10 ≤ X) :
    caseStudy2QualitativeDF X = 10 / X := by
  rcases eq_or_lt_of_le h10 with rfl | hgt
  · rw [caseStudy2QualitativeDF_ten]; norm_num
  · rw [caseStudy2QualitativeDF_def,
      qualitativeDF_of_gt_last caseStudy2Profile rationalPhiKernel (by decide)
        (by simpa [caseStudy2Profile] using hgt),
      qualitativeBranch_succ_of_lt caseStudy2Profile rationalPhiKernel (by decide) X]
    have hF2_10 : qualitativeBranch caseStudy2Profile rationalPhiKernel 2 10 = 1 := by
      rw [← qualitativeDF_eq_branch_on_Icc caseStudy2Profile
        isQualitativePhiKernel_rationalPhiKernel (j := 1) (by decide)
        (by norm_num [caseStudy2Profile]) (by norm_num [caseStudy2Profile])]
      exact caseStudy2QualitativeDF_ten
    have hX2 : caseStudy2Profile.xBar ⟨2, by decide⟩ = 10 := by simp [caseStudy2Profile]
    have hm2 : caseStudy2Profile.m ⟨2, by decide⟩ = 0 := by simp [caseStudy2Profile]
    have hY2 : caseStudy2Profile.yJump ⟨2, by decide⟩ = 0 := by simp [caseStudy2Profile]
    rw [hX2, hm2, hY2, hF2_10, rationalPhiKernel_of_ge_one (by linarith : 1 ≤ X / 10), one_div_div]
    ring

/-- Strict antitonicity of `caseStudy2QualitativeDF` on $[3, 6]$. -/
theorem strictAntiOn_caseStudy2QualitativeDF_Icc_three_six :
    StrictAntiOn caseStudy2QualitativeDF (Set.Icc 3 6) := by
  intro a ha b hb hab
  rw [caseStudy2QualitativeDF_of_mem_Icc_three_six ha.1 ha.2,
    caseStudy2QualitativeDF_of_mem_Icc_three_six hb.1 hb.2]
  exact div_lt_div_of_pos_left (by norm_num) (by linarith [ha.1]) hab

/-- Strict monotonicity of `caseStudy2QualitativeDF` on $[6, 10]$. -/
theorem strictMonoOn_caseStudy2QualitativeDF_Icc_six_ten :
    StrictMonoOn caseStudy2QualitativeDF (Set.Icc 6 10) := by
  intro a ha b hb hab
  rw [caseStudy2QualitativeDF_of_mem_Icc_six_ten ha.1 ha.2,
    caseStudy2QualitativeDF_of_mem_Icc_six_ten hb.1 hb.2]
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 15) (by linarith [ha.1])
    (by linarith : 2 * a < 2 * b)]

/-- Strict antitonicity of `caseStudy2QualitativeDF` on $[10, \infty)$. -/
theorem strictAntiOn_caseStudy2QualitativeDF_Ici_ten :
    StrictAntiOn caseStudy2QualitativeDF (Set.Ici 10) := by
  intro a ha b hb hab; rw [Set.mem_Ici] at ha hb
  rw [caseStudy2QualitativeDF_of_ge_ten ha, caseStudy2QualitativeDF_of_ge_ten hb]
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) hab

/-- Asymptotic limit $\lim_{X \to \infty} \tilde{F}(X) = 0$ in Case Study 2. -/
theorem tendsto_caseStudy2QualitativeDF_atTop : Tendsto caseStudy2QualitativeDF atTop (nhds 0) := by
  have h := tendsto_qualitativeDF_atTop caseStudy2Profile
    isQualitativePhiKernel_rationalPhiKernel (by decide)
  rwa [show caseStudy2Profile.m ⟨3 - 1, by decide⟩ = 0 from rfl] at h

/-- Asymptotic limit $\lim_{X \to \infty} F(X) = 0$ in Case Study 2. -/
theorem tendsto_caseStudy2ExactDF_atTop : Tendsto caseStudy2ExactDF atTop (nhds 0) := by
  rw [funext caseStudy2ExactDF_def]
  have hsum := (((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_deadZoneDF_atTop (-1) (X₁ := 3) (by norm_num))).add
    (tendsto_deadZoneDF_atTop (7 / 4) (X₁ := 6) (by norm_num))).add
    (tendsto_deadZoneDF_atTop (-7 / 4) (X₁ := 10) (by norm_num))
  rwa [show (1 : ℝ) + (-1) + 7 / 4 + (-7 / 4) = 0 by ring] at hsum

/-- Global upper bound $\tilde{F}(X) \le 1$ in Case Study 2. -/
theorem caseStudy2QualitativeDF_le_one (X : ℝ) : caseStudy2QualitativeDF X ≤ 1 := by
  rcases le_or_gt X 3 with h3 | h3
  · rw [caseStudy2QualitativeDF_of_le_three h3]
  · rcases le_or_gt X 6 with h6 | h6
    · rw [caseStudy2QualitativeDF_of_mem_Icc_three_six h3.le h6]
      exact (div_le_one (by linarith)).mpr h3.le
    · rcases le_or_gt X 10 with h10 | h10
      · rw [caseStudy2QualitativeDF_of_mem_Icc_six_ten h6.le h10]
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 15) (by linarith)
          (by linarith : 2 * X ≤ 20)]
      · rw [caseStudy2QualitativeDF_of_ge_ten h10.le]
        exact (div_le_one (by linarith)).mpr h10.le

/-- For $X \le 6$, the Second Case Study exact describing function reduces to
$1 - F_d(1, 3, X)$. -/
theorem caseStudy2ExactDF_eq_of_le_six {X : ℝ} (hX : X ≤ 6) :
    caseStudy2ExactDF X = 1 - deadZoneDF 1 3 X := by
  rw [caseStudy2ExactDF_def, deadZoneDF_neg_slope 1 3 X,
    deadZoneDF_of_le (7 / 4) (by norm_num) hX,
    deadZoneDF_of_le (-7 / 4) (by norm_num) (by linarith)]
  ring

/-- On $(3, 6)$, the Second Case Study exact describing function has strictly negative derivative.
-/
theorem deriv_caseStudy2ExactDF_neg_on_Ioo_three_six {X : ℝ} (h3 : 3 < X) (h6 : X < 6) :
    deriv caseStudy2ExactDF X < 0 := by
  have hd : HasDerivAt (deadZoneDF 1 3) (deriv (deadZoneDF 1 3) X) X :=
    (hasDerivAt_deadZoneDF 1 (by norm_num) h3).deriv ▸ hasDerivAt_deadZoneDF 1 (by norm_num) h3
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - deadZoneDF 1 3 y) (-deriv (deadZoneDF 1 3) X) X := by
    convert (hasDerivAt_const X (1 : ℝ)).sub hd using 1; ring
  have hcase : HasDerivAt caseStudy2ExactDF (-deriv (deadZoneDF 1 3) X) X := by
    apply hsub.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h6] with y (hy : y < 6)
    exact caseStudy2ExactDF_eq_of_le_six hy.le
  rw [hcase.deriv]
  linarith [deriv_deadZoneDF_pos (m := 1) (X₁ := 3) (by norm_num) (by norm_num) h3]

/-- Strict antitonicity of `caseStudy2ExactDF` on $[3, 6]$. -/
theorem strictAntiOn_caseStudy2ExactDF_Icc_three_six :
    StrictAntiOn caseStudy2ExactDF (Set.Icc 3 6) := by
  intro a ha b hb hab
  rw [caseStudy2ExactDF_eq_of_le_six ha.2, caseStudy2ExactDF_eq_of_le_six hb.2]
  linarith [strictMonoOn_deadZoneDF (m := 1) (X₁ := 3) (by norm_num) (by norm_num)
    (Set.mem_Ici.mpr ha.1) (Set.mem_Ici.mpr hb.1) hab]

theorem caseStudy2ExactDF_three : caseStudy2ExactDF 3 = 1 := by
  rw [caseStudy2ExactDF_eq_of_le_six (by norm_num), deadZoneDF_self 1 (by norm_num)]; ring

/-- Upper bound $F(6) = \frac{1}{3} + \frac{\sqrt{3}}{2\pi} < \frac{5}{8} < \frac{4}{5}$ at $X = 6$
in Case Study 2. -/
theorem caseStudy2ExactDF_six_lt_five_eighths : caseStudy2ExactDF 6 < 5 / 8 := by
  rw [caseStudy2ExactDF_eq_of_le_six le_rfl, deadZoneDF_of_ge 1 (by norm_num), phiKernel_def]
  have hdiv : 1 / ((6 : ℝ) / 3) = 1 / 2 := by norm_num
  rw [hdiv, arcsin_one_half]
  have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    have hrad : (1 : ℝ) - (1 / 2) ^ 2 = 3 * (1 / 2) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  rw [hsqrt]
  have hsqrt3_lt : Real.sqrt 3 < 7 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h_id : 1 - 1 * (1 - 2 / Real.pi * (Real.pi / 6 + 1 / 2 * (Real.sqrt 3 / 2))) =
      1 / 3 + Real.sqrt 3 / (2 * Real.pi) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  rw [h_id]
  have hbound : Real.sqrt 3 / (2 * Real.pi) < (7 / 4) / 6 :=
    lt_trans (div_lt_div_of_pos_right hsqrt3_lt (by positivity))
      (div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith))
  linarith

theorem caseStudy2ExactDF_six_lt_four_fifths : caseStudy2ExactDF 6 < 4 / 5 :=
  lt_trans caseStudy2ExactDF_six_lt_five_eighths (by norm_num)

/-- Global upper bound $F(X) < \frac{12}{5} = 2.4$ in Case Study 2. -/
theorem caseStudy2ExactDF_lt_twelve_div_five (X : ℝ) : caseStudy2ExactDF X < 12 / 5 := by
  have hneg1 : ∀ y : ℝ, deadZoneDF (-1) 3 y = -deadZoneDF 1 3 y := deadZoneDF_neg_slope 1 3
  have hneg3 : ∀ y : ℝ, deadZoneDF (-7 / 4) 10 y = -deadZoneDF (7 / 4) 10 y := by
    intro y; rw [show (-7 / 4 : ℝ) = -(7 / 4) by norm_num, deadZoneDF_neg_slope]
  rcases lt_or_ge X 6 with h6 | h6
  · rw [caseStudy2ExactDF_eq_of_le_six h6.le]
    linarith [deadZoneDF_nonneg (m := 1) (X₁ := 3) (by norm_num) (by norm_num) X]
  · have h_at_6 : caseStudy2ExactDF 6 = 1 - deadZoneDF 1 3 6 :=
      caseStudy2ExactDF_eq_of_le_six le_rfl
    have hmono : deadZoneDF 1 3 6 ≤ deadZoneDF 1 3 X :=
      (strictMonoOn_deadZoneDF (m := 1) (X₁ := 3) (by norm_num) (by norm_num)).monotoneOn
        (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) h6
    have h2 : deadZoneDF (7 / 4) 6 X < 7 / 4 := deadZoneDF_lt_slope (by norm_num) (by norm_num) X
    have h3 : 0 ≤ deadZoneDF (7 / 4) 10 X := deadZoneDF_nonneg (by norm_num) (by norm_num) X
    have h6_bound := caseStudy2ExactDF_six_lt_five_eighths
    rw [caseStudy2ExactDF_def, hneg1 X, hneg3 X]; linarith

/-- Second Case Study, Working Condition 1 ($k = 5$, $\bar{K}^a = 12/5$): no qualitative limit
cycle. -/
theorem not_isSelfSustaining_caseStudy2QualitativeDF_case_1 {ω X : ℝ} (hω : 0 < ω) :
    ¬ IsSelfSustaining caseStudy2QualitativeDF (caseStudy2Transfer 5) ω X := by
  rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) hω, caseStudy2GainMargin_five]
  rintro ⟨_, hFX⟩; linarith [caseStudy2QualitativeDF_le_one X]

/-- Second Case Study, Working Condition 1 ($k = 5$, $\bar{K}^a = 12/5$): no exact limit cycle. -/
theorem not_isSelfSustaining_caseStudy2ExactDF_case_1 {ω X : ℝ} (hω : 0 < ω) :
    ¬ IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 5) ω X := by
  rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) hω, caseStudy2GainMargin_five]
  exact fun ⟨_, hFX⟩ ↦ (caseStudy2ExactDF_lt_twelve_div_five X).ne hFX

/-- Negative derivative $\tilde{F}'(X) = -\frac{3}{X^2}$ on $(3, 6)$ in Case Study 2. -/
theorem hasDerivAt_caseStudy2QualitativeDF_on_Ioo_three_six {X : ℝ} (h3 : 3 < X) (h6 : X < 6) :
    HasDerivAt caseStudy2QualitativeDF (-3 / X ^ 2) X := by
  apply (hasDerivAt_const_div 3 (by linarith : X ≠ 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h3 h6] with y hy
  exact caseStudy2QualitativeDF_of_mem_Icc_three_six hy.1.le hy.2.le

/-- Positive derivative $\tilde{F}'(X) = \frac{15}{2 X^2}$ on $(6, 10)$ in Case Study 2. -/
theorem hasDerivAt_caseStudy2QualitativeDF_on_Ioo_six_ten {X : ℝ} (h6 : 6 < X) (h10 : X < 10) :
    HasDerivAt caseStudy2QualitativeDF (15 / (2 * X ^ 2)) X := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 7 / 4 - (15 / 2) / y) (15 / (2 * X ^ 2)) X := by
    convert (hasDerivAt_const X (7 / 4 : ℝ)).sub
      (hasDerivAt_const_div (15 / 2) (by linarith : X ≠ 0)) using 1; ring
  apply h1.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h6 h10] with y hy
  rw [caseStudy2QualitativeDF_of_mem_Icc_six_ten hy.1.le hy.2.le]; ring

/-- Negative derivative $\tilde{F}'(X) = -\frac{10}{X^2}$ on $(10, \infty)$ in Case Study 2. -/
theorem hasDerivAt_caseStudy2QualitativeDF_on_Ioi_ten {X : ℝ} (h10 : 10 < X) :
    HasDerivAt caseStudy2QualitativeDF (-10 / X ^ 2) X := by
  apply (hasDerivAt_const_div 10 (by linarith : X ≠ 0)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h10] with y hy
  exact caseStudy2QualitativeDF_of_ge_ten (le_of_lt hy)

/-- Second Case Study, Working Condition 2 ($k = 30$, $\bar{K}^c = 2/5$): unique qualitative stable
limit cycle $X = 25 > 10$ at $\bar\omega = \sqrt{3}$, while $\tilde{F}(X) \ge 1/2$ for $X \le 10$.
-/
theorem isSelfSustaining_caseStudy2QualitativeDF_case_2 :
    (10 : ℝ) < 25 ∧
      IsSelfSustaining caseStudy2QualitativeDF (caseStudy2Transfer 30) caseStudy2Freq 25 ∧
      IsStableLimitCycleIntersection caseStudy2QualitativeDF (caseStudy2GainMargin 30) 25 ∧
      (∀ X ≤ (10 : ℝ), 1 / 2 ≤ caseStudy2QualitativeDF X) ∧
      (∀ X, IsSelfSustaining caseStudy2QualitativeDF (caseStudy2Transfer 30) caseStudy2Freq X →
        X = 25) := by
  have hval : caseStudy2QualitativeDF 25 = 2 / 5 := by
    rw [caseStudy2QualitativeDF_of_ge_ten (by norm_num)]; norm_num
  have hderiv : deriv caseStudy2QualitativeDF 25 = -2 / 125 := by
    rw [(hasDerivAt_caseStudy2QualitativeDF_on_Ioi_ten (X := 25) (by norm_num)).deriv]; norm_num
  have hge_half : ∀ X ≤ (10 : ℝ), 1 / 2 ≤ caseStudy2QualitativeDF X := by
    intro X hX10
    rcases le_or_gt X 3 with h3 | h3
    · rw [caseStudy2QualitativeDF_of_le_three h3]; norm_num
    · rcases le_or_gt X 6 with h6 | h6
      · rw [caseStudy2QualitativeDF_of_mem_Icc_three_six h3.le h6]
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by linarith) h6]
      · rw [caseStudy2QualitativeDF_of_mem_Icc_six_ten h6.le hX10]
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 15) (by norm_num)
          (by linarith : (12 : ℝ) ≤ 2 * X)]
  refine ⟨by norm_num, ?_, ?_, hge_half, ?_⟩
  · rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
    exact ⟨rfl, hval.trans caseStudy2GainMargin_thirty.symm⟩
  · rw [isStableLimitCycleIntersection_iff, caseStudy2GainMargin_thirty, hval, hderiv]
    exact ⟨by norm_num, rfl, by norm_num⟩
  · intro X hSS
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos,
      caseStudy2GainMargin_thirty] at hSS
    rcases le_or_gt X 10 with h10 | h10
    · linarith [hge_half X h10, hSS.2]
    · have h1 := hSS.2
      rw [caseStudy2QualitativeDF_of_ge_ten h10.le, div_eq_iff (by linarith : X ≠ 0)] at h1
      linarith

/-- At $X = 10$, the Second Case Study exact describing function exceeds $\frac{4}{5} = 0.8$. -/
theorem caseStudy2ExactDF_ten_gt_four_fifths : 4 / 5 < caseStudy2ExactDF 10 := by
  rw [caseStudy2ExactDF_def, deadZoneDF_of_ge (-1) (by norm_num),
    deadZoneDF_of_ge (7 / 4) (by norm_num), deadZoneDF_self (-7 / 4) (by norm_num),
    phiKernel_def, phiKernel_def]
  have hdiv1 : 1 / ((10 : ℝ) / 3) = 3 / 10 := by norm_num
  have hdiv2 : 1 / ((10 : ℝ) / 6) = 3 / 5 := by norm_num
  rw [hdiv1, hdiv2]
  have hsqrt_3_5 : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    have h1 : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hsqrt_3_10 : (9 / 10 : ℝ) ≤ Real.sqrt (1 - (3 / 10 : ℝ) ^ 2) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hsqrt_3_5]
  have harcsin_3_10 : (3 / 10 : ℝ) ≤ Real.arcsin (3 / 10) :=
    le_arcsin_of_mem_Ioo (by norm_num) (by norm_num)
  have harcsin_3_5 : Real.arcsin (3 / 5) ≤ Real.pi / 6 + 1 / 8 := by
    have h := arcsin_sub_arcsin_le (a := 1 / 2) (b := 3 / 5) (M := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [arcsin_one_half] at h
    linarith [show (3 / 5 - 1 / 2 : ℝ) / (4 / 5) = 1 / 8 by norm_num]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_alg :
      1 + -1 * (1 - 2 / Real.pi * (Real.arcsin (3 / 10) +
        3 / 10 * Real.sqrt (1 - (3 / 10 : ℝ) ^ 2))) +
        7 / 4 * (1 - 2 / Real.pi * (Real.arcsin (3 / 5) + 3 / 5 * (4 / 5))) + 0 =
      7 / 4 - (1 / Real.pi) *
        ((7 / 2) * Real.arcsin (3 / 5) + 42 / 25 -
          2 * Real.arcsin (3 / 10) - (3 / 5) * Real.sqrt (1 - (3 / 10 : ℝ) ^ 2)) := by
    field_simp; ring
  rw [h_alg]
  have h_inner :
      (7 / 2) * Real.arcsin (3 / 5) + 42 / 25 -
        2 * Real.arcsin (3 / 10) - (3 / 5) * Real.sqrt (1 - (3 / 10 : ℝ) ^ 2) ≤
      (7 / 12) * Real.pi + 391 / 400 := by linarith
  have h_quot :
      (1 / Real.pi) * ((7 / 2) * Real.arcsin (3 / 5) + 42 / 25 -
        2 * Real.arcsin (3 / 10) - (3 / 5) * Real.sqrt (1 - (3 / 10 : ℝ) ^ 2)) <
      7 / 12 + 1 / 3 := by
    calc (1 / Real.pi) * ((7 / 2) * Real.arcsin (3 / 5) + 42 / 25 -
          2 * Real.arcsin (3 / 10) - (3 / 5) * Real.sqrt (1 - (3 / 10 : ℝ) ^ 2))
      _ ≤ (1 / Real.pi) * ((7 / 12) * Real.pi + 391 / 400) :=
        mul_le_mul_of_nonneg_left h_inner (by positivity)
      _ = 7 / 12 + (391 / 400) / Real.pi := by field_simp
      _ < 7 / 12 + 1 / 3 := by
        have h1 : (391 / 400 : ℝ) / Real.pi < 1 / 3 := by
          rw [div_lt_div_iff₀ hpi_pos (by norm_num)]; linarith
        linarith
  linarith

/-- Second Case Study, Working Condition 2 ($k = 30$, $\bar{K}^c = 2/5$): the exact describing
function $F(X)$ has a limit-cycle solution $X > 10$ solving $F(X)\,G_2(30, j\bar\omega) = -1$. -/
theorem exists_isSelfSustaining_caseStudy2ExactDF_case_2 :
    ∃ X > (10 : ℝ),
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 30) caseStudy2Freq X := by
  have h10 : 2 / 5 < caseStudy2ExactDF 10 :=
    lt_trans (by norm_num : (2 / 5 : ℝ) < 4 / 5) caseStudy2ExactDF_ten_gt_four_fifths
  obtain ⟨X, hX, hFX⟩ := exists_root_Ioi continuous_caseStudy2ExactDF
    tendsto_caseStudy2ExactDF_atTop (by norm_num) h10
  refine ⟨X, hX, ?_⟩
  rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
  exact ⟨rfl, hFX.trans caseStudy2GainMargin_thirty.symm⟩

/-- Second Case Study, Working Condition 3 ($k = 15$, $\bar{K}^b = 4/5$), Inner Root:
$X_1^b = 15/4 \in (3, 6)$ is a stable limit-cycle intersection at $\bar\omega = \sqrt{3}$. -/
theorem isSelfSustaining_caseStudy2QualitativeDF_case_3_inner_stable :
    (15 / 4 : ℝ) ∈ Set.Ioo 3 6 ∧
      IsSelfSustaining caseStudy2QualitativeDF (caseStudy2Transfer 15)
        caseStudy2Freq (15 / 4) ∧
      IsStableLimitCycleIntersection caseStudy2QualitativeDF
        (caseStudy2GainMargin 15) (15 / 4) := by
  have hval : caseStudy2QualitativeDF (15 / 4) = 4 / 5 := by
    rw [caseStudy2QualitativeDF_of_mem_Icc_three_six (by norm_num) (by norm_num)]; norm_num
  have hderiv : deriv caseStudy2QualitativeDF (15 / 4) = -16 / 75 := by
    rw [(hasDerivAt_caseStudy2QualitativeDF_on_Ioo_three_six
      (X := 15 / 4) (by norm_num) (by norm_num)).deriv]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
    exact ⟨rfl, hval.trans caseStudy2GainMargin_fifteen.symm⟩
  · rw [isStableLimitCycleIntersection_iff, caseStudy2GainMargin_fifteen, hval, hderiv]
    exact ⟨by norm_num, rfl, by norm_num⟩

/-- Second Case Study, Working Condition 3 ($k = 15$, $\bar{K}^b = 4/5$), Middle Root:
$X_2^b = 150/19 \in (6, 10)$ is an unstable limit-cycle intersection at $\bar\omega = \sqrt{3}$. -/
theorem isSelfSustaining_caseStudy2QualitativeDF_case_3_middle_unstable :
    (150 / 19 : ℝ) ∈ Set.Ioo 6 10 ∧
      IsSelfSustaining caseStudy2QualitativeDF (caseStudy2Transfer 15)
        caseStudy2Freq (150 / 19) ∧
      IsUnstableLimitCycleIntersection caseStudy2QualitativeDF
        (caseStudy2GainMargin 15) (150 / 19) := by
  have hval : caseStudy2QualitativeDF (150 / 19) = 4 / 5 := by
    rw [caseStudy2QualitativeDF_of_mem_Icc_six_ten (by norm_num) (by norm_num)]; norm_num
  have hderiv : deriv caseStudy2QualitativeDF (150 / 19) = 361 / 3000 := by
    rw [(hasDerivAt_caseStudy2QualitativeDF_on_Ioo_six_ten
      (X := 150 / 19) (by norm_num) (by norm_num)).deriv]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
    exact ⟨rfl, hval.trans caseStudy2GainMargin_fifteen.symm⟩
  · rw [isUnstableLimitCycleIntersection_iff, caseStudy2GainMargin_fifteen, hval, hderiv]
    exact ⟨by norm_num, rfl, by norm_num⟩

/-- Second Case Study, Working Condition 3 ($k = 15$, $\bar{K}^b = 4/5$), Outer Root:
$X_3^b = 25/2 \in (10, \infty)$ is a stable limit-cycle intersection at $\bar\omega = \sqrt{3}$. -/
theorem isSelfSustaining_caseStudy2QualitativeDF_case_3_outer_stable :
    (25 / 2 : ℝ) ∈ Set.Ioi 10 ∧
      IsSelfSustaining caseStudy2QualitativeDF (caseStudy2Transfer 15)
        caseStudy2Freq (25 / 2) ∧
      IsStableLimitCycleIntersection caseStudy2QualitativeDF
        (caseStudy2GainMargin 15) (25 / 2) := by
  have hval : caseStudy2QualitativeDF (25 / 2) = 4 / 5 := by
    rw [caseStudy2QualitativeDF_of_ge_ten (by norm_num)]; norm_num
  have hderiv : deriv caseStudy2QualitativeDF (25 / 2) = -8 / 125 := by
    rw [(hasDerivAt_caseStudy2QualitativeDF_on_Ioi_ten (X := 25 / 2) (by norm_num)).deriv]
    norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
    exact ⟨rfl, hval.trans caseStudy2GainMargin_fifteen.symm⟩
  · rw [isStableLimitCycleIntersection_iff, caseStudy2GainMargin_fifteen, hval, hderiv]
    exact ⟨by norm_num, rfl, by norm_num⟩

/-- Complete characterization of qualitative limit cycles for Second Case Study, Working Condition
3 ($k = 15$, $\bar{K}^b = 4/5$): the exact set of self-sustaining amplitudes is
$\{15/4, 150/19, 25/2\}$. -/
theorem isSelfSustaining_caseStudy2QualitativeDF_case_3_iff (X : ℝ) :
    IsSelfSustaining caseStudy2QualitativeDF (caseStudy2Transfer 15) caseStudy2Freq X ↔
      X = 15 / 4 ∨ X = 150 / 19 ∨ X = 25 / 2 := by
  constructor
  · intro hSS
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos,
      caseStudy2GainMargin_fifteen] at hSS
    have hval := hSS.2
    rcases le_or_gt X 3 with h3 | h3
    · rw [caseStudy2QualitativeDF_of_le_three h3] at hval; norm_num at hval
    · rcases le_or_gt X 6 with h6 | h6
      · left
        rw [caseStudy2QualitativeDF_of_mem_Icc_three_six h3.le h6,
          div_eq_iff (by linarith : X ≠ 0)] at hval
        linarith
      · rcases le_or_gt X 10 with h10 | h10
        · right; left
          rw [caseStudy2QualitativeDF_of_mem_Icc_six_ten h6.le h10] at hval
          have hX_ne : X ≠ 0 := by linarith
          field_simp at hval
          linarith
        · right; right
          rw [caseStudy2QualitativeDF_of_ge_ten h10.le,
            div_eq_iff (by linarith : X ≠ 0)] at hval
          linarith
  · rintro (rfl | rfl | rfl)
    · exact isSelfSustaining_caseStudy2QualitativeDF_case_3_inner_stable.2.1
    · exact isSelfSustaining_caseStudy2QualitativeDF_case_3_middle_unstable.2.1
    · exact isSelfSustaining_caseStudy2QualitativeDF_case_3_outer_stable.2.1

/-- Second Case Study, Working Condition 3 ($k = 15$, $\bar{K}^b = 4/5$): the exact describing
function $F(X)$ likewise has three distinct limit-cycle solutions $X_1^b \in (3, 6)$,
$X_2^b \in (6, 10)$, and $X_3^b \in (10, \infty)$ solving $F(X)\,G_2(15, j\bar\omega) = -1$. -/
theorem exists_three_isSelfSustaining_caseStudy2ExactDF_case_3 :
    (∃ X₁ ∈ Set.Ioo (3 : ℝ) 6,
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₁) ∧
    (∃ X₂ ∈ Set.Ioo (6 : ℝ) 10,
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₂) ∧
    (∃ X₃ > (10 : ℝ),
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₃) := by
  have h6 : caseStudy2ExactDF 6 < 4 / 5 := caseStudy2ExactDF_six_lt_four_fifths
  have h10 : 4 / 5 < caseStudy2ExactDF 10 := caseStudy2ExactDF_ten_gt_four_fifths
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X₁, hX₁, hFX₁⟩ := exists_root_Ioo continuous_caseStudy2ExactDF
      (by norm_num : (3 : ℝ) < 6) (Or.inr ⟨h6, by rw [caseStudy2ExactDF_three]; norm_num⟩)
    refine ⟨X₁, hX₁, ?_⟩
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
    exact ⟨rfl, hFX₁.trans caseStudy2GainMargin_fifteen.symm⟩
  · obtain ⟨X₂, hX₂, hFX₂⟩ := exists_root_Ioo continuous_caseStudy2ExactDF
      (by norm_num : (6 : ℝ) < 10) (Or.inl ⟨h6, h10⟩)
    refine ⟨X₂, hX₂, ?_⟩
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
    exact ⟨rfl, hFX₂.trans caseStudy2GainMargin_fifteen.symm⟩
  · obtain ⟨X₃, hX₃, hFX₃⟩ := exists_root_Ioi continuous_caseStudy2ExactDF
      tendsto_caseStudy2ExactDF_atTop (by norm_num) h10
    refine ⟨X₃, hX₃, ?_⟩
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
    exact ⟨rfl, hFX₃.trans caseStudy2GainMargin_fifteen.symm⟩

/-- Second Case Study, Working Condition 3 ($k = 15$, $\bar{K}^b = 4/5$): the exact describing
function $F(X)$ has a unique inner self-sustaining solution $X_1^b \in (3, 6)$, and it is a
stable limit-cycle intersection. -/
theorem exists_unique_isSelfSustaining_caseStudy2ExactDF_case_3_inner_stable :
    (∃! X₁, X₁ ∈ Set.Ioo (3 : ℝ) 6 ∧
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₁) ∧
    (∀ X₁ ∈ Set.Ioo (3 : ℝ) 6,
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₁ →
        IsStableLimitCycleIntersection caseStudy2ExactDF (caseStudy2GainMargin 15) X₁) := by
  constructor
  · obtain ⟨X₁, hX₁, hSS₁⟩ := exists_three_isSelfSustaining_caseStudy2ExactDF_case_3.1
    refine ⟨X₁, ⟨hX₁, hSS₁⟩, fun Y ⟨hY, hSSY⟩ ↦ ?_⟩
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
      at hSS₁ hSSY
    exact strictAntiOn_caseStudy2ExactDF_Icc_three_six.injOn
      ⟨hY.1.le, hY.2.le⟩ ⟨hX₁.1.le, hX₁.2.le⟩ (hSSY.2.trans hSS₁.2.symm)
  · intro X₁ hX₁ hSS₁
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos] at hSS₁
    rw [isStableLimitCycleIntersection_iff]
    exact ⟨by linarith [hX₁.1], hSS₁.2, deriv_caseStudy2ExactDF_neg_on_Ioo_three_six hX₁.1 hX₁.2⟩

end Papers.arxiv_2602_08435
