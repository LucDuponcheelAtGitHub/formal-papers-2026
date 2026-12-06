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

public import Papers.arxiv_2602_08435.CaseStudies
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Complete Exact Describing-Function Root Sets, Uniqueness, and Nyquist-Exit Stability

This module completes the Section V-A and V-B exact describing-function limit-cycle analyses of
Davide Tebaldi and Roberto Zanasi, *"An Approach for the Qualitative Graphical Representation of
the Describing Function in Nonlinear Systems Stability Analysis"* (`arXiv:2602.08435v1`), matching
the qualitative-DF completeness and verifying the upward Nyquist crossing orientation for both
plants $G_1$ and $G_2$.

## Main declarations

* `Papers.arxiv_2602_08435.deriv_caseStudy1Transfer_jw_im_pos`,
  `Papers.arxiv_2602_08435.deriv_caseStudy2Transfer_jw_im_pos`: Upward negative-real Nyquist
  crossing orientation $\frac{d}{d\omega}\mathrm{Im}\,G_i(k, j\bar\omega) > 0$ for $k > 0$,
  bridging `IsStableNyquistExit` / `IsUnstableNyquistEntry` to
  `IsStableLimitCycleIntersection` / `IsUnstableLimitCycleIntersection`.
* `Papers.arxiv_2602_08435.strictAntiOn_caseStudy1ExactDF_Ici_eight`,
  `Papers.arxiv_2602_08435.isSelfSustaining_caseStudy1ExactDF_case_b_complete`,
  `Papers.arxiv_2602_08435.exists_unique_isSelfSustaining_caseStudy1ExactDF_case_c`:
  Global exact-DF monotonicity, non-existence on $[7, \infty)$ for Case Study 1(c), and complete
  root sets, uniqueness, and Nyquist-exit stability/instability for Case Study 1(b) and 1(c).
* `Papers.arxiv_2602_08435.strictMonoOn_caseStudy2ExactDF_Icc_six_half_ten`,
  `Papers.arxiv_2602_08435.strictAntiOn_caseStudy2ExactDF_Ici_ten_seven`,
  `Papers.arxiv_2602_08435.exists_unique_isSelfSustaining_caseStudy2ExactDF_case_2`,
  `Papers.arxiv_2602_08435.exists_unique_three_isSelfSustaining_caseStudy2ExactDF_case_3`:
  Global uniqueness and Nyquist-exit stability for Case Study 2(2) and complete 3-root
  uniqueness and stability/instability characterization for Case Study 2(3).
-/

public section

namespace Papers.arxiv_2602_08435

open Filter Topology

/-! ### 1. Upward Nyquist-Crossing Orientation for $G_1$ and $G_2$ -/

private theorem hasDerivAt_sq' (x : ℝ) : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

private theorem hasDerivAt_caseStudy1Transfer_jw_im {k : ℝ} :
    HasDerivAt (fun w : ℝ ↦ (caseStudy1Transfer k (Complex.I * (w : ℂ))).im)
      (2 * k / 3) caseStudy1Freq := by
  have hω : caseStudy1Freq ≠ 0 := caseStudy1Freq_ne_zero
  have hnum : HasDerivAt (fun w : ℝ ↦ k * (w ^ 2 - 2)) (k * (2 * caseStudy1Freq))
      caseStudy1Freq := by
    simpa [mul_assoc] using ((hasDerivAt_sq' caseStudy1Freq).sub_const 2).const_mul k
  have hden : HasDerivAt (fun w : ℝ ↦ w * (w ^ 2 + 1))
      (1 * (caseStudy1Freq ^ 2 + 1) + caseStudy1Freq * (2 * caseStudy1Freq)) caseStudy1Freq :=
    (hasDerivAt_id caseStudy1Freq).mul ((hasDerivAt_sq' caseStudy1Freq).add_const 1)
  have hden_ne : caseStudy1Freq * (caseStudy1Freq ^ 2 + 1) ≠ 0 := by positivity
  have hdiv := hnum.div hden hden_ne
  have hval : (k * (2 * caseStudy1Freq) * (caseStudy1Freq * (caseStudy1Freq ^ 2 + 1)) -
      k * (caseStudy1Freq ^ 2 - 2) *
        (1 * (caseStudy1Freq ^ 2 + 1) + caseStudy1Freq * (2 * caseStudy1Freq))) /
      (caseStudy1Freq * (caseStudy1Freq ^ 2 + 1)) ^ 2 = 2 * k / 3 := by
    field_simp [hω]
    ring_nf
    rw [show caseStudy1Freq ^ 4 = (caseStudy1Freq ^ 2) ^ 2 by ring,
      show caseStudy1Freq ^ 6 = (caseStudy1Freq ^ 2) ^ 3 by ring,
      caseStudy1Freq_sq]
    ring
  rw [hval] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hω] with w hw
  exact caseStudy1Transfer_jw_im k hw

/-- For $k > 0$, the first case-study transfer function $G_1(k, j\omega)$ crosses the negative real
axis upward at $\bar\omega = \sqrt{2}$: $\frac{d}{d\omega}\mathrm{Im}\,G_1(k, j\bar\omega) =
\frac{2k}{3} > 0$. -/
theorem deriv_caseStudy1Transfer_jw_im_pos {k : ℝ} (hk : 0 < k) :
    0 < deriv (fun w : ℝ ↦ (caseStudy1Transfer k (Complex.I * (w : ℂ))).im) caseStudy1Freq := by
  rw [hasDerivAt_caseStudy1Transfer_jw_im.deriv]
  positivity

private theorem hasDerivAt_caseStudy2Transfer_jw_im {k : ℝ} :
    HasDerivAt (fun w : ℝ ↦ (caseStudy2Transfer k (Complex.I * (w : ℂ))).im)
      (k / 24) caseStudy2Freq := by
  have hω : caseStudy2Freq ≠ 0 := caseStudy2Freq_ne_zero
  have hnum : HasDerivAt (fun w : ℝ ↦ k * (w ^ 2 - 3)) (k * (2 * caseStudy2Freq))
      caseStudy2Freq := by
    simpa [mul_assoc] using ((hasDerivAt_sq' caseStudy2Freq).sub_const 3).const_mul k
  have hden1 : HasDerivAt (fun w : ℝ ↦ w * (w ^ 2 + 1))
      (1 * (caseStudy2Freq ^ 2 + 1) + caseStudy2Freq * (2 * caseStudy2Freq)) caseStudy2Freq :=
    (hasDerivAt_id caseStudy2Freq).mul ((hasDerivAt_sq' caseStudy2Freq).add_const 1)
  have hden := hden1.mul ((hasDerivAt_sq' caseStudy2Freq).add_const 9)
  have hden_ne : caseStudy2Freq * (caseStudy2Freq ^ 2 + 1) * (caseStudy2Freq ^ 2 + 9) ≠ 0 := by
    positivity
  have hdiv := hnum.div hden hden_ne
  simp only [Pi.mul_apply] at hdiv
  have hval : (k * (2 * caseStudy2Freq) *
        (caseStudy2Freq * (caseStudy2Freq ^ 2 + 1) * (caseStudy2Freq ^ 2 + 9)) -
      k * (caseStudy2Freq ^ 2 - 3) *
        ((1 * (caseStudy2Freq ^ 2 + 1) + caseStudy2Freq * (2 * caseStudy2Freq)) *
            (caseStudy2Freq ^ 2 + 9) +
          caseStudy2Freq * (caseStudy2Freq ^ 2 + 1) * (2 * caseStudy2Freq))) /
      (caseStudy2Freq * (caseStudy2Freq ^ 2 + 1) * (caseStudy2Freq ^ 2 + 9)) ^ 2 = k / 24 := by
    field_simp [hω]
    ring_nf
    rw [show caseStudy2Freq ^ 4 = (caseStudy2Freq ^ 2) ^ 2 by ring,
      show caseStudy2Freq ^ 6 = (caseStudy2Freq ^ 2) ^ 3 by ring,
      show caseStudy2Freq ^ 8 = (caseStudy2Freq ^ 2) ^ 4 by ring,
      show caseStudy2Freq ^ 10 = (caseStudy2Freq ^ 2) ^ 5 by ring,
      caseStudy2Freq_sq]
    ring
  rw [hval] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hω] with w hw
  exact caseStudy2Transfer_jw_im k hw

/-- For $k > 0$, the second case-study transfer function $G_2(k, j\omega)$ crosses the negative
real axis upward at $\bar\omega = \sqrt{3}$: $\frac{d}{d\omega}\mathrm{Im}\,G_2(k, j\bar\omega) =
\frac{k}{24} > 0$. -/
theorem deriv_caseStudy2Transfer_jw_im_pos {k : ℝ} (hk : 0 < k) :
    0 < deriv (fun w : ℝ ↦ (caseStudy2Transfer k (Complex.I * (w : ℂ))).im) caseStudy2Freq := by
  rw [hasDerivAt_caseStudy2Transfer_jw_im.deriv]
  positivity

/-- Equivalence between `IsStableNyquistExit` and `IsStableLimitCycleIntersection` for $G_1$. -/
theorem isStableNyquistExit_caseStudy1Transfer_iff {F : ℝ → ℝ} {k X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hk : 0 < k) :
    IsStableNyquistExit F (caseStudy1Transfer k) caseStudy1Freq X ↔
      IsStableLimitCycleIntersection F (caseStudy1GainMargin k) X :=
  isStableNyquistExit_iff_isStableLimitCycleIntersection hF
    (by rw [caseStudy1GainMargin_apply]; positivity)
    ((caseStudy1Transfer_at_caseStudy1Freq_eq_neg_inv_gainMargin k).trans (by ring))
    (deriv_caseStudy1Transfer_jw_im_pos hk)

/-- Equivalence between `IsUnstableNyquistEntry` and `IsUnstableLimitCycleIntersection` for $G_1$.
-/
theorem isUnstableNyquistEntry_caseStudy1Transfer_iff {F : ℝ → ℝ} {k X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hk : 0 < k) :
    IsUnstableNyquistEntry F (caseStudy1Transfer k) caseStudy1Freq X ↔
      IsUnstableLimitCycleIntersection F (caseStudy1GainMargin k) X :=
  isUnstableNyquistEntry_iff_isUnstableLimitCycleIntersection hF
    (by rw [caseStudy1GainMargin_apply]; positivity)
    ((caseStudy1Transfer_at_caseStudy1Freq_eq_neg_inv_gainMargin k).trans (by ring))
    (deriv_caseStudy1Transfer_jw_im_pos hk)

/-- Equivalence between `IsStableNyquistExit` and `IsStableLimitCycleIntersection` for $G_2$. -/
theorem isStableNyquistExit_caseStudy2Transfer_iff {F : ℝ → ℝ} {k X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hk : 0 < k) :
    IsStableNyquistExit F (caseStudy2Transfer k) caseStudy2Freq X ↔
      IsStableLimitCycleIntersection F (caseStudy2GainMargin k) X :=
  isStableNyquistExit_iff_isStableLimitCycleIntersection hF
    (by rw [caseStudy2GainMargin_apply]; positivity)
    ((caseStudy2Transfer_at_caseStudy2Freq_eq_neg_inv_gainMargin k).trans (by ring))
    (deriv_caseStudy2Transfer_jw_im_pos hk)

/-- Equivalence between `IsUnstableNyquistEntry` and `IsUnstableLimitCycleIntersection` for $G_2$.
-/
theorem isUnstableNyquistEntry_caseStudy2Transfer_iff {F : ℝ → ℝ} {k X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hk : 0 < k) :
    IsUnstableNyquistEntry F (caseStudy2Transfer k) caseStudy2Freq X ↔
      IsUnstableLimitCycleIntersection F (caseStudy2GainMargin k) X :=
  isUnstableNyquistEntry_iff_isUnstableLimitCycleIntersection hF
    (by rw [caseStudy2GainMargin_apply]; positivity)
    ((caseStudy2Transfer_at_caseStudy2Freq_eq_neg_inv_gainMargin k).trans (by ring))
    (deriv_caseStudy2Transfer_jw_im_pos hk)

/-! ### 2. Analytic Helper Lemmas -/

private theorem arcsin_one_half' : Real.arcsin (1 / 2) = Real.pi / 6 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]

private theorem le_arcsin_of_mem_Ioo' {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ≤ Real.arcsin x := by
  conv_lhs => rw [← Real.sin_arcsin (by linarith) hx1.le]
  exact Real.sin_le (Real.arcsin_nonneg.mpr hx0.le)

private theorem arcsin_sub_arcsin_le' {a b M : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (hM : 0 < M) (hsq : M ^ 2 ≤ 1 - b ^ 2) :
    Real.arcsin b - Real.arcsin a ≤ (b - a) / M := by
  set α := Real.arcsin a
  set β := Real.arcsin b
  have hαβ : α < β := Real.arcsin_lt_arcsin (by linarith) hab hb.le
  obtain ⟨θ, hθ, hMVT⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hαβ
    Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
  have hθ_nn : 0 ≤ θ := le_trans (Real.arcsin_nonneg.mpr ha) hθ.1.le
  have hθ_pi : θ ≤ Real.pi := by linarith [hθ.2, Real.arcsin_le_pi_div_two b, Real.pi_pos]
  have hβ_nn : 0 ≤ β := (Real.arcsin_nonneg.mpr ha).trans hαβ.le
  have hβ_pi : β ≤ Real.pi := by linarith [Real.arcsin_le_pi_div_two b, Real.pi_pos]
  have hcos_ge : M ≤ Real.cos θ := by
    have hcos_lt : Real.cos β < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hθ_nn, hθ_pi⟩ ⟨hβ_nn, hβ_pi⟩ hθ.2
    rw [Real.cos_arcsin] at hcos_lt
    exact (Real.le_sqrt_of_sq_le hsq).trans hcos_lt.le
  have hsin_eq : b - a = Real.cos θ * (β - α) := by
    have hsb : Real.sin β = b := Real.sin_arcsin (by linarith) hb.le
    have hsa : Real.sin α = a := Real.sin_arcsin (by linarith) (by linarith)
    rw [← hsb, ← hsa, hMVT, div_mul_cancel₀ _ (sub_ne_zero.mpr hαβ.ne')]
  have hmul : M * (β - α) ≤ Real.cos θ * (β - α) :=
    mul_le_mul_of_nonneg_right hcos_ge (sub_nonneg.mpr hαβ.le)
  rw [← hsin_eq] at hmul
  exact (le_div_iff₀' hM).mpr hmul

private theorem deadZoneDF_neg_slope' (m X₁ X : ℝ) :
    deadZoneDF (-m) X₁ X = -deadZoneDF m X₁ X := by
  rw [deadZoneDF_def, deadZoneDF_def]; split_ifs <;> ring

private theorem mul_sqrt_lt_of_sq_lt {c₁ c₂ r₁ r₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hsq : c₁ ^ 2 * r₁ < c₂ ^ 2 * r₂) :
    c₁ * Real.sqrt r₁ < c₂ * Real.sqrt r₂ := by
  have hsq' : (c₁ * Real.sqrt r₁) ^ 2 < (c₂ * Real.sqrt r₂) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr₁, Real.sq_sqrt hr₂]
    exact hsq
  nlinarith [mul_nonneg hc₁ (Real.sqrt_nonneg r₁), mul_nonneg hc₂ (Real.sqrt_nonneg r₂)]

private theorem deadZoneDF_sub_eq_deriv_mul {m X₁ a b : ℝ} (hX₁ : 0 < X₁) (ha : X₁ ≤ a)
    (hab : a < b) :
    ∃ c ∈ Set.Ioo a b,
      deadZoneDF m X₁ b - deadZoneDF m X₁ a = deriv (deadZoneDF m X₁) c * (b - a) := by
  have hcont : ContinuousOn (deadZoneDF m X₁) (Set.Icc a b) :=
    (continuous_deadZoneDF m hX₁).continuousOn
  have hderiv : ∀ c ∈ Set.Ioo a b,
      HasDerivAt (deadZoneDF m X₁) (deriv (deadZoneDF m X₁) c) c := fun c hc ↦ by
    have h := hasDerivAt_deadZoneDF m (X₁ := X₁) (X := c) hX₁ (lt_of_le_of_lt ha hc.1)
    rwa [h.deriv]
  obtain ⟨c, hc, hMVT⟩ := exists_hasDerivAt_eq_slope (deadZoneDF m X₁)
    (deriv (deadZoneDF m X₁)) hab hcont hderiv
  exact ⟨c, hc, by rw [hMVT, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]⟩

/-! ### 3. First Case Study: Global Exact-DF Monotonicity, Uniqueness, and Stability -/

/-- On $(-\infty, 2]$, the First Case Study exact describing function vanishes. -/
theorem caseStudy1ExactDF_of_le_two {X : ℝ} (hX : X ≤ 2) : caseStudy1ExactDF X = 0 := by
  rw [caseStudy1ExactDF_eq_deadZone_of_le_seven (by linarith),
    deadZoneDF_of_le (9 / 10) (by norm_num) hX]

/-- On $(2, 7)$, `caseStudy1ExactDF` is differentiable. -/
theorem differentiableAt_caseStudy1ExactDF_of_Ioo_two_seven {X : ℝ} (h2 : 2 < X) (h7 : X < 7) :
    DifferentiableAt ℝ caseStudy1ExactDF X := by
  have heq : caseStudy1ExactDF =ᶠ[nhds X] deadZoneDF (9 / 10) 2 := by
    filter_upwards [Iio_mem_nhds h7] with y (hy : y < 7)
    exact caseStudy1ExactDF_eq_deadZone_of_le_seven hy.le
  exact ((hasDerivAt_deadZoneDF (9 / 10) (by norm_num) h2).differentiableAt).congr_of_eventuallyEq
    heq

/-- On $(7, 20)$, `caseStudy1ExactDF` is differentiable. -/
theorem differentiableAt_caseStudy1ExactDF_of_Ioo_seven_twenty {X : ℝ} (h7 : 7 < X)
    (h20 : X < 20) : DifferentiableAt ℝ caseStudy1ExactDF X := by
  have heq : caseStudy1ExactDF =ᶠ[nhds X]
      fun y ↦ deadZoneDF (9 / 10) 2 y + deadZoneDF (5 / 24 - 9 / 10) 7 y := by
    filter_upwards [Iio_mem_nhds h20] with y (hy : y < 20)
    rw [caseStudy1ExactDF_def, relayDF_of_lt (-3) hy, add_zero]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  exact (hasDerivAt_deadZoneDF (9 / 10) (by norm_num) (by linarith)).differentiableAt.add
    (hasDerivAt_deadZoneDF (5 / 24 - 9 / 10) (by norm_num) h7).differentiableAt

/-- On $(8, 20)$, `caseStudy1ExactDF` has strictly negative derivative. -/
theorem deriv_caseStudy1ExactDF_neg_on_Ioo_eight_twenty {X : ℝ} (h8 : 8 < X) (h20 : X < 20) :
    deriv caseStudy1ExactDF X < 0 := by
  have heq : caseStudy1ExactDF =ᶠ[nhds X]
      fun y ↦ deadZoneDF (9 / 10) 2 y + deadZoneDF (5 / 24 - 9 / 10) 7 y := by
    filter_upwards [Iio_mem_nhds h20] with y (hy : y < 20)
    rw [caseStudy1ExactDF_def, relayDF_of_lt (-3) hy, add_zero]
  rw [heq.deriv_eq,
    show (fun y ↦ deadZoneDF (9 / 10) 2 y + deadZoneDF (5 / 24 - 9 / 10) 7 y) =
      deadZoneDF (9 / 10) 2 + deadZoneDF (5 / 24 - 9 / 10) 7 by rfl]
  have hd1 := (hasDerivAt_deadZoneDF (9 / 10) (by norm_num) (by linarith : 2 < X)).differentiableAt
  have hd2 := (hasDerivAt_deadZoneDF (5 / 24 - 9 / 10) (by norm_num)
    (by linarith : 7 < X)).differentiableAt
  rw [deriv_add hd1 hd2, deriv_deadZoneDF_eq_sqrt (9 / 10) (by norm_num) (by linarith),
    deriv_deadZoneDF_eq_sqrt (5 / 24 - 9 / 10) (by norm_num) (by linarith),
    show (2 : ℝ) ^ 2 = 4 by norm_num, show (7 : ℝ) ^ 2 = 49 by norm_num]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hden : 0 < Real.pi * X ^ 3 := by positivity
  have hrad_lt : 216 * Real.sqrt (X ^ 2 - 4) < 581 * Real.sqrt (X ^ 2 - 49) :=
    mul_sqrt_lt_of_sq_lt (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by nlinarith)
  have hnum : 4 * (9 / 10) * 2 * Real.sqrt (X ^ 2 - 4) +
      4 * (5 / 24 - 9 / 10) * 7 * Real.sqrt (X ^ 2 - 49) < 0 := by linarith
  rw [← add_div]
  exact div_neg_of_neg_of_pos hnum hden

/-- On $(20, \infty)$, `caseStudy1ExactDF` has strictly negative derivative. -/
theorem deriv_caseStudy1ExactDF_neg_on_Ioi_twenty {X : ℝ} (h20 : 20 < X) :
    deriv caseStudy1ExactDF X < 0 := by
  have hd1 := (hasDerivAt_deadZoneDF (9 / 10) (by norm_num) (by linarith : 2 < X)).differentiableAt
  have hd2 := (hasDerivAt_deadZoneDF (5 / 24 - 9 / 10) (by norm_num)
    (by linarith : 7 < X)).differentiableAt
  have hd3 := (hasDerivAt_relayDF (-3) (by norm_num) h20).differentiableAt
  have hfun : caseStudy1ExactDF =
      (deadZoneDF (9 / 10) 2 + deadZoneDF (5 / 24 - 9 / 10) 7) + relayDF (-3) 20 := by
    ext y; rw [caseStudy1ExactDF_def]; rfl
  rw [hfun, deriv_add (hd1.add hd2) hd3, deriv_add hd1 hd2,
    deriv_deadZoneDF_eq_sqrt (9 / 10) (by norm_num) (by linarith),
    deriv_deadZoneDF_eq_sqrt (5 / 24 - 9 / 10) (by norm_num) (by linarith),
    deriv_relayDF (-3) (by norm_num) h20,
    show (2 : ℝ) ^ 2 = 4 by norm_num, show (7 : ℝ) ^ 2 = 49 by norm_num,
    show (20 : ℝ) ^ 2 = 400 by norm_num]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hden : 0 < Real.pi * X ^ 3 := by positivity
  have hdz_neg : 4 * (9 / 10) * 2 * Real.sqrt (X ^ 2 - 4) +
      4 * (5 / 24 - 9 / 10) * 7 * Real.sqrt (X ^ 2 - 49) < 0 := by
    have hrad_lt : 216 * Real.sqrt (X ^ 2 - 4) < 581 * Real.sqrt (X ^ 2 - 49) :=
      mul_sqrt_lt_of_sq_lt (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by nlinarith)
    linarith
  rcases le_or_gt (X ^ 2) 800 with hle | hgt
  · have hdz_div : (4 * (9 / 10) * 2 * Real.sqrt (X ^ 2 - 4) +
        4 * (5 / 24 - 9 / 10) * 7 * Real.sqrt (X ^ 2 - 49)) / (Real.pi * X ^ 3) < 0 :=
      div_neg_of_neg_of_pos hdz_neg hden
    have hr_le : 4 * (-3 : ℝ) * (2 * 400 - X ^ 2) /
        (Real.pi * X ^ 3 * Real.sqrt (X ^ 2 - 400)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith
      · positivity
    have h1 := add_div (4 * (9 / 10) * 2 * Real.sqrt (X ^ 2 - 4))
      (4 * (5 / 24 - 9 / 10) * 7 * Real.sqrt (X ^ 2 - 49)) (Real.pi * X ^ 3)
    linarith
  · have hsqrt400_pos : 0 < Real.sqrt (X ^ 2 - 400) := Real.sqrt_pos.mpr (by linarith)
    have hsqrt4_lt : Real.sqrt (X ^ 2 - 4) < X := by
      rw [Real.sqrt_lt' (by linarith)]; linarith
    have hsqrt400_lt : Real.sqrt (X ^ 2 - 400) < X := by
      rw [Real.sqrt_lt' (by linarith)]; linarith
    have hsqrt49_gt : X - 30 / X < Real.sqrt (X ^ 2 - 49) := by
      rw [Real.lt_sqrt (by
        rw [sub_nonneg, div_le_iff₀ (by linarith)]; nlinarith)]
      have hsub_sq : (X - 30 / X) ^ 2 = X ^ 2 - 60 + 900 / X ^ 2 := by
        field_simp; ring
      have h900 : 900 / X ^ 2 < 11 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hrel_bound : (X ^ 2 - 800) / Real.sqrt (X ^ 2 - 400) < X - 400 / X := by
      have hid : (X ^ 2 - 800) / Real.sqrt (X ^ 2 - 400) =
          Real.sqrt (X ^ 2 - 400) - 400 / Real.sqrt (X ^ 2 - 400) := by
        have hsq : Real.sqrt (X ^ 2 - 400) * Real.sqrt (X ^ 2 - 400) = X ^ 2 - 400 :=
          Real.mul_self_sqrt (by linarith)
        field_simp
        nlinarith
      have hinv : 400 / X < 400 / Real.sqrt (X ^ 2 - 400) :=
        div_lt_div_of_pos_left (by norm_num) hsqrt400_pos hsqrt400_lt
      linarith
    have hrel_eq : 4 * (-3 : ℝ) * (2 * 400 - X ^ 2) /
        (Real.pi * X ^ 3 * Real.sqrt (X ^ 2 - 400)) =
        (12 * ((X ^ 2 - 800) / Real.sqrt (X ^ 2 - 400))) / (Real.pi * X ^ 3) := by
      ring
    have hnum_lt : 4 * (9 / 10) * 2 * Real.sqrt (X ^ 2 - 4) +
        4 * (5 / 24 - 9 / 10) * 7 * Real.sqrt (X ^ 2 - 49) +
        12 * ((X ^ 2 - 800) / Real.sqrt (X ^ 2 - 400)) < 0 := by
      have hterm1 : 4 * (9 / 10) * 2 * Real.sqrt (X ^ 2 - 4) < (36 / 5) * X := by nlinarith
      have hterm2 : 4 * (5 / 24 - 9 / 10) * 7 * Real.sqrt (X ^ 2 - 49) <
          (-581 / 30) * (X - 30 / X) := by nlinarith
      have hterm3 : 12 * ((X ^ 2 - 800) / Real.sqrt (X ^ 2 - 400)) < 12 * (X - 400 / X) := by
        nlinarith
      have hcomb : (36 / 5) * X + (-581 / 30) * (X - 30 / X) + 12 * (X - 400 / X) =
          -(1 / 6) * X - 4219 / X := by ring
      have hneg : -(1 / 6 : ℝ) * X - 4219 / X < 0 := by
        have : 0 < 4219 / X := by positivity
        linarith
      linarith
    rw [hrel_eq, ← add_div, ← add_div]
    exact div_neg_of_neg_of_pos hnum_lt hden

/-- Strict antitonicity of `caseStudy1ExactDF` on $[8, \infty)$. -/
theorem strictAntiOn_caseStudy1ExactDF_Ici_eight :
    StrictAntiOn caseStudy1ExactDF (Set.Ici 8) := by
  have h1 : StrictAntiOn caseStudy1ExactDF (Set.Icc 8 20) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 8 20) continuous_caseStudy1ExactDF.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact deriv_caseStudy1ExactDF_neg_on_Ioo_eight_twenty hx.1 hx.2
  have h2 : StrictAntiOn caseStudy1ExactDF (Set.Ici 20) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 20) continuous_caseStudy1ExactDF.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    exact deriv_caseStudy1ExactDF_neg_on_Ioi_twenty hx
  intro a ha b hb hab
  rcases le_or_gt b 20 with hb20 | hb20
  · exact h1 ⟨ha, by linarith⟩ ⟨hb, hb20⟩ hab
  · rcases le_or_gt a 20 with ha20 | ha20
    · rcases eq_or_lt_of_le ha20 with rfl | ha_lt
      · exact h2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb20.le) hab
      · exact lt_trans (h2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb20.le) hb20)
          (h1 ⟨ha, ha20⟩ ⟨by norm_num, le_rfl⟩ ha_lt)
    · exact h2 (Set.mem_Ici.mpr ha20.le) (Set.mem_Ici.mpr hb20.le) hab

/-- For all $X \ge 8$, the First Case Study exact describing function stays strictly above its
asymptotic limit $\frac{5}{24}$. -/
theorem caseStudy1ExactDF_gt_five_div_twenty_four_of_ge_eight {X : ℝ} (h8 : 8 ≤ X) :
    5 / 24 < caseStudy1ExactDF X := by
  by_contra! hle
  have hle' : ∀ᶠ y in atTop, caseStudy1ExactDF y ≤ caseStudy1ExactDF X := by
    filter_upwards [eventually_ge_atTop (X + 1)] with y hy
    exact (strictAntiOn_caseStudy1ExactDF_Ici_eight h8
      (Set.mem_Ici.mpr (by linarith)) (by linarith)).le
  have hlim_le : 5 / 24 ≤ caseStudy1ExactDF X :=
    le_of_tendsto tendsto_caseStudy1ExactDF_atTop
      (hle'.mono fun y hy ↦ hy)
  rcases lt_or_eq_of_le hlim_le with hgt | heq
  · linarith
  · have hlt : caseStudy1ExactDF (X + 1) < caseStudy1ExactDF X :=
      strictAntiOn_caseStudy1ExactDF_Ici_eight h8
        (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hlim_le2 : 5 / 24 ≤ caseStudy1ExactDF (X + 1) := by
      refine le_of_tendsto tendsto_caseStudy1ExactDF_atTop ?_
      filter_upwards [eventually_ge_atTop (X + 2)] with y hy
      exact (strictAntiOn_caseStudy1ExactDF_Ici_eight
        (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)).le
    linarith

/-- On $[7, 8]$, the First Case Study exact describing function stays strictly above $\frac{2}{5}$.
-/
theorem caseStudy1ExactDF_gt_two_fifths_on_Icc_seven_eight {X : ℝ} (h7 : 7 ≤ X) (h8 : X ≤ 8) :
    2 / 5 < caseStudy1ExactDF X := by
  have hdz1_lb : 27 / 50 < deadZoneDF (9 / 10) 2 7 := by
    rw [deadZoneDF_of_ge (9 / 10) (by norm_num), phiKernel_def]
    have hdiv : 1 / ((7 : ℝ) / 2) = 2 / 7 := by norm_num
    rw [hdiv]
    have harcsin : Real.arcsin (2 / 7) ≤ 1 / 3 := by
      have h := arcsin_sub_arcsin_le' (a := 0) (b := 2 / 7) (M := 6 / 7)
        le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Real.arcsin_zero, sub_zero] at h
      linarith [show (2 / 7 - 0 : ℝ) / (6 / 7) = 1 / 3 by norm_num]
    have hsqrt : Real.sqrt (1 - (2 / 7 : ℝ) ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsum : Real.arcsin (2 / 7) + (2 / 7) * Real.sqrt (1 - (2 / 7 : ℝ) ^ 2) ≤ 13 / 21 := by
      linarith
    have hmul : (2 / Real.pi) *
        (Real.arcsin (2 / 7) + (2 / 7) * Real.sqrt (1 - (2 / 7 : ℝ) ^ 2)) < 2 / 5 := by
      calc (2 / Real.pi) * (Real.arcsin (2 / 7) + (2 / 7) * Real.sqrt (1 - (2 / 7 : ℝ) ^ 2))
        _ ≤ (2 / Real.pi) * (13 / 21) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (26 / 21) / Real.pi := by ring
        _ < (26 / 21) / 3.14 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
        _ < 2 / 5 := by norm_num
    linarith
  have hdz2_ub : deadZoneDF (83 / 120) 7 8 < 7 / 50 := by
    rw [deadZoneDF_of_ge (83 / 120) (by norm_num), phiKernel_def]
    have hdiv : 1 / ((8 : ℝ) / 7) = 7 / 8 := by norm_num
    rw [hdiv]
    have harcsin : (7 / 8 : ℝ) ≤ Real.arcsin (7 / 8) :=
      le_arcsin_of_mem_Ioo' (by norm_num) (by norm_num)
    have hsqrt : (48 / 100 : ℝ) ≤ Real.sqrt (1 - (7 / 8 : ℝ) ^ 2) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsum : (259 / 200 : ℝ) ≤
        Real.arcsin (7 / 8) + (7 / 8) * Real.sqrt (1 - (7 / 8 : ℝ) ^ 2) := by linarith
    have hmul : (41 / 50 : ℝ) < (2 / Real.pi) *
        (Real.arcsin (7 / 8) + (7 / 8) * Real.sqrt (1 - (7 / 8 : ℝ) ^ 2)) := by
      calc (41 / 50 : ℝ) < (259 / 100) / 3.15 := by norm_num
        _ < (259 / 100) / Real.pi := div_lt_div_of_pos_left (by norm_num) hpi_pos hpi_lt
        _ = (2 / Real.pi) * (259 / 200) := by ring
        _ ≤ (2 / Real.pi) * (Real.arcsin (7 / 8) + (7 / 8) * Real.sqrt (1 - (7 / 8 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith
  have hm1 : deadZoneDF (9 / 10) 2 7 ≤ deadZoneDF (9 / 10) 2 X :=
    (strictMonoOn_deadZoneDF (m := 9 / 10) (X₁ := 2) (by norm_num) (by norm_num)).monotoneOn
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) h7
  have hm2 : deadZoneDF (83 / 120) 7 X ≤ deadZoneDF (83 / 120) 7 8 :=
    (strictMonoOn_deadZoneDF (m := 83 / 120) (X₁ := 7) (by norm_num) (by norm_num)).monotoneOn
      (Set.mem_Ici.mpr h7) (Set.mem_Ici.mpr (by norm_num)) h8
  have hneg : deadZoneDF (5 / 24 - 9 / 10) 7 X = -deadZoneDF (83 / 120) 7 X := by
    rw [show (5 / 24 - 9 / 10 : ℝ) = -(83 / 120) by norm_num, deadZoneDF_neg_slope']
  rw [caseStudy1ExactDF_def, hneg, relayDF_of_le (-3) (by linarith), add_zero]
  linarith

/-- For all $X \ge 7$, the First Case Study exact describing function stays strictly above
$\frac{1}{6}$. -/
theorem caseStudy1ExactDF_gt_one_sixth_of_ge_seven {X : ℝ} (h7 : 7 ≤ X) :
    1 / 6 < caseStudy1ExactDF X := by
  rcases le_or_gt X 8 with h8 | h8
  · exact lt_trans (by norm_num) (caseStudy1ExactDF_gt_two_fifths_on_Icc_seven_eight h7 h8)
  · exact lt_trans (by norm_num) (caseStudy1ExactDF_gt_five_div_twenty_four_of_ge_eight h8.le)

/-- Complete characterization of exact describing-function limit cycles for First Case Study,
Working Condition (b) ($k = 5/2$, $\bar{K}^b = 2/5$): `caseStudy1ExactDF` has **exactly two**
self-sustaining solutions on $\mathbb{R}$, namely a unique unstable root $X_1^b \in (2, 7)$ and a
unique stable root $X_2^b \in (7, 20)$ (both satisfying the general Nyquist-exit/entry criteria).
-/
theorem isSelfSustaining_caseStudy1ExactDF_case_b_complete :
    (∃! X₁, X₁ ∈ Set.Ioo (2 : ℝ) 7 ∧
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₁) ∧
    (∀ X₁ ∈ Set.Ioo (2 : ℝ) 7,
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₁ →
        IsUnstableLimitCycleIntersection caseStudy1ExactDF (caseStudy1GainMargin (5 / 2)) X₁ ∧
        IsUnstableNyquistEntry caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₁) ∧
    (∃! X₂, X₂ ∈ Set.Ioo (7 : ℝ) 20 ∧
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₂) ∧
    (∀ X₂ ∈ Set.Ioo (7 : ℝ) 20,
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₂ →
        IsStableLimitCycleIntersection caseStudy1ExactDF (caseStudy1GainMargin (5 / 2)) X₂ ∧
        IsStableNyquistExit caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X₂) ∧
    (∀ X, IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X →
      X ∈ Set.Ioo (2 : ℝ) 7 ∨ X ∈ Set.Ioo (7 : ℝ) 20) := by
  have h1b := exists_unique_isSelfSustaining_caseStudy1ExactDF_case_b
  have hmem_iff : ∀ X,
      IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X →
        X ∈ Set.Ioo (2 : ℝ) 7 ∨ X ∈ Set.Ioo (8 : ℝ) 20 := by
    intro X hSS
    rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos,
      caseStudy1GainMargin_two_point_five] at hSS
    rcases le_or_gt X 2 with h2 | h2
    · rw [caseStudy1ExactDF_of_le_two h2] at hSS; norm_num at hSS
    · rcases lt_or_ge X 7 with h7 | h7
      · exact Or.inl ⟨h2, h7⟩
      · rcases le_or_gt X 8 with h8 | h8
        · linarith [caseStudy1ExactDF_gt_two_fifths_on_Icc_seven_eight h7 h8, hSS.2]
        · rcases lt_or_ge X 20 with h20 | h20
          · exact Or.inr ⟨h8, h20⟩
          · have hle : caseStudy1ExactDF X ≤ caseStudy1ExactDF 20 := by
              rcases eq_or_lt_of_le h20 with rfl | hgt
              · exact le_rfl
              · exact (strictAntiOn_caseStudy1ExactDF_Ici_eight (Set.mem_Ici.mpr (by norm_num))
                  (Set.mem_Ici.mpr (by linarith)) hgt).le
            linarith [caseStudy1ExactDF_twenty_lt_two_fifths, hSS.2]
  refine ⟨h1b.1, ?_, ?_, ?_, ?_⟩
  · intro X₁ hX₁ hSS₁
    have hu := h1b.2.1 X₁ hX₁ hSS₁
    have hdiff := differentiableAt_caseStudy1ExactDF_of_Ioo_two_seven hX₁.1 hX₁.2
    exact ⟨hu, (isUnstableNyquistEntry_caseStudy1Transfer_iff hdiff (by norm_num)).mpr hu⟩
  · obtain ⟨X₂, hX₂, hSS₂⟩ := h1b.2.2
    refine ⟨X₂, ⟨hX₂, hSS₂⟩, fun Y ⟨hY, hSSY⟩ ↦ ?_⟩
    have hX₂_8 : X₂ ∈ Set.Ioo (8 : ℝ) 20 := by
      rcases hmem_iff X₂ hSS₂ with h | h <;> [linarith [h.2, hX₂.1]; exact h]
    have hY_8 : Y ∈ Set.Ioo (8 : ℝ) 20 := by
      rcases hmem_iff Y hSSY with h | h <;> [linarith [h.2, hY.1]; exact h]
    rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos]
      at hSS₂ hSSY
    exact strictAntiOn_caseStudy1ExactDF_Ici_eight.injOn
      (Set.mem_Ici.mpr hY_8.1.le) (Set.mem_Ici.mpr hX₂_8.1.le) (hSSY.2.trans hSS₂.2.symm)
  · intro X₂ hX₂ hSS₂
    have hX₂_8 : X₂ ∈ Set.Ioo (8 : ℝ) 20 := by
      rcases hmem_iff X₂ hSS₂ with h | h <;> [linarith [h.2, hX₂.1]; exact h]
    have hSS_eq := (isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num)
      caseStudy1Freq_pos).mp hSS₂
    have hs :
        IsStableLimitCycleIntersection caseStudy1ExactDF (caseStudy1GainMargin (5 / 2)) X₂ := by
      rw [isStableLimitCycleIntersection_iff]
      exact ⟨by linarith [hX₂.1], hSS_eq.2,
        deriv_caseStudy1ExactDF_neg_on_Ioo_eight_twenty hX₂_8.1 hX₂_8.2⟩
    have hdiff := differentiableAt_caseStudy1ExactDF_of_Ioo_seven_twenty hX₂.1 hX₂.2
    exact ⟨hs, (isStableNyquistExit_caseStudy1Transfer_iff hdiff (by norm_num)).mpr hs⟩
  · intro X hSS
    rcases hmem_iff X hSS with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by linarith [h.1], h.2⟩

/-- Complete characterization of exact describing-function limit cycles for First Case Study,
Working Condition (c) ($k = 6$, $\bar{K}^c = 1/6$): `caseStudy1ExactDF` has a **unique**
self-sustaining solution $X_1^c$ on all of $\mathbb{R}$, lying in $(2, 7)$ and unstable. -/
theorem exists_unique_isSelfSustaining_caseStudy1ExactDF_case_c :
    (∃! X₁, IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer 6) caseStudy1Freq X₁) ∧
    (∀ X₁, IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer 6) caseStudy1Freq X₁ →
      X₁ ∈ Set.Ioo (2 : ℝ) 7 ∧
      IsUnstableLimitCycleIntersection caseStudy1ExactDF (caseStudy1GainMargin 6) X₁ ∧
      IsUnstableNyquistEntry caseStudy1ExactDF (caseStudy1Transfer 6) caseStudy1Freq X₁) := by
  have h1c := exists_unique_isSelfSustaining_caseStudy1ExactDF_case_c_Ioo_two_seven
  have hmem : ∀ X, IsSelfSustaining caseStudy1ExactDF (caseStudy1Transfer 6) caseStudy1Freq X →
      X ∈ Set.Ioo (2 : ℝ) 7 := by
    intro X hSS
    rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos,
      caseStudy1GainMargin_six] at hSS
    rcases le_or_gt X 2 with h2 | h2
    · rw [caseStudy1ExactDF_of_le_two h2] at hSS; norm_num at hSS
    · rcases lt_or_ge X 7 with h7 | h7
      · exact ⟨h2, h7⟩
      · linarith [caseStudy1ExactDF_gt_one_sixth_of_ge_seven h7, hSS.2]
  constructor
  · obtain ⟨X₁, ⟨hX₁, hSS₁⟩, huniq⟩ := h1c.1
    exact ⟨X₁, hSS₁, fun Y hSSY ↦ huniq Y ⟨hmem Y hSSY, hSSY⟩⟩
  · intro X₁ hSS₁
    have hX₁ := hmem X₁ hSS₁
    have hu := h1c.2 X₁ hX₁ hSS₁
    have hdiff := differentiableAt_caseStudy1ExactDF_of_Ioo_two_seven hX₁.1 hX₁.2
    exact ⟨hX₁, hu, (isUnstableNyquistEntry_caseStudy1Transfer_iff hdiff (by norm_num)).mpr hu⟩

/-- Complete characterization of qualitative limit cycles for First Case Study, Working Condition
(b) ($k = 5/2$, $\bar{K}^b = 2/5$): the exact set of self-sustaining amplitudes on $\mathbb{R}$ is
$\{18/5, 365/23\}$. -/
theorem isSelfSustaining_caseStudy1QualitativeDF_case_b_iff (X : ℝ) :
    IsSelfSustaining caseStudy1QualitativeDF (caseStudy1Transfer (5 / 2)) caseStudy1Freq X ↔
      X = 18 / 5 ∨ X = 365 / 23 := by
  constructor
  · intro hSS
    rw [isSelfSustaining_caseStudy1Transfer_iff_of_pos (by norm_num) caseStudy1Freq_pos,
      caseStudy1GainMargin_two_point_five] at hSS
    rcases le_or_gt X 2 with h2 | h2
    · rw [caseStudy1QualitativeDF_of_le_two h2] at hSS; norm_num at hSS
    · rcases le_or_gt X 7 with h7 | h7
      · left
        have h18 : caseStudy1QualitativeDF (18 / 5) = 2 / 5 := by
          rw [caseStudy1QualitativeDF_of_mem_Icc_two_seven (by norm_num) (by norm_num)]; norm_num
        exact strictMonoOn_caseStudy1QualitativeDF_Icc_two_seven.injOn
          ⟨h2.le, h7⟩ ⟨by norm_num, by norm_num⟩ (hSS.2.trans h18.symm)
      · rcases le_or_gt X 20 with h20 | h20
        · right
          have h365 : caseStudy1QualitativeDF (365 / 23) = 2 / 5 := by
            rw [caseStudy1QualitativeDF_of_mem_Icc_seven_twenty (by norm_num) (by norm_num)]
            norm_num
          exact strictAntiOn_caseStudy1QualitativeDF_Icc_seven_twenty.injOn
            ⟨h7.le, h20⟩ ⟨by norm_num, by norm_num⟩ (hSS.2.trans h365.symm)
        · exfalso
          have h_eq := caseStudy1QualitativeDF_of_gt_twenty h20
          have h_pos : 0 < 1 - 20 / X := sub_pos.mpr ((div_lt_one (by linarith)).mpr h20)
          have h_psi : 0 ≤ qualitativePsiKernel X 20 := by
            rw [qualitativePsiKernel_def]
            exact relayDF_nonneg zero_le_one (by norm_num) X
          nlinarith [hSS.2]
  · rintro (rfl | rfl)
    · exact isSelfSustaining_caseStudy1QualitativeDF_case_b_unstable.2.1
    · exact isSelfSustaining_caseStudy1QualitativeDF_case_b_stable.2.1

/-! ### 4. Second Case Study: Global Exact-DF Monotonicity, Uniqueness, and Stability -/

/-- On $(-\infty, 3]$, the Second Case Study exact describing function equals $1$. -/
theorem caseStudy2ExactDF_of_le_three {X : ℝ} (hX : X ≤ 3) : caseStudy2ExactDF X = 1 := by
  rw [caseStudy2ExactDF_eq_of_le_six (by linarith), deadZoneDF_of_le 1 (by norm_num) hX, sub_zero]

/-- On $(3, 6)$, `caseStudy2ExactDF` is differentiable. -/
theorem differentiableAt_caseStudy2ExactDF_of_Ioo_three_six {X : ℝ} (h3 : 3 < X) (h6 : X < 6) :
    DifferentiableAt ℝ caseStudy2ExactDF X := by
  have heq : caseStudy2ExactDF =ᶠ[nhds X] fun y ↦ 1 - deadZoneDF 1 3 y := by
    filter_upwards [Iio_mem_nhds h6] with y (hy : y < 6)
    exact caseStudy2ExactDF_eq_of_le_six hy.le
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  exact (differentiableAt_const (1 : ℝ)).sub
    (hasDerivAt_deadZoneDF 1 (by norm_num) h3).differentiableAt

/-- On $(6, 10)$, `caseStudy2ExactDF` is differentiable. -/
theorem differentiableAt_caseStudy2ExactDF_of_Ioo_six_ten {X : ℝ} (h6 : 6 < X) (h10 : X < 10) :
    DifferentiableAt ℝ caseStudy2ExactDF X := by
  have heq : caseStudy2ExactDF =ᶠ[nhds X]
      fun y ↦ 1 + deadZoneDF (-1) 3 y + deadZoneDF (7 / 4) 6 y := by
    filter_upwards [Iio_mem_nhds h10] with y (hy : y < 10)
    rw [caseStudy2ExactDF_def, deadZoneDF_of_lt (-7 / 4) hy, add_zero]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  exact ((differentiableAt_const (1 : ℝ)).add
    (hasDerivAt_deadZoneDF (-1) (by norm_num) (by linarith)).differentiableAt).add
    (hasDerivAt_deadZoneDF (7 / 4) (by norm_num) h6).differentiableAt

/-- On $(10, \infty)$, `caseStudy2ExactDF` is differentiable. -/
theorem differentiableAt_caseStudy2ExactDF_of_Ioi_ten {X : ℝ} (h10 : 10 < X) :
    DifferentiableAt ℝ caseStudy2ExactDF X := by
  have hfun : caseStudy2ExactDF =
      ((fun _ : ℝ ↦ (1 : ℝ)) + deadZoneDF (-1) 3) +
        deadZoneDF (7 / 4) 6 + deadZoneDF (-7 / 4) 10 := by
    ext y; rw [caseStudy2ExactDF_def]; rfl
  have hd1 := (hasDerivAt_deadZoneDF (-1) (by norm_num) (by linarith : 3 < X)).differentiableAt
  have hd2 := (hasDerivAt_deadZoneDF (7 / 4) (by norm_num) (by linarith : 6 < X)).differentiableAt
  have hd3 := (hasDerivAt_deadZoneDF (-7 / 4) (by norm_num) h10).differentiableAt
  rw [hfun]
  exact (((differentiableAt_const (1 : ℝ)).add hd1).add hd2).add hd3

/-- On $[6, 13/2]$, the Second Case Study exact describing function lies strictly in $(2/5, 4/5)$.
-/
theorem caseStudy2ExactDF_mem_Ioo_on_Icc_six_six_half {X : ℝ} (h6 : 6 ≤ X) (h65 : X ≤ 13 / 2) :
    2 / 5 < caseStudy2ExactDF X ∧ caseStudy2ExactDF X < 4 / 5 := by
  have hmvt_dz2 : deadZoneDF (7 / 4) 6 X ≤ 1 / 12 := by
    rcases eq_or_lt_of_le h6 with rfl | h6lt
    · rw [deadZoneDF_self (7 / 4) (by norm_num)]; norm_num
    · obtain ⟨c, hc, hval⟩ := deadZoneDF_sub_eq_deriv_mul (m := 7 / 4) (by norm_num) le_rfl h6lt
      rw [deadZoneDF_self (7 / 4) (by norm_num), sub_zero] at hval
      rw [hval, deriv_deadZoneDF_eq_sqrt (7 / 4) (by norm_num) hc.1]
      have hsqrt_le : Real.sqrt (c ^ 2 - 36) ≤ 5 / 2 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [hc.1, hc.2])
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hc3 : 216 ≤ c ^ 3 := by nlinarith [hc.1]
      have hden_ge : 648 ≤ Real.pi * c ^ 3 := by nlinarith [hpi_gt, hc3]
      have hd_le : 4 * (7 / 4) * 6 * Real.sqrt (c ^ 2 - 36) / (Real.pi * c ^ 3) ≤ 1 / 6 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
  have hmvt_dz1 : deadZoneDF 1 3 X - deadZoneDF 1 3 6 ≤ 1 / 18 := by
    rcases eq_or_lt_of_le h6 with rfl | h6lt
    · simp
    · obtain ⟨c, hc, hval⟩ :=
        deadZoneDF_sub_eq_deriv_mul (m := 1) (X₁ := 3) (by norm_num) (by norm_num) h6lt
      rw [hval, deriv_deadZoneDF_eq_sqrt 1 (by norm_num) (by linarith [hc.1])]
      have hsqrt_le : Real.sqrt (c ^ 2 - 9) ≤ 6 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [hc.1, hc.2])
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hc3 : 216 ≤ c ^ 3 := by nlinarith [hc.1]
      have hden_ge : 648 ≤ Real.pi * c ^ 3 := by nlinarith [hpi_gt, hc3]
      have hd_le : 4 * 1 * 3 * Real.sqrt (c ^ 2 - 9) / (Real.pi * c ^ 3) ≤ 1 / 9 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
  have h6_lb : 1 / 2 < caseStudy2ExactDF 6 := by
    rw [caseStudy2ExactDF_eq_of_le_six le_rfl, deadZoneDF_of_ge 1 (by norm_num), phiKernel_def]
    have hdiv : 1 / ((6 : ℝ) / 3) = 1 / 2 := by norm_num
    rw [hdiv, arcsin_one_half']
    have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 : ℝ) - (1 / 2) ^ 2 = 3 * (1 / 2) ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]; ring
    rw [hsqrt]
    have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h_id : 1 - 1 * (1 - 2 / Real.pi * (Real.pi / 6 + 1 / 2 * (Real.sqrt 3 / 2))) =
        1 / 3 + Real.sqrt 3 / (2 * Real.pi) := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp; ring
    rw [h_id]
    have hbound : (17 / 10 : ℝ) / (2 * 3.15) < Real.sqrt 3 / (2 * Real.pi) :=
      lt_trans (div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith))
        (div_lt_div_of_pos_right hsqrt3_gt (by positivity))
    linarith
  have h6_ub := caseStudy2ExactDF_six_lt_five_eighths
  have h_at_6 : caseStudy2ExactDF 6 = 1 - deadZoneDF 1 3 6 := caseStudy2ExactDF_eq_of_le_six le_rfl
  have hmono1 : deadZoneDF 1 3 6 ≤ deadZoneDF 1 3 X :=
    (strictMonoOn_deadZoneDF (m := 1) (X₁ := 3) (by norm_num) (by norm_num)).monotoneOn
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) h6
  have hdz2_nn : 0 ≤ deadZoneDF (7 / 4) 6 X :=
    deadZoneDF_nonneg (by norm_num) (by norm_num) X
  have hneg1 : deadZoneDF (-1) 3 X = -deadZoneDF 1 3 X := deadZoneDF_neg_slope' 1 3 X
  rw [caseStudy2ExactDF_def, hneg1, deadZoneDF_of_le (-7 / 4) (by norm_num) (by linarith), add_zero]
  constructor <;> linarith

/-- On $(13/2, 10)$, `caseStudy2ExactDF` has strictly positive derivative. -/
theorem deriv_caseStudy2ExactDF_pos_on_Ioo_six_half_ten {X : ℝ} (h65 : 13 / 2 < X)
    (h10 : X < 10) : 0 < deriv caseStudy2ExactDF X := by
  have heq : caseStudy2ExactDF =ᶠ[nhds X]
      (fun y ↦ 1 + (deadZoneDF (-1) 3 + deadZoneDF (7 / 4) 6) y) := by
    filter_upwards [Iio_mem_nhds h10] with y (hy : y < 10)
    rw [caseStudy2ExactDF_def, deadZoneDF_of_lt (-7 / 4) hy, add_zero, add_assoc]
    rfl
  rw [heq.deriv_eq, deriv_const_add]
  have hd1 := (hasDerivAt_deadZoneDF (-1) (by norm_num) (by linarith : 3 < X)).differentiableAt
  have hd2 := (hasDerivAt_deadZoneDF (7 / 4) (by norm_num) (by linarith : 6 < X)).differentiableAt
  rw [deriv_add hd1 hd2, deriv_deadZoneDF_eq_sqrt (-1) (by norm_num) (by linarith),
    deriv_deadZoneDF_eq_sqrt (7 / 4) (by norm_num) (by linarith),
    show (3 : ℝ) ^ 2 = 9 by norm_num, show (6 : ℝ) ^ 2 = 36 by norm_num]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hden : 0 < Real.pi * X ^ 3 := by positivity
  have hrad_lt : 2 * Real.sqrt (X ^ 2 - 9) < 7 * Real.sqrt (X ^ 2 - 36) :=
    mul_sqrt_lt_of_sq_lt (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by nlinarith)
  have hnum : 0 < 4 * (-1) * 3 * Real.sqrt (X ^ 2 - 9) +
      4 * (7 / 4) * 6 * Real.sqrt (X ^ 2 - 36) := by linarith
  rw [← add_div]
  exact div_pos hnum hden

/-- Strict monotonicity of `caseStudy2ExactDF` on $[13/2, 10]$. -/
theorem strictMonoOn_caseStudy2ExactDF_Icc_six_half_ten :
    StrictMonoOn caseStudy2ExactDF (Set.Icc (13 / 2) 10) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (13 / 2) 10) continuous_caseStudy2ExactDF.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_caseStudy2ExactDF_pos_on_Ioo_six_half_ten hx.1 hx.2

/-- Tighter lower bound $F_2(10) > 86 / 100$ in Case Study 2. -/
theorem caseStudy2ExactDF_ten_gt_eighty_six_hundredths : 86 / 100 < caseStudy2ExactDF 10 := by
  rw [caseStudy2ExactDF_def, deadZoneDF_of_ge (-1) (by norm_num),
    deadZoneDF_of_ge (7 / 4) (by norm_num), deadZoneDF_self (-7 / 4) (by norm_num),
    phiKernel_def, phiKernel_def]
  have hdiv1 : 1 / ((10 : ℝ) / 3) = 3 / 10 := by norm_num
  have hdiv2 : 1 / ((10 : ℝ) / 6) = 3 / 5 := by norm_num
  rw [hdiv1, hdiv2]
  have hsqrt_3_5 : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_3_10 : (95 / 100 : ℝ) ≤ Real.sqrt (1 - (3 / 10 : ℝ) ^ 2) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hsqrt_3_5]
  have harcsin_3_10 : (3 / 10 : ℝ) ≤ Real.arcsin (3 / 10) :=
    le_arcsin_of_mem_Ioo' (by norm_num) (by norm_num)
  have harcsin_step1 : Real.arcsin (11 / 20) - Real.arcsin (1 / 2) ≤ 10 / 167 := by
    have h := arcsin_sub_arcsin_le' (a := 1 / 2) (b := 11 / 20) (M := 167 / 200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith [show (11 / 20 - 1 / 2 : ℝ) / (167 / 200) = 10 / 167 by norm_num]
  have harcsin_step2 : Real.arcsin (3 / 5) - Real.arcsin (11 / 20) ≤ 1 / 16 := by
    have h := arcsin_sub_arcsin_le' (a := 11 / 20) (b := 3 / 5) (M := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith [show (3 / 5 - 11 / 20 : ℝ) / (4 / 5) = 1 / 16 by norm_num]
  have harcsin_3_5 : Real.arcsin (3 / 5) ≤ Real.pi / 6 + 10 / 167 + 1 / 16 := by
    linarith [arcsin_one_half']
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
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
      (7 / 12) * Real.pi + 19 / 20 := by linarith
  have h_quot :
      (1 / Real.pi) * ((7 / 2) * Real.arcsin (3 / 5) + 42 / 25 -
        2 * Real.arcsin (3 / 10) - (3 / 5) * Real.sqrt (1 - (3 / 10 : ℝ) ^ 2)) <
      7 / 12 + (19 / 20) / 3.14 := by
    calc (1 / Real.pi) * ((7 / 2) * Real.arcsin (3 / 5) + 42 / 25 -
          2 * Real.arcsin (3 / 10) - (3 / 5) * Real.sqrt (1 - (3 / 10 : ℝ) ^ 2))
      _ ≤ (1 / Real.pi) * ((7 / 12) * Real.pi + 19 / 20) :=
        mul_le_mul_of_nonneg_left h_inner (by positivity)
      _ = 7 / 12 + (19 / 20) / Real.pi := by field_simp
      _ < 7 / 12 + (19 / 20) / 3.14 := by
        gcongr
  linarith

/-- On $[10, 10.7]$, the Second Case Study exact describing function stays strictly above
$\frac{4}{5}$. -/
theorem caseStudy2ExactDF_gt_four_fifths_on_Icc_ten_ten_seven {X : ℝ} (h10 : 10 ≤ X)
    (h107 : X ≤ 107 / 10) : 4 / 5 < caseStudy2ExactDF X := by
  have hdz3_ub : deadZoneDF (7 / 4) 10 X ≤ 3 / 50 := by
    rcases eq_or_lt_of_le h10 with rfl | h10lt
    · rw [deadZoneDF_self (7 / 4) (by norm_num)]; norm_num
    · obtain ⟨c, hc, hval⟩ := deadZoneDF_sub_eq_deriv_mul (m := 7 / 4) (by norm_num) le_rfl h10lt
      rw [deadZoneDF_self (7 / 4) (by norm_num), sub_zero] at hval
      rw [hval, deriv_deadZoneDF_eq_sqrt (7 / 4) (by norm_num) hc.1,
        show (10 : ℝ) ^ 2 = 100 by norm_num]
      have hsqrt_le : Real.sqrt (c ^ 2 - 100) ≤ 381 / 100 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [hc.1, hc.2])
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hc3 : 1000 ≤ c ^ 3 := by nlinarith [hc.1]
      have hden_ge : 3140 ≤ Real.pi * c ^ 3 := by nlinarith [hpi_gt, hc3]
      have hd_le : 4 * (7 / 4) * 10 * Real.sqrt (c ^ 2 - 100) / (Real.pi * c ^ 3) ≤ 3 / 35 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
  have h10_lb := caseStudy2ExactDF_ten_gt_eighty_six_hundredths
  have h_no3_mono : 1 + deadZoneDF (-1) 3 10 + deadZoneDF (7 / 4) 6 10 ≤
      1 + deadZoneDF (-1) 3 X + deadZoneDF (7 / 4) 6 X := by
    let H : ℝ → ℝ := fun y ↦ 1 + (deadZoneDF (-1) 3 + deadZoneDF (7 / 4) 6) y
    have hH_mono : StrictMonoOn H (Set.Ici (13 / 2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici (13 / 2))
      · exact (continuous_const.add ((continuous_deadZoneDF (-1) (by norm_num)).add
          (continuous_deadZoneDF (7 / 4) (by norm_num)))).continuousOn
      · intro c hc
        rw [interior_Ici] at hc
        have hc' : (13 / 2 : ℝ) < c := hc
        have hd1 :=
          (hasDerivAt_deadZoneDF (-1) (by norm_num) (by linarith : 3 < c)).differentiableAt
        have hd2 :=
          (hasDerivAt_deadZoneDF (7 / 4) (by norm_num) (by linarith : 6 < c)).differentiableAt
        dsimp only [H]
        rw [deriv_const_add, deriv_add hd1 hd2,
          deriv_deadZoneDF_eq_sqrt (-1) (by norm_num) (by linarith),
          deriv_deadZoneDF_eq_sqrt (7 / 4) (by norm_num) (by linarith),
          show (3 : ℝ) ^ 2 = 9 by norm_num, show (6 : ℝ) ^ 2 = 36 by norm_num]
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        have hden : 0 < Real.pi * c ^ 3 := by positivity
        have hrad_lt : 2 * Real.sqrt (c ^ 2 - 9) < 7 * Real.sqrt (c ^ 2 - 36) :=
          mul_sqrt_lt_of_sq_lt (by norm_num) (by norm_num) (by nlinarith) (by nlinarith)
            (by nlinarith)
        rw [← add_div]
        exact div_pos (by linarith) hden
    have hH_le : H 10 ≤ H X :=
      hH_mono.monotoneOn (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) h10
    simpa [H, add_assoc] using hH_le
  have h10_eq : caseStudy2ExactDF 10 = 1 + deadZoneDF (-1) 3 10 + deadZoneDF (7 / 4) 6 10 := by
    rw [caseStudy2ExactDF_def, deadZoneDF_self (-7 / 4) (by norm_num), add_zero]
  have hneg3 : deadZoneDF (-7 / 4) 10 X = -deadZoneDF (7 / 4) 10 X := by
    rw [show (-7 / 4 : ℝ) = -(7 / 4) by norm_num, deadZoneDF_neg_slope']
  rw [caseStudy2ExactDF_def, hneg3]
  linarith

/-- On $(10.7, \infty)$, `caseStudy2ExactDF` has strictly negative derivative. -/
theorem deriv_caseStudy2ExactDF_neg_on_Ioi_ten_seven {X : ℝ} (h107 : 107 / 10 < X) :
    deriv caseStudy2ExactDF X < 0 := by
  have hd1 := (hasDerivAt_deadZoneDF (-1) (by norm_num) (by linarith : 3 < X)).differentiableAt
  have hd2 := (hasDerivAt_deadZoneDF (7 / 4) (by norm_num) (by linarith : 6 < X)).differentiableAt
  have hd3 := (hasDerivAt_deadZoneDF (-7 / 4) (by norm_num) (by linarith : 10 < X)).differentiableAt
  have hfun : caseStudy2ExactDF =
      ((fun _ : ℝ ↦ (1 : ℝ)) + (deadZoneDF (-1) 3 + deadZoneDF (7 / 4) 6)) +
        deadZoneDF (-7 / 4) 10 := by
    ext y; rw [caseStudy2ExactDF_def]; dsimp only [Pi.add_apply]; ring
  rw [hfun, deriv_add ((differentiableAt_const (1 : ℝ)).add (hd1.add hd2)) hd3,
    deriv_add (differentiableAt_const (1 : ℝ)) (hd1.add hd2), deriv_const, zero_add,
    deriv_add hd1 hd2,
    deriv_deadZoneDF_eq_sqrt (-1) (by norm_num) (by linarith),
    deriv_deadZoneDF_eq_sqrt (7 / 4) (by norm_num) (by linarith),
    deriv_deadZoneDF_eq_sqrt (-7 / 4) (by norm_num) (by linarith),
    show (3 : ℝ) ^ 2 = 9 by norm_num, show (6 : ℝ) ^ 2 = 36 by norm_num,
    show (10 : ℝ) ^ 2 = 100 by norm_num]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hden : 0 < Real.pi * X ^ 3 := by positivity
  have hnum : 4 * (-1) * 3 * Real.sqrt (X ^ 2 - 9) +
      4 * (7 / 4) * 6 * Real.sqrt (X ^ 2 - 36) +
      4 * (-7 / 4) * 10 * Real.sqrt (X ^ 2 - 100) < 0 := by
    rcases le_or_gt X 11 with h11 | h11
    · have h1 : Real.sqrt (X ^ 2 - 36) ≤ 922 / 100 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith)
      have h2 : 38 / 10 ≤ Real.sqrt (X ^ 2 - 100) :=
        (Real.le_sqrt (by norm_num) (by nlinarith)).mpr (by nlinarith)
      have h3 : 1027 / 100 ≤ Real.sqrt (X ^ 2 - 9) :=
        (Real.le_sqrt (by norm_num) (by nlinarith)).mpr (by nlinarith)
      linarith
    · rcases le_or_gt X 12 with h12 | h12
      · have h1 : Real.sqrt (X ^ 2 - 36) ≤ 104 / 10 :=
          (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith)
        have h2 : 45 / 10 ≤ Real.sqrt (X ^ 2 - 100) :=
          (Real.le_sqrt (by norm_num) (by nlinarith)).mpr (by nlinarith)
        have h3 : 105 / 10 ≤ Real.sqrt (X ^ 2 - 9) :=
          (Real.le_sqrt (by norm_num) (by nlinarith)).mpr (by nlinarith)
        linarith
      · have hsq_lt : (3 * Real.sqrt (X ^ 2 - 36)) ^ 2 < (5 * Real.sqrt (X ^ 2 - 100)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
          nlinarith
        have hrad_lt : 3 * Real.sqrt (X ^ 2 - 36) < 5 * Real.sqrt (X ^ 2 - 100) := by
          nlinarith [Real.sqrt_nonneg (X ^ 2 - 36), Real.sqrt_nonneg (X ^ 2 - 100)]
        have h3_nn : 0 ≤ Real.sqrt (X ^ 2 - 9) := Real.sqrt_nonneg _
        linarith
  rw [← add_div, ← add_div]
  exact div_neg_of_neg_of_pos hnum hden

/-- Strict antitonicity of `caseStudy2ExactDF` on $[10.7, \infty)$. -/
theorem strictAntiOn_caseStudy2ExactDF_Ici_ten_seven :
    StrictAntiOn caseStudy2ExactDF (Set.Ici (107 / 10)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (107 / 10))
    continuous_caseStudy2ExactDF.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  exact deriv_caseStudy2ExactDF_neg_on_Ioi_ten_seven hx

/-- Complete characterization of exact describing-function limit cycles for Second Case Study,
Working Condition 2 ($k = 30$, $\bar{K}^c = 2/5$): `caseStudy2ExactDF` has a **unique**
self-sustaining solution $X > 10$ on all of $\mathbb{R}$, and it is stable (satisfying both
`IsStableLimitCycleIntersection` and `IsStableNyquistExit`). -/
theorem exists_unique_isSelfSustaining_caseStudy2ExactDF_case_2 :
    (∃! X, IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 30) caseStudy2Freq X) ∧
    (∀ X, IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 30) caseStudy2Freq X →
      10 < X ∧
      IsStableLimitCycleIntersection caseStudy2ExactDF (caseStudy2GainMargin 30) X ∧
      IsStableNyquistExit caseStudy2ExactDF (caseStudy2Transfer 30) caseStudy2Freq X) := by
  have hmem : ∀ X, IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 30) caseStudy2Freq X →
      107 / 10 < X := by
    intro X hSS
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos,
      caseStudy2GainMargin_thirty] at hSS
    rcases le_or_gt X 3 with h3 | h3
    · rw [caseStudy2ExactDF_of_le_three h3] at hSS; norm_num at hSS
    · rcases le_or_gt X 6 with h6 | h6
      · have hle : caseStudy2ExactDF 6 ≤ caseStudy2ExactDF X :=
          strictAntiOn_caseStudy2ExactDF_Icc_three_six.antitoneOn
            ⟨h3.le, h6⟩ ⟨by norm_num, le_rfl⟩ h6
        have h6_lb : 2 / 5 < caseStudy2ExactDF 6 :=
          (caseStudy2ExactDF_mem_Ioo_on_Icc_six_six_half le_rfl (by norm_num)).1
        linarith [hSS.2]
      · rcases le_or_gt X (13 / 2) with h65 | h65
        · linarith [(caseStudy2ExactDF_mem_Ioo_on_Icc_six_six_half h6.le h65).1, hSS.2]
        · rcases le_or_gt X 10 with h10 | h10
          · have hge : caseStudy2ExactDF (13 / 2) ≤ caseStudy2ExactDF X :=
              strictMonoOn_caseStudy2ExactDF_Icc_six_half_ten.monotoneOn
                ⟨le_rfl, by norm_num⟩ ⟨h65.le, h10⟩ h65.le
            linarith [(caseStudy2ExactDF_mem_Ioo_on_Icc_six_six_half (by norm_num) le_rfl).1, hSS.2]
          · rcases le_or_gt X (107 / 10) with h107 | h107
            · linarith [caseStudy2ExactDF_gt_four_fifths_on_Icc_ten_ten_seven h10.le h107, hSS.2]
            · exact h107
  obtain ⟨X₀, hX₀_10, hSS₀⟩ := exists_isSelfSustaining_caseStudy2ExactDF_case_2
  have hX₀_gt : 107 / 10 < X₀ := hmem X₀ hSS₀
  constructor
  · refine ⟨X₀, hSS₀, fun Y hSSY ↦ ?_⟩
    have hY_gt : 107 / 10 < Y := hmem Y hSSY
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
      at hSS₀ hSSY
    exact strictAntiOn_caseStudy2ExactDF_Ici_ten_seven.injOn
      (Set.mem_Ici.mpr hY_gt.le) (Set.mem_Ici.mpr hX₀_gt.le) (hSSY.2.trans hSS₀.2.symm)
  · intro X hSS
    have hX_gt : 107 / 10 < X := hmem X hSS
    have hSS_eq := (isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num)
      caseStudy2Freq_pos).mp hSS
    have hs : IsStableLimitCycleIntersection caseStudy2ExactDF (caseStudy2GainMargin 30) X := by
      rw [isStableLimitCycleIntersection_iff]
      exact ⟨by linarith, hSS_eq.2, deriv_caseStudy2ExactDF_neg_on_Ioi_ten_seven hX_gt⟩
    have hdiff := differentiableAt_caseStudy2ExactDF_of_Ioi_ten (by linarith : 10 < X)
    exact ⟨by linarith, hs, (isStableNyquistExit_caseStudy2Transfer_iff hdiff (by norm_num)).mpr hs⟩

/-- Complete characterization of exact describing-function limit cycles for Second Case Study,
Working Condition 3 ($k = 15$, $\bar{K}^b = 4/5$): `caseStudy2ExactDF` has **exactly three**
self-sustaining solutions on all of $\mathbb{R}$, namely a unique stable root $X_1^b \in (3, 6)$, a
unique unstable root $X_2^b \in (6, 10)$, and a unique stable root $X_3^b \in (10, \infty)$ (all
satisfying the general Nyquist-exit/entry criteria). -/
theorem exists_unique_three_isSelfSustaining_caseStudy2ExactDF_case_3 :
    (∃! X₁, X₁ ∈ Set.Ioo (3 : ℝ) 6 ∧
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₁) ∧
    (∀ X₁ ∈ Set.Ioo (3 : ℝ) 6,
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₁ →
        IsStableLimitCycleIntersection caseStudy2ExactDF (caseStudy2GainMargin 15) X₁ ∧
        IsStableNyquistExit caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₁) ∧
    (∃! X₂, X₂ ∈ Set.Ioo (6 : ℝ) 10 ∧
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₂) ∧
    (∀ X₂ ∈ Set.Ioo (6 : ℝ) 10,
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₂ →
        IsUnstableLimitCycleIntersection caseStudy2ExactDF (caseStudy2GainMargin 15) X₂ ∧
        IsUnstableNyquistEntry caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₂) ∧
    (∃! X₃, (10 : ℝ) < X₃ ∧
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₃) ∧
    (∀ X₃ > (10 : ℝ),
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₃ →
        IsStableLimitCycleIntersection caseStudy2ExactDF (caseStudy2GainMargin 15) X₃ ∧
        IsStableNyquistExit caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X₃) ∧
    (∀ X, IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X →
      X ∈ Set.Ioo (3 : ℝ) 6 ∨ X ∈ Set.Ioo (6 : ℝ) 10 ∨ 10 < X) := by
  have h23 := exists_three_isSelfSustaining_caseStudy2ExactDF_case_3
  have h23_inner := exists_unique_isSelfSustaining_caseStudy2ExactDF_case_3_inner_stable
  have hmem_gt10 : ∀ X > (10 : ℝ),
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X →
        107 / 10 < X := by
    intro X hX10 hSS
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos,
      caseStudy2GainMargin_fifteen] at hSS
    rcases le_or_gt X (107 / 10) with hle | hgt
    · linarith [caseStudy2ExactDF_gt_four_fifths_on_Icc_ten_ten_seven hX10.le hle, hSS.2]
    · exact hgt
  have hmem_6_10 : ∀ X ∈ Set.Ioo (6 : ℝ) 10,
      IsSelfSustaining caseStudy2ExactDF (caseStudy2Transfer 15) caseStudy2Freq X →
        X ∈ Set.Ioo (13 / 2 : ℝ) 10 := by
    intro X hX hSS
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos,
      caseStudy2GainMargin_fifteen] at hSS
    rcases le_or_gt X (13 / 2) with hle | hgt
    · linarith [(caseStudy2ExactDF_mem_Ioo_on_Icc_six_six_half hX.1.le hle).2, hSS.2]
    · exact ⟨hgt, hX.2⟩
  refine ⟨h23_inner.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X₁ hX₁ hSS₁
    have hs := h23_inner.2 X₁ hX₁ hSS₁
    have hdiff := differentiableAt_caseStudy2ExactDF_of_Ioo_three_six hX₁.1 hX₁.2
    exact ⟨hs, (isStableNyquistExit_caseStudy2Transfer_iff hdiff (by norm_num)).mpr hs⟩
  · obtain ⟨X₂, hX₂, hSS₂⟩ := h23.2.1
    refine ⟨X₂, ⟨hX₂, hSS₂⟩, fun Y ⟨hY, hSSY⟩ ↦ ?_⟩
    have hX₂' := hmem_6_10 X₂ hX₂ hSS₂
    have hY' := hmem_6_10 Y hY hSSY
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
      at hSS₂ hSSY
    exact strictMonoOn_caseStudy2ExactDF_Icc_six_half_ten.injOn
      ⟨hY'.1.le, hY'.2.le⟩ ⟨hX₂'.1.le, hX₂'.2.le⟩ (hSSY.2.trans hSS₂.2.symm)
  · intro X₂ hX₂ hSS₂
    have hX₂' := hmem_6_10 X₂ hX₂ hSS₂
    have hSS_eq := (isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num)
      caseStudy2Freq_pos).mp hSS₂
    have hu : IsUnstableLimitCycleIntersection caseStudy2ExactDF (caseStudy2GainMargin 15) X₂ := by
      rw [isUnstableLimitCycleIntersection_iff]
      exact ⟨by linarith [hX₂.1], hSS_eq.2,
        deriv_caseStudy2ExactDF_pos_on_Ioo_six_half_ten hX₂'.1 hX₂'.2⟩
    have hdiff := differentiableAt_caseStudy2ExactDF_of_Ioo_six_ten hX₂.1 hX₂.2
    exact ⟨hu, (isUnstableNyquistEntry_caseStudy2Transfer_iff hdiff (by norm_num)).mpr hu⟩
  · obtain ⟨X₃, hX₃, hSS₃⟩ := h23.2.2
    refine ⟨X₃, ⟨hX₃, hSS₃⟩, fun Y ⟨hY, hSSY⟩ ↦ ?_⟩
    have hX₃' := hmem_gt10 X₃ hX₃ hSS₃
    have hY' := hmem_gt10 Y hY hSSY
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos]
      at hSS₃ hSSY
    exact strictAntiOn_caseStudy2ExactDF_Ici_ten_seven.injOn
      (Set.mem_Ici.mpr hY'.le) (Set.mem_Ici.mpr hX₃'.le) (hSSY.2.trans hSS₃.2.symm)
  · intro X₃ hX₃ hSS₃
    have hX₃' := hmem_gt10 X₃ hX₃ hSS₃
    have hSS_eq := (isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num)
      caseStudy2Freq_pos).mp hSS₃
    have hs : IsStableLimitCycleIntersection caseStudy2ExactDF (caseStudy2GainMargin 15) X₃ := by
      rw [isStableLimitCycleIntersection_iff]
      exact ⟨by linarith, hSS_eq.2, deriv_caseStudy2ExactDF_neg_on_Ioi_ten_seven hX₃'⟩
    have hdiff := differentiableAt_caseStudy2ExactDF_of_Ioi_ten hX₃
    exact ⟨hs, (isStableNyquistExit_caseStudy2Transfer_iff hdiff (by norm_num)).mpr hs⟩
  · intro X hSS
    rw [isSelfSustaining_caseStudy2Transfer_iff_of_pos (by norm_num) caseStudy2Freq_pos,
      caseStudy2GainMargin_fifteen] at hSS
    rcases le_or_gt X 3 with h3 | h3
    · rw [caseStudy2ExactDF_of_le_three h3] at hSS; norm_num at hSS
    · rcases lt_or_gt_of_ne (show X ≠ 6 by
          rintro rfl; linarith [caseStudy2ExactDF_six_lt_four_fifths, hSS.2]) with h6 | h6
      · exact Or.inl ⟨h3, h6⟩
      · rcases lt_or_gt_of_ne (show X ≠ 10 by
            rintro rfl; linarith [caseStudy2ExactDF_ten_gt_four_fifths, hSS.2]) with h10 | h10
        · exact Or.inr (Or.inl ⟨h6, h10⟩)
        · exact Or.inr (Or.inr h10)

end Papers.arxiv_2602_08435
