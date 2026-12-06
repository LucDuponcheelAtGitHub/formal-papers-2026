module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Diaz, Pascal Normanyo, "Dirichlet
   Series and Asymptotics for Generalized Legendre Factorials", arXiv:2603.13720 (v2),
   https://arxiv.org/abs/2603.13720v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2603_13720.ContourBounds
public import Papers.arxiv_2603_13720.PerronFormula

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Asymptotic Theorem for Generalized Legendre Factorials

This module proves Theorem 1.1 (`thm:main`) of Diaz–Normanyo, *Dirichlet Series and
Stirling-Type Asymptotics for Generalized Legendre Factorials* (`arXiv:2603.13720v2`), via
contour integration (complementing the Section 7 Dirichlet hyperbola derivation
`thm_main_via_hyperbola` in `MertensFormula.lean`), using standard Lean axioms.

## Main declarations

* `contour_shift_rect_no_excZero`: contour shift on `[1 - η(T), b] × [-T, T]` for `T ≥ T_c`,
  picking up the double-pole residue `residueAtOne K S f c x` at `s = 1` and bounding the shifted
  left vertical and horizontal contour integrals.
* `contour_shift_rect_with_excZero`: intermediate contour shift on `[σ₀, b] × [-T, T]` when an
  exceptional real zero `β₁ ∈ (σ₀, 1)` of `ζ_K` lies inside the rectangle, picking up
  `constExc c β₁ * x ^ β₁` in addition to `residueAtOne K S f c x`.
* `thm_main` and `thm_main_with_excZero`: the asymptotic expansion
  `S_{K,f,S}(x) = (1 / c) x log x + C_{K,f,S} x + O(x exp(-c₁ √(log x)))` (and with the explicit
  `Option.elim (excZero K) 0 (fun β₁ ↦ constExc c β₁ * x ^ β₁)` term).
* `thm_main_absNorm_natCast` and `thm_main_rat_stirling`: natural-number factorial norm version
  and specialization to `K = ℚ`, `S = ∅`, `f(p) = N(p)` recovering Stirling's asymptotic.

## Source correspondence

* Section 1 (`thm:main`, exceptional-zero remark) and Section 8 Example 8.3 (ordinary factorial):
  `contour_shift_rect_no_excZero`, `contour_shift_rect_with_excZero`, `thm_main`,
  `thm_main_with_excZero`, `thm_main_absNorm_natCast`, `thm_main_rat_stirling`.
-/

public section

namespace Papers.arxiv_2603_13720

open Complex Filter MeasureTheory Set
open scoped NumberField Topology

/-! ### 1. Contour-integral bounds and contour shifts -/

private lemma integral_neg_to_pos_inv_one_add_abs {T : ℝ} (hT : 0 ≤ T) :
    ∫ y in (-T)..T, (1 + |y|)⁻¹ = 2 * Real.log (1 + T) := by
  have hcont : Continuous fun y : ℝ ↦ (1 + |y|)⁻¹ :=
    (continuous_const.add continuous_abs).inv₀ fun y ↦ by
      change 1 + |y| ≠ 0
      linarith [abs_nonneg y]
  have hI1 : IntervalIntegrable (fun y : ℝ ↦ (1 + |y|)⁻¹) volume (-T) 0 :=
    hcont.intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun y : ℝ ↦ (1 + |y|)⁻¹) volume 0 T :=
    hcont.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  have hpos : ∫ y in (0 : ℝ)..T, (1 + |y|)⁻¹ = Real.log (1 + T) := by
    have hcongr : ∫ y in (0 : ℝ)..T, (1 + |y|)⁻¹ = ∫ y in (0 : ℝ)..T, (1 + y)⁻¹ := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hT] at hy
      rw [abs_of_nonneg hy.1]
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + y)⁻¹) y := by
      intro y hy
      rw [Set.uIcc_of_le hT] at hy
      have hne : 1 + y ≠ 0 := by linarith [hy.1]
      simpa [one_div] using ((hasDerivAt_id y).const_add (1 : ℝ)).log hne
    have hint : IntervalIntegrable (fun y : ℝ ↦ (1 + y)⁻¹) volume 0 T := by
      refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
      rw [Set.uIcc_of_le hT] at hy
      exact ((continuousAt_const.add continuousAt_id).inv₀ (by
        change 1 + y ≠ 0
        linarith [hy.1])).continuousWithinAt
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_zero,
      Real.log_one, sub_zero]
  have hneg : ∫ y in (-T)..(0 : ℝ), (1 + |y|)⁻¹ = ∫ y in (0 : ℝ)..T, (1 + |y|)⁻¹ := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
      (fun y : ℝ ↦ (1 + |y|)⁻¹)
    simp only [abs_neg, neg_zero] at h1
    exact h1.symm
  rw [← hsplit, hneg, hpos]
  ring

private lemma edge_integrable_dirichletSeriesDCont (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ x : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) (hx : 0 < x)
    {z w : ℂ} (hz_re : max (1 - δ) 0 < z.re)
    (h1 : (1 : ℂ) ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im)
    (hne : ∀ u ∈ Complex.Rectangle z w, u ≠ 1 → dedekindZetaSC K S u ≠ 0) :
    (∀ y₀ ∈ ({z.im, w.im} : Set ℝ),
      IntervalIntegrable (fun t : ℝ ↦
        dirichletSeriesDCont K S f c ((t : ℂ) + (y₀ : ℂ) * I) *
          ((x : ℂ) ^ ((t : ℂ) + (y₀ : ℂ) * I) / ((t : ℂ) + (y₀ : ℂ) * I))) volume z.re w.re) ∧
    (∀ x₀ ∈ ({z.re, w.re} : Set ℝ),
      IntervalIntegrable (fun y : ℝ ↦
        dirichletSeriesDCont K S f c ((x₀ : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((x₀ : ℂ) + (y : ℂ) * I) / ((x₀ : ℂ) + (y : ℂ) * I))) volume z.im w.im) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hz_le : z.re ≤ w.re := (h1.1.1.trans h1.1.2).le
  have hdiff : ∀ u ∈ Complex.Rectangle z w, u ≠ 1 →
      DifferentiableAt ℂ (fun v ↦ dirichletSeriesDCont K S f c v * ((x : ℂ) ^ v / v)) u := by
    intro u hu hu1
    have hu_re : z.re ≤ u.re := (Set.uIcc_of_le hz_le ▸ hu.1).1
    have hu_max : max (1 - δ) 0 < u.re := lt_of_lt_of_le hz_re hu_re
    have hu_pos : 0 < u.re := lt_of_le_of_lt (le_max_right _ _) hu_max
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_pos
    have hD := (analyticAt_dirichletSeriesDCont K S f hf_pos hf_lin hu_max hu1
      (hne u hu hu1)).differentiableAt
    have hker : DifferentiableAt ℂ (fun v : ℂ ↦ (x : ℂ) ^ v / v) u :=
      (differentiableAt_id.const_cpow (Or.inl hx0)).div differentiableAt_id hu0
    exact hD.mul hker
  constructor
  · intro y₀ hy₀
    have hy₀_mem : y₀ ∈ Set.uIcc z.im w.im := by
      rcases hy₀ with rfl | rfl
      · exact Set.left_mem_uIcc
      · exact Set.right_mem_uIcc
    have hy₀_ne : y₀ ≠ 0 := by
      rcases hy₀ with rfl | rfl
      · exact (by simpa using h1.2.1.ne : z.im ≠ 0)
      · exact (by simpa using h1.2.2.ne' : w.im ≠ 0)
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have hmem : (t : ℂ) + (y₀ : ℂ) * I ∈ Complex.Rectangle z w :=
      ⟨by simpa using ht, by simpa using hy₀_mem⟩
    have hne1 : (t : ℂ) + (y₀ : ℂ) * I ≠ 1 := fun h ↦
      hy₀_ne (by simpa using congrArg Complex.im h)
    exact ((hdiff _ hmem hne1).continuousAt.comp
      (f := fun s : ℝ ↦ (s : ℂ) + (y₀ : ℂ) * I) (by fun_prop)).continuousWithinAt
  · intro x₀ hx₀
    have hx₀_mem : x₀ ∈ Set.uIcc z.re w.re := by
      rcases hx₀ with rfl | rfl
      · exact Set.left_mem_uIcc
      · exact Set.right_mem_uIcc
    have hx₀_ne : x₀ ≠ 1 := by
      rcases hx₀ with rfl | rfl
      · exact (by simpa using h1.1.1.ne : z.re ≠ 1)
      · exact (by simpa using h1.1.2.ne' : w.re ≠ 1)
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    have hmem : (x₀ : ℂ) + (y : ℂ) * I ∈ Complex.Rectangle z w :=
      ⟨by simpa using hx₀_mem, by simpa using hy⟩
    have hne1 : (x₀ : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦
      hx₀_ne (by simpa using congrArg Complex.re h)
    exact ((hdiff _ hmem hne1).continuousAt.comp
      (f := fun s : ℝ ↦ (x₀ : ℂ) + (s : ℂ) * I) (by fun_prop)).continuousWithinAt

private lemma norm_integral_left_vertical_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c σ T x C_c : ℝ}
    (hx : 0 < x) (hT : 4 ≤ T) (hσ : (1 / 2 : ℝ) ≤ σ) (hCc : 0 ≤ C_c)
    (hint_v : IntervalIntegrable (fun y : ℝ ↦
        dirichletSeriesDCont K S f c ((σ : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I))) volume (-T) T)
    (hD : ∀ u : ℂ, u.re = σ → |u.im| ≤ T →
      ‖dirichletSeriesDCont K S f c u‖ ≤ C_c * (Real.log T) ^ 3) :
    ‖∫ y in -T..T,
        dirichletSeriesDCont K S f c ((σ : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I))‖ ≤
      (12 * C_c) * x ^ σ * (Real.log T) ^ 4 := by
  have hT_nn : 0 ≤ T := by linarith
  have hle_T : -T ≤ T := by linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hbound : ∀ y ∈ Set.Icc (-T) T,
      ‖dirichletSeriesDCont K S f c ((σ : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I))‖ ≤
        (3 * C_c * x ^ σ * (Real.log T) ^ 3) * (1 + |y|)⁻¹ := by
    intro y hy
    let u : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hu_re : u.re = σ := by simp [u]
    have hu_im : |u.im| ≤ T := by simpa [u] using abs_le.mpr hy
    have hDu := hD u hu_re hu_im
    have hxpow : ‖(x : ℂ) ^ u‖ = x ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hu_re]
    have h1y_le : 1 + |y| ≤ 3 * ‖u‖ := by
      have hre : σ ≤ ‖u‖ := by
        have h1 := Complex.abs_re_le_norm u
        rw [hu_re, abs_of_nonneg (by linarith)] at h1
        exact h1
      have him : |y| ≤ ‖u‖ := by
        simpa [u] using Complex.abs_im_le_norm u
      linarith
    have hden_pos : 0 < 1 + |y| := by positivity
    have hu_pos : 0 < ‖u‖ := by linarith
    have hinv_le : ‖u‖⁻¹ ≤ 3 * (1 + |y|)⁻¹ := by
      calc ‖u‖⁻¹ = 3 * (3 * ‖u‖)⁻¹ := by ring
        _ ≤ 3 * (1 + |y|)⁻¹ := by gcongr
    rw [norm_mul, norm_div, hxpow]
    calc ‖dirichletSeriesDCont K S f c u‖ * (x ^ σ / ‖u‖)
        ≤ (C_c * (Real.log T) ^ 3) * (x ^ σ * (3 * (1 + |y|)⁻¹)) := by
          rw [div_eq_mul_inv]
          gcongr
      _ = (3 * C_c * x ^ σ * (Real.log T) ^ 3) * (1 + |y|)⁻¹ := by ring
  have hcont : Continuous fun y : ℝ ↦ (1 + |y|)⁻¹ :=
    (continuous_const.add continuous_abs).inv₀ fun y ↦ by
      change 1 + |y| ≠ 0
      linarith [abs_nonneg y]
  have hint_g : IntervalIntegrable
      (fun y : ℝ ↦ (3 * C_c * x ^ σ * (Real.log T) ^ 3) * (1 + |y|)⁻¹) volume (-T) T :=
    (hcont.intervalIntegrable (-T) T).const_mul _
  have hnorm_le :
      ‖∫ y in -T..T,
          dirichletSeriesDCont K S f c ((σ : ℂ) + (y : ℂ) * I) *
            ((x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I))‖ ≤
        ∫ y in -T..T,
          ‖dirichletSeriesDCont K S f c ((σ : ℂ) + (y : ℂ) * I) *
            ((x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I))‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle_T
  have hint_mono := intervalIntegral.integral_mono_on hle_T hint_v.norm hint_g hbound
  rw [intervalIntegral.integral_const_mul (3 * C_c * x ^ σ * (Real.log T) ^ 3),
    integral_neg_to_pos_inv_one_add_abs hT_nn] at hint_mono
  have hlog_1T : Real.log (1 + T) ≤ 2 * Real.log T := by
    have hle : 1 + T ≤ T ^ 2 := by nlinarith
    have hlog := Real.log_le_log (by positivity) hle
    simpa [Real.log_pow] using hlog
  calc ‖∫ y in -T..T,
        dirichletSeriesDCont K S f c ((σ : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I))‖
      ≤ (3 * C_c * x ^ σ * (Real.log T) ^ 3) * (2 * Real.log (1 + T)) := hnorm_le.trans hint_mono
    _ ≤ (3 * C_c * x ^ σ * (Real.log T) ^ 3) * (2 * (2 * Real.log T)) := by gcongr
    _ = (12 * C_c) * x ^ σ * (Real.log T) ^ 4 := by ring

private lemma norm_integral_horiz_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c σ b y₀ T x C_c : ℝ}
    (hx1 : 1 ≤ x) (hT : 4 ≤ T) (hσ0 : 0 ≤ σ) (hσb : σ ≤ b) (hb2 : b ≤ 2) (hCc : 0 ≤ C_c)
    (hy₀ : |y₀| = T)
    (hD : ∀ u : ℂ, σ ≤ u.re → u.re ≤ b → |u.im| = T →
      ‖dirichletSeriesDCont K S f c u‖ ≤ C_c * (Real.log T) ^ 3) :
    ‖∫ t in σ..b,
        dirichletSeriesDCont K S f c ((t : ℂ) + (y₀ : ℂ) * I) *
          ((x : ℂ) ^ ((t : ℂ) + (y₀ : ℂ) * I) / ((t : ℂ) + (y₀ : ℂ) * I))‖ ≤
      (2 * C_c) * (x ^ b / T) * (Real.log T) ^ 3 := by
  have hT_pos : 0 < T := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hbound : ∀ t ∈ Set.uIoc σ b,
      ‖dirichletSeriesDCont K S f c ((t : ℂ) + (y₀ : ℂ) * I) *
          ((x : ℂ) ^ ((t : ℂ) + (y₀ : ℂ) * I) / ((t : ℂ) + (y₀ : ℂ) * I))‖ ≤
        C_c * (x ^ b / T) * (Real.log T) ^ 3 := by
    intro t ht
    rw [Set.uIoc_of_le hσb] at ht
    let u : ℂ := (t : ℂ) + (y₀ : ℂ) * I
    have hu_re : u.re = t := by simp [u]
    have hu_im : |u.im| = T := by simpa [u] using hy₀
    have hDu := hD u (hu_re ▸ ht.1.le) (hu_re ▸ ht.2) hu_im
    have hxpow : ‖(x : ℂ) ^ u‖ ≤ x ^ b := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hu_re]
      exact Real.rpow_le_rpow_of_exponent_le hx1 ht.2
    have him_ge : T ≤ ‖u‖ := by
      have h1 := Complex.abs_im_le_norm u
      linarith
    have hinv_le : ‖u‖⁻¹ ≤ T⁻¹ := inv_anti₀ hT_pos him_ge
    rw [norm_mul, norm_div]
    calc ‖dirichletSeriesDCont K S f c u‖ * (‖(x : ℂ) ^ u‖ / ‖u‖)
        ≤ (C_c * (Real.log T) ^ 3) * (x ^ b * T⁻¹) := by
          rw [div_eq_mul_inv]
          gcongr
      _ = C_c * (x ^ b / T) * (Real.log T) ^ 3 := by ring
  have hconst := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |b - σ| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hσb)]
    linarith
  calc ‖∫ t in σ..b,
        dirichletSeriesDCont K S f c ((t : ℂ) + (y₀ : ℂ) * I) *
          ((x : ℂ) ^ ((t : ℂ) + (y₀ : ℂ) * I) / ((t : ℂ) + (y₀ : ℂ) * I))‖
      ≤ C_c * (x ^ b / T) * (Real.log T) ^ 3 * |b - σ| := hconst
    _ ≤ C_c * (x ^ b / T) * (Real.log T) ^ 3 * 2 := by gcongr
    _ = (2 * C_c) * (x ^ b / T) * (Real.log T) ^ 3 := by ring

/-- **Contour shift for `T ≥ T_c`**: shifts the vertical integral on `Re(s) = b ∈ (1, 2]` to
`Re(s) = 1 - η(T)`, extracting `residueAtOne K S f c x` and bounding the left vertical and
horizontal segments by `O(x^{1 - η(T)} (log T)^4 + (x^b / T) (log T)^3)`. -/
theorem contour_shift_rect_no_excZero (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ (a_c Q_c T_c C_c : ℝ), 0 < a_c ∧ 3 ≤ Q_c ∧ 4 ≤ T_c ∧ 0 < C_c ∧
      ∀ {x b T : ℝ}, 1 ≤ x → 1 < b → b ≤ 2 → T_c ≤ T →
        let η := a_c / Real.log (Q_c * (T + 3))
        max (1 - δ) (1 / 2) < 1 - η ∧ 0 < η ∧ η ≤ 1 / 4 ∧
        (∀ β₁ : ℝ, excZero K = some β₁ → β₁ < 1 - η) ∧
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (-T)..T,
            dirichletSeriesDCont K S f c ((b : ℂ) + (y : ℂ) * I) *
              ((x : ℂ) ^ ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))) -
            residueAtOne K S f c x‖ ≤
          ((12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 4 +
            (4 * C_c) * (x ^ b / T) * (Real.log T) ^ 3) / (2 * Real.pi) := by
  obtain ⟨a_c, Q_c, T_c, C_c, ha_c, hQc3, hTc4, hCc_pos, hbd⟩ :=
    exists_contour_bounds_dirichletSeriesDCont K S f hf_pos hf_lin
  refine ⟨a_c, Q_c, T_c, C_c, ha_c, hQc3, hTc4, hCc_pos, fun {x b T} hx1 hb1 hb2 hT ↦ ?_⟩
  dsimp only
  set η : ℝ := a_c / Real.log (Q_c * (T + 3))
  obtain ⟨hη_max, hη_pos, hη_quarter, hη_exc, hnonvanish, hD_vert, hD_horiz⟩ :=
    hbd T hT b hb1 hb2
  have hT4 : 4 ≤ T := hTc4.trans hT
  have hT_pos : 0 < T := by linarith
  have hx_pos : 0 < x := by linarith
  let z : ℂ := ((1 - η : ℝ) : ℂ) + (-T : ℂ) * I
  let w : ℂ := (b : ℂ) + (T : ℂ) * I
  have hz_re : max (1 - δ) 0 < z.re := by
    have h1 := lt_of_le_of_lt (max_le_max_left (1 - δ) (by norm_num : (0 : ℝ) ≤ 1 / 2)) hη_max
    simpa [z] using h1
  have h1_in : (1 : ℂ) ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa [z] using hη_pos
    · simpa [w] using hb1
    · simpa [z] using neg_lt_zero.mpr hT_pos
    · simpa [w] using hT_pos
  have hrect_ne : ∀ u ∈ Complex.Rectangle z w, u ≠ 1 → dedekindZetaSC K S u ≠ 0 := by
    intro u hu hu1
    have hre_le : z.re ≤ w.re := (h1_in.1.1.trans h1_in.1.2).le
    have him_le : z.im ≤ w.im := (h1_in.2.1.trans h1_in.2.2).le
    have hu_re : 1 - η ≤ u.re ∧ u.re ≤ b := by
      have h1 := hu.1
      rw [Set.uIcc_of_le hre_le] at h1
      simpa [z, w] using h1
    have hu_im : |u.im| ≤ T := by
      have h1 := hu.2
      rw [Set.uIcc_of_le him_le] at h1
      exact abs_le.mpr (by simpa [z, w] using h1)
    exact hnonvanish u hu_re.1 hu_re.2 hu_im hu1
  have hrect := integral_boundary_rect_dirichletSeriesDCont_mul_cpow_div
    K S f hf_pos hf_lin hx_pos hz_re h1_in hrect_ne
  obtain ⟨_, h_edge_v⟩ := edge_integrable_dirichletSeriesDCont
    K S f hf_pos hf_lin hx_pos hz_re h1_in hrect_ne
  have hint_v : IntervalIntegrable (fun y : ℝ ↦
      dirichletSeriesDCont K S f c (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) *
        ((x : ℂ) ^ (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) /
          (((1 - η : ℝ) : ℂ) + (y : ℂ) * I))) volume (-T) T := by
    have h1 := h_edge_v z.re (by simp)
    have hz_re_eq : z.re = 1 - η := by simp [z]
    have hz_im_eq : z.im = -T := by simp [z]
    have hw_im_eq : w.im = T := by simp [w]
    simpa only [hz_re_eq, hz_im_eq, hw_im_eq] using h1
  have h1η_half : (1 / 2 : ℝ) ≤ 1 - η := (le_max_right (1 - δ) (1 / 2 : ℝ)).trans hη_max.le
  have hleft_bd := norm_integral_left_vertical_le K S f hx_pos hT4 h1η_half hCc_pos.le hint_v
    hD_vert
  have hbot_bd := norm_integral_horiz_le K S f hx1 hT4 (by linarith) (by linarith) hb2 hCc_pos.le
    (abs_neg T ▸ abs_of_pos hT_pos : |-T| = T) hD_horiz
  have htop_bd := norm_integral_horiz_le K S f hx1 hT4 (by linarith) (by linarith) hb2 hCc_pos.le
    (abs_of_pos hT_pos : |T| = T) hD_horiz
  have hpi2_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := mul_ne_zero hpi2_ne I_ne_zero
  have hbot_bd' : ‖∫ t in (1 - η)..b,
      dirichletSeriesDCont K S f c ((t : ℂ) + -(T : ℂ) * I) *
        ((x : ℂ) ^ ((t : ℂ) + -(T : ℂ) * I) / ((t : ℂ) + -(T : ℂ) * I))‖ ≤
      (2 * C_c) * (x ^ b / T) * (Real.log T) ^ 3 := by
    simpa only [Complex.ofReal_neg] using hbot_bd
  have htop_bd' : ‖∫ t in (1 - η)..b,
      dirichletSeriesDCont K S f c ((t : ℂ) + (T : ℂ) * I) *
        ((x : ℂ) ^ ((t : ℂ) + (T : ℂ) * I) / ((t : ℂ) + (T : ℂ) * I))‖ ≤
      (2 * C_c) * (x ^ b / T) * (Real.log T) ^ 3 :=
    htop_bd
  have hdiff_eq :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (-T)..T,
          dirichletSeriesDCont K S f c ((b : ℂ) + (y : ℂ) * I) *
            ((x : ℂ) ^ ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))) -
        residueAtOne K S f c x =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (I * (∫ y in (-T)..T,
            dirichletSeriesDCont K S f c (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) *
              ((x : ℂ) ^ (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) /
                (((1 - η : ℝ) : ℂ) + (y : ℂ) * I))) +
          (∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + (T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + (T : ℂ) * I) / ((t : ℂ) + (T : ℂ) * I))) -
          (∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + -(T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + -(T : ℂ) * I) / ((t : ℂ) + -(T : ℂ) * I)))) := by
    have hrect' :
        ((∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + -(T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + -(T : ℂ) * I) / ((t : ℂ) + -(T : ℂ) * I))) -
          (∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + (T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + (T : ℂ) * I) / ((t : ℂ) + (T : ℂ) * I)))) +
        I * (∫ y in (-T)..T,
          dirichletSeriesDCont K S f c ((b : ℂ) + (y : ℂ) * I) *
            ((x : ℂ) ^ ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))) -
        I * (∫ y in (-T)..T,
          dirichletSeriesDCont K S f c (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) *
            ((x : ℂ) ^ (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) /
              (((1 - η : ℝ) : ℂ) + (y : ℂ) * I))) =
        2 * (Real.pi : ℂ) * I * residueAtOne K S f c x := by
      simpa [z, w] using hrect
    have hmul : I * (∫ y in (-T)..T,
          dirichletSeriesDCont K S f c ((b : ℂ) + (y : ℂ) * I) *
            ((x : ℂ) ^ ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))) -
          2 * (Real.pi : ℂ) * I * residueAtOne K S f c x =
        I * (∫ y in (-T)..T,
            dirichletSeriesDCont K S f c (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) *
              ((x : ℂ) ^ (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) /
                (((1 - η : ℝ) : ℂ) + (y : ℂ) * I))) +
          (∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + (T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + (T : ℂ) * I) / ((t : ℂ) + (T : ℂ) * I))) -
          (∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + -(T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + -(T : ℂ) * I) / ((t : ℂ) + -(T : ℂ) * I))) := by
      linear_combination hrect'
    apply mul_left_cancel₀ hpi_ne
    have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [hcast, mul_sub, mul_inv_cancel_left₀ hpi_ne, ← hmul]
    rw [show (2 * (Real.pi : ℂ) * I) * ((2 * (Real.pi : ℂ))⁻¹ *
        (∫ y in (-T)..T, dirichletSeriesDCont K S f c ((b : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)))) =
        I * (∫ y in (-T)..T, dirichletSeriesDCont K S f c ((b : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))) by
      rw [mul_right_comm (2 * (Real.pi : ℂ)) I, mul_inv_cancel_left₀ hpi2_ne, mul_comm]]
  have hnorm_pref : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg]
  refine ⟨hη_max, hη_pos, hη_quarter, hη_exc, ?_⟩
  rw [hdiff_eq, norm_mul, hnorm_pref]
  have htri : ‖I * (∫ y in (-T)..T,
          dirichletSeriesDCont K S f c (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) *
            ((x : ℂ) ^ (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) /
              (((1 - η : ℝ) : ℂ) + (y : ℂ) * I))) +
        (∫ t in (1 - η)..b,
          dirichletSeriesDCont K S f c ((t : ℂ) + (T : ℂ) * I) *
            ((x : ℂ) ^ ((t : ℂ) + (T : ℂ) * I) / ((t : ℂ) + (T : ℂ) * I))) -
        (∫ t in (1 - η)..b,
          dirichletSeriesDCont K S f c ((t : ℂ) + -(T : ℂ) * I) *
            ((x : ℂ) ^ ((t : ℂ) + -(T : ℂ) * I) / ((t : ℂ) + -(T : ℂ) * I)))‖ ≤
      (12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 4 +
        (4 * C_c) * (x ^ b / T) * (Real.log T) ^ 3 := by
    calc ‖I * _ + _ - _‖
        ≤ ‖I * _ + _‖ + ‖∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + -(T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + -(T : ℂ) * I) / ((t : ℂ) + -(T : ℂ) * I))‖ :=
          norm_sub_le _ _
      _ ≤ (‖I * (∫ y in (-T)..T,
            dirichletSeriesDCont K S f c (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) *
              ((x : ℂ) ^ (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) /
                (((1 - η : ℝ) : ℂ) + (y : ℂ) * I)))‖ +
          ‖∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + (T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + (T : ℂ) * I) / ((t : ℂ) + (T : ℂ) * I))‖) +
          ‖∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + -(T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + -(T : ℂ) * I) / ((t : ℂ) + -(T : ℂ) * I))‖ := by
          gcongr
          exact norm_add_le _ _
      _ = ‖∫ y in (-T)..T,
            dirichletSeriesDCont K S f c (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) *
              ((x : ℂ) ^ (((1 - η : ℝ) : ℂ) + (y : ℂ) * I) /
                (((1 - η : ℝ) : ℂ) + (y : ℂ) * I))‖ +
          ‖∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + (T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + (T : ℂ) * I) / ((t : ℂ) + (T : ℂ) * I))‖ +
          ‖∫ t in (1 - η)..b,
            dirichletSeriesDCont K S f c ((t : ℂ) + -(T : ℂ) * I) *
              ((x : ℂ) ^ ((t : ℂ) + -(T : ℂ) * I) / ((t : ℂ) + -(T : ℂ) * I))‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ (12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 4 +
            (2 * C_c) * (x ^ b / T) * (Real.log T) ^ 3 +
            (2 * C_c) * (x ^ b / T) * (Real.log T) ^ 3 := by
          gcongr
      _ = (12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 4 +
            (4 * C_c) * (x ^ b / T) * (Real.log T) ^ 3 := by ring
  calc (2 * Real.pi)⁻¹ * ‖I * _ + _ - _‖
      ≤ (2 * Real.pi)⁻¹ * ((12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 4 +
          (4 * C_c) * (x ^ b / T) * (Real.log T) ^ 3) := by gcongr
    _ = ((12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 4 +
          (4 * C_c) * (x ^ b / T) * (Real.log T) ^ 3) / (2 * Real.pi) := by
        ring

/-- **Intermediate contour shift across an exceptional real zero `β₁`**: on any rectangle
`[σ₀, b] × [-T, T]` enclosing `1` and `β₁` (`σ₀ < β₁ < 1 < b`) on which `dedekindZetaSC K S`
has no other zeros, the counterclockwise boundary integral of `D_{K,f,S}(u) x^u / u` equals
`2πi * (residueAtOne K S f c x + constExc c β₁ * x ^ β₁)`. -/
theorem contour_shift_rect_with_excZero (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ σ₀ b T x β₁ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ)
    (hx : 0 < x) (hσ₀_max : max (1 - δ) 0 < σ₀) (hσ₀_β : σ₀ < β₁)
    (hexc : excZero K = some β₁) (hb : 1 < b) (hT : 0 < T)
    (hne : ∀ u ∈ Complex.Rectangle ((σ₀ : ℂ) + (-T : ℂ) * I) ((b : ℂ) + (T : ℂ) * I),
      u ≠ 1 → u ≠ (β₁ : ℂ) → dedekindZetaSC K S u ≠ 0) :
    let z : ℂ := (σ₀ : ℂ) + (-T : ℂ) * I
    let w : ℂ := (b : ℂ) + (T : ℂ) * I
    (∫ t in z.re..w.re,
        dirichletSeriesDCont K S f c ((t : ℂ) + (z.im : ℂ) * I) *
          ((x : ℂ) ^ ((t : ℂ) + (z.im : ℂ) * I) / ((t : ℂ) + (z.im : ℂ) * I))) -
      (∫ t in z.re..w.re,
        dirichletSeriesDCont K S f c ((t : ℂ) + (w.im : ℂ) * I) *
          ((x : ℂ) ^ ((t : ℂ) + (w.im : ℂ) * I) / ((t : ℂ) + (w.im : ℂ) * I))) +
      I * (∫ y in z.im..w.im,
        dirichletSeriesDCont K S f c ((w.re : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((w.re : ℂ) + (y : ℂ) * I) / ((w.re : ℂ) + (y : ℂ) * I))) -
      I * (∫ y in z.im..w.im,
        dirichletSeriesDCont K S f c ((z.re : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((z.re : ℂ) + (y : ℂ) * I) / ((z.re : ℂ) + (y : ℂ) * I))) =
      2 * (Real.pi : ℂ) * I *
        (residueAtOne K S f c x + ((constExc c β₁ * x ^ β₁ : ℝ) : ℂ)) := by
  obtain ⟨hβ₁_half, hβ₁_lt, hζ_zero, hζ_deriv⟩ := (excZero_spec K).1 β₁ hexc
  have hβ₁_pos : 0 < β₁ := by linarith
  have hβ₁_max : max (1 - δ) 0 < β₁ := lt_trans hσ₀_max hσ₀_β
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  obtain ⟨L1, hL1⟩ := cor_residue_tendsto K S f hf_pos hf_lin hx
  obtain ⟨L2, hL2⟩ := tendsto_dirichletSeriesDCont_mul_cpow_div_sub_exc K S f hf_pos hf_lin
    hβ₁_max hβ₁_pos hβ₁_lt hζ_zero hζ_deriv hx
  let z : ℂ := (σ₀ : ℂ) + (-T : ℂ) * I
  let w : ℂ := (b : ℂ) + (T : ℂ) * I
  have hp1 : (1 : ℂ) ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z, w] <;> linarith
  have hpq_mem : (β₁ : ℂ) ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z, w] <;> linarith
  have hne_1β : (1 : ℂ) ≠ (β₁ : ℂ) := by exact_mod_cast hβ₁_lt.ne'
  refine integral_boundary_rect_eq_of_double_and_simple_pole hp1 hpq_mem hne_1β
    (fun u hu hu1 huβ ↦ ?_) hL1 hL2
  have hσ₀_le : z.re ≤ w.re := by simp [z, w]; linarith
  have hu_re : σ₀ ≤ u.re := by
    have h1 := hu.1
    rw [Set.uIcc_of_le hσ₀_le] at h1
    simpa [z] using h1.1
  have hu_max : max (1 - δ) 0 < u.re := lt_of_lt_of_le hσ₀_max hu_re
  have hu_pos : 0 < u.re := lt_of_le_of_lt (le_max_right _ _) hu_max
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_pos
  have hD := (analyticAt_dirichletSeriesDCont K S f hf_pos hf_lin hu_max hu1
    (hne u hu hu1 huβ)).differentiableAt
  have hker := (differentiableAt_id.const_cpow (Or.inl hx0)).div differentiableAt_id hu0
  exact hD.mul hker

/-! ### 2. Error-balancing helpers and Main Theorem (`thm:main`) -/

private lemma exists_pow_mul_exp_neg_le_one (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ U : ℝ, ∀ u : ℝ, U ≤ u → u ^ k * Real.exp (-α * u) ≤ 1 := by
  have htend_base := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have htend_comp := htend_base.comp (tendsto_id.const_mul_atTop hα)
  have htend : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-α * u)) atTop (𝓝 0) := by
    have hmul := htend_comp.mul_const ((α ^ k)⁻¹)
    rw [zero_mul] at hmul
    refine hmul.congr fun u ↦ ?_
    simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]
    have hαk : α ^ k ≠ 0 := pow_ne_zero k hα.ne'
    field_simp [hαk]
  obtain ⟨U, hU⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds one_pos))
  exact ⟨U, fun u hu ↦ mem_Iic.mp (hU u hu)⟩

private lemma abs_mul_log_sub_le {x x₀ : ℝ} (hx₀ : 3 ≤ x₀) (hdiff : |x - x₀| ≤ 1 / 2) :
    |x * Real.log x - x₀ * Real.log x₀| ≤ Real.log x / 2 + 1 := by
  have hx_ge : (5 / 2 : ℝ) ≤ x := by linarith [(abs_le.mp hdiff).1]
  have hx_pos : 0 < x := by linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hlog_diff : |Real.log x - Real.log x₀| ≤ 1 / x₀ := by
    rw [← Real.log_div hx_pos.ne' hx₀_pos.ne']
    have hupper : Real.log (x / x₀) ≤ (x - x₀) / x₀ := by
      calc Real.log (x / x₀) ≤ x / x₀ - 1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hx₀_pos)
        _ = (x - x₀) / x₀ := by field_simp [hx₀_pos.ne']
    have hlower : (x - x₀) / x ≤ Real.log (x / x₀) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx_pos hx₀_pos)
      rwa [inv_div, show 1 - x₀ / x = (x - x₀) / x by field_simp [hx_pos.ne']] at h1
    rw [abs_le]
    constructor
    · rcases le_total 0 (x - x₀) with hnn | hnp
      · have h0 : -(1 / x₀) ≤ (x - x₀) / x := by
          have : 0 ≤ (x - x₀) / x := div_nonneg hnn hx_pos.le
          linarith [show 0 < 1 / x₀ by positivity]
        exact h0.trans hlower
      · have hle : x₀ / 2 ≤ x := by linarith [(abs_le.mp hdiff).1]
        have hpos_neg : -(x - x₀) ≤ 1 / 2 := by linarith [(abs_le.mp hdiff).1]
        have h1 : -(x - x₀) / x ≤ -(x - x₀) / (x₀ / 2) :=
          div_le_div_of_nonneg_left (neg_nonneg.mpr hnp) (by positivity) hle
        have h2 : -(x - x₀) / (x₀ / 2) ≤ (1 / 2) / (x₀ / 2) :=
          div_le_div_of_nonneg_right hpos_neg (by positivity)
        have h3 : (1 / 2) / (x₀ / 2) = 1 / x₀ := by field_simp [hx₀_pos.ne']
        rw [neg_div] at h1
        exact le_trans (by linarith) hlower
    · calc Real.log (x / x₀) ≤ (x - x₀) / x₀ := hupper
        _ ≤ (1 / 2) / x₀ := div_le_div_of_nonneg_right (abs_le.mp hdiff).2 hx₀_pos.le
        _ ≤ 1 / x₀ := by gcongr; norm_num
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc |x * Real.log x - x₀ * Real.log x₀|
      = |(x - x₀) * Real.log x + x₀ * (Real.log x - Real.log x₀)| := by ring_nf
    _ ≤ |(x - x₀) * Real.log x| + |x₀ * (Real.log x - Real.log x₀)| := abs_add_le _ _
    _ = |x - x₀| * |Real.log x| + |x₀| * |Real.log x - Real.log x₀| := by
        rw [abs_mul, abs_mul]
    _ ≤ (1 / 2) * Real.log x + x₀ * (1 / x₀) := by
        rw [abs_of_nonneg hlogx_nn, abs_of_pos hx₀_pos]
        gcongr
    _ = Real.log x / 2 + 1 := by
        field_simp [hx₀_pos.ne']

private lemma abs_sqrt_log_sub_le {x x₀ : ℝ} (hx₀ : 3 ≤ x₀) (hdiff : |x - x₀| ≤ 1 / 2) :
    Real.sqrt (Real.log x) - Real.sqrt (Real.log x₀) ≤ 1 := by
  have hx_ge : (5 / 2 : ℝ) ≤ x := by linarith [(abs_le.mp hdiff).1]
  have hx_pos : 0 < x := by linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hlogx0_ge : 1 ≤ Real.log x₀ := by
    have he : Real.exp 1 ≤ x₀ :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans hx₀
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hsqrt_x0 : 1 ≤ Real.sqrt (Real.log x₀) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlogx0_ge
  have hlog_le : Real.log x - Real.log x₀ ≤ 1 := by
    rw [← Real.log_div hx_pos.ne' hx₀_pos.ne']
    calc Real.log (x / x₀) ≤ x / x₀ - 1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hx₀_pos)
      _ = (x - x₀) / x₀ := by field_simp [hx₀_pos.ne']
      _ ≤ (1 / 2) / 3 := by gcongr; exact (abs_le.mp hdiff).2
      _ ≤ 1 := by norm_num
  rcases le_total (Real.sqrt (Real.log x)) (Real.sqrt (Real.log x₀)) with hle | hlt
  · linarith
  · have hpos_sum : 0 < Real.sqrt (Real.log x) + Real.sqrt (Real.log x₀) := by positivity
    have hprod : (Real.sqrt (Real.log x) - Real.sqrt (Real.log x₀)) *
          (Real.sqrt (Real.log x) + Real.sqrt (Real.log x₀)) =
        Real.log x - Real.log x₀ := by
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hlogx0_nn : 0 ≤ Real.log x₀ := by linarith
      nlinarith [Real.mul_self_sqrt hlogx_nn, Real.mul_self_sqrt hlogx0_nn]
    have h1 : Real.sqrt (Real.log x) - Real.sqrt (Real.log x₀) ≤
        (Real.sqrt (Real.log x) - Real.sqrt (Real.log x₀)) *
          (Real.sqrt (Real.log x) + Real.sqrt (Real.log x₀)) :=
      le_mul_of_one_le_right (sub_nonneg.mpr hlt) (by linarith)
    linarith

/-- **Main Theorem (`thm:main`)**: under positivity and linear prime growth
`f(p) = c N(p) + O(N(p)^{1 - δ})`, there exists `c₁ > 0` such that
`S_{K,f,S}(x) = (1 / c) x log x + C_{K,f,S} x + O(x exp(-c₁ √(log x)))`. -/
theorem thm_main (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      (fun x : ℝ ↦
          summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x -
            (c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x))
        =O[atTop] (fun x : ℝ ↦ x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
  have hc : 0 < c := hf_lin.1
  have hδ : 0 < δ := hf_lin.2.1
  let δ' : ℝ := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  obtain ⟨a_c, Q_c, T_c, C_c, ha_c, hQc3, hTc4, hCc_pos, hshift⟩ :=
    contour_shift_rect_no_excZero K S f hf_pos hf_lin
  obtain ⟨C_P, hCP_pos, hperron⟩ := prop_perron_halfInt_contour K S f hf_pos hf_lin
  let c₁ : ℝ := min (a_c / 4) (min (1 / 4) (δ' / 4))
  have hc₁_pos : 0 < c₁ := by positivity
  obtain ⟨U₁, hU₁⟩ := exists_pow_mul_exp_neg_le_one 4 (div_pos ha_c (by norm_num : (0 : ℝ) < 4))
  obtain ⟨U₂, hU₂⟩ := exists_pow_mul_exp_neg_le_one 5 (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨U₃, hU₃⟩ := exists_pow_mul_exp_neg_le_one 4 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨U₄, hU₄⟩ := exists_pow_mul_exp_neg_le_one 2 (by norm_num : (0 : ℝ) < 1)
  let U₀ : ℝ := max 4 (max (Real.log T_c) (max (Real.log (2 * Q_c))
    (max (2 / δ' + 4) (max U₁ (max U₂ (max U₃ U₄))))))
  have hU₀_4 : 4 ≤ U₀ := le_max_left _ _
  let X₀ : ℝ := Real.exp (U₀ ^ 2) + 4
  let C_half : ℝ := C_P * 4 + (12 * C_c + 4 * C_c * Real.exp 1) / (2 * Real.pi)
  have hC_half_nn : 0 ≤ C_half := by positivity
  let C_fin : ℝ := C_half * (2 * Real.exp c₁) + c⁻¹ * (1 / 2 + 1) + |constC_KFS_real K S f c| / 2
  refine ⟨c₁, hc₁_pos, Asymptotics.IsBigO.of_bound C_fin ?_⟩
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  have hx4 : 4 ≤ x := by
    have : (0 : ℝ) < Real.exp (U₀ ^ 2) := Real.exp_pos _
    dsimp [X₀] at hx
    linarith only [hx, this]
  let N : ℕ := ⌊x⌋₊
  have hN_ge : Real.exp (U₀ ^ 2) + 3 ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    dsimp [X₀] at hx
    dsimp [N]
    linarith only [hx, hlt]
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) ≤ N := by linarith only [hN_ge, Real.exp_pos (U₀ ^ 2)]
    exact_mod_cast (by linarith only [this] : (3 : ℝ) ≤ (N : ℝ))
  let x₀ : ℝ := (N : ℝ) + 1 / 2
  have hx₀_ge3 : 3 ≤ x₀ := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    dsimp [x₀]
    linarith only [this]
  have hx₀_pos : 0 < x₀ := by linarith only [hx₀_ge3]
  have hx₀_ge_exp : Real.exp (U₀ ^ 2) ≤ x₀ := by
    dsimp [x₀]
    linarith only [hN_ge]
  have hlog_x₀_ge : U₀ ^ 2 ≤ Real.log x₀ := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx₀_ge_exp
  let u₀ : ℝ := Real.sqrt (Real.log x₀)
  have hu₀_ge : U₀ ≤ u₀ := by
    rw [← Real.sqrt_sq (by linarith only [hU₀_4] : 0 ≤ U₀)]
    exact Real.sqrt_le_sqrt hlog_x₀_ge
  have hu₀_sq : u₀ ^ 2 = Real.log x₀ := Real.sq_sqrt (Real.log_nonneg (by linarith only [hx₀_ge3]))
  have hu₀_4 : 4 ≤ u₀ := hU₀_4.trans hu₀_ge
  have hx₀_eq_exp : x₀ = Real.exp (u₀ ^ 2) := by
    rw [hu₀_sq, Real.exp_log hx₀_pos]
  let T : ℝ := Real.exp u₀
  have hT_ge_Tc : T_c ≤ T := by
    have h1 : Real.log T_c ≤ u₀ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hu₀_ge
    simpa [T, Real.exp_log (by linarith only [hTc4] : 0 < T_c)] using Real.exp_le_exp.mpr h1
  have hT_ge4 : 4 ≤ T := hTc4.trans hT_ge_Tc
  have hT_ge2 : 2 ≤ T := by linarith only [hT_ge4]
  have hT_le_x₀ : T ≤ x₀ := by
    rw [hx₀_eq_exp]
    exact Real.exp_le_exp.mpr (by nlinarith only [hu₀_4])
  have hlogT_eq : Real.log T = u₀ := Real.log_exp u₀
  have hperr := hperron hN3 hT_ge2 hT_le_x₀
  dsimp only at hperr
  obtain ⟨hb1, hb2, hperr_norm⟩ := hperr
  let b : ℝ := 1 + 1 / Real.log x₀
  have hsh := hshift (by linarith only [hx₀_ge3] : 1 ≤ x₀) hb1 hb2 hT_ge_Tc
  dsimp only at hsh
  obtain ⟨_, _, _, _, hsh_norm⟩ := hsh
  set η : ℝ := a_c / Real.log (Q_c * (T + 3))
  have hlogQT_le : Real.log (Q_c * (T + 3)) ≤ 2 * u₀ := by
    have hlog2Qc : Real.log (2 * Q_c) ≤ u₀ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hu₀_ge
    have h1 : Q_c * (T + 3) ≤ (2 * Q_c) * T := by nlinarith only [hQc3, hT_ge4]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', hlogT_eq] at h2
    linarith only [h2, hlog2Qc]
  have hη_ge : a_c / (2 * u₀) ≤ η := by
    dsimp [η]
    have hlogQT_pos : 0 < Real.log (Q_c * (T + 3)) :=
      Real.log_pos (by nlinarith only [hQc3, hT_ge4])
    exact div_le_div_of_nonneg_left ha_c.le hlogQT_pos hlogQT_le
  have hx₀_η : x₀ ^ (1 - η) ≤ x₀ * Real.exp (-(a_c / 2) * u₀) := by
    rw [Real.rpow_def_of_pos hx₀_pos, mul_sub, mul_one, Real.exp_sub, div_eq_mul_inv,
      ← Real.exp_neg, Real.exp_log hx₀_pos]
    gcongr
    have h1 : (a_c / 2) * u₀ ≤ η * Real.log x₀ := by
      calc (a_c / 2) * u₀ = (a_c / (2 * u₀)) * u₀ ^ 2 := by
            field_simp [(by linarith only [hu₀_4] : u₀ ≠ 0)]
        _ ≤ η * u₀ ^ 2 := mul_le_mul_of_nonneg_right hη_ge (sq_nonneg u₀)
        _ = η * Real.log x₀ := by rw [hu₀_sq]
    linarith only [h1]
  have hc₁_ac : c₁ ≤ a_c / 4 := min_le_left _ _
  have hc₁_14 : c₁ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₁_δ4 : c₁ ≤ δ' / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hterm_left : x₀ ^ (1 - η) * (Real.log T) ^ 4 ≤ x₀ * Real.exp (-c₁ * u₀) := by
    have hu_pos : u₀ ≥ U₁ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hu₀_ge
    have h1 : u₀ ^ 4 * Real.exp (-(a_c / 4) * u₀) ≤ 1 := hU₁ u₀ hu_pos
    have hexp_split : Real.exp (-(a_c / 2) * u₀) =
        Real.exp (-c₁ * u₀) * Real.exp (-(a_c / 2 - c₁) * u₀) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_le : Real.exp (-(a_c / 2 - c₁) * u₀) ≤ Real.exp (-(a_c / 4) * u₀) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hc₁_ac, hu₀_4]
    rw [hlogT_eq]
    calc x₀ ^ (1 - η) * u₀ ^ 4
        ≤ (x₀ * Real.exp (-(a_c / 2) * u₀)) * u₀ ^ 4 :=
          mul_le_mul_of_nonneg_right hx₀_η (pow_nonneg (by linarith only [hu₀_4]) 4)
      _ = x₀ * Real.exp (-c₁ * u₀) * (u₀ ^ 4 * Real.exp (-(a_c / 2 - c₁) * u₀)) := by
          rw [hexp_split]
          ring
      _ ≤ x₀ * Real.exp (-c₁ * u₀) * (u₀ ^ 4 * Real.exp (-(a_c / 4) * u₀)) := by gcongr
      _ ≤ x₀ * Real.exp (-c₁ * u₀) * 1 := by gcongr
      _ = x₀ * Real.exp (-c₁ * u₀) := mul_one _
  have hxb_eq : x₀ ^ b = Real.exp 1 * x₀ := by
    dsimp [b]
    rw [Real.rpow_add hx₀_pos, Real.rpow_one, Real.rpow_def_of_pos hx₀_pos,
      mul_one_div_cancel (by rw [← hu₀_sq]; positivity : Real.log x₀ ≠ 0), mul_comm]
  have hterm_xT5 : (x₀ / T) * (Real.log x₀) ^ 2 * Real.log T ≤ x₀ * Real.exp (-c₁ * u₀) := by
    have hu_pos : u₀ ≥ U₂ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hu₀_ge
    have h1 : u₀ ^ 5 * Real.exp (-(1 / 2 : ℝ) * u₀) ≤ 1 := hU₂ u₀ hu_pos
    have hT_inv : T⁻¹ = Real.exp (-u₀) := (Real.exp_neg u₀).symm
    have hexp_split : Real.exp (-u₀) = Real.exp (-c₁ * u₀) * Real.exp (-(1 - c₁) * u₀) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_le : Real.exp (-(1 - c₁) * u₀) ≤ Real.exp (-(1 / 2 : ℝ) * u₀) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hc₁_14, hu₀_4]
    rw [div_eq_mul_inv, hT_inv, ← hu₀_sq, hlogT_eq]
    calc (x₀ * Real.exp (-u₀)) * (u₀ ^ 2) ^ 2 * u₀
        = x₀ * Real.exp (-c₁ * u₀) * (u₀ ^ 5 * Real.exp (-(1 - c₁) * u₀)) := by
          rw [hexp_split]
          ring
      _ ≤ x₀ * Real.exp (-c₁ * u₀) * (u₀ ^ 5 * Real.exp (-(1 / 2 : ℝ) * u₀)) := by gcongr
      _ ≤ x₀ * Real.exp (-c₁ * u₀) * 1 := by gcongr
      _ = x₀ * Real.exp (-c₁ * u₀) := mul_one _
  have hterm_horiz : (x₀ ^ b / T) * (Real.log T) ^ 3 ≤ Real.exp 1 * (x₀ * Real.exp (-c₁ * u₀)) := by
    rw [hxb_eq, hlogT_eq]
    have hu3_5 : u₀ ^ 3 ≤ u₀ ^ 5 := pow_le_pow_right₀ (by linarith only [hu₀_4]) (by omega)
    have h1 : (x₀ / T) * u₀ ^ 3 ≤ (x₀ / T) * (Real.log x₀) ^ 2 * Real.log T := by
      rw [← hu₀_sq, hlogT_eq]
      calc (x₀ / T) * u₀ ^ 3 ≤ (x₀ / T) * u₀ ^ 5 := by gcongr
        _ = (x₀ / T) * (u₀ ^ 2) ^ 2 * u₀ := by ring
    calc (Real.exp 1 * x₀ / T) * u₀ ^ 3
        = Real.exp 1 * ((x₀ / T) * u₀ ^ 3) := by ring
      _ ≤ Real.exp 1 * ((x₀ / T) * (Real.log x₀) ^ 2 * Real.log T) := by gcongr
      _ ≤ Real.exp 1 * (x₀ * Real.exp (-c₁ * u₀)) := by gcongr
  have hterm_Tlog : T * Real.log x₀ ≤ x₀ * Real.exp (-c₁ * u₀) := by
    have hu_pos : u₀ ≥ U₄ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _))))))).trans hu₀_ge
    have h1 : u₀ ^ 2 * Real.exp (-u₀) ≤ 1 := by
      rw [show -u₀ = -1 * u₀ by ring]
      exact hU₄ u₀ hu_pos
    have hsub : u₀ ≤ u₀ ^ 2 - (1 + c₁) * u₀ := by nlinarith only [hu₀_4, hc₁_14]
    have hexp_eq : T = x₀ * Real.exp (-(u₀ ^ 2 - u₀)) := by
      dsimp [T]
      rw [hx₀_eq_exp, ← Real.exp_add]
      congr 1
      ring
    have hexp_split : Real.exp (-(u₀ ^ 2 - u₀)) =
        Real.exp (-c₁ * u₀) * Real.exp (-(u₀ ^ 2 - (1 + c₁) * u₀)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_le : Real.exp (-(u₀ ^ 2 - (1 + c₁) * u₀)) ≤ Real.exp (-u₀) :=
      Real.exp_le_exp.mpr (by linarith only [hsub])
    rw [hexp_eq, ← hu₀_sq]
    calc (x₀ * Real.exp (-(u₀ ^ 2 - u₀))) * u₀ ^ 2
        = x₀ * Real.exp (-c₁ * u₀) * (u₀ ^ 2 * Real.exp (-(u₀ ^ 2 - (1 + c₁) * u₀))) := by
          rw [hexp_split]
          ring
      _ ≤ x₀ * Real.exp (-c₁ * u₀) * (u₀ ^ 2 * Real.exp (-u₀)) := by gcongr
      _ ≤ x₀ * Real.exp (-c₁ * u₀) * 1 := by gcongr
      _ = x₀ * Real.exp (-c₁ * u₀) := mul_one _
  have hterm_delta : x₀ ^ (1 - δ') * T ^ δ' * Real.log x₀ ≤ x₀ * Real.exp (-c₁ * u₀) := by
    have hu_pos : u₀ ≥ U₄ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _))))))).trans hu₀_ge
    have hu_δ : 2 / δ' + 4 ≤ u₀ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))).trans hu₀_ge
    have h1 : u₀ ^ 2 * Real.exp (-u₀) ≤ 1 := by
      rw [show -u₀ = -1 * u₀ by ring]
      exact hU₄ u₀ hu_pos
    have hmul_δ : 2 + 4 * δ' ≤ δ' * u₀ := by
      have h := mul_le_mul_of_nonneg_left hu_δ hδ'0.le
      have h2 : δ' * (2 / δ' + 4) = 2 + 4 * δ' := by
        field_simp [hδ'0.ne']
      linarith only [h, h2]
    have hsub : u₀ ≤ δ' * u₀ ^ 2 - (δ' + c₁) * u₀ := by
      have hlin : 1 ≤ δ' * u₀ - (δ' + c₁) := by linarith only [hmul_δ, hc₁_δ4, hδ'0]
      nlinarith only [hlin, hu₀_4]
    have hrpow : x₀ ^ (1 - δ') * T ^ δ' = x₀ * Real.exp (-(δ' * u₀ ^ 2 - δ' * u₀)) := by
      rw [Real.rpow_def_of_pos hx₀_pos, ← hu₀_sq, Real.rpow_def_of_pos (Real.exp_pos _),
        hlogT_eq, ← Real.exp_add, hx₀_eq_exp, ← Real.exp_add]
      congr 1
      ring
    have hexp_split : Real.exp (-(δ' * u₀ ^ 2 - δ' * u₀)) =
        Real.exp (-c₁ * u₀) * Real.exp (-(δ' * u₀ ^ 2 - (δ' + c₁) * u₀)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_le : Real.exp (-(δ' * u₀ ^ 2 - (δ' + c₁) * u₀)) ≤ Real.exp (-u₀) :=
      Real.exp_le_exp.mpr (by linarith only [hsub])
    rw [hrpow, ← hu₀_sq]
    calc (x₀ * Real.exp (-(δ' * u₀ ^ 2 - δ' * u₀))) * u₀ ^ 2
        = x₀ * Real.exp (-c₁ * u₀) * (u₀ ^ 2 * Real.exp (-(δ' * u₀ ^ 2 - (δ' + c₁) * u₀))) := by
          rw [hexp_split]
          ring
      _ ≤ x₀ * Real.exp (-c₁ * u₀) * (u₀ ^ 2 * Real.exp (-u₀)) := by gcongr
      _ ≤ x₀ * Real.exp (-c₁ * u₀) * 1 := by gcongr
      _ = x₀ * Real.exp (-c₁ * u₀) := mul_one _
  have hterm_sqrt : Real.sqrt x₀ * (Real.log x₀) ^ 2 ≤ x₀ * Real.exp (-c₁ * u₀) := by
    have hu_pos : u₀ ≥ U₃ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _))))))).trans hu₀_ge
    have h1 : u₀ ^ 4 * Real.exp (-u₀) ≤ 1 := by
      rw [show -u₀ = -1 * u₀ by ring]
      exact hU₃ u₀ hu_pos
    have hsub : u₀ ≤ (1 / 2 : ℝ) * u₀ ^ 2 - c₁ * u₀ := by nlinarith only [hu₀_4, hc₁_14]
    have hsqrt_eq : Real.sqrt x₀ = x₀ * Real.exp (-((1 / 2 : ℝ) * u₀ ^ 2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx₀_pos, ← hu₀_sq, hx₀_eq_exp, ← Real.exp_add]
      congr 1
      ring
    have hexp_split : Real.exp (-((1 / 2 : ℝ) * u₀ ^ 2)) =
        Real.exp (-c₁ * u₀) * Real.exp (-((1 / 2 : ℝ) * u₀ ^ 2 - c₁ * u₀)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_le : Real.exp (-((1 / 2 : ℝ) * u₀ ^ 2 - c₁ * u₀)) ≤ Real.exp (-u₀) :=
      Real.exp_le_exp.mpr (by linarith only [hsub])
    rw [hsqrt_eq, ← hu₀_sq]
    calc (x₀ * Real.exp (-((1 / 2 : ℝ) * u₀ ^ 2))) * (u₀ ^ 2) ^ 2
        = x₀ * Real.exp (-c₁ * u₀) * (u₀ ^ 4 * Real.exp (-((1 / 2 : ℝ) * u₀ ^ 2 - c₁ * u₀))) := by
          rw [hexp_split]
          ring
      _ ≤ x₀ * Real.exp (-c₁ * u₀) * (u₀ ^ 4 * Real.exp (-u₀)) := by gcongr
      _ ≤ x₀ * Real.exp (-c₁ * u₀) * 1 := by gcongr
      _ = x₀ * Real.exp (-c₁ * u₀) := mul_one _
  have hhalf_norm : ‖(summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x₀ : ℂ) -
        residueAtOne K S f c x₀‖ ≤
      C_half * (x₀ * Real.exp (-c₁ * u₀)) := by
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x₀ : ℂ)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (-T)..T,
          dirichletSeriesDCont K S f c ((b : ℂ) + (y : ℂ) * I) *
            ((x₀ : ℂ) ^ ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))))
      (residueAtOne K S f c x₀)
    have hperr' : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (-T)..T,
            dirichletSeriesDCont K S f c ((b : ℂ) + (y : ℂ) * I) *
              ((x₀ : ℂ) ^ ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))) -
          (summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x₀ : ℂ)‖ ≤
        C_P * (4 * (x₀ * Real.exp (-c₁ * u₀))) := by
      refine hperr_norm.trans (mul_le_mul_of_nonneg_left ?_ hCP_pos.le)
      change (x₀ / T) * (Real.log x₀) ^ 2 * Real.log T + T * Real.log x₀ +
        x₀ ^ (1 - δ') * T ^ δ' * Real.log x₀ + Real.sqrt x₀ * (Real.log x₀) ^ 2 ≤
          4 * (x₀ * Real.exp (-c₁ * u₀))
      linarith only [hterm_xT5, hterm_Tlog, hterm_delta, hterm_sqrt]
    rw [norm_sub_rev] at hperr'
    have hsh' : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (-T)..T,
            dirichletSeriesDCont K S f c ((b : ℂ) + (y : ℂ) * I) *
              ((x₀ : ℂ) ^ ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))) -
          residueAtOne K S f c x₀‖ ≤
        ((12 * C_c + 4 * C_c * Real.exp 1) / (2 * Real.pi)) * (x₀ * Real.exp (-c₁ * u₀)) := by
      refine hsh_norm.trans ?_
      have h1 : (12 * C_c) * x₀ ^ (1 - η) * (Real.log T) ^ 4 +
            (4 * C_c) * (x₀ ^ b / T) * (Real.log T) ^ 3 ≤
          (12 * C_c + 4 * C_c * Real.exp 1) * (x₀ * Real.exp (-c₁ * u₀)) := by
        calc (12 * C_c) * x₀ ^ (1 - η) * (Real.log T) ^ 4 +
              (4 * C_c) * (x₀ ^ b / T) * (Real.log T) ^ 3
            = (12 * C_c) * (x₀ ^ (1 - η) * (Real.log T) ^ 4) +
                (4 * C_c) * ((x₀ ^ b / T) * (Real.log T) ^ 3) := by ring
          _ ≤ (12 * C_c) * (x₀ * Real.exp (-c₁ * u₀)) +
                (4 * C_c) * (Real.exp 1 * (x₀ * Real.exp (-c₁ * u₀))) := by gcongr
          _ = (12 * C_c + 4 * C_c * Real.exp 1) * (x₀ * Real.exp (-c₁ * u₀)) := by ring
      calc ((12 * C_c) * x₀ ^ (1 - η) * (Real.log T) ^ 4 +
              (4 * C_c) * (x₀ ^ b / T) * (Real.log T) ^ 3) / (2 * Real.pi)
          ≤ ((12 * C_c + 4 * C_c * Real.exp 1) * (x₀ * Real.exp (-c₁ * u₀))) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.pi)
        _ = ((12 * C_c + 4 * C_c * Real.exp 1) / (2 * Real.pi)) * (x₀ * Real.exp (-c₁ * u₀)) := by
            ring
    calc ‖(summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x₀ : ℂ) -
            residueAtOne K S f c x₀‖
        ≤ C_P * (4 * (x₀ * Real.exp (-c₁ * u₀))) +
            ((12 * C_c + 4 * C_c * Real.exp 1) / (2 * Real.pi)) * (x₀ * Real.exp (-c₁ * u₀)) := by
          linarith only [htri, hperr', hsh']
      _ = C_half * (x₀ * Real.exp (-c₁ * u₀)) := by dsimp [C_half]; ring
  have hS_eq : summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x =
      summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x₀ := by
    rw [summatoryS_def, summatoryS_def]
    have hfl_eq : ⌊x₀⌋₊ = N := by
      dsimp [x₀]
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by linarith only, by linarith only⟩
    rw [hfl_eq]
  have hhalf_real : |summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x₀ -
        (c⁻¹ * x₀ * Real.log x₀ + constC_KFS_real K S f c * x₀)| ≤
      C_half * (x₀ * Real.exp (-c₁ * u₀)) := by
    rw [← residueAtOne_real_def, ← ofReal_residueAtOne_real] at *
    simpa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hhalf_norm
  have hdiff_half : |x - x₀| ≤ 1 / 2 := by
    have h1 : (N : ℝ) ≤ x := Nat.floor_le (by linarith only [hx4])
    have h2 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [abs_le]
    dsimp [x₀]
    constructor <;> linarith only [h1, h2]
  have hres_diff : |(c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x) -
        (c⁻¹ * x₀ * Real.log x₀ + constC_KFS_real K S f c * x₀)| ≤
      c⁻¹ * (Real.log x / 2 + 1) + |constC_KFS_real K S f c| / 2 := by
    have h1 := abs_mul_log_sub_le hx₀_ge3 hdiff_half
    have h2 : |constC_KFS_real K S f c * (x - x₀)| ≤ |constC_KFS_real K S f c| / 2 := by
      rw [abs_mul]
      calc |constC_KFS_real K S f c| * |x - x₀| ≤ |constC_KFS_real K S f c| * (1 / 2) :=
            mul_le_mul_of_nonneg_left hdiff_half (abs_nonneg _)
        _ = |constC_KFS_real K S f c| / 2 := by ring
    calc |(c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x) -
          (c⁻¹ * x₀ * Real.log x₀ + constC_KFS_real K S f c * x₀)|
        = |c⁻¹ * (x * Real.log x - x₀ * Real.log x₀) +
            constC_KFS_real K S f c * (x - x₀)| := by ring_nf
      _ ≤ |c⁻¹ * (x * Real.log x - x₀ * Real.log x₀)| +
            |constC_KFS_real K S f c * (x - x₀)| := abs_add_le _ _
      _ = c⁻¹ * |x * Real.log x - x₀ * Real.log x₀| +
            |constC_KFS_real K S f c * (x - x₀)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hc)]
      _ ≤ c⁻¹ * (Real.log x / 2 + 1) + |constC_KFS_real K S f c| / 2 := add_le_add
          (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)) h2
  have hu_ge_U₀ : U₀ ≤ Real.sqrt (Real.log x) := by
    have hx_exp : Real.exp (U₀ ^ 2) ≤ x := by dsimp [X₀] at hx; linarith only [hx]
    have hlogx : U₀ ^ 2 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
    rw [← Real.sqrt_sq (by linarith only [hU₀_4] : 0 ≤ U₀)]
    exact Real.sqrt_le_sqrt hlogx
  let u : ℝ := Real.sqrt (Real.log x)
  have hu_sq : u ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg (by linarith only [hx4]))
  have hx_eq_exp : x = Real.exp (u ^ 2) := by
    rw [hu_sq, Real.exp_log (by linarith only [hx4])]
  have hcomp_exp : x₀ * Real.exp (-c₁ * u₀) ≤ (2 * Real.exp c₁) * (x * Real.exp (-c₁ * u)) := by
    have hx₀_2x : x₀ ≤ 2 * x := by
      dsimp [x₀]
      have : (N : ℝ) ≤ x := Nat.floor_le (by linarith only [hx4])
      linarith only [this, hx4]
    have hsub_u : u - u₀ ≤ 1 := abs_sqrt_log_sub_le hx₀_ge3 hdiff_half
    have hexp_u : Real.exp (-c₁ * u₀) ≤ Real.exp c₁ * Real.exp (-c₁ * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hsub_u, hc₁_pos]
    calc x₀ * Real.exp (-c₁ * u₀) ≤ (2 * x) * (Real.exp c₁ * Real.exp (-c₁ * u)) := by
          gcongr
      _ = (2 * Real.exp c₁) * (x * Real.exp (-c₁ * u)) := by ring
  have hlogx_bd : Real.log x ≤ x * Real.exp (-c₁ * u) := by
    have hu_pos : u ≥ U₄ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _))))))).trans hu_ge_U₀
    have hu4 : 4 ≤ u := hU₀_4.trans hu_ge_U₀
    have h1 : u ^ 2 * Real.exp (-u) ≤ 1 := by
      rw [show -u = -1 * u by ring]
      exact hU₄ u hu_pos
    have hsub : u ≤ u ^ 2 - c₁ * u := by nlinarith only [hu4, hc₁_14]
    have hexp_le : Real.exp (-(u ^ 2 - c₁ * u)) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (by linarith only [hsub])
    have hprod_one : Real.exp (u ^ 2) * Real.exp (-c₁ * u) * Real.exp (-(u ^ 2 - c₁ * u)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add,
        show u ^ 2 + -c₁ * u + -(u ^ 2 - c₁ * u) = 0 by ring, Real.exp_zero]
    calc Real.log x = u ^ 2 := hu_sq.symm
      _ = (Real.exp (u ^ 2) * Real.exp (-c₁ * u)) * (u ^ 2 * Real.exp (-(u ^ 2 - c₁ * u))) := by
          rw [show (Real.exp (u ^ 2) * Real.exp (-c₁ * u)) *
                (u ^ 2 * Real.exp (-(u ^ 2 - c₁ * u))) =
              u ^ 2 * (Real.exp (u ^ 2) * Real.exp (-c₁ * u) *
                Real.exp (-(u ^ 2 - c₁ * u))) by ring, hprod_one, mul_one]
      _ ≤ (x * Real.exp (-c₁ * u)) * (u ^ 2 * Real.exp (-u)) := by
          rw [← hx_eq_exp]
          gcongr
      _ ≤ (x * Real.exp (-c₁ * u)) * 1 := by gcongr
      _ = x * Real.exp (-c₁ * u) := mul_one _
  have hone_bd : 1 ≤ x * Real.exp (-c₁ * u) := by
    have hu4 : 4 ≤ u := hU₀_4.trans hu_ge_U₀
    have h1 : (1 : ℝ) ≤ Real.log x := by rw [← hu_sq]; nlinarith only [hu4]
    exact h1.trans hlogx_bd
  have hxe_nn : 0 ≤ x * Real.exp (-c₁ * u) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hxe_nn, hS_eq]
  calc |summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x₀ -
        (c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x)|
      ≤ |summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x₀ -
          (c⁻¹ * x₀ * Real.log x₀ + constC_KFS_real K S f c * x₀)| +
        |(c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x) -
          (c⁻¹ * x₀ * Real.log x₀ + constC_KFS_real K S f c * x₀)| := by
        rw [abs_sub_comm (c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x)]
        have := abs_sub_le
          (summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x₀)
          (c⁻¹ * x₀ * Real.log x₀ + constC_KFS_real K S f c * x₀)
          (c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x)
        simpa [abs_sub_comm] using this
    _ ≤ C_half * (x₀ * Real.exp (-c₁ * u₀)) +
          (c⁻¹ * (Real.log x / 2 + 1) + |constC_KFS_real K S f c| / 2) :=
        add_le_add hhalf_real hres_diff
    _ ≤ C_half * ((2 * Real.exp c₁) * (x * Real.exp (-c₁ * u))) +
          (c⁻¹ * ((x * Real.exp (-c₁ * u)) / 2 + x * Real.exp (-c₁ * u)) +
            (|constC_KFS_real K S f c| / 2) * (x * Real.exp (-c₁ * u))) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hone_bd
    _ = C_fin * (x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
        dsimp [C_fin, u]
        ring

/-- **Main Theorem with explicit exceptional-zero term (`thm:main`, Section 1 lines 222–225
and Section 5 lines 507–509)**:
explicitly displays the secondary exceptional real zero term `Option.elim (excZero K) 0
(fun β₁ ↦ constExc c β₁ * x ^ β₁)` alongside `(1 / c) x log x + C_{K,f,S} x`, with
`constExc c β₁ > 0` and `O(x exp(-c₁ √(log x)))` remainder. -/
theorem thm_main_with_excZero (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      (∀ β₁ : ℝ, excZero K = some β₁ → 0 < constExc c β₁ ∧ 1 / 2 < β₁ ∧ β₁ < 1) ∧
      (fun x : ℝ ↦
          summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x -
            (c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x +
              (excZero K).elim 0 fun β₁ ↦ constExc c β₁ * x ^ β₁))
        =O[atTop] (fun x : ℝ ↦ x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
  obtain ⟨c₁, hc₁_pos, hmain⟩ := thm_main K S f hf_pos hf_lin
  have hexc_prop : ∀ β₁ : ℝ, excZero K = some β₁ → 0 < constExc c β₁ ∧ 1 / 2 < β₁ ∧ β₁ < 1 := by
    intro β₁ hβ₁
    obtain ⟨hhalf, hlt, _, _⟩ := (excZero_spec K).1 β₁ hβ₁
    exact ⟨constExc_pos hf_lin.1 (by linarith) hlt, hhalf, hlt⟩
  have hexc_bigO :
      (fun x : ℝ ↦ ((excZero K).elim 0 fun β₁ ↦ constExc c β₁ * x ^ β₁))
        =O[atTop] (fun x : ℝ ↦ x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
    cases hexc : excZero K with
    | none =>
      simp only [Option.elim_none]
      exact Asymptotics.isBigO_zero _ _
    | some β₁ =>
      obtain ⟨_, hhalf, hlt⟩ := hexc_prop β₁ hexc
      have h1β : 0 < 1 - β₁ := sub_pos.mpr hlt
      let U_e : ℝ := max 1 (c₁ / (1 - β₁))
      let X_e : ℝ := Real.exp (U_e ^ 2) + 2
      refine Asymptotics.IsBigO.of_bound |constExc c β₁| ?_
      filter_upwards [Filter.eventually_ge_atTop X_e] with x hx
      have hx2 : 2 ≤ x := by
        have : 0 < Real.exp (U_e ^ 2) := Real.exp_pos _
        dsimp [X_e] at hx
        linarith
      have hx_pos : 0 < x := by linarith
      have hx_exp : Real.exp (U_e ^ 2) ≤ x := by
        dsimp [X_e] at hx
        linarith
      have hlogx : U_e ^ 2 ≤ Real.log x := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
      let u : ℝ := Real.sqrt (Real.log x)
      have hu_ge : U_e ≤ u := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ U_e)]
        exact Real.sqrt_le_sqrt hlogx
      have hu_sq : u ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg (by linarith))
      have hx_eq_exp : x = Real.exp (u ^ 2) := by
        rw [hu_sq, Real.exp_log hx_pos]
      have hc₁_le : c₁ * u ≤ (1 - β₁) * u ^ 2 := by
        have hu1 : c₁ / (1 - β₁) ≤ u := (le_max_right _ _).trans hu_ge
        have h1 : c₁ ≤ u * (1 - β₁) := (div_le_iff₀ h1β).mp hu1
        nlinarith [le_trans (le_max_left 1 (c₁ / (1 - β₁))) hu_ge]
      have hxβ_le : x ^ β₁ ≤ x * Real.exp (-c₁ * u) := by
        rw [Real.rpow_def_of_pos hx_pos, ← hu_sq, hx_eq_exp, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      simp only [Option.elim_some, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos β₁),
        abs_of_nonneg (mul_nonneg hx_pos.le (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left hxβ_le (abs_nonneg _)
  refine ⟨c₁, hc₁_pos, hexc_prop, ?_⟩
  refine (hmain.sub hexc_bigO).congr_left fun x ↦ ?_
  ring

/-- Natural-number ideal-norm version of `thm:main`:
`log N(n!_{K,f}) = (1 / c) n log n + C_{K,f,S} n + O(n exp(-c₁ √(log n)))`. -/
theorem thm_main_absNorm_natCast (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      (fun n : ℕ ↦
          Real.log (Ideal.absNorm (legendreFactorialIdeal K (S : Set _) f hf_pos
            hf_lin.hasFiniteSublevel n)) -
            (c⁻¹ * (n : ℝ) * Real.log n + constC_KFS_real K S f c * n))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log n))) := by
  obtain ⟨c₁, hc₁_pos, hmain⟩ := thm_main K S f hf_pos hf_lin
  refine ⟨c₁, hc₁_pos, ?_⟩
  have hcomp := hmain.comp_tendsto tendsto_natCast_atTop_atTop
  refine hcomp.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  simp only [Function.comp_apply, summatoryS_natCast_eq_log_absNorm]

/-- Over `K = ℚ`, `S = ∅`, and `f(p) = N(p)` (`c = 1`), `thm:main` specializes to Stirling's
asymptotic `log (n!) = n log n - n + O(n exp(-c₁ √(log n)))` with zero exceptional-zero term. -/
theorem thm_main_rat_stirling :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      (fun n : ℕ ↦ Real.log (Nat.factorial n) - ((n : ℝ) * Real.log n - n))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log n))) := by
  have hf_pos : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      p ∉ ((∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) : Set _) →
      1 ≤ Ideal.absNorm p.asIdeal := fun p _ ↦ le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p)
  have hf_lin : HasLinearPrimeGrowth ℚ (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (fun p ↦ Ideal.absNorm p.asIdeal) 1 1 := by
    simpa using hasLinearPrimeGrowth_rat_absNorm
  obtain ⟨c₁, hc₁_pos, hmain⟩ := thm_main_absNorm_natCast ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal)
    hf_pos hf_lin
  refine ⟨c₁, hc₁_pos, ?_⟩
  refine hmain.congr_left fun n ↦ ?_
  have hC : constC_KFS_real ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal) 1 = -1 :=
    constC_KFS_real_rat_absNorm
  have haux : ∀ (T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (hp : ∀ p, p ∉ T → 1 ≤ Ideal.absNorm p.asIdeal)
      (hs : HasFiniteSublevel ℚ T (fun p ↦ Ideal.absNorm p.asIdeal)),
      T = ∅ → Ideal.absNorm (legendreFactorialIdeal ℚ T
        (fun p ↦ Ideal.absNorm p.asIdeal) hp hs n) = Nat.factorial n := by
    rintro _ hp hs rfl
    exact absNorm_legendreFactorialIdeal_rat hp hs n
  have habs : Ideal.absNorm (legendreFactorialIdeal ℚ
      ((∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) : Set _)
      (fun p ↦ Ideal.absNorm p.asIdeal) hf_pos hf_lin.hasFiniteSublevel n) =
      Nat.factorial n :=
    haux _ hf_pos hf_lin.hasFiniteSublevel Finset.coe_empty
  rw [habs, hC]
  ring

end Papers.arxiv_2603_13720

end
