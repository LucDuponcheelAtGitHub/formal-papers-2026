module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14812.HybridCoordinates

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Hybrid Coordinates on the Half-Open Azimuthal Domain `[0, 2π)`

This module complements `Papers.arxiv_2604_14812.HybridCoordinates` by establishing the
`φ ∈ [0, 2π)` azimuthal parameter domain from Appendix D (`TDLPT-revised_v2.tex`, line 1342)
alongside the `(-π, π)` slit-domain diffeomorphism:

* `Papers.arxiv_2604_14812.hybridHalfOpenDomain`,
  `Papers.arxiv_2604_14812.cartOffAxisDomain`,
  `Papers.arxiv_2604_14812.cartToHybridHalfOpen`: the `[0, 2π)` hybrid domain
  `0 < r`, `|z| < r`, `0 ≤ φ < 2π` and its explicit inverse onto the off-axis region
  `{x | |x 2| < ‖x‖}` (whose complement is the `z`-axis).
* `Papers.arxiv_2604_14812.hybridToCartVec_bijOn_halfOpen`: exact bijection between
  `hybridHalfOpenDomain` and `cartOffAxisDomain`.
* `Papers.arxiv_2604_14812.integral_euclidean3_eq_hybrid_Ico` and
  `Papers.arxiv_2604_14812.integral_euclidean3_eq_hybrid_Ioo_zero_two_pi`:
  3D change-of-variables volume integrals over `φ ∈ [0, 2π)` and `φ ∈ (0, 2π)`.
-/

public section

namespace Papers.arxiv_2604_14812

open MeasureTheory

section HalfOpenAzimuthalDomain

/-- Hybrid coordinate domain with half-open azimuthal interval `0 ≤ φ < 2π`, matching
`TDLPT-revised_v2.tex`, Appendix D, line 1342 (`r > 0`, `|z| < r`, `φ ∈ [0, 2π)`). -/
def hybridHalfOpenDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 < p 0 ∧ |p 2| < p 0 ∧ 0 ≤ p 1 ∧ p 1 < 2 * Real.pi}

theorem hybridHalfOpenDomain_def :
    hybridHalfOpenDomain =
      {p : EuclideanSpace ℝ (Fin 3) | 0 < p 0 ∧ |p 2| < p 0 ∧ 0 ≤ p 1 ∧ p 1 < 2 * Real.pi} :=
  (rfl)

theorem hybridHalfOpenDomain_subset_smooth : hybridHalfOpenDomain ⊆ hybridSmoothDomain := by
  rw [hybridHalfOpenDomain_def, hybridSmoothDomain_def]
  exact fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- Open off-axis Cartesian domain `{x : ℝ³ | |x 2| < ‖x‖}` (equivalently `0 < x 0 ^ 2 + x 1 ^ 2`,
omitting only the `z`-axis). -/
def cartOffAxisDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | |x 2| < ‖x‖}

theorem cartOffAxisDomain_def :
    cartOffAxisDomain = {x : EuclideanSpace ℝ (Fin 3) | |x 2| < ‖x‖} :=
  (rfl)

/-- Half-open azimuthal inverse mapping `cartOffAxisDomain` into `hybridHalfOpenDomain`. -/
noncomputable def cartToHybridHalfOpen (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let θ := Complex.arg ⟨x 0, x 1⟩
  let φ := if 0 ≤ θ then θ else θ + 2 * Real.pi
  ‖x‖ • stdBasis 0 + φ • stdBasis 1 + x 2 • stdBasis 2

theorem cartToHybridHalfOpen_def (x : EuclideanSpace ℝ (Fin 3)) :
    cartToHybridHalfOpen x =
      let θ := Complex.arg ⟨x 0, x 1⟩
      let φ := if 0 ≤ θ then θ else θ + 2 * Real.pi
      ‖x‖ • stdBasis 0 + φ • stdBasis 1 + x 2 • stdBasis 2 :=
  (rfl)

@[simp]
theorem cartToHybridHalfOpen_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    cartToHybridHalfOpen x 0 = ‖x‖ := by
  dsimp only [cartToHybridHalfOpen]
  split_ifs <;> simp

@[simp]
theorem cartToHybridHalfOpen_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    cartToHybridHalfOpen x 1 =
      if 0 ≤ Complex.arg ⟨x 0, x 1⟩ then Complex.arg ⟨x 0, x 1⟩
      else Complex.arg ⟨x 0, x 1⟩ + 2 * Real.pi := by
  dsimp only [cartToHybridHalfOpen]
  split_ifs <;> simp [*]

@[simp]
theorem cartToHybridHalfOpen_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    cartToHybridHalfOpen x 2 = x 2 := by
  dsimp only [cartToHybridHalfOpen]
  split_ifs <;> simp

private lemma norm_sq_euclidean3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma xy_ne_zero_of_mem_cartOffAxis {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cartOffAxisDomain) : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
  intro h0
  have hx0 : x 0 = 0 := congrArg Complex.re h0
  have hx1 : x 1 = 0 := congrArg Complex.im h0
  have hnorm : ‖x‖ = |x 2| := by
    have hsq : ‖x‖ ^ 2 = |x 2| ^ 2 := by
      rw [norm_sq_euclidean3, hx0, hx1, sq_abs]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  exact absurd hx (by rw [cartOffAxisDomain_def, Set.mem_ofPred_eq, hnorm]; exact lt_irrefl _)

/-- `cartToHybridHalfOpen` maps `cartOffAxisDomain` into `hybridHalfOpenDomain`. -/
theorem cartToHybridHalfOpen_mem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cartOffAxisDomain) :
    cartToHybridHalfOpen x ∈ hybridHalfOpenDomain := by
  rw [cartOffAxisDomain_def, Set.mem_ofPred_eq] at hx
  rw [hybridHalfOpenDomain_def, Set.mem_ofPred_eq]
  refine ⟨by simpa using (abs_nonneg (x 2)).trans_lt hx, by simpa using hx, ?_, ?_⟩
  · simp only [cartToHybridHalfOpen_apply_one]
    split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg (⟨x 0, x 1⟩ : ℂ)]
  · simp only [cartToHybridHalfOpen_apply_one]
    split_ifs with h
    · linarith [Complex.arg_le_pi (⟨x 0, x 1⟩ : ℂ), Real.pi_pos]
    · linarith [not_le.mp h]

/-- `hybridToCartVec` maps `hybridHalfOpenDomain` into `cartOffAxisDomain`. -/
theorem hybridToCartVec_mem_cartOffAxis {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ hybridHalfOpenDomain) :
    hybridToCartVec p ∈ cartOffAxisDomain := by
  rw [cartOffAxisDomain_def, Set.mem_ofPred_eq, hybridToCartVec_def, hybridToCart_apply_two,
    norm_hybridToCart hp.2.1.le]
  exact hp.2.1

/-- Right inverse: `hybridToCartVec (cartToHybridHalfOpen x) = x` on `cartOffAxisDomain`. -/
theorem hybridToCartVec_cartToHybridHalfOpen {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cartOffAxisDomain) :
    hybridToCartVec (cartToHybridHalfOpen x) = x := by
  have hxy : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := xy_ne_zero_of_mem_cartOffAxis hx
  have hnorm_xy : ‖(⟨x 0, x 1⟩ : ℂ)‖ = Real.sqrt (‖x‖ ^ 2 - x 2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    linarith [norm_sq_euclidean3 x]
  have hnorm_pos : 0 < ‖(⟨x 0, x 1⟩ : ℂ)‖ := norm_pos_iff.mpr hxy
  have hcos_arg : Real.cos (Complex.arg ⟨x 0, x 1⟩) = x 0 / Real.sqrt (‖x‖ ^ 2 - x 2 ^ 2) := by
    rw [← hnorm_xy]; exact Complex.cos_arg hxy
  have hsin_arg : Real.sin (Complex.arg ⟨x 0, x 1⟩) = x 1 / Real.sqrt (‖x‖ ^ 2 - x 2 ^ 2) := by
    rw [← hnorm_xy]; exact Complex.sin_arg ⟨x 0, x 1⟩
  have hcos : Real.cos (cartToHybridHalfOpen x 1) = x 0 / Real.sqrt (‖x‖ ^ 2 - x 2 ^ 2) := by
    rw [cartToHybridHalfOpen_apply_one]
    split_ifs
    · exact hcos_arg
    · rw [Real.cos_add_two_pi]; exact hcos_arg
  have hsin : Real.sin (cartToHybridHalfOpen x 1) = x 1 / Real.sqrt (‖x‖ ^ 2 - x 2 ^ 2) := by
    rw [cartToHybridHalfOpen_apply_one]
    split_ifs
    · exact hsin_arg
    · rw [Real.sin_add_two_pi]; exact hsin_arg
  have hsqrt_ne : Real.sqrt (‖x‖ ^ 2 - x 2 ^ 2) ≠ 0 := hnorm_xy ▸ hnorm_pos.ne'
  ext i
  fin_cases i
  · change hybridToCartVec (cartToHybridHalfOpen x) 0 = x 0
    rw [hybridToCartVec_apply_zero, cartToHybridHalfOpen_apply_zero,
      cartToHybridHalfOpen_apply_two, hcos]
    exact mul_div_cancel₀ (x 0) hsqrt_ne
  · change hybridToCartVec (cartToHybridHalfOpen x) 1 = x 1
    rw [hybridToCartVec_apply_one, cartToHybridHalfOpen_apply_zero,
      cartToHybridHalfOpen_apply_two, hsin]
    exact mul_div_cancel₀ (x 1) hsqrt_ne
  · simp

/-- `hybridToCartVec` is injective on `hybridHalfOpenDomain`. -/
theorem hybridToCartVec_injOn_halfOpen :
    Set.InjOn hybridToCartVec hybridHalfOpenDomain := by
  intro p hp q hq hpq
  have hr : p 0 = q 0 := by
    have h1 := congrArg norm hpq
    rw [hybridToCartVec_def, hybridToCartVec_def, norm_hybridToCart hp.2.1.le,
      norm_hybridToCart hq.2.1.le] at h1
    exact h1
  have hz : p 2 = q 2 := by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hpq
    simpa [hybridToCartVec_apply_two] using h2
  have hρ : 0 < Real.sqrt (p 0 ^ 2 - p 2 ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    nlinarith [abs_lt.mp hp.2.1]
  have hcos : Real.cos (p 1) = Real.cos (q 1) := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hpq
    simp only [hybridToCartVec_apply_zero, hr, hz] at h0
    exact mul_left_cancel₀ hρ.ne' (by simpa only [hr, hz] using h0)
  have hsin : Real.sin (p 1) = Real.sin (q 1) := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hpq
    simp only [hybridToCartVec_apply_one, hr, hz] at h1
    exact mul_left_cancel₀ hρ.ne' (by simpa only [hr, hz] using h1)
  have hexp : Complex.exp ((p 1 : ℂ) * Complex.I) = Complex.exp ((q 1 : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hdiff_re : p 1 - q 1 = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    have hl : ((p 1 : ℂ) * Complex.I).im = p 1 := by simp
    have h2pi : ((2 * (Real.pi : ℂ) : ℂ)).re = 2 * Real.pi := by norm_cast
    have hr' : ((q 1 : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
        q 1 + (k : ℝ) * (2 * Real.pi) := by
      simp [Complex.mul_im, h2pi]
    rw [hl, hr'] at him
    linarith
  have hk0 : k = 0 := by
    have hlt : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) ∧
        (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      rw [← hdiff_re]
      exact ⟨by linarith [hp.2.2.1, hq.2.2.2], by linarith [hp.2.2.2, hq.2.2.1]⟩
    have hpi : 0 < 2 * Real.pi := by positivity
    have hk_lt : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := ⟨by nlinarith, by nlinarith⟩
    have hk_int : (-1 : ℤ) < k ∧ k < 1 :=
      ⟨by exact_mod_cast hk_lt.1, by exact_mod_cast hk_lt.2⟩
    omega
  have hφ : p 1 = q 1 := by rw [hk0, Int.cast_zero, zero_mul] at hdiff_re; linarith
  ext i
  fin_cases i
  · exact hr
  · exact hφ
  · exact hz

/-- Bijection `hybridToCartVec` from `hybridHalfOpenDomain` (`φ ∈ [0, 2π)`) onto
`cartOffAxisDomain`. -/
theorem hybridToCartVec_bijOn_halfOpen :
    Set.BijOn hybridToCartVec hybridHalfOpenDomain cartOffAxisDomain :=
  ⟨fun _ hp ↦ hybridToCartVec_mem_cartOffAxis hp, hybridToCartVec_injOn_halfOpen,
    fun x hx ↦ ⟨cartToHybridHalfOpen x, cartToHybridHalfOpen_mem hx,
      hybridToCartVec_cartToHybridHalfOpen hx⟩⟩

/-- 3D Euclidean integral in hybrid coordinates on the half-open azimuthal interval `φ ∈ [0, 2π)`
(`TDLPT-revised_v2.tex`, Appendix D, lines 1342 and 1413). -/
theorem integral_euclidean3_eq_hybrid_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EuclideanSpace ℝ (Fin 3) → E} (hF : Integrable F) :
    ∫ x : EuclideanSpace ℝ (Fin 3), F x =
      ∫ r in Set.Ioi (0 : ℝ), ∫ φ in Set.Ico (0 : ℝ) (2 * Real.pi),
        ∫ z in Set.Ioo (-r) r, r • F (hybridToCart r φ z) := by
  rw [integral_euclidean3_eq_hybrid hF]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  let G : ℝ → E := fun φ ↦ ∫ z in Set.Ioo (-r) r, r • F (hybridToCart r φ z)
  have hper : Function.Periodic G (2 * Real.pi) := by
    intro φ
    simp only [G]
    have hpt : ∀ z : ℝ, hybridToCart r (φ + 2 * Real.pi) z = hybridToCart r φ z := by
      intro z
      ext i
      fin_cases i <;> simp [hybridToCart_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp_rw [hpt]
  have h1 : ∫ φ in Set.Ioo (-Real.pi) Real.pi, G φ = ∫ φ in (-Real.pi)..Real.pi, G φ := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h2 : ∫ φ in (-Real.pi)..Real.pi, G φ = ∫ φ in (0 : ℝ)..(2 * Real.pi), G φ := by
    have hp := hper.intervalIntegral_add_eq (-Real.pi) 0
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hp
  have h3 : ∫ φ in (0 : ℝ)..(2 * Real.pi), G φ = ∫ φ in Set.Ico (0 : ℝ) (2 * Real.pi), G φ := by
    rw [intervalIntegral.integral_of_le (by positivity),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo]
  exact h1.trans (h2.trans h3)

/-- 3D Euclidean integral in hybrid coordinates on `φ ∈ (0, 2π)`. -/
theorem integral_euclidean3_eq_hybrid_Ioo_zero_two_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : EuclideanSpace ℝ (Fin 3) → E} (hF : Integrable F) :
    ∫ x : EuclideanSpace ℝ (Fin 3), F x =
      ∫ r in Set.Ioi (0 : ℝ), ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ z in Set.Ioo (-r) r, r • F (hybridToCart r φ z) := by
  rw [integral_euclidean3_eq_hybrid_Ico hF]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  exact MeasureTheory.integral_Ico_eq_integral_Ioo

end HalfOpenAzimuthalDomain

end Papers.arxiv_2604_14812
