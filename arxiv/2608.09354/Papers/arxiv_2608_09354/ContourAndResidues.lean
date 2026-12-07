module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "A new example of
   crystalline-type measure with unit masses and an application to tiling of the real line by
   translates of a function", arXiv:2608.09354v1, https://arxiv.org/abs/2608.09354. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2608_09354.Defs
public import Papers.arxiv_2608_09354.Distribution
public import Papers.arxiv_2608_09354.PaleyWiener

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rectangular Contour Integration and Direct Geometric-Series Evaluation

Direct evaluation of the rectangular contour integral `∫_{γ_n} F(z) / Φ(z) dz` via geometric
series and horizontal contour shifts for `arXiv:2608.09354v1` (principal parts, residues, and
Theorem 1.1 follow in `RemovableSingularities.lean` and `MainTheorem.lean`).

## Main declarations

* `Papers.«arxiv-2608.09354».rectBoundaryIntegral`: counterclockwise boundary integral of a
  function `g : ℂ → ℂ` over `[-M, M] × [-T, T]`.
* `Papers.«arxiv-2608.09354».tendsto_rectBoundaryIntegral_paleyWiener_div_phiTrig`: convergence
  of `∫_{γ_n} F(z) / Φ(z) dz` to the difference of horizontal line integrals along `ℝ ∓ i T`.
* `Papers.«arxiv-2608.09354».rectBoundaryIntegral_paleyWiener_div_phiTrig_tendsto_direct`:
  direct geometric-series evaluation
  `lim_{n → ∞} ∫_{γ_n} F(z) / Φ(z) dz = -8 i ∑_{λ ∈ Λ} 𝓕(𝓕⁻ f)(λ)`.

## Source correspondence

From `cryst_and_tiling_v5.tex` (`arXiv:2608.09354v1`):
* Section 2.2.1 (lines 413–449): `rectBoundaryIntegral`,
  `tendsto_rectBoundaryIntegral_paleyWiener_div_phiTrig` (`\label{eq:2.19}`), and
  `rectBoundaryIntegral_paleyWiener_div_phiTrig_tendsto_direct` (`\label{eq:2.21}`,
  `\label{eq:integral_direct}`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform Interval Pointwise SchwartzMap Topology

namespace Papers.arxiv_2608_09354

/-! ### 1. Rectangular Contour Integral and Lateral Side Decay -/

/-- Counterclockwise rectangular boundary integral of `g : ℂ → ℂ` over `[-M, M] × [-T, T]`. -/
def rectBoundaryIntegral (g : ℂ → ℂ) (M T : ℝ) : ℂ :=
  (∫ x : ℝ in (-M)..M, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
  (∫ x : ℝ in (-M)..M, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
  Complex.I • (∫ y : ℝ in (-T)..T, g ((M : ℂ) + (y : ℂ) * Complex.I)) -
  Complex.I • (∫ y : ℝ in (-T)..T, g ((-M : ℂ) + (y : ℂ) * Complex.I))

/-- Definitional equation for `rectBoundaryIntegral`. -/
theorem rectBoundaryIntegral_def (g : ℂ → ℂ) (M T : ℝ) :
    rectBoundaryIntegral g M T =
      (∫ x : ℝ in (-M)..M, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
      (∫ x : ℝ in (-M)..M, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (-T)..T, g ((M : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-T)..T, g ((-M : ℂ) + (y : ℂ) * Complex.I)) := rfl

/-- Cauchy's theorem on `[-M, M] × [-T, T]`: if `g` is holomorphic on `[-M, M] × [-T, T]`, then
its rectangular boundary integral vanishes. -/
theorem rectBoundaryIntegral_eq_zero_of_differentiableOn {g : ℂ → ℂ} {M T : ℝ}
    (hg : DifferentiableOn ℂ g (Set.uIcc (-M) M ×ℂ Set.uIcc (-T) T)) :
    rectBoundaryIntegral g M T = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    (((-M : ℝ) : ℂ) - (T : ℂ) * Complex.I) ((M : ℂ) + (T : ℂ) * Complex.I) ?_
  · simpa only [rectBoundaryIntegral, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.neg_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
      sub_self, sub_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.neg_im, Complex.mul_im, zero_add, zero_sub, neg_zero, Complex.ofReal_neg,
      neg_mul, ← sub_eq_add_neg] using h
  · convert hg using 2
    · simp
    · simp

/-- Along good contour radii `M : ℕ → ℝ` with `n < M n < n + 1` and `‖Φ(±M n + i y)‖ ≥ 1 / 729`,
the vertical side integrals of `F / Φ` vanish as `n → ∞`, so `rectBoundaryIntegral (F / Φ) (M n) T`
converges to the difference of horizontal line integrals along `ℝ ∓ i T`. -/
theorem tendsto_rectBoundaryIntegral_paleyWiener_div_phiTrig {f : 𝓢(ℝ, ℂ)}
    (hf : HasCompactSupport (f : ℝ → ℂ)) {T : ℝ} (hT : 0 < T) {M : ℕ → ℝ}
    (hM_gt : ∀ n : ℕ, (n : ℝ) < M n)
    (hM_vert : ∀ (n : ℕ) (y : ℝ),
      (1 : ℝ) / 729 ≤ ‖phiTrig ((M n : ℂ) + (y : ℂ) * Complex.I)‖ ∧
      (1 : ℝ) / 729 ≤ ‖phiTrig ((-M n : ℂ) + (y : ℂ) * Complex.I)‖) :
    Tendsto
      (fun n : ℕ ↦
        rectBoundaryIntegral (fun z ↦ paleyWienerExt f z / phiTrig z) (M n) T)
      atTop
      (𝓝 ((∫ x : ℝ, paleyWienerExt f ((x : ℂ) - (T : ℂ) * Complex.I) /
            phiTrig ((x : ℂ) - (T : ℂ) * Complex.I)) -
          (∫ x : ℝ, paleyWienerExt f ((x : ℂ) + (T : ℂ) * Complex.I) /
            phiTrig ((x : ℂ) + (T : ℂ) * Complex.I)))) := by
  let g : ℂ → ℂ := fun z ↦ paleyWienerExt f z / phiTrig z
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_bound_paleyWienerExt_strip hf hT
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := norm_phiTrig_horiz_ge hT
  have hhoriz_int (s : ℝ) (hs : |s| = T)
      (hphi_lo : ∀ x : ℝ, δ ≤ ‖phiTrig ((x : ℂ) + (s : ℂ) * Complex.I)‖) :
      Integrable (fun x : ℝ ↦ g ((x : ℂ) + (s : ℂ) * Complex.I)) volume := by
    have hcont : Continuous (fun x : ℝ ↦ g ((x : ℂ) + (s : ℂ) * Complex.I)) := by
      refine Continuous.div ?_ ?_ fun x ↦ ?_
      · exact (differentiable_paleyWienerExt hf).continuous.comp
          (Complex.continuous_ofReal.add continuous_const)
      · exact differentiable_phiTrig.continuous.comp
          (Complex.continuous_ofReal.add continuous_const)
      · intro h0
        have hle := hphi_lo x
        rw [h0, norm_zero] at hle
        linarith
    refine ((integrable_inv_one_add_sq.const_mul (C / δ)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only [g]
    rw [norm_div]
    have him : ((x : ℂ) + (s : ℂ) * Complex.I).im = s := by simp
    have hnum : ‖paleyWienerExt f ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C / (1 + x ^ 2) := by
      have h1 := hC_bd ((x : ℂ) + (s : ℂ) * Complex.I) (by simp [him, hs])
      have hsq : x ^ 2 ≤ ‖(x : ℂ) + (s : ℂ) * Complex.I‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, zero_add]
        nlinarith [sq_nonneg s]
      exact h1.trans (div_le_div_of_nonneg_left hC_pos.le (by positivity) (by linarith))
    calc ‖paleyWienerExt f ((x : ℂ) + (s : ℂ) * Complex.I)‖ /
          ‖phiTrig ((x : ℂ) + (s : ℂ) * Complex.I)‖
        ≤ (C / (1 + x ^ 2)) / δ :=
          div_le_div₀ (by positivity) hnum hδ_pos (hphi_lo x)
      _ = (C / δ) * (1 + x ^ 2)⁻¹ := by ring
  have hbot_int : Integrable (fun x : ℝ ↦ g ((x : ℂ) - (T : ℂ) * Complex.I)) volume := by
    have h1 := hhoriz_int (-T) (abs_neg T ▸ abs_of_pos hT) (fun x ↦ by
      simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using (hδ_bd x).2)
    simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h1
  have htop_int : Integrable (fun x : ℝ ↦ g ((x : ℂ) + (T : ℂ) * Complex.I)) volume :=
    hhoriz_int T (abs_of_pos hT) (fun x ↦ (hδ_bd x).1)
  have hM_top : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hM_gt n).le) tendsto_natCast_atTop_atTop
  have hnegM_bot : Tendsto (fun n ↦ -M n) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hM_top
  have hbot_lim := MeasureTheory.intervalIntegral_tendsto_integral hbot_int hnegM_bot hM_top
  have htop_lim := MeasureTheory.intervalIntegral_tendsto_integral htop_int hnegM_bot hM_top
  have hvert_lim (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
      (hlo : ∀ (n : ℕ) (y : ℝ),
        (1 : ℝ) / 729 ≤ ‖phiTrig (((sgn * M n : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) :
      Tendsto (fun n : ℕ ↦
        Complex.I • (∫ y : ℝ in (-T)..T,
          g (((sgn * M n : ℝ) : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqueeze : Tendsto (fun n : ℕ ↦ (729 * C / (1 + (n : ℝ) ^ 2)) * (2 * T)) atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa using ((tendsto_const_nhds.div_atTop hsq_top).mul_const (2 * T))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsqueeze
    rw [norm_smul, Complex.norm_I, one_mul]
    have hlen : |T - -T| = 2 * T := by
      rw [show T - -T = 2 * T by ring, abs_of_pos (by positivity)]
    rw [← hlen]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have hy_uIcc := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hy)
    have hy_abs : |y| ≤ T := abs_le.mpr ⟨by rcases hy_uIcc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith,
      by rcases hy_uIcc with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith⟩
    dsimp only [g]
    rw [norm_div]
    have him : (((sgn * M n : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hre : (((sgn * M n : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = sgn * M n := by simp
    have hnorm_sq : (n : ℝ) ^ 2 ≤ ‖((sgn * M n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hMn_sq : (n : ℝ) ^ 2 ≤ (sgn * M n) ^ 2 := by
        calc (n : ℝ) ^ 2 ≤ (M n) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg n) (hM_gt n).le 2
          _ = 1 * (M n) ^ 2 := (one_mul _).symm
          _ = sgn ^ 2 * (M n) ^ 2 := by rw [hsgn]
          _ = (sgn * M n) ^ 2 := by ring
      nlinarith [sq_nonneg y]
    have hnum : ‖paleyWienerExt f (((sgn * M n : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C / (1 + (n : ℝ) ^ 2) :=
      (hC_bd _ (by simp [hy_abs])).trans
        (div_le_div_of_nonneg_left hC_pos.le (by positivity) (by linarith))
    calc ‖paleyWienerExt f (((sgn * M n : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ /
          ‖phiTrig (((sgn * M n : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (C / (1 + (n : ℝ) ^ 2)) / ((1 : ℝ) / 729) :=
          div_le_div₀ (by positivity) hnum (by positivity) (hlo n y)
      _ = 729 * C / (1 + (n : ℝ) ^ 2) := by ring
  have hvert_pos := hvert_lim 1 (one_pow 2) (fun n y ↦ by simpa using (hM_vert n y).1)
  have hvert_neg := hvert_lim (-1) (by ring) (fun n y ↦ by simpa using (hM_vert n y).2)
  have hall := ((hbot_lim.sub htop_lim).add hvert_pos).sub hvert_neg
  simpa only [rectBoundaryIntegral, g, one_mul, neg_one_mul, Complex.ofReal_neg,
    sub_zero, add_zero] using hall

/-! ### 2. Triple Geometric Series Expansion and Direct Horizontal Evaluation -/

private def natTripleToLambdaOne : ℕ × ℕ × ℕ → ↥lambdaOne :=
  fun p ↦ ⟨shiftA + (p.1 : ℝ) * omega1 + (p.2.1 : ℝ) * omega2 + (p.2.2 : ℝ) * omega3,
    mem_lambdaOne_iff.mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩

private lemma bijective_natTripleToLambdaOne : Function.Bijective natTripleToLambdaOne := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n1, n2, n3⟩ ⟨m1, m2, m3⟩ h
    have hval : shiftA + (n1 : ℝ) * omega1 + (n2 : ℝ) * omega2 + (n3 : ℝ) * omega3 =
        shiftA + (m1 : ℝ) * omega1 + (m2 : ℝ) * omega2 + (m3 : ℝ) * omega3 :=
      congrArg Subtype.val h
    exact lambdaOne_coord_injective (a₁ := (n1, n2, n3)) (a₂ := (m1, m2, m3)) hval
  · rintro ⟨x, hx⟩
    obtain ⟨n1, n2, n3, rfl⟩ := mem_lambdaOne_iff.mp hx
    exact ⟨(n1, n2, n3), rfl⟩

private noncomputable def equivNatTripleLambdaOne : (ℕ × ℕ × ℕ) ≃ ↥lambdaOne :=
  Equiv.ofBijective natTripleToLambdaOne bijective_natTripleToLambdaOne

private lemma norm_exp_signed_two_pi_I_mul_omega (s : ℝ) (ω x T : ℝ) :
    ‖Complex.exp (2 * (s : ℂ) * Real.pi * Complex.I * (ω : ℂ) *
      ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I))‖ =
      Real.exp (-2 * Real.pi * ω * T * s ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma horizontal_integral_paleyWiener_div_phiTrig_signed {f : 𝓢(ℝ, ℂ)}
    (hf : HasCompactSupport (f : ℝ → ℂ)) {T : ℝ} (hT : 0 < T) (s : ℝ) (hs : s ^ 2 = 1) :
    (∫ x : ℝ, paleyWienerExt f ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I) /
        phiTrig ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)) =
      (s : ℂ) * 8 * Complex.I *
        ∑' y : ↥lambdaOne, 𝓕 (𝓕⁻ f) (-(s * y.1)) := by
  obtain ⟨hω1, hω2, hω3, ha_pos⟩ := omega_pos
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_bound_paleyWienerExt_strip hf hT
  let r1 : ℝ := Real.exp (-2 * Real.pi * omega1 * T)
  let r2 : ℝ := Real.exp (-2 * Real.pi * omega2 * T)
  let r3 : ℝ := Real.exp (-2 * Real.pi * omega3 * T)
  have hr1_lt : r1 < 1 := Real.exp_lt_one_iff.mpr <| by
    have hp : 0 < 2 * Real.pi * omega1 * T := by positivity
    linarith
  have hr2_lt : r2 < 1 := Real.exp_lt_one_iff.mpr <| by
    have hp : 0 < 2 * Real.pi * omega2 * T := by positivity
    linarith
  have hr3_lt : r3 < 1 := Real.exp_lt_one_iff.mpr <| by
    have hp : 0 < 2 * Real.pi * omega3 * T := by positivity
    linarith
  have hr1_nonneg : 0 ≤ r1 := Real.exp_nonneg _
  have hr2_nonneg : 0 ≤ r2 := Real.exp_nonneg _
  have hr3_nonneg : 0 ≤ r3 := Real.exp_nonneg _
  let term : (ℕ × ℕ × ℕ) → ℝ → ℂ := fun p x ↦
    ((s : ℂ) * 8 * Complex.I) *
      (paleyWienerExt f ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * ((s * (natTripleToLambdaOne p).1 : ℝ) : ℂ) *
          ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)))
  have hterm_norm_le (p : ℕ × ℕ × ℕ) (x : ℝ) :
      ‖term p x‖ ≤
        (8 * C * Real.exp (-2 * Real.pi * shiftA * T) *
          r1 ^ p.1 * r2 ^ p.2.1 * r3 ^ p.2.2) / (1 + x ^ 2) := by
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_exp]
    have habs_s : |s| = 1 := by
      have h1 : |s| ^ 2 = 1 := by rw [sq_abs, hs]
      nlinarith [abs_nonneg s]
    have him : ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I).im = s * T := by simp
    have habs_im : |((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I).im| ≤ T := by
      rw [him, abs_mul, habs_s, one_mul, abs_of_pos hT]
    have hsq : x ^ 2 ≤ ‖(x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, add_zero, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, zero_add]
      nlinarith [sq_nonneg (s * T)]
    have hF_bd : ‖paleyWienerExt f ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)‖ ≤
        C / (1 + x ^ 2) :=
      (hC_bd _ habs_im).trans
        (div_le_div_of_nonneg_left hC_pos.le (by positivity) (by linarith))
    have hexp_re :
        (2 * (Real.pi : ℂ) * Complex.I * ((s * (natTripleToLambdaOne p).1 : ℝ) : ℂ) *
          ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)).re =
        -2 * Real.pi * shiftA * T +
          (p.1 : ℝ) * (-2 * Real.pi * omega1 * T) +
          (p.2.1 : ℝ) * (-2 * Real.pi * omega2 * T) +
          (p.2.2 : ℝ) * (-2 * Real.pi * omega3 * T) := by
      have hre0 :
          (2 * (Real.pi : ℂ) * Complex.I * ((s * (natTripleToLambdaOne p).1 : ℝ) : ℂ) *
            ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)).re =
          -2 * Real.pi * (natTripleToLambdaOne p).1 * T * s ^ 2 := by
        simp [Complex.mul_re, Complex.mul_im]
        ring
      rw [hre0, hs]
      dsimp only [natTripleToLambdaOne]
      ring
    have hexp_eq :
        Real.exp ((2 * (Real.pi : ℂ) * Complex.I * ((s * (natTripleToLambdaOne p).1 : ℝ) : ℂ) *
          ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)).re) =
        Real.exp (-2 * Real.pi * shiftA * T) * r1 ^ p.1 * r2 ^ p.2.1 * r3 ^ p.2.2 := by
      rw [hexp_re, Real.exp_add, Real.exp_add, Real.exp_add,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    rw [habs_s, one_mul, hexp_eq]
    calc 8 * (‖paleyWienerExt f ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)‖ *
          (Real.exp (-2 * Real.pi * shiftA * T) * r1 ^ p.1 * r2 ^ p.2.1 * r3 ^ p.2.2))
        ≤ 8 * ((C / (1 + x ^ 2)) *
            (Real.exp (-2 * Real.pi * shiftA * T) * r1 ^ p.1 * r2 ^ p.2.1 * r3 ^ p.2.2)) := by
          gcongr
      _ = (8 * C * Real.exp (-2 * Real.pi * shiftA * T) *
            r1 ^ p.1 * r2 ^ p.2.1 * r3 ^ p.2.2) / (1 + x ^ 2) := by ring
  have hterm_int (p : ℕ × ℕ × ℕ) : Integrable (term p) volume := by
    have hcont : Continuous (term p) := by
      dsimp only [term]
      refine continuous_const.mul (((differentiable_paleyWienerExt hf).continuous.comp
        (Complex.continuous_ofReal.add continuous_const)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.add continuous_const))))
    let K : ℝ := 8 * C * Real.exp (-2 * Real.pi * shiftA * T) *
      r1 ^ p.1 * r2 ^ p.2.1 * r3 ^ p.2.2
    refine ((integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_))
    simpa [K, div_eq_mul_inv] using hterm_norm_le p x
  have hterm_sum_int : Summable (fun p : ℕ × ℕ × ℕ ↦ ∫ x : ℝ, ‖term p x‖) := by
    let I_sq : ℝ := ∫ x : ℝ, (1 + x ^ 2)⁻¹
    have hI_nonneg : 0 ≤ I_sq := integral_nonneg fun _ ↦ by positivity
    have hs1 : Summable (fun n : ℕ ↦ r1 ^ n) := summable_geometric_of_lt_one hr1_nonneg hr1_lt
    have hs2 : Summable (fun n : ℕ ↦ r2 ^ n) := summable_geometric_of_lt_one hr2_nonneg hr2_lt
    have hs3 : Summable (fun n : ℕ ↦ r3 ^ n) := summable_geometric_of_lt_one hr3_nonneg hr3_lt
    have hs23 : Summable (fun q : ℕ × ℕ ↦ r2 ^ q.1 * r3 ^ q.2) :=
      Summable.mul_of_nonneg hs2 hs3 (fun _ ↦ pow_nonneg hr2_nonneg _)
        (fun _ ↦ pow_nonneg hr3_nonneg _)
    have hs123 : Summable (fun p : ℕ × ℕ × ℕ ↦ r1 ^ p.1 * (r2 ^ p.2.1 * r3 ^ p.2.2)) :=
      Summable.mul_of_nonneg hs1 hs23 (fun _ ↦ pow_nonneg hr1_nonneg _)
        (fun _ ↦ mul_nonneg (pow_nonneg hr2_nonneg _) (pow_nonneg hr3_nonneg _))
    have hmaj : Summable (fun p : ℕ × ℕ × ℕ ↦
        (8 * C * Real.exp (-2 * Real.pi * shiftA * T) * I_sq) *
          (r1 ^ p.1 * (r2 ^ p.2.1 * r3 ^ p.2.2))) :=
      hs123.mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_) hmaj
    let K : ℝ := 8 * C * Real.exp (-2 * Real.pi * shiftA * T) *
      r1 ^ p.1 * r2 ^ p.2.1 * r3 ^ p.2.2
    have hint_le : (∫ x : ℝ, ‖term p x‖) ≤ ∫ x : ℝ, K * (1 + x ^ 2)⁻¹ :=
      integral_mono (hterm_int p).norm (integrable_inv_one_add_sq.const_mul K)
        fun x ↦ by simpa [K, div_eq_mul_inv] using hterm_norm_le p x
    rw [MeasureTheory.integral_const_mul] at hint_le
    calc (∫ x : ℝ, ‖term p x‖) ≤ K * I_sq := hint_le
      _ = (8 * C * Real.exp (-2 * Real.pi * shiftA * T) * I_sq) *
            (r1 ^ p.1 * (r2 ^ p.2.1 * r3 ^ p.2.2)) := by dsimp only [K]; ring
  have hpointwise (x : ℝ) :
      (∑' p : ℕ × ℕ × ℕ, term p x) =
        paleyWienerExt f ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I) /
          phiTrig ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I) := by
    let z : ℂ := (x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I
    have hz_phi : phiTrig z ≠ 0 := by
      intro h0
      obtain ⟨u, _, hu⟩ := (phiTrig_eq_zero_iff z).mp h0
      have him_z : z.im = s * T := by simp [z]
      have him_u : ((u : ℂ)).im = 0 := Complex.ofReal_im u
      rw [hu, him_u] at him_z
      rcases mul_eq_zero.mp him_z.symm with rfl | hT0
      · simp at hs
      · linarith
    let q1 : ℂ := Complex.exp (2 * (s : ℂ) * Real.pi * Complex.I * omega1 * z)
    let q2 : ℂ := Complex.exp (2 * (s : ℂ) * Real.pi * Complex.I * omega2 * z)
    let q3 : ℂ := Complex.exp (2 * (s : ℂ) * Real.pi * Complex.I * omega3 * z)
    have hq1_norm : ‖q1‖ < 1 := by
      dsimp only [q1, z]
      rw [norm_exp_signed_two_pi_I_mul_omega, hs, mul_one]
      exact hr1_lt
    have hq2_norm : ‖q2‖ < 1 := by
      dsimp only [q2, z]
      rw [norm_exp_signed_two_pi_I_mul_omega, hs, mul_one]
      exact hr2_lt
    have hq3_norm : ‖q3‖ < 1 := by
      dsimp only [q3, z]
      rw [norm_exp_signed_two_pi_I_mul_omega, hs, mul_one]
      exact hr3_lt
    have hg1 := summable_geometric_of_norm_lt_one hq1_norm
    have hg2 := summable_geometric_of_norm_lt_one hq2_norm
    have hg3 := summable_geometric_of_norm_lt_one hq3_norm
    have hg23 : Summable (fun q : ℕ × ℕ ↦ q2 ^ q.1 * q3 ^ q.2) :=
      ((Summable.mul_of_nonneg hg2.norm hg3.norm (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).congr (fun q ↦ (norm_mul _ _).symm)).of_norm
    have hg123 : Summable (fun p : ℕ × ℕ × ℕ ↦ q1 ^ p.1 * (q2 ^ p.2.1 * q3 ^ p.2.2)) :=
      ((Summable.mul_of_nonneg hg1.norm hg23.norm (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).congr (fun p ↦ (norm_mul _ _).symm)).of_norm
    have hprod23 : (∑' q : ℕ × ℕ, q2 ^ q.1 * q3 ^ q.2) = (1 - q2)⁻¹ * (1 - q3)⁻¹ := by
      rw [← tsum_mul_tsum_of_summable_norm hg2.norm hg3.norm,
        tsum_geometric_of_norm_lt_one hq2_norm, tsum_geometric_of_norm_lt_one hq3_norm]
    have hprod123 :
        (∑' p : ℕ × ℕ × ℕ, q1 ^ p.1 * (q2 ^ p.2.1 * q3 ^ p.2.2)) =
          (1 - q1)⁻¹ * ((1 - q2)⁻¹ * (1 - q3)⁻¹) := by
      rw [← tsum_mul_tsum_of_summable_norm hg1.norm hg23.norm,
        tsum_geometric_of_norm_lt_one hq1_norm, hprod23]
    have hterm_eq (p : ℕ × ℕ × ℕ) :
        term p x =
          ((s : ℂ) * 8 * Complex.I * paleyWienerExt f z *
            Complex.exp (2 * (s : ℂ) * Real.pi * Complex.I * shiftA * z)) *
            (q1 ^ p.1 * (q2 ^ p.2.1 * q3 ^ p.2.2)) := by
      dsimp only [term, z, q1, q2, q3]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_add]
      have hexp_arg :
          (p.1 : ℂ) * (2 * (s : ℂ) * (Real.pi : ℂ) * Complex.I * (omega1 : ℂ) *
              ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)) +
            ((p.2.1 : ℂ) * (2 * (s : ℂ) * (Real.pi : ℂ) * Complex.I * (omega2 : ℂ) *
                ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)) +
              (p.2.2 : ℂ) * (2 * (s : ℂ) * (Real.pi : ℂ) * Complex.I * (omega3 : ℂ) *
                ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I))) =
          2 * (Real.pi : ℂ) * Complex.I * ((s * (natTripleToLambdaOne p).1 : ℝ) : ℂ) *
            ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I) -
            2 * (s : ℂ) * (Real.pi : ℂ) * Complex.I * (shiftA : ℂ) *
              ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I) := by
        dsimp only [natTripleToLambdaOne]
        push_cast
        ring
      rw [hexp_arg, sub_eq_add_neg, Complex.exp_add]
      have hexp_cancel :
          Complex.exp (2 * (s : ℂ) * (Real.pi : ℂ) * Complex.I * (shiftA : ℂ) *
              ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)) *
            Complex.exp (-(2 * (s : ℂ) * (Real.pi : ℂ) * Complex.I * (shiftA : ℂ) *
              ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      calc (s : ℂ) * 8 * Complex.I *
            (paleyWienerExt f ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((s * (natTripleToLambdaOne p).1 : ℝ) : ℂ) *
                ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)))
          = (s : ℂ) * 8 * Complex.I *
              paleyWienerExt f ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I) *
              (Complex.exp (2 * (s : ℂ) * (Real.pi : ℂ) * Complex.I * (shiftA : ℂ) *
                  ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)) *
                Complex.exp (-(2 * (s : ℂ) * (Real.pi : ℂ) * Complex.I * (shiftA : ℂ) *
                  ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((s * (natTripleToLambdaOne p).1 : ℝ) : ℂ) *
                ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)) := by
            rw [hexp_cancel, mul_one]
            ring
        _ = (s : ℂ) * 8 * Complex.I *
              paleyWienerExt f ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I) *
              Complex.exp (2 * (s : ℂ) * (Real.pi : ℂ) * Complex.I * (shiftA : ℂ) *
                ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((s * (natTripleToLambdaOne p).1 : ℝ) : ℂ) *
                  ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)) *
                Complex.exp (-(2 * (s : ℂ) * (Real.pi : ℂ) * Complex.I * (shiftA : ℂ) *
                  ((x : ℂ) + (s : ℂ) * (T : ℂ) * Complex.I)))) := by ring
    simp_rw [hterm_eq]
    rw [tsum_mul_left, hprod123]
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · rw [div_eq_mul_inv, inv_phiTrig_eq_upper hz_phi, div_eq_mul_inv, mul_inv, mul_inv]
      dsimp only [z, q1, q2, q3]
      push_cast
      ring_nf
    · rw [div_eq_mul_inv, inv_phiTrig_eq_lower hz_phi, div_eq_mul_inv, mul_inv, mul_inv]
      dsimp only [z, q1, q2, q3]
      push_cast
      ring_nf
  simp_rw [← hpointwise]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hterm_sum_int]
  have hinner (p : ℕ × ℕ × ℕ) :
      (∫ x : ℝ, term p x) =
        ((s : ℂ) * 8 * Complex.I) * 𝓕 (𝓕⁻ f) (-(s * (natTripleToLambdaOne p).1)) := by
    dsimp only [term]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hlam_pos : 0 < (natTripleToLambdaOne p).1 := by
      have h1 := shiftA_le_of_mem_lambdaOne (natTripleToLambdaOne p).2
      linarith
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · have hshift := integral_paleyWienerExt_mul_exp_add_I_mul_of_nonneg hf hT hlam_pos.le
      simpa only [Complex.ofReal_one, one_mul, mul_one] using hshift
    · have hshift := integral_paleyWienerExt_mul_exp_sub_I_mul_of_nonpos hf hT
        (by linarith : -(natTripleToLambdaOne p).1 ≤ 0)
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,
        ← sub_eq_add_neg] using hshift
  simp_rw [hinner]
  rw [tsum_mul_left]
  congr 1
  exact equivNatTripleLambdaOne.tsum_eq
    (fun y : ↥lambdaOne ↦ 𝓕 (𝓕⁻ f) (-(s * y.1)))

private lemma horizontal_integral_diff_eq {f : 𝓢(ℝ, ℂ)}
    (hf : HasCompactSupport (f : ℝ → ℂ)) {T : ℝ} (hT : 0 < T) :
    (∫ x : ℝ, paleyWienerExt f ((x : ℂ) - (T : ℂ) * Complex.I) /
        phiTrig ((x : ℂ) - (T : ℂ) * Complex.I)) -
      (∫ x : ℝ, paleyWienerExt f ((x : ℂ) + (T : ℂ) * Complex.I) /
        phiTrig ((x : ℂ) + (T : ℂ) * Complex.I)) =
      -8 * Complex.I * ∑' y : ↥lambdaSet, 𝓕 (𝓕⁻ f) y.1 := by
  classical
  have hbot :
      (∫ x : ℝ, paleyWienerExt f ((x : ℂ) - (T : ℂ) * Complex.I) /
        phiTrig ((x : ℂ) - (T : ℂ) * Complex.I)) =
      -8 * Complex.I * ∑' y : ↥lambdaOne, 𝓕 (𝓕⁻ f) y.1 := by
    have h1 := horizontal_integral_paleyWiener_div_phiTrig_signed hf hT (-1) (by ring)
    simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h1
  have htop :
      (∫ x : ℝ, paleyWienerExt f ((x : ℂ) + (T : ℂ) * Complex.I) /
        phiTrig ((x : ℂ) + (T : ℂ) * Complex.I)) =
      8 * Complex.I * ∑' y : ↥lambdaOne, 𝓕 (𝓕⁻ f) (-y.1) := by
    have h1 := horizontal_integral_paleyWiener_div_phiTrig_signed hf hT 1 (one_pow 2)
    simpa only [Complex.ofReal_one, one_mul] using h1
  let eNeg : ↥lambdaOne ≃ ↥(-lambdaOne) :=
    { toFun := fun y ↦ ⟨-y.1, Set.neg_mem_neg.mpr y.2⟩
      invFun := fun y ↦ ⟨-y.1, by
        have hy : -y.1 ∈ -(-lambdaOne) := Set.neg_mem_neg.mpr y.2
        rwa [neg_neg] at hy⟩
      left_inv := fun y ↦ Subtype.ext (neg_neg y.1)
      right_inv := fun y ↦ Subtype.ext (neg_neg y.1) }
  have hneg_sum : (∑' y : ↥lambdaOne, 𝓕 (𝓕⁻ f) (-y.1)) =
      ∑' y : ↥(-lambdaOne), 𝓕 (𝓕⁻ f) y.1 :=
    eNeg.tsum_eq (fun y : ↥(-lambdaOne) ↦ 𝓕 (𝓕⁻ f) y.1)
  have hset_sum : (∑' y : ↥lambdaSet, 𝓕 (𝓕⁻ f) y.1) =
      (∑' y : ↥lambdaOne, 𝓕 (𝓕⁻ f) y.1) + (∑' y : ↥(-lambdaOne), 𝓕 (𝓕⁻ f) y.1) := by
    let g : ℝ → ℂ := fun x ↦ 𝓕 (𝓕⁻ f) x
    have hsum_set : Summable (lambdaSet.indicator g) :=
      (summable_subtype_iff_indicator (s := lambdaSet) (f := g)).mp
        (summable_eval_lambdaSet (𝓕 (𝓕⁻ f)))
    have hsum1 : Summable (lambdaOne.indicator g) := by
      have hsub : lambdaOne ⊆ lambdaSet := Set.subset_union_left
      have heq : lambdaOne.indicator (lambdaSet.indicator g) = lambdaOne.indicator g := by
        funext x
        by_cases hx : x ∈ lambdaOne
        · simp only [Set.indicator, hx, ↓reduceIte, hsub hx]
        · simp only [Set.indicator, hx, ↓reduceIte]
      exact heq ▸ hsum_set.indicator lambdaOne
    have hsum2 : Summable ((-lambdaOne).indicator g) := by
      have hsub : (-lambdaOne) ⊆ lambdaSet := Set.subset_union_right
      have heq : (-lambdaOne).indicator (lambdaSet.indicator g) = (-lambdaOne).indicator g := by
        funext x
        by_cases hx : x ∈ -lambdaOne
        · simp only [Set.indicator, hx, ↓reduceIte, hsub hx]
        · simp only [Set.indicator, hx, ↓reduceIte]
      exact heq ▸ hsum_set.indicator (-lambdaOne)
    rw [tsum_subtype lambdaSet g, tsum_subtype lambdaOne g, tsum_subtype (-lambdaOne) g]
    have hind : lambdaSet.indicator g = lambdaOne.indicator g + (-lambdaOne).indicator g :=
      Set.indicator_union_of_disjoint disjoint_lambdaOne_neg_lambdaOne g
    rw [hind]
    exact hsum1.tsum_add hsum2
  rw [hbot, htop, hneg_sum, hset_sum]
  ring

/-- Direct evaluation `\eqref{eq:integral_direct}`: along good contour radii `M : ℕ → ℝ`,
`lim_{n → ∞} ∫_{γ_n} F(z) / Φ(z) dz = -8 i ∑_{λ ∈ Λ} 𝓕(𝓕⁻ f)(λ)`. -/
theorem rectBoundaryIntegral_paleyWiener_div_phiTrig_tendsto_direct {f : 𝓢(ℝ, ℂ)}
    (hf : HasCompactSupport (f : ℝ → ℂ)) {T : ℝ} (hT : 0 < T) {M : ℕ → ℝ}
    (hM_gt : ∀ n : ℕ, (n : ℝ) < M n)
    (hM_vert : ∀ (n : ℕ) (y : ℝ),
      (1 : ℝ) / 729 ≤ ‖phiTrig ((M n : ℂ) + (y : ℂ) * Complex.I)‖ ∧
      (1 : ℝ) / 729 ≤ ‖phiTrig ((-M n : ℂ) + (y : ℂ) * Complex.I)‖) :
    Tendsto
      (fun n : ℕ ↦
        rectBoundaryIntegral (fun z ↦ paleyWienerExt f z / phiTrig z) (M n) T)
      atTop
      (𝓝 (-8 * Complex.I * ∑' y : ↥lambdaSet, 𝓕 (𝓕⁻ f) y.1)) :=
  (horizontal_integral_diff_eq hf hT) ▸
    tendsto_rectBoundaryIntegral_paleyWiener_div_phiTrig hf hT hM_gt hM_vert

end Papers.arxiv_2608_09354
