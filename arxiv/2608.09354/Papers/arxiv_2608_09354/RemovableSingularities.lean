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
public import Papers.arxiv_2608_09354.ContourAndResidues
public import Papers.arxiv_2608_09354.Defs
public import Papers.arxiv_2608_09354.PaleyWiener

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Principal Parts, Rectangular Integrals, and Local Removable Singularities

Principal parts of `F(z) / Φ(z)` at the triple pole `z = 0` and simple poles `k / ω_j` (`k ≠ 0`),
elementary rectangular boundary integrals of principal parts, and local holomorphic factorizations
via divided differences (`dslope`) for `arXiv:2608.09354v1`.

## Main declarations

* `Papers.«arxiv-2608.09354».principalPartZero`,
  `Papers.«arxiv-2608.09354».principalPartNonzero`: principal parts of `F(z) / Φ(z)` at `z = 0`
  and at simple poles `k / ω_j` (`k ≠ 0`).
* `Papers.«arxiv-2608.09354».rectBoundaryIntegral_principalPartZero`,
  `Papers.«arxiv-2608.09354».rectBoundaryIntegral_principalPartNonzero`: exact boundary integrals
  of principal parts on `[-M, M] × [-T, T]`.
* `Papers.«arxiv-2608.09354».exists_holomorphic_sub_principalPartZero`,
  `Papers.«arxiv-2608.09354».exists_holomorphic_sub_simplePole`: local holomorphic subtraction of
  triple and simple poles via `dslope`.

## Source correspondence

From `cryst_and_tiling_v5.tex` (`arXiv:2608.09354v1`):
* Section 2.2.2 (lines 453–496): principal parts at `0` and `k / ω_j` (`k ≠ 0`) and local
  holomorphic extensions across poles.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2608_09354

/-! ### 1. Principal Parts and Elementary Rectangular Boundary Integrals -/

/-- Principal part of `F(z) / Φ(z)` at the triple pole `z = 0`. -/
def principalPartZero (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (F 0 / ((Real.pi : ℂ) ^ 3 * (paramP : ℂ))) * z⁻¹ ^ 3 +
  (deriv F 0 / ((Real.pi : ℂ) ^ 3 * (paramP : ℂ))) * z⁻¹ ^ 2 +
  ((deriv (deriv F) 0 / (2 * (Real.pi : ℂ) ^ 3 * (paramP : ℂ))) +
    ((paramQ : ℂ) * F 0 / (6 * (Real.pi : ℂ) * (paramP : ℂ)))) * z⁻¹

/-- Principal part of `F(z) / Φ(z)` at the simple poles `k`, `k / √2`, `k / √3` (`k ≠ 0`). -/
def principalPartNonzero (F : ℂ → ℂ) (k : ℤ) (z : ℂ) : ℂ :=
  (-(4 / (Real.pi : ℂ)) * (coeffB k : ℂ) * F (k : ℝ)) * (z - (k : ℝ))⁻¹ +
  (-(4 / (Real.pi : ℂ)) * (coeffC k : ℂ) * F ((k : ℝ) / omega2)) *
    (z - (((k : ℝ) / omega2 : ℝ) : ℂ))⁻¹ +
  (-(4 / (Real.pi : ℂ)) * (coeffD k : ℂ) * F ((k : ℝ) / omega3)) *
    (z - (((k : ℝ) / omega3 : ℝ) : ℂ))⁻¹

/-- Pointwise definitional equation for `principalPartNonzero`. -/
theorem principalPartNonzero_apply (F : ℂ → ℂ) (k : ℤ) (z : ℂ) :
    principalPartNonzero F k z =
      (-(4 / (Real.pi : ℂ)) * (coeffB k : ℂ) * F (k : ℝ)) * (z - (k : ℝ))⁻¹ +
      (-(4 / (Real.pi : ℂ)) * (coeffC k : ℂ) * F ((k : ℝ) / omega2)) *
        (z - (((k : ℝ) / omega2 : ℝ) : ℂ))⁻¹ +
      (-(4 / (Real.pi : ℂ)) * (coeffD k : ℂ) * F ((k : ℝ) / omega3)) *
        (z - (((k : ℝ) / omega3 : ℝ) : ℂ))⁻¹ := rfl

private lemma inv_ofReal_add_ofReal_mul_I (u v : ℝ) (hv : v ≠ 0) :
    ((u : ℂ) + (v : ℂ) * Complex.I)⁻¹ =
      ((u / (u ^ 2 + v ^ 2) : ℝ) : ℂ) + ((-v / (u ^ 2 + v ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hden : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by
    have hpos : 0 < u ^ 2 + v ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hz : (u : ℂ) + (v : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [hv] at him
  apply mul_left_cancel₀ hz
  rw [mul_inv_cancel₀ hz, eq_comm]
  push_cast
  calc ((u : ℂ) + (v : ℂ) * Complex.I) *
        ((u : ℂ) / ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) +
          (-(v : ℂ) / ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) * Complex.I)
      = ((u : ℂ) ^ 2 + (v : ℂ) ^ 2 - (v : ℂ) ^ 2 * (Complex.I ^ 2 + 1)) /
          ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) := by
        field_simp [hden]
        ring
    _ = 1 := by
        rw [Complex.I_sq]
        field_simp [hden]
        ring

private noncomputable def simplePoleAntideriv (v u : ℝ) : ℂ :=
  (((1 / 2 : ℝ) * Real.log (u ^ 2 + v ^ 2) : ℝ) : ℂ) +
    ((-Real.arctan (u / v) : ℝ) : ℂ) * Complex.I

private lemma hasDerivAt_simplePoleAntideriv {v : ℝ} (hv : v ≠ 0) (u : ℝ) :
    HasDerivAt (simplePoleAntideriv v) (((u : ℂ) + (v : ℂ) * Complex.I)⁻¹) u := by
  have hden_pos : 0 < u ^ 2 + v ^ 2 := by positivity
  have hre_deriv : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (t ^ 2 + v ^ 2))
      (u / (u ^ 2 + v ^ 2)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + v ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (v ^ 2)
    have h2 := (h1.log hden_pos.ne').const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    field_simp [hden_pos.ne']
  have him_deriv : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / v)) (-v / (u ^ 2 + v ^ 2)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / v) (1 / v) u := by
      simpa using (hasDerivAt_id u).div_const v
    have h2 := h1.arctan.neg
    refine h2.congr_deriv ?_
    field_simp [hv, hden_pos.ne']
    ring
  have hre_c : HasDerivAt (fun t : ℝ ↦ (((1 / 2 : ℝ) * Real.log (t ^ 2 + v ^ 2) : ℝ) : ℂ))
      (((u / (u ^ 2 + v ^ 2) : ℝ) : ℂ)) u := by
    have h := Complex.ofRealCLM.hasDerivAt.scomp u hre_deriv
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using h
  have him_c : HasDerivAt (fun t : ℝ ↦ ((-Real.arctan (t / v) : ℝ) : ℂ) * Complex.I)
      (((-v / (u ^ 2 + v ^ 2) : ℝ) : ℂ) * Complex.I) u := by
    have h := (Complex.ofRealCLM.hasDerivAt.scomp u him_deriv).mul_const Complex.I
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using h
  have hsum := hre_c.add him_c
  rw [inv_ofReal_add_ofReal_mul_I u v hv]
  exact hsum

private lemma intervalIntegral_inv_add_const_I {v : ℝ} (hv : v ≠ 0) (a b x₀ : ℝ) :
    (∫ x : ℝ in a..b, (((x - x₀ : ℝ) : ℂ) + (v : ℂ) * Complex.I)⁻¹) =
      simplePoleAntideriv v (b - x₀) - simplePoleAntideriv v (a - x₀) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ simplePoleAntideriv v (t - x₀))
        (((x - x₀ : ℝ) : ℂ) + (v : ℂ) * Complex.I)⁻¹ x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
    have h := (hasDerivAt_simplePoleAntideriv hv (x - x₀)).scomp x h1
    simpa [Function.comp_def] using h
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (((x - x₀ : ℝ) : ℂ) + (v : ℂ) * Complex.I)⁻¹) volume a b := by
    refine Continuous.intervalIntegrable (Continuous.inv₀ ?_ fun x ↦ ?_) a b
    · exact (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).add
        continuous_const
    · intro h0
      have him := congrArg Complex.im h0
      simp [hv] at him
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma rectBoundaryIntegral_inv_sub_eq_two_pi_I {x₀ y₀ M T : ℝ}
    (hx₀ : |x₀| < M) (hy₀ : |y₀| < T) :
    rectBoundaryIntegral
      (fun z ↦ (z - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹) M T =
      2 * Real.pi * Complex.I := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_lt.mp hx₀
  obtain ⟨hy_lo, hy_hi⟩ := abs_lt.mp hy₀
  have hbot_eq :
      (∫ x : ℝ in (-M)..M,
        (((x : ℂ) - (T : ℂ) * Complex.I) - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹) =
      simplePoleAntideriv (-T - y₀) (M - x₀) - simplePoleAntideriv (-T - y₀) (-M - x₀) := by
    have hv : -T - y₀ ≠ 0 := by linarith
    refine Eq.trans (intervalIntegral.integral_congr fun x _ ↦ ?_)
      (intervalIntegral_inv_add_const_I hv (-M) M x₀)
    congr 1
    push_cast
    ring
  have htop_eq :
      (∫ x : ℝ in (-M)..M,
        (((x : ℂ) + (T : ℂ) * Complex.I) - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹) =
      simplePoleAntideriv (T - y₀) (M - x₀) - simplePoleAntideriv (T - y₀) (-M - x₀) := by
    have hv : T - y₀ ≠ 0 := by linarith
    refine Eq.trans (intervalIntegral.integral_congr fun x _ ↦ ?_)
      (intervalIntegral_inv_add_const_I hv (-M) M x₀)
    congr 1
    push_cast
    ring
  have hright_eq :
      Complex.I • (∫ y : ℝ in (-T)..T,
        (((M : ℂ) + (y : ℂ) * Complex.I) - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹) =
      simplePoleAntideriv (-(M - x₀)) (T - y₀) - simplePoleAntideriv (-(M - x₀)) (-T - y₀) := by
    have hv : -(M - x₀) ≠ 0 := by linarith
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine Eq.trans (intervalIntegral.integral_congr fun y _ ↦ ?_)
      (intervalIntegral_inv_add_const_I hv (-T) T y₀)
    have hIinv : (-Complex.I)⁻¹ = Complex.I :=
      inv_eq_of_mul_eq_one_right (by rw [neg_mul, Complex.I_mul_I, neg_neg])
    have h_alg :
        ((y - y₀ : ℝ) : ℂ) + ((-(M - x₀) : ℝ) : ℂ) * Complex.I =
          (((M : ℂ) + (y : ℂ) * Complex.I) - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)) * (-Complex.I) := by
      push_cast
      calc (y : ℂ) - (y₀ : ℂ) + -((M : ℂ) - (x₀ : ℂ)) * Complex.I
          = ((M : ℂ) - (x₀ : ℂ)) * (-Complex.I) + ((y : ℂ) - (y₀ : ℂ)) * (-Complex.I ^ 2) := by
            rw [Complex.I_sq]
            ring
        _ = (((M : ℂ) + (y : ℂ) * Complex.I) - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)) *
            (-Complex.I) := by
            ring
    rw [h_alg, mul_inv, hIinv, mul_comm]
  have hleft_eq :
      Complex.I • (∫ y : ℝ in (-T)..T,
        (((-M : ℂ) + (y : ℂ) * Complex.I) - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹) =
      simplePoleAntideriv (-(-M - x₀)) (T - y₀) -
        simplePoleAntideriv (-(-M - x₀)) (-T - y₀) := by
    have hv : -(-M - x₀) ≠ 0 := by linarith
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine Eq.trans (intervalIntegral.integral_congr fun y _ ↦ ?_)
      (intervalIntegral_inv_add_const_I hv (-T) T y₀)
    have hIinv : (-Complex.I)⁻¹ = Complex.I :=
      inv_eq_of_mul_eq_one_right (by rw [neg_mul, Complex.I_mul_I, neg_neg])
    have h_alg :
        ((y - y₀ : ℝ) : ℂ) + ((-(-M - x₀) : ℝ) : ℂ) * Complex.I =
          (((-M : ℂ) + (y : ℂ) * Complex.I) - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)) *
            (-Complex.I) := by
      push_cast
      calc (y : ℂ) - (y₀ : ℂ) + -(-(M : ℂ) - (x₀ : ℂ)) * Complex.I
          = (-(M : ℂ) - (x₀ : ℂ)) * (-Complex.I) + ((y : ℂ) - (y₀ : ℂ)) * (-Complex.I ^ 2) := by
            rw [Complex.I_sq]
            ring
        _ = (((-M : ℂ) + (y : ℂ) * Complex.I) - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)) *
            (-Complex.I) := by
            ring
    rw [h_alg, mul_inv, hIinv, mul_comm]
  rw [rectBoundaryIntegral_def, hbot_eq, htop_eq, hright_eq, hleft_eq]
  dsimp only [simplePoleAntideriv]
  set α1 : ℝ := M - x₀
  set α2 : ℝ := x₀ + M
  set β1 : ℝ := T - y₀
  set β2 : ℝ := y₀ + T
  have hα1 : 0 < α1 := by dsimp only [α1]; linarith
  have hα2 : 0 < α2 := by dsimp only [α2]; linarith
  have hβ1 : 0 < β1 := by dsimp only [β1]; linarith
  have hβ2 : 0 < β2 := by dsimp only [β2]; linarith
  have hlog1 : Real.log (α1 ^ 2 + (-T - y₀) ^ 2) = Real.log ((-T - y₀) ^ 2 + (-(M - x₀)) ^ 2) := by
    congr 1; dsimp only [α1]; ring
  have hlog2 : Real.log ((-M - x₀) ^ 2 + (-T - y₀) ^ 2) =
      Real.log ((-T - y₀) ^ 2 + (-(-M - x₀)) ^ 2) := by
    congr 1; ring
  have hlog3 : Real.log (α1 ^ 2 + (T - y₀) ^ 2) = Real.log ((T - y₀) ^ 2 + (-(M - x₀)) ^ 2) := by
    congr 1; dsimp only [α1]; ring
  have hlog4 : Real.log ((-M - x₀) ^ 2 + (T - y₀) ^ 2) =
      Real.log ((T - y₀) ^ 2 + (-(-M - x₀)) ^ 2) := by
    congr 1; ring
  have ha_b1 : Real.arctan (α1 / (-T - y₀)) = -Real.arctan (α1 / β2) := by
    rw [← Real.arctan_neg, ← neg_div]; congr 1
    have hne : -T - y₀ ≠ 0 := by linarith
    rw [div_eq_div_iff hne hβ2.ne']
    dsimp only [α1, β2]; ring
  have ha_b2 : Real.arctan ((-M - x₀) / (-T - y₀)) = Real.arctan (α2 / β2) := by
    congr 1
    have hne : -T - y₀ ≠ 0 := by linarith
    rw [div_eq_div_iff hne hβ2.ne']
    dsimp only [α2, β2]; ring
  have ha_t1 : Real.arctan (α1 / (T - y₀)) = Real.arctan (α1 / β1) := rfl
  have ha_t2 : Real.arctan ((-M - x₀) / (T - y₀)) = -Real.arctan (α2 / β1) := by
    rw [← Real.arctan_neg, ← neg_div]; congr 1
    rw [div_eq_div_iff hβ1.ne' hβ1.ne']
    dsimp only [α2, β1]; ring
  have ha_r1 : Real.arctan ((T - y₀) / (-(M - x₀))) = -Real.arctan (β1 / α1) := by
    rw [← Real.arctan_neg, ← neg_div]; congr 1
    have hne : -(M - x₀) ≠ 0 := by linarith
    rw [div_eq_div_iff hne hα1.ne']
    dsimp only [α1, β1]; ring
  have ha_r2 : Real.arctan ((-T - y₀) / (-(M - x₀))) = Real.arctan (β2 / α1) := by
    congr 1
    have hne : -(M - x₀) ≠ 0 := by linarith
    rw [div_eq_div_iff hne hα1.ne']
    dsimp only [α1, β2]; ring
  have ha_l1 : Real.arctan ((T - y₀) / (-(-M - x₀))) = Real.arctan (β1 / α2) := by
    congr 1
    have hne : -(-M - x₀) ≠ 0 := by linarith
    rw [div_eq_div_iff hne hα2.ne']
    dsimp only [α2, β1]; ring
  have ha_l2 : Real.arctan ((-T - y₀) / (-(-M - x₀))) = -Real.arctan (β2 / α2) := by
    rw [← Real.arctan_neg, ← neg_div]; congr 1
    have hne : -(-M - x₀) ≠ 0 := by linarith
    rw [div_eq_div_iff hne hα2.ne']
    dsimp only [α2, β2]; ring
  have hc1 : Real.arctan (α1 / β1) + Real.arctan (β1 / α1) = Real.pi / 2 := by
    have hinv := Real.arctan_inv_of_pos (div_pos hα1 hβ1)
    rw [inv_div] at hinv
    linarith
  have hc2 : Real.arctan (α2 / β1) + Real.arctan (β1 / α2) = Real.pi / 2 := by
    have hinv := Real.arctan_inv_of_pos (div_pos hα2 hβ1)
    rw [inv_div] at hinv
    linarith
  have hc3 : Real.arctan (α1 / β2) + Real.arctan (β2 / α1) = Real.pi / 2 := by
    have hinv := Real.arctan_inv_of_pos (div_pos hα1 hβ2)
    rw [inv_div] at hinv
    linarith
  have hc4 : Real.arctan (α2 / β2) + Real.arctan (β2 / α2) = Real.pi / 2 := by
    have hinv := Real.arctan_inv_of_pos (div_pos hα2 hβ2)
    rw [inv_div] at hinv
    linarith
  have hsum_pi :
      Real.arctan (α1 / β1) + Real.arctan (β1 / α1) +
        (Real.arctan (α2 / β1) + Real.arctan (β1 / α2)) +
        (Real.arctan (α1 / β2) + Real.arctan (β2 / α1)) +
        (Real.arctan (α2 / β2) + Real.arctan (β2 / α2)) = 2 * Real.pi := by
    linarith
  have hsum_pi_c := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum_pi
  push_cast at hsum_pi_c
  rw [hlog1, hlog2, hlog3, hlog4, ha_b1, ha_b2, ha_t1, ha_t2, ha_r1, ha_r2, ha_l1, ha_l2]
  push_cast
  linear_combination hsum_pi_c * Complex.I

private lemma rectBoundaryIntegral_zero_inv_pow_eq_zero {M T : ℝ} (hM : 0 < M) (hT : 0 < T)
    {k : ℕ} (hk : 2 ≤ k) :
    rectBoundaryIntegral (fun z : ℂ ↦ z⁻¹ ^ k) M T = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  let A : ℂ → ℂ := fun z ↦ -(((m + 1 : ℂ))⁻¹ * z⁻¹ ^ (m + 1))
  have hderiv {z : ℂ} (hz : z ≠ 0) : HasDerivAt A (z⁻¹ ^ (m + 2)) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz
    have h2 := h1.pow (m + 1)
    have h3 := (h2.const_mul (((m + 1 : ℂ))⁻¹)).neg
    refine h3.congr_deriv ?_
    have hm1 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hz, hm1]
    rw [pow_add]
    field_simp [hz]
  have hbot_nz : ∀ x ∈ Set.uIcc (-M) M, ((x : ℂ) - (T : ℂ) * Complex.I) ≠ 0 := by
    intro x _ h0
    have him := congrArg Complex.im h0
    simp [hT.ne'] at him
  have htop_nz : ∀ x ∈ Set.uIcc (-M) M, ((x : ℂ) + (T : ℂ) * Complex.I) ≠ 0 := by
    intro x _ h0
    have him := congrArg Complex.im h0
    simp [hT.ne'] at him
  have hright_nz : ∀ y ∈ Set.uIcc (-T) T, ((M : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro y _ h0
    have hre := congrArg Complex.re h0
    simp [hM.ne'] at hre
  have hleft_nz : ∀ y ∈ Set.uIcc (-T) T, ((-M : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro y _ h0
    have hre := congrArg Complex.re h0
    simp [hM.ne'] at hre
  have hbot :
      (∫ x : ℝ in (-M)..M, ((x : ℂ) - (T : ℂ) * Complex.I)⁻¹ ^ (m + 2)) =
      A ((M : ℂ) - (T : ℂ) * Complex.I) - A ((-M : ℂ) - (T : ℂ) * Complex.I) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ A ((x : ℂ) - (T : ℂ) * Complex.I))
      (f' := fun x : ℝ ↦ ((x : ℂ) - (T : ℂ) * Complex.I)⁻¹ ^ (m + 2))
      (fun x hx ↦ ?_) (Continuous.intervalIntegrable ?_ (-M) M)
    · simpa only [Complex.ofReal_neg] using h
    · have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - (T : ℂ) * Complex.I) 1 x := by
        simpa using Complex.ofRealCLM.hasDerivAt.sub_const ((T : ℂ) * Complex.I)
      simpa [Function.comp_def] using (hderiv (hbot_nz x hx)).comp x h1
    · refine Continuous.pow (Continuous.inv₀ ?_ fun x ↦ ?_) (m + 2)
      · exact Complex.continuous_ofReal.sub continuous_const
      · intro h0; have him := congrArg Complex.im h0; simp [hT.ne'] at him
  have htop :
      (∫ x : ℝ in (-M)..M, ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ ^ (m + 2)) =
      A ((M : ℂ) + (T : ℂ) * Complex.I) - A ((-M : ℂ) + (T : ℂ) * Complex.I) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ A ((x : ℂ) + (T : ℂ) * Complex.I))
      (f' := fun x : ℝ ↦ ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ ^ (m + 2))
      (fun x hx ↦ ?_) (Continuous.intervalIntegrable ?_ (-M) M)
    · simpa only [Complex.ofReal_neg] using h
    · have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * Complex.I) 1 x := by
        simpa using Complex.ofRealCLM.hasDerivAt.add_const ((T : ℂ) * Complex.I)
      simpa [Function.comp_def] using (hderiv (htop_nz x hx)).comp x h1
    · refine Continuous.pow (Continuous.inv₀ ?_ fun x ↦ ?_) (m + 2)
      · exact Complex.continuous_ofReal.add continuous_const
      · intro h0; have him := congrArg Complex.im h0; simp [hT.ne'] at him
  have hright :
      Complex.I • (∫ y : ℝ in (-T)..T, ((M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ (m + 2)) =
      A ((M : ℂ) + (T : ℂ) * Complex.I) - A ((M : ℂ) - (T : ℂ) * Complex.I) := by
    rw [smul_eq_mul, mul_comm, ← intervalIntegral.integral_mul_const]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ A ((M : ℂ) + (y : ℂ) * Complex.I))
      (f' := fun y : ℝ ↦ ((M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ (m + 2) * Complex.I)
      (fun y hy ↦ ?_) (Continuous.intervalIntegrable ?_ (-T) T)
    · simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h
    · have h1 : HasDerivAt (fun t : ℝ ↦ (M : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (M : ℂ)
      simpa [Function.comp_def] using (hderiv (hright_nz y hy)).comp y h1
    · refine Continuous.mul (Continuous.pow (Continuous.inv₀ ?_ fun y ↦ ?_) (m + 2))
        continuous_const
      · exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      · intro h0; have hre := congrArg Complex.re h0; simp [hM.ne'] at hre
  have hleft :
      Complex.I • (∫ y : ℝ in (-T)..T, ((-M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ (m + 2)) =
      A ((-M : ℂ) + (T : ℂ) * Complex.I) - A ((-M : ℂ) - (T : ℂ) * Complex.I) := by
    rw [smul_eq_mul, mul_comm, ← intervalIntegral.integral_mul_const]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ A ((-M : ℂ) + (y : ℂ) * Complex.I))
      (f' := fun y : ℝ ↦ ((-M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ (m + 2) * Complex.I)
      (fun y hy ↦ ?_) (Continuous.intervalIntegrable ?_ (-T) T)
    · simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h
    · have h1 : HasDerivAt (fun t : ℝ ↦ (-M : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (-M : ℂ)
      simpa [Function.comp_def] using (hderiv (hleft_nz y hy)).comp y h1
    · refine Continuous.mul (Continuous.pow (Continuous.inv₀ ?_ fun y ↦ ?_) (m + 2))
        continuous_const
      · exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      · intro h0; have hre := congrArg Complex.re h0; simp [hM.ne'] at hre
  rw [rectBoundaryIntegral_def, hbot, htop, hright, hleft]
  ring

/-- Boundary integral of `principalPartZero F` on `[-M, M] × [-T, T]` (`M > 0, T > 0`). -/
theorem rectBoundaryIntegral_principalPartZero (F : ℂ → ℂ) {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    rectBoundaryIntegral (principalPartZero F) M T =
      Complex.I *
        (deriv (deriv F) 0 / ((Real.pi : ℂ) ^ 2 * (paramP : ℂ)) +
          (paramQ : ℂ) * F 0 / (3 * (paramP : ℂ))) := by
  have h3 : rectBoundaryIntegral (fun z : ℂ ↦ z⁻¹ ^ 3) M T = 0 :=
    rectBoundaryIntegral_zero_inv_pow_eq_zero hM hT (by norm_num)
  have h2 : rectBoundaryIntegral (fun z : ℂ ↦ z⁻¹ ^ 2) M T = 0 :=
    rectBoundaryIntegral_zero_inv_pow_eq_zero hM hT (by norm_num)
  have h1 : rectBoundaryIntegral (fun z : ℂ ↦ z⁻¹) M T = 2 * Real.pi * Complex.I := by
    simpa using rectBoundaryIntegral_inv_sub_eq_two_pi_I (x₀ := 0) (y₀ := 0)
      (by simp [hM]) (by simp [hT])
  have hlin (c3 c2 c1 : ℂ) :
      rectBoundaryIntegral (fun z : ℂ ↦ c3 * z⁻¹ ^ 3 + c2 * z⁻¹ ^ 2 + c1 * z⁻¹) M T =
        c3 * rectBoundaryIntegral (fun z : ℂ ↦ z⁻¹ ^ 3) M T +
        c2 * rectBoundaryIntegral (fun z : ℂ ↦ z⁻¹ ^ 2) M T +
        c1 * rectBoundaryIntegral (fun z : ℂ ↦ z⁻¹) M T := by
    rw [rectBoundaryIntegral_def, rectBoundaryIntegral_def, rectBoundaryIntegral_def,
      rectBoundaryIntegral_def]
    have hcont_pow (k : ℕ) (hk : 1 ≤ k) :
        ∀ (w : ℂ) (hw : w.im ≠ 0),
          IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + w)⁻¹ ^ k) volume (-M) M := by
      intro w hw
      refine Continuous.intervalIntegrable (Continuous.pow (Continuous.inv₀ ?_ fun x ↦ ?_) k) (-M) M
      · exact Complex.continuous_ofReal.add continuous_const
      · intro h0; have him := congrArg Complex.im h0; simp [hw] at him
    have hcont_pow_v (k : ℕ) (hk : 1 ≤ k) :
        ∀ (w : ℂ) (hw : w.re ≠ 0),
          IntervalIntegrable (fun y : ℝ ↦ (w + (y : ℂ) * Complex.I)⁻¹ ^ k) volume (-T) T := by
      intro w hw
      refine Continuous.intervalIntegrable (Continuous.pow (Continuous.inv₀ ?_ fun y ↦ ?_) k) (-T) T
      · exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      · intro h0; have hre := congrArg Complex.re h0; simp [hw] at hre
    have hbot_int :
        (∫ x : ℝ in (-M)..M,
          c3 * ((x : ℂ) - (T : ℂ) * Complex.I)⁻¹ ^ 3 +
          c2 * ((x : ℂ) - (T : ℂ) * Complex.I)⁻¹ ^ 2 +
          c1 * ((x : ℂ) - (T : ℂ) * Complex.I)⁻¹) =
        c3 * (∫ x : ℝ in (-M)..M, ((x : ℂ) - (T : ℂ) * Complex.I)⁻¹ ^ 3) +
        c2 * (∫ x : ℝ in (-M)..M, ((x : ℂ) - (T : ℂ) * Complex.I)⁻¹ ^ 2) +
        c1 * (∫ x : ℝ in (-M)..M, ((x : ℂ) - (T : ℂ) * Complex.I)⁻¹) := by
      have i3 := (hcont_pow 3 (by norm_num) (-(T : ℂ) * Complex.I) (by simp [hT.ne'])).const_mul c3
      have i2 := (hcont_pow 2 (by norm_num) (-(T : ℂ) * Complex.I) (by simp [hT.ne'])).const_mul c2
      have i1 := (hcont_pow 1 (by norm_num) (-(T : ℂ) * Complex.I) (by simp [hT.ne'])).const_mul c1
      simp only [sub_eq_add_neg, ← neg_mul] at i3 i2 i1 ⊢
      rw [intervalIntegral.integral_add (i3.add i2) (by simpa using i1),
        intervalIntegral.integral_add i3 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have htop_int :
        (∫ x : ℝ in (-M)..M,
          c3 * ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ ^ 3 +
          c2 * ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ ^ 2 +
          c1 * ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) =
        c3 * (∫ x : ℝ in (-M)..M, ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ ^ 3) +
        c2 * (∫ x : ℝ in (-M)..M, ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ ^ 2) +
        c1 * (∫ x : ℝ in (-M)..M, ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) := by
      have i3 := (hcont_pow 3 (by norm_num) ((T : ℂ) * Complex.I) (by simp [hT.ne'])).const_mul c3
      have i2 := (hcont_pow 2 (by norm_num) ((T : ℂ) * Complex.I) (by simp [hT.ne'])).const_mul c2
      have i1 := (hcont_pow 1 (by norm_num) ((T : ℂ) * Complex.I) (by simp [hT.ne'])).const_mul c1
      rw [intervalIntegral.integral_add (i3.add i2) (by simpa using i1),
        intervalIntegral.integral_add i3 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hright_int :
        (∫ y : ℝ in (-T)..T,
          c3 * ((M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ 3 +
          c2 * ((M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ 2 +
          c1 * ((M : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        c3 * (∫ y : ℝ in (-T)..T, ((M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ 3) +
        c2 * (∫ y : ℝ in (-T)..T, ((M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ 2) +
        c1 * (∫ y : ℝ in (-T)..T, ((M : ℂ) + (y : ℂ) * Complex.I)⁻¹) := by
      have i3 := (hcont_pow_v 3 (by norm_num) (M : ℂ) (by simp [hM.ne'])).const_mul c3
      have i2 := (hcont_pow_v 2 (by norm_num) (M : ℂ) (by simp [hM.ne'])).const_mul c2
      have i1 := (hcont_pow_v 1 (by norm_num) (M : ℂ) (by simp [hM.ne'])).const_mul c1
      rw [intervalIntegral.integral_add (i3.add i2) (by simpa using i1),
        intervalIntegral.integral_add i3 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hleft_int :
        (∫ y : ℝ in (-T)..T,
          c3 * ((-M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ 3 +
          c2 * ((-M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ 2 +
          c1 * ((-M : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        c3 * (∫ y : ℝ in (-T)..T, ((-M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ 3) +
        c2 * (∫ y : ℝ in (-T)..T, ((-M : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ 2) +
        c1 * (∫ y : ℝ in (-T)..T, ((-M : ℂ) + (y : ℂ) * Complex.I)⁻¹) := by
      have i3 := (hcont_pow_v 3 (by norm_num) (-M : ℂ) (by simp [hM.ne'])).const_mul c3
      have i2 := (hcont_pow_v 2 (by norm_num) (-M : ℂ) (by simp [hM.ne'])).const_mul c2
      have i1 := (hcont_pow_v 1 (by norm_num) (-M : ℂ) (by simp [hM.ne'])).const_mul c1
      rw [intervalIntegral.integral_add (i3.add i2) (by simpa using i1),
        intervalIntegral.integral_add i3 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hbot_int, htop_int, hright_int, hleft_int]
    simp only [smul_eq_mul]
    ring
  change rectBoundaryIntegral (fun z ↦
    (F 0 / ((Real.pi : ℂ) ^ 3 * (paramP : ℂ))) * z⁻¹ ^ 3 +
    (deriv F 0 / ((Real.pi : ℂ) ^ 3 * (paramP : ℂ))) * z⁻¹ ^ 2 +
    ((deriv (deriv F) 0 / (2 * (Real.pi : ℂ) ^ 3 * (paramP : ℂ))) +
      ((paramQ : ℂ) * F 0 / (6 * (Real.pi : ℂ) * (paramP : ℂ)))) * z⁻¹) M T = _
  rw [hlin, h3, h2, h1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hP : (paramP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr paramP_pos.ne'
  field_simp [hpi, hP]
  ring

/-! ### 2. Simple-Pole Boundary Integrals -/

private lemma rectBoundaryIntegral_const_mul_inv_sub (c : ℂ) {x₀ M T : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hx₀ : |x₀| ≠ M) :
    rectBoundaryIntegral (fun z : ℂ ↦ c * (z - (x₀ : ℂ))⁻¹) M T =
      if |x₀| < M then c * (2 * Real.pi * Complex.I) else 0 := by
  have hmul :
      rectBoundaryIntegral (fun z : ℂ ↦ c * (z - (x₀ : ℂ))⁻¹) M T =
        c * rectBoundaryIntegral (fun z : ℂ ↦ (z - (x₀ : ℂ))⁻¹) M T := by
    rw [rectBoundaryIntegral_def, rectBoundaryIntegral_def]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul]
    ring
  rw [hmul]
  split_ifs with hlt
  · have h1 := rectBoundaryIntegral_inv_sub_eq_two_pi_I (x₀ := x₀) (y₀ := 0) hlt
      (by simpa [abs_zero] using hT)
    simpa using congrArg (c * ·) h1
  · have hgt : M < |x₀| := lt_of_le_of_ne (not_lt.mp hlt) hx₀.symm
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - (x₀ : ℂ))⁻¹)
        (Set.uIcc (-M) M ×ℂ Set.uIcc (-T) T) := by
      intro z hz
      have hre : z.re ∈ Set.Icc (-M) M := by
        have := hz.1
        rwa [Set.uIcc_of_le (by linarith)] at this
      have hne : z - (x₀ : ℂ) ≠ 0 := by
        intro h0
        have hreq : z.re = x₀ := sub_eq_zero.mp (congrArg Complex.re h0)
        have habs : |x₀| ≤ M := hreq ▸ abs_le.mpr hre
        linarith
      exact ((differentiableAt_id.sub_const (x₀ : ℂ)).inv hne).differentiableWithinAt
    rw [rectBoundaryIntegral_eq_zero_of_differentiableOn hdiff, mul_zero]

/-- Boundary integral of `principalPartNonzero F k` on `[-M, M] × [-T, T]` when none of
`k`, `k / √2`, `k / √3` has absolute value `M`. -/
theorem rectBoundaryIntegral_principalPartNonzero (F : ℂ → ℂ) (k : ℤ) {M T : ℝ}
    (hM : 0 < M) (hT : 0 < T)
    (hk1 : |(k : ℝ)| ≠ M) (hk2 : |(k : ℝ) / omega2| ≠ M) (hk3 : |(k : ℝ) / omega3| ≠ M) :
    rectBoundaryIntegral (principalPartNonzero F k) M T =
      -8 * Complex.I *
        ((if |(k : ℝ)| < M then (coeffB k : ℂ) * F (k : ℝ) else 0) +
         (if |(k : ℝ) / omega2| < M then (coeffC k : ℂ) * F ((k : ℝ) / omega2) else 0) +
         (if |(k : ℝ) / omega3| < M then (coeffD k : ℂ) * F ((k : ℝ) / omega3) else 0)) := by
  have hcont_h (x₀ : ℝ) (v : ℝ) (hv : v ≠ 0) :
      IntervalIntegrable (fun x : ℝ ↦ (((x : ℂ) + (v : ℂ) * Complex.I) - (x₀ : ℂ))⁻¹)
        volume (-M) M := by
    refine Continuous.intervalIntegrable (Continuous.inv₀ ?_ fun x ↦ ?_) (-M) M
    · exact (Complex.continuous_ofReal.add continuous_const).sub continuous_const
    · intro h0; have him := congrArg Complex.im h0; simp [hv] at him
  have hcont_v (x₀ : ℝ) (u : ℝ) (hu : u ≠ x₀) :
      IntervalIntegrable (fun y : ℝ ↦ (((u : ℂ) + (y : ℂ) * Complex.I) - (x₀ : ℂ))⁻¹)
        volume (-T) T := by
    refine Continuous.intervalIntegrable (Continuous.inv₀ ?_ fun y ↦ ?_) (-T) T
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const
    · intro h0
      have hre : u - x₀ = 0 := by simpa using congrArg Complex.re h0
      exact hu (sub_eq_zero.mp hre)
  have hlin (c1 c2 c3 : ℂ) (x1 x2 x3 : ℝ)
      (hx1 : |x1| ≠ M) (hx2 : |x2| ≠ M) (hx3 : |x3| ≠ M) :
      rectBoundaryIntegral
          (fun z : ℂ ↦ c1 * (z - (x1 : ℂ))⁻¹ + c2 * (z - (x2 : ℂ))⁻¹ + c3 * (z - (x3 : ℂ))⁻¹)
          M T =
        rectBoundaryIntegral (fun z : ℂ ↦ c1 * (z - (x1 : ℂ))⁻¹) M T +
        rectBoundaryIntegral (fun z : ℂ ↦ c2 * (z - (x2 : ℂ))⁻¹) M T +
        rectBoundaryIntegral (fun z : ℂ ↦ c3 * (z - (x3 : ℂ))⁻¹) M T := by
    have hneM (x₀ : ℝ) (hx : |x₀| ≠ M) : M ≠ x₀ ∧ -M ≠ x₀ := by
      refine ⟨?_, ?_⟩
      · rintro rfl; exact hx (abs_of_pos hM)
      · rintro rfl; exact hx (by rw [abs_neg, abs_of_pos hM])
    obtain ⟨hM1, hmM1⟩ := hneM x1 hx1
    obtain ⟨hM2, hmM2⟩ := hneM x2 hx2
    obtain ⟨hM3, hmM3⟩ := hneM x3 hx3
    rw [rectBoundaryIntegral_def, rectBoundaryIntegral_def, rectBoundaryIntegral_def,
      rectBoundaryIntegral_def]
    have hbot :
        (∫ x : ℝ in (-M)..M,
          c1 * ((x : ℂ) - (T : ℂ) * Complex.I - (x1 : ℂ))⁻¹ +
          c2 * ((x : ℂ) - (T : ℂ) * Complex.I - (x2 : ℂ))⁻¹ +
          c3 * ((x : ℂ) - (T : ℂ) * Complex.I - (x3 : ℂ))⁻¹) =
        (∫ x : ℝ in (-M)..M, c1 * ((x : ℂ) - (T : ℂ) * Complex.I - (x1 : ℂ))⁻¹) +
        (∫ x : ℝ in (-M)..M, c2 * ((x : ℂ) - (T : ℂ) * Complex.I - (x2 : ℂ))⁻¹) +
        (∫ x : ℝ in (-M)..M, c3 * ((x : ℂ) - (T : ℂ) * Complex.I - (x3 : ℂ))⁻¹) := by
      have i1 := (hcont_h x1 (-T) (neg_ne_zero.mpr hT.ne')).const_mul c1
      have i2 := (hcont_h x2 (-T) (neg_ne_zero.mpr hT.ne')).const_mul c2
      have i3 := (hcont_h x3 (-T) (neg_ne_zero.mpr hT.ne')).const_mul c3
      simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at i1 i2 i3
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
    have htop :
        (∫ x : ℝ in (-M)..M,
          c1 * ((x : ℂ) + (T : ℂ) * Complex.I - (x1 : ℂ))⁻¹ +
          c2 * ((x : ℂ) + (T : ℂ) * Complex.I - (x2 : ℂ))⁻¹ +
          c3 * ((x : ℂ) + (T : ℂ) * Complex.I - (x3 : ℂ))⁻¹) =
        (∫ x : ℝ in (-M)..M, c1 * ((x : ℂ) + (T : ℂ) * Complex.I - (x1 : ℂ))⁻¹) +
        (∫ x : ℝ in (-M)..M, c2 * ((x : ℂ) + (T : ℂ) * Complex.I - (x2 : ℂ))⁻¹) +
        (∫ x : ℝ in (-M)..M, c3 * ((x : ℂ) + (T : ℂ) * Complex.I - (x3 : ℂ))⁻¹) := by
      have i1 := (hcont_h x1 T hT.ne').const_mul c1
      have i2 := (hcont_h x2 T hT.ne').const_mul c2
      have i3 := (hcont_h x3 T hT.ne').const_mul c3
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
    have hright :
        (∫ y : ℝ in (-T)..T,
          c1 * ((M : ℂ) + (y : ℂ) * Complex.I - (x1 : ℂ))⁻¹ +
          c2 * ((M : ℂ) + (y : ℂ) * Complex.I - (x2 : ℂ))⁻¹ +
          c3 * ((M : ℂ) + (y : ℂ) * Complex.I - (x3 : ℂ))⁻¹) =
        (∫ y : ℝ in (-T)..T, c1 * ((M : ℂ) + (y : ℂ) * Complex.I - (x1 : ℂ))⁻¹) +
        (∫ y : ℝ in (-T)..T, c2 * ((M : ℂ) + (y : ℂ) * Complex.I - (x2 : ℂ))⁻¹) +
        (∫ y : ℝ in (-T)..T, c3 * ((M : ℂ) + (y : ℂ) * Complex.I - (x3 : ℂ))⁻¹) := by
      have i1 := (hcont_v x1 M hM1).const_mul c1
      have i2 := (hcont_v x2 M hM2).const_mul c2
      have i3 := (hcont_v x3 M hM3).const_mul c3
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
    have hleft :
        (∫ y : ℝ in (-T)..T,
          c1 * ((-M : ℂ) + (y : ℂ) * Complex.I - (x1 : ℂ))⁻¹ +
          c2 * ((-M : ℂ) + (y : ℂ) * Complex.I - (x2 : ℂ))⁻¹ +
          c3 * ((-M : ℂ) + (y : ℂ) * Complex.I - (x3 : ℂ))⁻¹) =
        (∫ y : ℝ in (-T)..T, c1 * ((-M : ℂ) + (y : ℂ) * Complex.I - (x1 : ℂ))⁻¹) +
        (∫ y : ℝ in (-T)..T, c2 * ((-M : ℂ) + (y : ℂ) * Complex.I - (x2 : ℂ))⁻¹) +
        (∫ y : ℝ in (-T)..T, c3 * ((-M : ℂ) + (y : ℂ) * Complex.I - (x3 : ℂ))⁻¹) := by
      have i1 := (hcont_v x1 (-M) hmM1).const_mul c1
      have i2 := (hcont_v x2 (-M) hmM2).const_mul c2
      have i3 := (hcont_v x3 (-M) hmM3).const_mul c3
      simp only [Complex.ofReal_neg] at i1 i2 i3
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
    rw [hbot, htop, hright, hleft]
    simp only [smul_eq_mul]
    ring
  change rectBoundaryIntegral (fun z : ℂ ↦
    (-(4 / (Real.pi : ℂ)) * (coeffB k : ℂ) * F (k : ℝ)) * (z - (k : ℝ))⁻¹ +
    (-(4 / (Real.pi : ℂ)) * (coeffC k : ℂ) * F ((k : ℝ) / omega2)) *
      (z - (((k : ℝ) / omega2 : ℝ) : ℂ))⁻¹ +
    (-(4 / (Real.pi : ℂ)) * (coeffD k : ℂ) * F ((k : ℝ) / omega3)) *
      (z - (((k : ℝ) / omega3 : ℝ) : ℂ))⁻¹) M T = _
  rw [hlin _ _ _ (k : ℝ) ((k : ℝ) / omega2) ((k : ℝ) / omega3) hk1 hk2 hk3,
    rectBoundaryIntegral_const_mul_inv_sub _ hM hT hk1,
    rectBoundaryIntegral_const_mul_inv_sub _ hM hT hk2,
    rectBoundaryIntegral_const_mul_inv_sub _ hM hT hk3]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs <;> field_simp [hpi] <;> ring

/-! ### 3. Local Holomorphic Factorizations via `dslope` -/

private noncomputable def sinSlope (c : ℂ) : ℂ → ℂ :=
  dslope (fun w : ℂ ↦ Complex.sin (c * w)) 0

private lemma differentiable_sinSlope (c : ℂ) : Differentiable ℂ (sinSlope c) := by
  have h : Differentiable ℂ (fun w : ℂ ↦ Complex.sin (c * w)) :=
    Complex.differentiable_sin.comp (differentiable_id.const_mul c)
  exact fun z ↦ ((h.analyticAt z).dslope 0).differentiableAt

private lemma mul_sinSlope (c z : ℂ) : z * sinSlope c z = Complex.sin (c * z) := by
  have h := sub_smul_dslope (fun w : ℂ ↦ Complex.sin (c * w)) 0 z
  simpa [sinSlope] using h

private lemma sinSlope_zero (c : ℂ) : sinSlope c 0 = c := by
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.sin (c * w)) c 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ c * w) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
    have h2 := (Complex.hasDerivAt_sin (c * 0)).comp (0 : ℂ) h1
    simpa [Function.comp_def] using h2
  rw [sinSlope, dslope_same, hd.deriv]

private lemma sinSlope_neg (c z : ℂ) : sinSlope c (-z) = sinSlope c z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · apply mul_left_cancel₀ hz
    have h1 : (-z) * sinSlope c (-z) = Complex.sin (c * (-z)) := mul_sinSlope c (-z)
    have h2 : z * sinSlope c z = Complex.sin (c * z) := mul_sinSlope c z
    rw [neg_mul, mul_neg, Complex.sin_neg] at h1
    linear_combination -h1 - h2

private lemma deriv_sinSlope_zero (c : ℂ) : deriv (sinSlope c) 0 = 0 := by
  have hd : HasDerivAt (sinSlope c) (deriv (sinSlope c) 0) 0 :=
    ((differentiable_sinSlope c) 0).hasDerivAt
  have hd_neg : HasDerivAt (fun z : ℂ ↦ sinSlope c (-z)) (-deriv (sinSlope c) 0) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ -z) (-1) 0 := by
      have hneg := (hasDerivAt_id (0 : ℂ)).neg
      change HasDerivAt (fun z : ℂ ↦ -z) (-1) 0 at hneg
      exact hneg
    have hd' : HasDerivAt (sinSlope c) (deriv (sinSlope c) 0) (-(0 : ℂ)) := by simpa using hd
    simpa [Function.comp_def] using hd'.comp (0 : ℂ) h1
  have heq : (fun z : ℂ ↦ sinSlope c (-z)) = sinSlope c := funext (sinSlope_neg c)
  rw [heq] at hd_neg
  have huniq := hd.unique hd_neg
  have h2 : (2 : ℂ) * deriv (sinSlope c) 0 = 0 := by linear_combination huniq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Complex derivatives of entire functions remain entire. -/
theorem differentiable_deriv_complex {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ (deriv g) :=
  fun z ↦ (hg.analyticAt z).deriv.differentiableAt

private lemma van_order_three_of_deriv_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h0 : g 0 = 0) (h1 : deriv g 0 = 0) (h2 : deriv (deriv g) 0 = 0) :
    ∃ r : ℂ → ℂ, Differentiable ℂ r ∧ ∀ z : ℂ, g z = z ^ 3 * r z := by
  let g1 := dslope g 0
  let g2 := dslope g1 0
  let r := dslope g2 0
  have hg1 : Differentiable ℂ g1 := fun z ↦ ((hg.analyticAt z).dslope 0).differentiableAt
  have hg2 : Differentiable ℂ g2 := fun z ↦ ((hg1.analyticAt z).dslope 0).differentiableAt
  have hr : Differentiable ℂ r := fun z ↦ ((hg2.analyticAt z).dslope 0).differentiableAt
  have hg1_0 : g1 0 = 0 := by rw [show g1 = dslope g 0 from rfl, dslope_same, h1]
  have hg_eq1 (z : ℂ) : g z = z * g1 z := by
    have h := sub_smul_dslope g 0 z
    simpa [g1, h0] using h.symm
  have hg2_0 : g2 0 = 0 := by
    have hd_all (z : ℂ) : HasDerivAt g (g1 z + z * deriv g1 z) z := by
      rw [show g = fun w : ℂ ↦ w * g1 w from funext hg_eq1]
      have h := (hasDerivAt_id z).mul (hg1 z).hasDerivAt
      change HasDerivAt (fun w : ℂ ↦ w * g1 w) (1 * g1 z + z * deriv g1 z) z at h
      simpa [add_comm, mul_comm] using h
    have hd_eq : deriv g = fun z : ℂ ↦ g1 z + z * deriv g1 z :=
      funext fun z ↦ (hd_all z).deriv
    have hd2 : HasDerivAt (deriv g) (2 * deriv g1 0) 0 := by
      rw [hd_eq]
      have ha := (hg1 0).hasDerivAt
      have hb := (hasDerivAt_id (0 : ℂ)).mul (differentiable_deriv_complex hg1 0).hasDerivAt
      have hab := ha.add hb
      change HasDerivAt (fun z : ℂ ↦ g1 z + z * deriv g1 z) _ 0 at hab
      simpa [two_mul] using hab
    have h2' : 2 * deriv g1 0 = 0 := hd2.deriv.symm.trans h2
    rw [show g2 = dslope g1 0 from rfl, dslope_same]
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
  refine ⟨r, hr, fun z ↦ ?_⟩
  have h_eq2 : g1 z = z * g2 z := by
    have h := sub_smul_dslope g1 0 z
    simpa [g2, hg1_0] using h.symm
  have h_eq3 : g2 z = z * r z := by
    have h := sub_smul_dslope g2 0 z
    simpa [r, hg2_0] using h.symm
  rw [hg_eq1 z, h_eq2, h_eq3]
  ring

private lemma third_deriv_pow_three_mul {r : ℂ → ℂ} (hr : Differentiable ℂ r) :
    deriv (deriv (deriv (fun z : ℂ ↦ z ^ 3 * r z))) 0 = 6 * r 0 := by
  have hr1 := differentiable_deriv_complex hr
  have hr2 := differentiable_deriv_complex hr1
  have hd1 : deriv (fun z : ℂ ↦ z ^ 3 * r z) =
      fun z : ℂ ↦ z ^ 2 * (3 * r z + z * deriv r z) := by
    funext z
    have h := ((hasDerivAt_pow 3 z).mul (hr z).hasDerivAt).deriv
    change deriv (fun w : ℂ ↦ w ^ 3 * r w) z = _ at h
    rw [h]
    ring
  have hd2 : deriv (fun z : ℂ ↦ z ^ 2 * (3 * r z + z * deriv r z)) =
      fun z : ℂ ↦ z * (6 * r z + 6 * z * deriv r z + z ^ 2 * deriv (deriv r) z) := by
    funext z
    have ha := (hr z).hasDerivAt.const_mul 3
    have hb := (hasDerivAt_id z).mul (hr1 z).hasDerivAt
    have h := ((hasDerivAt_pow 2 z).mul (ha.add hb)).deriv
    change deriv (fun w : ℂ ↦ w ^ 2 * (3 * r w + w * deriv r w)) z = _ at h
    rw [h]
    dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
    ring
  rw [hd1, hd2]
  have hg_diff : DifferentiableAt ℂ
      (fun z : ℂ ↦ 6 * r z + 6 * z * deriv r z + z ^ 2 * deriv (deriv r) z) 0 := by
    fun_prop
  have hd3 := ((hasDerivAt_id (0 : ℂ)).mul hg_diff.hasDerivAt).deriv
  change deriv (fun z : ℂ ↦ z * (6 * r z + 6 * z * deriv r z + z ^ 2 * deriv (deriv r) z)) 0 =
    _ at hd3
  simpa using hd3

private lemma deriv_deriv_sinSlope_zero (c : ℂ) :
    deriv (deriv (sinSlope c)) 0 = -(c ^ 3 / 3) := by
  let s1 := dslope (sinSlope c) 0
  let r := dslope s1 0
  have hs_diff := differentiable_sinSlope c
  have hs1_diff : Differentiable ℂ s1 := fun z ↦ ((hs_diff.analyticAt z).dslope 0).differentiableAt
  have hr_diff : Differentiable ℂ r := fun z ↦ ((hs1_diff.analyticAt z).dslope 0).differentiableAt
  have hs1_0 : s1 0 = 0 := by
    rw [show s1 = dslope (sinSlope c) 0 from rfl, dslope_same, deriv_sinSlope_zero]
  have hs_eq (z : ℂ) : sinSlope c z = c + z ^ 2 * r z := by
    have h1 := sub_smul_dslope (sinSlope c) 0 z
    have h2 := sub_smul_dslope s1 0 z
    simp only [sinSlope_zero, smul_eq_mul, sub_zero] at h1
    simp only [hs1_0, smul_eq_mul, sub_zero] at h2
    change z * s1 z = sinSlope c z - c at h1
    change z * r z = s1 z at h2
    calc sinSlope c z = c + z * s1 z := by linear_combination -h1
      _ = c + z * (z * r z) := by linear_combination -z * h2
      _ = c + z ^ 2 * r z := by ring
  have hd2_lhs : deriv (deriv (sinSlope c)) 0 = 2 * r 0 := by
    have hd1 : deriv (sinSlope c) = fun z : ℂ ↦ z * (2 * r z + z * deriv r z) := by
      funext z
      rw [show sinSlope c = fun w : ℂ ↦ c + w ^ 2 * r w from funext hs_eq]
      have h := (((hasDerivAt_pow 2 z).mul (hr_diff z).hasDerivAt).const_add c).deriv
      change deriv (fun w : ℂ ↦ c + w ^ 2 * r w) z = _ at h
      rw [h]
      ring
    rw [hd1]
    have hg_diff : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * r z + z * deriv r z) 0 := by
      have := differentiable_deriv_complex hr_diff
      fun_prop
    have hd2 := ((hasDerivAt_id (0 : ℂ)).mul hg_diff.hasDerivAt).deriv
    change deriv (fun z : ℂ ↦ z * (2 * r z + z * deriv r z)) 0 = _ at hd2
    simpa [two_mul] using hd2
  have hsin_eq : (fun z : ℂ ↦ Complex.sin (c * z)) =
      fun z : ℂ ↦ c * z + z ^ 3 * r z := by
    funext z
    rw [← mul_sinSlope c z, hs_eq z]
    ring
  have hd3_sin : deriv (deriv (deriv (fun z : ℂ ↦ Complex.sin (c * z)))) 0 = -c ^ 3 := by
    have hd1 : deriv (fun z : ℂ ↦ Complex.sin (c * z)) = fun z : ℂ ↦ c * Complex.cos (c * z) := by
      funext z
      have h := ((Complex.hasDerivAt_sin (c * z)).comp z
        ((hasDerivAt_id z).const_mul c)).deriv
      simpa [Function.comp_def, mul_comm] using h
    have hd2 : deriv (fun z : ℂ ↦ c * Complex.cos (c * z)) =
        fun z : ℂ ↦ -(c ^ 2) * Complex.sin (c * z) := by
      funext z
      have h := (((Complex.hasDerivAt_cos (c * z)).comp z
        ((hasDerivAt_id z).const_mul c)).const_mul c).deriv
      simp only [Function.comp_def] at h
      rw [h]
      ring
    have hd3 : deriv (fun z : ℂ ↦ -(c ^ 2) * Complex.sin (c * z)) =
        fun z : ℂ ↦ -(c ^ 3) * Complex.cos (c * z) := by
      funext z
      have h := (((Complex.hasDerivAt_sin (c * z)).comp z
        ((hasDerivAt_id z).const_mul c)).const_mul (-(c ^ 2))).deriv
      simp only [Function.comp_def] at h
      rw [h]
      ring
    rw [hd1, hd2, hd3]
    simp
  have hd3_rhs : deriv (deriv (deriv (fun z : ℂ ↦ c * z + z ^ 3 * r z))) 0 = 6 * r 0 := by
    have hd1 : deriv (fun z : ℂ ↦ c * z + z ^ 3 * r z) =
        fun z : ℂ ↦ c + deriv (fun w : ℂ ↦ w ^ 3 * r w) z := by
      funext z
      have h1 : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
        simpa using (hasDerivAt_id z).const_mul c
      have h2 := ((differentiable_id.pow 3).mul hr_diff z).hasDerivAt
      exact (h1.add h2).deriv
    have hd2 : deriv (fun z : ℂ ↦ c + deriv (fun w : ℂ ↦ w ^ 3 * r w) z) =
        deriv (deriv (fun w : ℂ ↦ w ^ 3 * r w)) := by
      funext z
      have h := differentiable_deriv_complex ((differentiable_id.pow 3).mul hr_diff) z
      exact (h.hasDerivAt.const_add c).deriv
    rw [hd1, hd2, third_deriv_pow_three_mul hr_diff]
  rw [hsin_eq] at hd3_sin
  have h6 : 6 * r 0 = -c ^ 3 := hd3_rhs.symm.trans hd3_sin
  rw [hd2_lhs]
  linear_combination h6 / 3

private noncomputable def phiZeroAux (z : ℂ) : ℂ :=
  sinSlope (Real.pi : ℂ) z *
    sinSlope ((Real.pi : ℂ) * (omega2 : ℂ)) z *
    sinSlope ((Real.pi : ℂ) * (omega3 : ℂ)) z

private lemma differentiable_phiZeroAux : Differentiable ℂ phiZeroAux :=
  ((differentiable_sinSlope _).mul (differentiable_sinSlope _)).mul (differentiable_sinSlope _)

private lemma phiTrig_eq_pow_three_mul_phiZeroAux (z : ℂ) :
    phiTrig z = z ^ 3 * phiZeroAux z := by
  rw [phiTrig_def]
  dsimp only
  rw [omega1_def, Complex.ofReal_one, mul_one, phiZeroAux,
    ← mul_sinSlope (Real.pi : ℂ) z,
    ← mul_sinSlope ((Real.pi : ℂ) * (omega2 : ℂ)) z,
    ← mul_sinSlope ((Real.pi : ℂ) * (omega3 : ℂ)) z]
  ring

private lemma phiZeroAux_zero :
    phiZeroAux 0 = (Real.pi : ℂ) ^ 3 * (paramP : ℂ) := by
  rw [phiZeroAux, sinSlope_zero, sinSlope_zero, sinSlope_zero, paramP_def, omega1_def]
  push_cast
  ring

private lemma phiZeroAux_zero_ne_zero : phiZeroAux 0 ≠ 0 := by
  rw [phiZeroAux_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hP : (paramP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr paramP_pos.ne'
  exact mul_ne_zero (pow_ne_zero 3 hpi) hP

private lemma deriv_phiZeroAux_zero : deriv phiZeroAux 0 = 0 := by
  have h1 := ((differentiable_sinSlope (Real.pi : ℂ)) 0).hasDerivAt
  have h2 := ((differentiable_sinSlope ((Real.pi : ℂ) * (omega2 : ℂ))) 0).hasDerivAt
  have h3 := ((differentiable_sinSlope ((Real.pi : ℂ) * (omega3 : ℂ))) 0).hasDerivAt
  have hprod := ((h1.mul h2).mul h3).deriv
  change deriv phiZeroAux 0 = _ at hprod
  rw [hprod, deriv_sinSlope_zero, deriv_sinSlope_zero, deriv_sinSlope_zero]
  ring

private lemma deriv_deriv_phiZeroAux_zero :
    deriv (deriv phiZeroAux) 0 =
      -((Real.pi : ℂ) ^ 5 * (paramP : ℂ) * (paramQ : ℂ) / 3) := by
  let f1 := sinSlope (Real.pi : ℂ)
  let f2 := sinSlope ((Real.pi : ℂ) * (omega2 : ℂ))
  let f3 := sinSlope ((Real.pi : ℂ) * (omega3 : ℂ))
  have hf1 := differentiable_sinSlope (Real.pi : ℂ)
  have hf2 := differentiable_sinSlope ((Real.pi : ℂ) * (omega2 : ℂ))
  have hf3 := differentiable_sinSlope ((Real.pi : ℂ) * (omega3 : ℂ))
  have hd1 : deriv phiZeroAux =
      fun z : ℂ ↦
        deriv f1 z * f2 z * f3 z + f1 z * deriv f2 z * f3 z + f1 z * f2 z * deriv f3 z := by
    funext z
    have h := (((hf1 z).hasDerivAt.mul (hf2 z).hasDerivAt).mul (hf3 z).hasDerivAt).deriv
    change deriv phiZeroAux z = _ at h
    rw [h]
    dsimp only [Pi.mul_apply]
    ring
  rw [hd1]
  have hf1' := differentiable_deriv_complex hf1
  have hf2' := differentiable_deriv_complex hf2
  have hf3' := differentiable_deriv_complex hf3
  have ha :=
    (((hf1' 0).hasDerivAt.mul (hf2 0).hasDerivAt).mul (hf3 0).hasDerivAt)
  have hb := (((hf1 0).hasDerivAt.mul (hf2' 0).hasDerivAt).mul (hf3 0).hasDerivAt)
  have hc := (((hf1 0).hasDerivAt.mul (hf2 0).hasDerivAt).mul (hf3' 0).hasDerivAt)
  have hsum := ((ha.add hb).add hc).deriv
  change deriv (fun z : ℂ ↦ deriv f1 z * f2 z * f3 z + f1 z * deriv f2 z * f3 z +
    f1 z * f2 z * deriv f3 z) 0 = _ at hsum
  rw [hsum]
  dsimp only [f1, f2, f3, Pi.mul_apply]
  simp only [sinSlope_zero, deriv_sinSlope_zero, deriv_deriv_sinSlope_zero]
  rw [paramP_def, paramQ_def, omega1_def]
  push_cast
  ring

/-- Local holomorphic extension of `F(z) / Φ(z) - principalPartZero F z` across `z = 0`. -/
theorem exists_holomorphic_sub_principalPartZero {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ H₀ : ℂ → ℂ, DifferentiableAt ℂ H₀ 0 ∧
      ∀ z : ℂ, z ≠ 0 → phiTrig z ≠ 0 →
        F z / phiTrig z - principalPartZero F z = H₀ z := by
  let A3 : ℂ := F 0 / ((Real.pi : ℂ) ^ 3 * (paramP : ℂ))
  let A2 : ℂ := deriv F 0 / ((Real.pi : ℂ) ^ 3 * (paramP : ℂ))
  let A1 : ℂ := deriv (deriv F) 0 / (2 * (Real.pi : ℂ) ^ 3 * (paramP : ℂ)) +
    (paramQ : ℂ) * F 0 / (6 * (Real.pi : ℂ) * (paramP : ℂ))
  let P : ℂ → ℂ := fun z ↦ A3 + A2 * z + A1 * z ^ 2
  let N0 : ℂ → ℂ := fun z ↦ F z - P z * phiZeroAux z
  have hP_diff : Differentiable ℂ P := by fun_prop
  have hN0_diff : Differentiable ℂ N0 := hF.sub (hP_diff.mul differentiable_phiZeroAux)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hparP : (paramP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr paramP_pos.ne'
  have hP0 : P 0 = A3 := by simp [P]
  have hP1 : deriv P 0 = A2 := by
    have hd : HasDerivAt P (A2 + 2 * A1 * (0 : ℂ)) 0 := by
      have ha : HasDerivAt (fun z : ℂ ↦ A3 + A2 * z) A2 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul A2).const_add A3
      have hb : HasDerivAt (fun z : ℂ ↦ A1 * z ^ 2) (A1 * (2 * (0 : ℂ) ^ 1)) 0 :=
        (hasDerivAt_pow 2 (0 : ℂ)).const_mul A1
      have hab := ha.add hb
      change HasDerivAt P (A2 + A1 * (2 * (0 : ℂ) ^ 1)) 0 at hab
      simpa using hab
    simpa using hd.deriv
  have hP2 : deriv (deriv P) 0 = 2 * A1 := by
    have hd1 : deriv P = fun z : ℂ ↦ A2 + 2 * A1 * z := by
      funext z
      have ha : HasDerivAt (fun w : ℂ ↦ A3 + A2 * w) A2 z := by
        simpa using ((hasDerivAt_id z).const_mul A2).const_add A3
      have hb : HasDerivAt (fun w : ℂ ↦ A1 * w ^ 2) (2 * A1 * z) z := by
        refine ((hasDerivAt_pow 2 z).const_mul A1).congr_deriv ?_
        ring
      exact (ha.add hb).deriv
    rw [hd1]
    have hd2 : HasDerivAt (fun z : ℂ ↦ A2 + 2 * A1 * z) (2 * A1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * A1)).const_add A2
    exact hd2.deriv
  have hN0_0 : N0 0 = 0 := by
    dsimp only [N0]
    rw [hP0, phiZeroAux_zero]
    dsimp only [A3]
    field_simp [hpi, hparP]
    ring
  have hN0_1 : deriv N0 0 = 0 := by
    have hd := ((hF 0).hasDerivAt.sub
      ((hP_diff 0).hasDerivAt.mul (differentiable_phiZeroAux 0).hasDerivAt)).deriv
    change deriv N0 0 = deriv F 0 - (deriv P 0 * phiZeroAux 0 + P 0 * deriv phiZeroAux 0) at hd
    rw [hd, hP1, hP0, phiZeroAux_zero, deriv_phiZeroAux_zero]
    dsimp only [A2]
    field_simp [hpi, hparP]
    ring
  have hN0_2 : deriv (deriv N0) 0 = 0 := by
    have hF' := differentiable_deriv_complex hF
    have hP' := differentiable_deriv_complex hP_diff
    have hPhi' := differentiable_deriv_complex differentiable_phiZeroAux
    have hd1 : deriv N0 =
        fun z : ℂ ↦ deriv F z - (deriv P z * phiZeroAux z + P z * deriv phiZeroAux z) := by
      funext z
      exact ((hF z).hasDerivAt.sub
        ((hP_diff z).hasDerivAt.mul (differentiable_phiZeroAux z).hasDerivAt)).deriv
    rw [hd1]
    have ha := (hF' 0).hasDerivAt
    have hb := (hP' 0).hasDerivAt.mul (differentiable_phiZeroAux 0).hasDerivAt
    have hc := (hP_diff 0).hasDerivAt.mul (hPhi' 0).hasDerivAt
    have hsub := (ha.sub (hb.add hc)).deriv
    change deriv (fun z : ℂ ↦ deriv F z - (deriv P z * phiZeroAux z + P z * deriv phiZeroAux z)) 0 =
      _ at hsub
    rw [hsub, hP2, hP1, hP0, phiZeroAux_zero, deriv_phiZeroAux_zero,
      deriv_deriv_phiZeroAux_zero]
    dsimp only [A1, A3]
    field_simp [hpi, hparP]
    ring
  obtain ⟨r, hr_diff, hr_eq⟩ := van_order_three_of_deriv_zero hN0_diff hN0_0 hN0_1 hN0_2
  refine ⟨fun z : ℂ ↦ r z / phiZeroAux z,
    (hr_diff 0).div (differentiable_phiZeroAux 0) phiZeroAux_zero_ne_zero, ?_⟩
  intro z hz0 hzphi
  have hphi_aux : phiZeroAux z ≠ 0 := by
    intro h0
    apply hzphi
    rw [phiTrig_eq_pow_three_mul_phiZeroAux, h0, mul_zero]
  have hcalc : F z - principalPartZero F z * phiTrig z = N0 z := by
    rw [phiTrig_eq_pow_three_mul_phiZeroAux]
    change F z - (A3 * z⁻¹ ^ 3 + A2 * z⁻¹ ^ 2 + A1 * z⁻¹) * (z ^ 3 * phiZeroAux z) =
      F z - (A3 + A2 * z + A1 * z ^ 2) * phiZeroAux z
    have h1 : (A3 * z⁻¹ ^ 3 + A2 * z⁻¹ ^ 2 + A1 * z⁻¹) * (z ^ 3 * phiZeroAux z) =
        (A3 + A2 * z + A1 * z ^ 2) * phiZeroAux z := by
      field_simp [hz0]
    rw [h1]
  rw [div_sub' (a := F z) (b := principalPartZero F z) (c := phiTrig z) hzphi,
    mul_comm (phiTrig z) (principalPartZero F z),
    hcalc, hr_eq z, phiTrig_eq_pow_three_mul_phiZeroAux z]
  have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
  field_simp [hz3, hphi_aux]

/-- Local holomorphic extension of `F(z) / Φ(z) - c * (z - p)⁻¹` across a simple zero `p` of `Φ`
with `c = F(p) / Φ'(p)`. -/
theorem exists_holomorphic_sub_simplePole {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {p c : ℂ} (hp_zero : phiTrig p = 0) (hp_deriv_ne : deriv phiTrig p ≠ 0)
    (hc : c = F p / deriv phiTrig p) :
    ∃ Hp : ℂ → ℂ, DifferentiableAt ℂ Hp p ∧
      ∀ z : ℂ, z ≠ p → phiTrig z ≠ 0 →
        F z / phiTrig z - c * (z - p)⁻¹ = Hp z := by
  let d1 := dslope phiTrig p
  let d2 := dslope d1 p
  let df := dslope F p
  have hd1_diff : Differentiable ℂ d1 :=
    fun z ↦ ((differentiable_phiTrig.analyticAt z).dslope p).differentiableAt
  have hd2_diff : Differentiable ℂ d2 :=
    fun z ↦ ((hd1_diff.analyticAt z).dslope p).differentiableAt
  have hdf_diff : Differentiable ℂ df :=
    fun z ↦ ((hF.analyticAt z).dslope p).differentiableAt
  have hd1_p : d1 p = deriv phiTrig p := by rw [show d1 = dslope phiTrig p from rfl, dslope_same]
  let num : ℂ → ℂ := fun z ↦ df z * deriv phiTrig p - F p * d2 z
  let den : ℂ → ℂ := fun z ↦ deriv phiTrig p * d1 z
  have hnum_diff : Differentiable ℂ num :=
    (hdf_diff.mul (differentiable_const _)).sub ((differentiable_const _).mul hd2_diff)
  have hden_diff : Differentiable ℂ den := (differentiable_const _).mul hd1_diff
  have hden_p : den p ≠ 0 := by
    dsimp only [den]
    rw [hd1_p]
    exact mul_ne_zero hp_deriv_ne hp_deriv_ne
  refine ⟨fun z ↦ num z / den z, (hnum_diff p).div (hden_diff p) hden_p, ?_⟩
  intro z hzp hzphi
  have hzp_sub : z - p ≠ 0 := sub_ne_zero.mpr hzp
  have hphi_fac : phiTrig z = (z - p) * d1 z := by
    have h := sub_smul_dslope phiTrig p z
    simp only [hp_zero, sub_zero, smul_eq_mul] at h
    exact h.symm
  have hd1_z : d1 z ≠ 0 := by
    intro h0
    apply hzphi
    rw [hphi_fac, h0, mul_zero]
  have hF_fac : F z = F p + (z - p) * df z := by
    have h := sub_smul_dslope F p z
    change (z - p) * df z = F z - F p at h
    linear_combination -h
  have hd1_fac : d1 z = deriv phiTrig p + (z - p) * d2 z := by
    have h := sub_smul_dslope d1 p z
    change (z - p) * d2 z = d1 z - d1 p at h
    rw [hd1_p] at h
    linear_combination -h
  rw [hc, hphi_fac, hF_fac]
  dsimp only [num, den]
  rw [hd1_fac]
  have hd1_z' : deriv phiTrig p + (z - p) * d2 z ≠ 0 := hd1_fac ▸ hd1_z
  field_simp [hzp_sub, hp_deriv_ne, hd1_z']
  ring

end Papers.arxiv_2608_09354
