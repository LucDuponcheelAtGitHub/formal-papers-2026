module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, I. V. Korenev, "Quasi-local
   probability averaging in the context of cutoff regularization", arXiv:2603.28235 (v1),
   https://arxiv.org/abs/2603.28235. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_28235.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three-Dimensional Exponential Averaging Kernel Example

Formalizes the three-dimensional exponential kernel family `ω_α(t) = ρ_α e^{α t} / (2 π t)` on
`Ω = (0, 1/2)`, including its normalization constant `ρ_α`, explicit piecewise 3D Laplacian
integrals `A_3 R_{α,1}` and `A_3 R_{α,2}`, closed-form averaged fundamental solution
`G_{3, ω_α}(r)` with `C¹` gluing at `r = 1/2` and `r = 1`, the zero-value functionals `φ_α` and
`ψ_α`, strict antitonicity and limits of `φ_α`, positivity, unique critical point `α_c ≈ 3.72`,
monotonicity, and limits of `ψ_α`, and the large-`α` asymptotic of `ω_α(t)`.

All proofs in this module use only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.28235».rho3D` and `Papers.«arxiv-2603.28235».expKernel3D`: normalization
  constant `ρ_α` and radial kernel `ω_α(t)` on `Ω = (0, 1/2)`.
* `Papers.«arxiv-2603.28235».expKernel3D_norm_L1` and
  `Papers.«arxiv-2603.28235».isNormalizedRadialWeight_expKernel3D`: `L¹` normalization.
* `Papers.«arxiv-2603.28235».lapR1ThreeD`, `Papers.«arxiv-2603.28235».lapR2ThreeD`,
  `Papers.«arxiv-2603.28235».lapR1_3D_eq_doubleIntegral`, and
  `Papers.«arxiv-2603.28235».lapR2_3D_eq_doubleIntegral`: explicit 3D Laplacian double integrals.
* `Papers.«arxiv-2603.28235».r1ThreeD`, `Papers.«arxiv-2603.28235».r2ThreeD`, and
  `Papers.«arxiv-2603.28235».g3ExpClosedForm`: closed-form 3D radial potentials, ODEs, and `C¹`
  gluing conditions.
* `Papers.«arxiv-2603.28235».phi3D` and `Papers.«arxiv-2603.28235».psi3D`: zero-value functionals
  `G_{3, ω_α}(0) = φ_α` and `‖ω_α‖_{L²(ℝ³)}² = ψ_α`, monotonicity, limits, and unique critical
  point `α_c ∈ (3.71, 3.73)`.
* `Papers.«arxiv-2603.28235».tendsto_expKernel3D_asymptotic`: large-`α` asymptotic of `ω_α(t)`.

## Source correspondence

Formalizes Section 4.2 (lines 519–638) of
`35-eng.tex` (`arXiv:2603.28235v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter MeasureTheory Set Topology
open scoped Real

private theorem radialDomain_eq_Ioo : radialDomain = Ioo (0 : ℝ) (1 / 2) :=
  Set.ext fun _ ↦ mem_radialDomain

private theorem rpow_neg_two {x : ℝ} (hx : 0 ≤ x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast]

private theorem exp_two_mul (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private theorem exp_three_mul (x : ℝ) : Real.exp (3 * x) = Real.exp x ^ 3 := by
  rw [show (3 : ℝ) * x = (3 : ℕ) * x by norm_num, Real.exp_nat_mul]

private theorem exp_eq_sq_half (α : ℝ) : Real.exp α = Real.exp (α / 2) ^ 2 := by
  simpa [show 2 * (α / 2) = α by ring] using exp_two_mul (α / 2)

private theorem hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).const_mul c).exp

private theorem integral_exp_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Real.exp (c * t) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun x ↦ Real.exp (c * x) / c) (Real.exp (c * t)) t :=
    fun t _ ↦ ((hasDerivAt_exp_mul c t).div_const c).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (c * t)).intervalIntegrable a b)]; ring

private theorem integral_mul_exp_Icc (α s : ℝ) :
    ∫ t in (0 : ℝ)..s, t * Real.exp (α * t) =
      if α = 0 then s ^ 2 / 2 else ((α * s - 1) * Real.exp (α * s) + 1) / α ^ 2 := by
  by_cases hα : α = 0
  · subst hα; simp only [zero_mul, Real.exp_zero, mul_one, ↓reduceIte]; rw [integral_id]; ring
  · simp only [hα, ↓reduceIte]
    have hd : ∀ t ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun x ↦ ((α * x - 1) / α ^ 2) * Real.exp (α * x))
          (t * Real.exp (α * t)) t := fun t _ ↦
      (((((hasDerivAt_id' t).const_mul α).sub_const 1).div_const (α ^ 2)).mul
        (hasDerivAt_exp_mul α t)).congr_deriv (by field_simp [hα]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (α * t)).intervalIntegrable 0 s)]
    simp only [mul_zero, Real.exp_zero]; ring

private theorem integral_t_exp_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (γ s : ℝ) :
    0 < ∫ t in a..b, t * Real.exp (γ * (t - s)) := by
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    continuousOn_const
    (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (γ * (t - s))).continuousOn
    (fun t ht ↦ mul_nonneg (by linarith [ht.1]) (Real.exp_pos _).le)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, mul_pos (by linarith) (Real.exp_pos _)⟩

/-! ### Part 1: Normalization constant `ρ_α` and 3D exponential kernel `ω_α` -/

/-- Normalization constant `ρ_α = α² / ((α - 2) e^{α/2} + 2)` (extended continuously by `ρ_0 = 4`)
for the 3D exponential averaging kernel `ω_α`. -/
def rho3D (α : ℝ) : ℝ :=
  if α = 0 then 4 else α ^ 2 / ((α - 2) * Real.exp (α / 2) + 2)

/-- Defining equation for `rho3D`. -/
theorem rho3D_def (α : ℝ) :
    rho3D α = if α = 0 then 4 else α ^ 2 / ((α - 2) * Real.exp (α / 2) + 2) := by
  rw [rho3D]

/-- Value of `rho3D` at `α = 0`. -/
@[simp]
theorem rho3D_zero : rho3D 0 = 4 := by
  rw [rho3D_def]; simp

/-- Value of `rho3D` for `α ≠ 0`. -/
theorem rho3D_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    rho3D α = α ^ 2 / ((α - 2) * Real.exp (α / 2) + 2) := by
  rw [rho3D_def]; simp [hα]

/-- Positivity of the denominator `(α - 2) e^{α/2} + 2` for every `α ≠ 0`. -/
theorem denom3D_pos {α : ℝ} (hα : α ≠ 0) : 0 < (α - 2) * Real.exp (α / 2) + 2 := by
  have h1 : -(α / 2) + 1 < Real.exp (-(α / 2)) :=
    Real.add_one_lt_exp (neg_ne_zero.mpr (div_ne_zero hα two_ne_zero))
  have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (α / 2))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

/-- Strict positivity of `rho3D α` for all `α : ℝ`. -/
theorem rho3D_pos (α : ℝ) : 0 < rho3D α := by
  by_cases hα : α = 0
  · rw [hα, rho3D_zero]; norm_num
  · rw [rho3D_of_ne_zero hα]; exact div_pos (sq_pos_of_ne_zero hα) (denom3D_pos hα)

/-- Nonzeroness of `rho3D α` for all `α : ℝ`. -/
theorem rho3D_ne_zero (α : ℝ) : rho3D α ≠ 0 :=
  (rho3D_pos α).ne'

/-- Integral representation `ρ_α = 2 / ∫_0^1 x e^{(α/2) x} dx` valid for all `α : ℝ`. -/
theorem rho3D_eq_two_div_integral (α : ℝ) :
    rho3D α = 2 / ∫ x in (0 : ℝ)..1, x * Real.exp ((α / 2) * x) := by
  rw [integral_mul_exp_Icc]
  by_cases hα : α = 0
  · subst hα; simp [rho3D_zero]; norm_num
  · have hh : α / 2 ≠ 0 := div_ne_zero hα two_ne_zero
    simp only [hh, ↓reduceIte, mul_one]; rw [rho3D_of_ne_zero hα]
    have hd2 : (α / 2 - 1) * Real.exp (α / 2) + 1 ≠ 0 := by linarith [denom3D_pos hα]
    field_simp [hα, hh, (denom3D_pos hα).ne', hd2]

/-- Continuity of `rho3D` on all of `ℝ` (including at `α = 0`). -/
theorem continuous_rho3D : Continuous rho3D := by
  rw [show rho3D = fun α ↦ 2 / ∫ x in (0 : ℝ)..1, x * Real.exp ((α / 2) * x) from
    funext rho3D_eq_two_div_integral]
  exact continuous_const.div
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous (Function.uncurry fun α x : ℝ ↦ x * Real.exp ((α / 2) * x))) 0 1)
    fun α ↦ by simpa using (integral_t_exp_pos le_rfl zero_lt_one (α / 2) 0).ne'

/-- The 3D exponential averaging kernel `ω_α(t) = ρ_α e^{α t} / (2 π t)` supported on
`Ω = (0, 1/2)`. -/
def expKernel3D (α t : ℝ) : ℝ :=
  radialDomain.indicator (fun u ↦ rho3D α * Real.exp (α * u) / (2 * Real.pi * u)) t

/-- Defining equation for `expKernel3D`. -/
theorem expKernel3D_def (α t : ℝ) :
    expKernel3D α t =
      radialDomain.indicator (fun u ↦ rho3D α * Real.exp (α * u) / (2 * Real.pi * u)) t := by
  rw [expKernel3D]

/-- Value of `expKernel3D` inside `Ω = (0, 1/2)`. -/
theorem expKernel3D_of_mem {α t : ℝ} (ht : t ∈ radialDomain) :
    expKernel3D α t = rho3D α * Real.exp (α * t) / (2 * Real.pi * t) := by
  rw [expKernel3D_def, Set.indicator_of_mem ht]

/-- Value of `expKernel3D` outside `Ω = (0, 1/2)`. -/
theorem expKernel3D_of_notMem {α t : ℝ} (ht : t ∉ radialDomain) :
    expKernel3D α t = 0 := by
  rw [expKernel3D_def, Set.indicator_of_notMem ht]

/-- Identification of `expKernel3D α` with `kernelOfWeight 3 (1/2)` for the weight
`w(t) = ρ_α e^{α t} / (2 π)`. -/
theorem expKernel3D_eq_kernelOfWeight (α t : ℝ) :
    expKernel3D α t =
      kernelOfWeight 3 (1 / 2) (fun u ↦ rho3D α * Real.exp (α * u) / (2 * Real.pi)) t := by
  by_cases ht : t ∈ radialDomain
  · rw [expKernel3D_of_mem ht, kernelOfWeight_of_mem ht, kroneckerOne_of_ne_one (by decide),
      show -((((3 : ℕ) : ℝ) - 0) / 2) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
    field_simp [(mem_radialDomain.mp ht).1.ne', Real.pi_pos.ne']
  · rw [expKernel3D_of_notMem ht, kernelOfWeight_of_notMem ht]

/-- Non-negativity of `expKernel3D α t` everywhere. -/
theorem expKernel3D_nonneg (α t : ℝ) : 0 ≤ expKernel3D α t := by
  by_cases ht : t ∈ radialDomain
  · rw [expKernel3D_of_mem ht]
    exact div_nonneg (mul_nonneg (rho3D_pos α).le (Real.exp_pos _).le)
      (mul_nonneg (by positivity) (mem_radialDomain.mp ht).1.le)
  · rw [expKernel3D_of_notMem ht]

private theorem integral_pow_mul_expKernel3D (α : ℝ) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    ∫ t in a..b, t ^ (k + 1) * expKernel3D α t =
      (rho3D α / (2 * Real.pi)) * ∫ t in a..b, t ^ k * Real.exp (α * t) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ b by rw [ae_iff]; simp] with t htb ht_mem
  rw [uIoc_of_le hab] at ht_mem
  have ht_pos : 0 < t := lt_of_le_of_lt ha ht_mem.1
  rw [expKernel3D_of_mem (mem_radialDomain.mpr
    ⟨ht_pos, lt_of_lt_of_le (lt_of_le_of_ne ht_mem.2 htb) hb⟩), pow_succ]
  field_simp [ht_pos.ne', Real.pi_pos.ne']

private theorem integral_sq_expKernel3D (α : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    ∫ t in (0 : ℝ)..s, t ^ 2 * expKernel3D α t =
      (rho3D α / (2 * Real.pi)) * ∫ t in (0 : ℝ)..s, t * Real.exp (α * t) := by
  simpa [pow_one] using integral_pow_mul_expKernel3D α 1 le_rfl hs0 hs1

private theorem setIntegral_radialDomain_eq (f : ℝ → ℝ) :
    ∫ t in radialDomain, f t = ∫ t in (0 : ℝ)..(1 / 2), f t := by
  rw [radialDomain_eq_Ioo, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

/-- Normalization of `expKernel3D α` in `L¹(ℝ³)`: `S_2 ∫_Ω t² ω_α(t) dt = 1`. -/
theorem expKernel3D_norm_L1 (α : ℝ) :
    sphereArea 3 * ∫ t in radialDomain, t ^ 2 * expKernel3D α t = 1 := by
  rw [setIntegral_radialDomain_eq, integral_sq_expKernel3D α (by norm_num) le_rfl,
    integral_mul_exp_Icc, sphereArea_three]
  by_cases hα : α = 0
  · subst hα; simp only [↓reduceIte, rho3D_zero]; field_simp [Real.pi_pos.ne']; ring
  · simp only [hα, ↓reduceIte]; rw [rho3D_of_ne_zero hα, show α * (1 / 2 : ℝ) = α / 2 by ring]
    field_simp [hα, (denom3D_pos hα).ne', Real.pi_pos.ne']; ring

/-- The exponential weight `w_α(t) = ρ_α e^{α t} / (2 π)` satisfies `IsNormalizedRadialWeight`
for `n = 3, ν = 1/2`. -/
theorem isNormalizedRadialWeight_expKernel3D (α : ℝ) :
    IsNormalizedRadialWeight 3 (1 / 2)
      (fun t ↦ rho3D α * Real.exp (α * t) / (2 * Real.pi)) := by
  rw [isNormalizedRadialWeight_iff]
  refine ⟨?_, ae_of_all _ fun t ↦ div_nonneg (mul_nonneg (rho3D_pos α).le (Real.exp_pos _).le)
    (by positivity), ?_⟩
  · rw [radialDomain_eq_Ioo]
    exact ((by fun_prop : Continuous fun t ↦ rho3D α * Real.exp (α * t) / (2 * Real.pi))
      |>.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1 / 2)).mono_set Ioo_subset_Icc_self
  · simp_rw [show (3 : ℕ) - 1 = 2 by decide, ← expKernel3D_eq_kernelOfWeight]
    exact expKernel3D_norm_L1 α

/-! ### Part 2: Explicit 3D Laplacian double integrals `lapR1ThreeD` and `lapR2ThreeD` -/

/-- Explicit formula for `A_3 R_{α,1}(r)` on `0 < r < 1/2` (extended continuously to `α = 0`). -/
def lapR1ThreeD (α r : ℝ) : ℝ :=
  if α = 0 then 32 - 48 * r
  else (2 * (rho3D α) ^ 2 / (α ^ 2 * r)) *
    (Real.exp α - Real.exp (α * (1 - r)) - α * r * Real.exp (α * r))

/-- Defining equation for `lapR1ThreeD`. -/
theorem lapR1_3D_def (α r : ℝ) :
    lapR1ThreeD α r =
      if α = 0 then 32 - 48 * r
      else (2 * (rho3D α) ^ 2 / (α ^ 2 * r)) *
        (Real.exp α - Real.exp (α * (1 - r)) - α * r * Real.exp (α * r)) := by
  rw [lapR1ThreeD]

/-- Explicit formula for `A_3 R_{α,2}(r)` on `1/2 ≤ r ≤ 1` (extended continuously to `α = 0`). -/
def lapR2ThreeD (α r : ℝ) : ℝ :=
  if α = 0 then 16 * (1 - r) ^ 2 / r
  else (2 * (rho3D α) ^ 2 / (α ^ 2 * r)) *
    (Real.exp α - Real.exp (α * r) - α * (1 - r) * Real.exp (α * r))

/-- Defining equation for `lapR2ThreeD`. -/
theorem lapR2_3D_def (α r : ℝ) :
    lapR2ThreeD α r =
      if α = 0 then 16 * (1 - r) ^ 2 / r
      else (2 * (rho3D α) ^ 2 / (α ^ 2 * r)) *
        (Real.exp α - Real.exp (α * r) - α * (1 - r) * Real.exp (α * r)) := by
  rw [lapR2ThreeD]

private theorem doubleIntegral_expKernel3D (α : ℝ) {a b : ℝ} {l u : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hlu : ∀ s ∈ Ioc a b, 0 ≤ l s ∧ l s ≤ u s ∧ u s ≤ 1 / 2) :
    ∫ s in a..b, ∫ t in (l s)..(u s), s * expKernel3D α s * (t * expKernel3D α t) =
      (rho3D α / (2 * Real.pi)) ^ 2 *
        ∫ s in a..b, Real.exp (α * s) * ∫ t in (l s)..(u s), Real.exp (α * t) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ b by rw [ae_iff]; simp] with s hsb hs_mem
  rw [uIoc_of_le hab] at hs_mem
  have hs_pos : 0 < s := lt_of_le_of_lt ha hs_mem.1
  have h1 : ∫ t in (l s)..(u s), t * expKernel3D α t =
      (rho3D α / (2 * Real.pi)) * ∫ t in (l s)..(u s), Real.exp (α * t) := by
    simpa [pow_zero, pow_one, one_mul] using
      integral_pow_mul_expKernel3D α 0 (hlu s hs_mem).1 (hlu s hs_mem).2.1 (hlu s hs_mem).2.2
  rw [intervalIntegral.integral_const_mul, h1, expKernel3D_of_mem (mem_radialDomain.mpr
    ⟨hs_pos, lt_of_lt_of_le (lt_of_le_of_ne hs_mem.2 hsb) hb⟩)]
  field_simp [hs_pos.ne', Real.pi_pos.ne']

private theorem integral_linear (c d a b : ℝ) :
    ∫ s in a..b, (c * s + d) = c * (b ^ 2 - a ^ 2) / 2 + d * (b - a) := by
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ c * x).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]; ring

/-- Double-integral evaluation for `A_3 R_{α,1}(r)` on `0 < r < 1/2`. -/
theorem lapR1_3D_eq_doubleIntegral (α : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    (8 * Real.pi ^ 2 / r) *
      ((∫ s in (0 : ℝ)..(1 / 2), ∫ t in (0 : ℝ)..(1 / 2),
          s * expKernel3D α s * (t * expKernel3D α t)) -
        2 * (∫ s in r..(1 / 2), ∫ t in (0 : ℝ)..(s - r),
          s * expKernel3D α s * (t * expKernel3D α t)) -
        (∫ s in (0 : ℝ)..r, ∫ t in (0 : ℝ)..(r - s),
          s * expKernel3D α s * (t * expKernel3D α t))) =
      lapR1ThreeD α r := by
  rw [doubleIntegral_expKernel3D α le_rfl (by norm_num) le_rfl
      (fun _ _ ↦ ⟨le_rfl, by norm_num, le_rfl⟩),
    doubleIntegral_expKernel3D α hr0.le hr1.le le_rfl
      (fun s hs ↦ ⟨le_rfl, by linarith [hs.1], by linarith [hs.2]⟩),
    doubleIntegral_expKernel3D α le_rfl hr0.le hr1.le
      (fun s hs ↦ ⟨le_rfl, by linarith [hs.2], by linarith [hs.1]⟩), lapR1_3D_def]
  by_cases hα : α = 0
  · subst hα
    simp only [zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, sub_zero, rho3D_zero, ↓reduceIte]
    rw [show (fun s : ℝ ↦ s - r) = fun s ↦ 1 * s + (-r) by ext; ring, integral_linear,
      show (fun s : ℝ ↦ r - s) = fun s ↦ (-1) * s + r by ext; ring, integral_linear]
    field_simp [Real.pi_pos.ne', hr0.ne']; ring
  · simp only [hα, ↓reduceIte]
    have hJ1 : ∫ s in (0 : ℝ)..(1 / 2), Real.exp (α * s) * ∫ t in (0 : ℝ)..(1 / 2),
        Real.exp (α * t) = ((Real.exp (α / 2) - 1) / α) ^ 2 := by
      rw [integral_exp_mul hα, intervalIntegral.integral_mul_const, integral_exp_mul hα]
      simp only [mul_zero, Real.exp_zero, show α * (1 / 2 : ℝ) = α / 2 by ring]; ring
    have hJ2 : ∫ s in r..(1 / 2), Real.exp (α * s) * ∫ t in (0 : ℝ)..(s - r),
        Real.exp (α * t) = ((Real.exp (α * (1 - r)) - Real.exp (α * r)) / (2 * α) -
          (Real.exp (α / 2) - Real.exp (α * r)) / α) / α := by
      rw [show (fun s : ℝ ↦ Real.exp (α * s) * ∫ t in (0 : ℝ)..(s - r), Real.exp (α * t)) =
          fun s ↦ (Real.exp (-(α * r)) * Real.exp ((2 * α) * s) - Real.exp (α * s)) / α by
        ext s; rw [integral_exp_mul hα]; simp only [mul_zero, Real.exp_zero]
        rw [show Real.exp (-(α * r)) * Real.exp (2 * α * s) =
            Real.exp (α * s) * Real.exp (α * (s - r)) by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]; ring,
        intervalIntegral.integral_div, intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun s ↦ Real.exp (-(α * r)) * Real.exp (2 * α * s))
            |>.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun s ↦ Real.exp (α * s)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_exp_mul (mul_ne_zero two_ne_zero hα),
        integral_exp_mul hα, show α * (1 / 2 : ℝ) = α / 2 by ring,
        show Real.exp (-(α * r)) *
            ((Real.exp (2 * α * (1 / 2)) - Real.exp (2 * α * r)) / (2 * α)) =
            (Real.exp (α * (1 - r)) - Real.exp (α * r)) / (2 * α) by
          rw [mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
          congr 2 <;> congr 1 <;> ring]
    have hJ3 : ∫ s in (0 : ℝ)..r, Real.exp (α * s) * ∫ t in (0 : ℝ)..(r - s),
        Real.exp (α * t) = (r * Real.exp (α * r) - (Real.exp (α * r) - 1) / α) / α := by
      rw [show (fun s : ℝ ↦ Real.exp (α * s) * ∫ t in (0 : ℝ)..(r - s), Real.exp (α * t)) =
          fun s ↦ (Real.exp (α * r) - Real.exp (α * s)) / α by
        ext s; rw [integral_exp_mul hα]; simp only [mul_zero, Real.exp_zero]
        rw [mul_div_assoc', mul_sub, mul_one, ← Real.exp_add,
          show α * s + α * (r - s) = α * r by ring],
        intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun s ↦ Real.exp (α * s)).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_exp_mul hα]
      simp only [mul_zero, Real.exp_zero]
    rw [hJ1, hJ2, hJ3, exp_eq_sq_half α]; field_simp [hα, Real.pi_pos.ne', hr0.ne']; ring

/-- Double-integral evaluation for `A_3 R_{α,2}(r)` on `1/2 ≤ r ≤ 1`. -/
theorem lapR2_3D_eq_doubleIntegral (α : ℝ) {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 1) :
    (8 * Real.pi ^ 2 / r) *
      (∫ s in (r - 1 / 2)..(1 / 2), ∫ t in (r - s)..(1 / 2),
        s * expKernel3D α s * (t * expKernel3D α t)) =
      lapR2ThreeD α r := by
  have hr0 : 0 < r := by linarith
  rw [doubleIntegral_expKernel3D α (by linarith) (by linarith) le_rfl
    (fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1], le_rfl⟩), lapR2_3D_def]
  by_cases hα : α = 0
  · subst hα
    simp only [zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, rho3D_zero, ↓reduceIte]
    rw [show (fun s : ℝ ↦ 1 / 2 - (r - s)) = fun s ↦ 1 * s + (1 / 2 - r) by ext; ring,
      integral_linear]
    field_simp [Real.pi_pos.ne', hr0.ne']; ring
  · simp only [hα, ↓reduceIte]
    rw [show (fun s : ℝ ↦ Real.exp (α * s) * ∫ t in (r - s)..(1 / 2), Real.exp (α * t)) =
        fun s ↦ (Real.exp (α / 2) * Real.exp (α * s) - Real.exp (α * r)) / α by
      ext s; rw [integral_exp_mul hα, mul_div_assoc', mul_sub,
        show Real.exp (α * s) * Real.exp (α * (1 / 2)) = Real.exp (α / 2) * Real.exp (α * s) by
          rw [mul_comm, show α * (1 / 2 : ℝ) = α / 2 by ring],
        show Real.exp (α * s) * Real.exp (α * (r - s)) = Real.exp (α * r) by
          rw [← Real.exp_add]; congr 1; ring],
      intervalIntegral.integral_div, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s ↦ Real.exp (α / 2) * Real.exp (α * s))
          |>.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_exp_mul hα,
      intervalIntegral.integral_const, smul_eq_mul,
      show Real.exp (α / 2) * ((Real.exp (α * (1 / 2)) - Real.exp (α * (r - 1 / 2))) / α) =
          (Real.exp α - Real.exp (α * r)) / α by
        rw [mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
        congr 2 <;> congr 1 <;> ring]
    field_simp [hα, Real.pi_pos.ne', hr0.ne']; ring

/-! ### Part 3: Closed-form potentials `R_{α,1}(r)`, `R_{α,2}(r)` and `G_{3, ω_α}(r)` -/

/-- Closed-form inner radial potential `R_{α,1}(r)` on `0 < r < 1/2` (`α ≠ 0`, lines 587–604). -/
def r1ThreeD (α r : ℝ) : ℝ :=
  1 + (2 * (rho3D α) ^ 2 / α ^ 2) *
    (Real.exp α / 2 * (1 - r)
      + Real.exp α / α ^ 2 * (2 - 2 * Real.exp (-α / 2) - (1 - Real.exp (-α * r)) / r)
      - 2 / α ^ 2 * (2 - 2 * Real.exp (α / 2) - (1 - Real.exp (α * r)) / r)
      - 1 / α * (Real.exp (α / 2) - Real.exp (α * r))
      + (3 + α) / α ^ 2 * (-1 - Real.exp α + 2 * Real.exp (α / 2))
      + 1 / α * (Real.exp α - Real.exp (α / 2))
      - 1 / α ^ 2 * (Real.exp α - Real.exp (α / 2) * (2 * α - 4) - α - 5))

/-- Defining equation for `r1ThreeD`. -/
theorem R1_3D_def (α r : ℝ) :
    r1ThreeD α r = 1 + (2 * (rho3D α) ^ 2 / α ^ 2) *
      (Real.exp α / 2 * (1 - r)
        + Real.exp α / α ^ 2 * (2 - 2 * Real.exp (-α / 2) - (1 - Real.exp (-α * r)) / r)
        - 2 / α ^ 2 * (2 - 2 * Real.exp (α / 2) - (1 - Real.exp (α * r)) / r)
        - 1 / α * (Real.exp (α / 2) - Real.exp (α * r))
        + (3 + α) / α ^ 2 * (-1 - Real.exp α + 2 * Real.exp (α / 2))
        + 1 / α * (Real.exp α - Real.exp (α / 2))
        - 1 / α ^ 2 * (Real.exp α - Real.exp (α / 2) * (2 * α - 4) - α - 5)) := by
  rw [r1ThreeD]

/-- Closed-form middle radial potential `R_{α,2}(r)` on `1/2 ≤ r ≤ 1` (`α ≠ 0`, lines 606–612). -/
def r2ThreeD (α r : ℝ) : ℝ :=
  1 + (2 * (rho3D α) ^ 2 / α ^ 2) *
    (Real.exp α / 2 * (1 - r)
      + (3 + α) / α ^ 2 * (1 - Real.exp α - (1 - Real.exp (α * r)) / r)
      + 1 / α * (Real.exp α - Real.exp (α * r))
      + (1 - r⁻¹) / α ^ 2 * (Real.exp α - Real.exp (α / 2) * (2 * α - 4) - α - 5))

/-- Defining equation for `r2ThreeD`. -/
theorem R2_3D_def (α r : ℝ) :
    r2ThreeD α r = 1 + (2 * (rho3D α) ^ 2 / α ^ 2) *
      (Real.exp α / 2 * (1 - r)
        + (3 + α) / α ^ 2 * (1 - Real.exp α - (1 - Real.exp (α * r)) / r)
        + 1 / α * (Real.exp α - Real.exp (α * r))
        + (1 - r⁻¹) / α ^ 2 * (Real.exp α - Real.exp (α / 2) * (2 * α - 4) - α - 5)) := by
  rw [r2ThreeD]

/-- Piecewise closed-form formula for the averaged 3D fundamental solution `G_{3, ω_α}(r)`. -/
def g3ExpClosedForm (α r : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * (if r < 1 / 2 then r1ThreeD α r else if r ≤ 1 then r2ThreeD α r else r⁻¹)

/-- Defining equation for `g3ExpClosedForm`. -/
theorem G3_exp_closedForm_def (α r : ℝ) :
    g3ExpClosedForm α r =
      (4 * Real.pi)⁻¹ *
        (if r < 1 / 2 then r1ThreeD α r else if r ≤ 1 then r2ThreeD α r else r⁻¹) := by
  rw [g3ExpClosedForm]

private def radialModel (C a b c d e α r : ℝ) : ℝ :=
  C + a * r + b * ((1 - Real.exp (-α * r)) / r) + c * ((1 - Real.exp (α * r)) / r) +
    d * Real.exp (α * r) + e * r⁻¹

private theorem hasDerivAt_one_sub_exp_div (c : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (c * u)) / u)
      ((-1 + Real.exp (c * r) - c * r * Real.exp (c * r)) / r ^ 2) r :=
  (((hasDerivAt_exp_mul c r).const_sub 1).div (hasDerivAt_id' r) hr).congr_deriv
    (by field_simp [hr]; ring)

private theorem hasDerivAt_radialModel (C a b c d e α : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialModel C a b c d e α)
      (a + b * ((-1 + Real.exp (-α * r) + α * r * Real.exp (-α * r)) / r ^ 2) +
        c * ((-1 + Real.exp (α * r) - α * r * Real.exp (α * r)) / r ^ 2) +
        d * (α * Real.exp (α * r)) - e / r ^ 2) r :=
  (((((((hasDerivAt_id' r).const_mul a).const_add C).congr_deriv (by ring)).add
    ((hasDerivAt_one_sub_exp_div (-α) hr).const_mul b)).add
    ((hasDerivAt_one_sub_exp_div α hr).const_mul c)).add
    ((hasDerivAt_exp_mul α r).const_mul d)).add
    ((hasDerivAt_inv hr).const_mul e) |>.congr_deriv (by ring)

private theorem radialLaplacian_radialModel (C a b c d e α : ℝ) {r : ℝ} (hr0 : 0 < r) :
    -(r ^ (-2 : ℝ)) * deriv (fun u ↦ u ^ 2 * deriv (radialModel C a b c d e α) u) r =
      -(2 * a - b * α ^ 2 * Real.exp (-α * r) - c * α ^ 2 * Real.exp (α * r) +
        d * (2 * α + α ^ 2 * r) * Real.exp (α * r)) / r := by
  have hr : r ≠ 0 := hr0.ne'
  rw [rpow_neg_two hr0.le]
  have hev : (fun u ↦ u ^ 2 * deriv (radialModel C a b c d e α) u) =ᶠ[𝓝 r]
      fun u ↦ a * u ^ 2 + b * (-1 + Real.exp (-α * u) + α * u * Real.exp (-α * u)) +
        c * (-1 + Real.exp (α * u) - α * u * Real.exp (α * u)) +
        d * α * u ^ 2 * Real.exp (α * u) - e := by
    filter_upwards [eventually_ne_nhds hr] with u hu
    rw [(hasDerivAt_radialModel C a b c d e α hu).deriv]; field_simp [hu]
  have hl : HasDerivAt (fun u : ℝ ↦ α * u) α r :=
    ((hasDerivAt_id' r).const_mul α).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u : ℝ ↦ a * u ^ 2) (2 * a * r) r :=
    ((hasDerivAt_pow 2 r).const_mul a).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ b * (-1 + Real.exp (-α * u) + α * u * Real.exp (-α * u)))
      (-b * α ^ 2 * r * Real.exp (-α * r)) r :=
    ((((hasDerivAt_exp_mul (-α) r).const_add (-1)).add
      (hl.mul (hasDerivAt_exp_mul (-α) r))).const_mul b).congr_deriv (by ring)
  have h3 : HasDerivAt (fun u : ℝ ↦ c * (-1 + Real.exp (α * u) - α * u * Real.exp (α * u)))
      (-c * α ^ 2 * r * Real.exp (α * r)) r :=
    ((((hasDerivAt_exp_mul α r).const_add (-1)).sub
      (hl.mul (hasDerivAt_exp_mul α r))).const_mul c).congr_deriv (by ring)
  have h4 : HasDerivAt (fun u : ℝ ↦ d * α * u ^ 2 * Real.exp (α * u))
      (d * (2 * α * r + α ^ 2 * r ^ 2) * Real.exp (α * r)) r :=
    (((hasDerivAt_pow 2 r).const_mul (d * α)).mul (hasDerivAt_exp_mul α r)).congr_deriv (by ring)
  rw [(((((h1.add h2).add h3).add h4).sub_const e).congr_of_eventuallyEq hev).deriv]
  field_simp [hr]; ring

private theorem R1_3D_eq_radialModel (α : ℝ) :
    r1ThreeD α = radialModel
      (1 + (2 * (rho3D α) ^ 2 / α ^ 2) *
        (Real.exp α / 2 + Real.exp α / α ^ 2 * (2 - 2 * Real.exp (-α / 2)) -
          2 / α ^ 2 * (2 - 2 * Real.exp (α / 2)) - 1 / α * Real.exp (α / 2) +
          (3 + α) / α ^ 2 * (-1 - Real.exp α + 2 * Real.exp (α / 2)) +
          1 / α * (Real.exp α - Real.exp (α / 2)) -
          1 / α ^ 2 * (Real.exp α - Real.exp (α / 2) * (2 * α - 4) - α - 5)))
      (-(2 * (rho3D α) ^ 2 / α ^ 2) * (Real.exp α / 2))
      (-(2 * (rho3D α) ^ 2 / α ^ 2) * (Real.exp α / α ^ 2))
      ((2 * (rho3D α) ^ 2 / α ^ 2) * (2 / α ^ 2))
      ((2 * (rho3D α) ^ 2 / α ^ 2) * (1 / α)) 0 α := by
  ext r; rw [R1_3D_def]; dsimp only [radialModel]; ring

private theorem R2_3D_eq_radialModel (α : ℝ) :
    r2ThreeD α = radialModel
      (1 + (2 * (rho3D α) ^ 2 / α ^ 2) *
        (Real.exp α / 2 + (3 + α) / α ^ 2 * (1 - Real.exp α) + 1 / α * Real.exp α +
          1 / α ^ 2 * (Real.exp α - Real.exp (α / 2) * (2 * α - 4) - α - 5)))
      (-(2 * (rho3D α) ^ 2 / α ^ 2) * (Real.exp α / 2))
      0
      (-(2 * (rho3D α) ^ 2 / α ^ 2) * ((3 + α) / α ^ 2))
      (-(2 * (rho3D α) ^ 2 / α ^ 2) * (1 / α))
      (-(2 * (rho3D α) ^ 2 / α ^ 2) *
        (1 / α ^ 2 * (Real.exp α - Real.exp (α / 2) * (2 * α - 4) - α - 5))) α := by
  ext r; rw [R2_3D_def]; dsimp only [radialModel]; ring

/-- Radial 3D Laplacian ODE for `r1ThreeD α` (`α ≠ 0`, `r > 0`, in particular on `(0, 1/2)`):
`-r⁻² (d/dr)(r² R'_{α,1}(r)) = A_3 R_{α,1}(r)`. -/
theorem radialLaplacian_R1_3D {α : ℝ} (hα : α ≠ 0) {r : ℝ} (hr0 : 0 < r) :
    -(r ^ (-2 : ℝ)) * deriv (fun u ↦ u ^ 2 * deriv (r1ThreeD α) u) r = lapR1ThreeD α r := by
  rw [R1_3D_eq_radialModel α, radialLaplacian_radialModel _ _ _ _ _ _ _ hr0, lapR1_3D_def]
  simp only [hα, ↓reduceIte]
  rw [show Real.exp (α * (1 - r)) = Real.exp α * Real.exp (-α * r) by
    rw [← Real.exp_add]; congr 1; ring]
  field_simp [hα, hr0.ne']; ring

/-- Radial 3D Laplacian ODE for `r2ThreeD α` (`α ≠ 0`, `r > 0`, in particular on `(1/2, 1)`):
`-r⁻² (d/dr)(r² R'_{α,2}(r)) = A_3 R_{α,2}(r)`. -/
theorem radialLaplacian_R2_3D {α : ℝ} (hα : α ≠ 0) {r : ℝ} (hr0 : 0 < r) :
    -(r ^ (-2 : ℝ)) * deriv (fun u ↦ u ^ 2 * deriv (r2ThreeD α) u) r = lapR2ThreeD α r := by
  rw [R2_3D_eq_radialModel α, radialLaplacian_radialModel _ _ _ _ _ _ _ hr0, lapR2_3D_def]
  simp only [hα, ↓reduceIte]; field_simp [hα, hr0.ne']; ring

/-- First `C¹` gluing condition at `r = 1/2`: `R_{α,1}(1/2) = R_{α,2}(1/2)`. -/
theorem R1_3D_half_eq_R2_3D_half {α : ℝ} (hα : α ≠ 0) :
    r1ThreeD α (1 / 2) = r2ThreeD α (1 / 2) := by
  rw [R1_3D_def, R2_3D_def, show -α * (1 / 2 : ℝ) = -α / 2 by ring,
    show α * (1 / 2 : ℝ) = α / 2 by ring]
  field_simp [hα]; ring

/-- Second `C¹` gluing condition at `r = 1/2`: `R'_{α,1}(1/2) = R'_{α,2}(1/2)`. -/
theorem deriv_R1_3D_half_eq_deriv_R2_3D_half {α : ℝ} (hα : α ≠ 0) :
    deriv (r1ThreeD α) (1 / 2) = deriv (r2ThreeD α) (1 / 2) := by
  rw [R1_3D_eq_radialModel α, R2_3D_eq_radialModel α,
    (hasDerivAt_radialModel _ _ _ _ _ _ _ (by norm_num)).deriv,
    (hasDerivAt_radialModel _ _ _ _ _ _ _ (by norm_num)).deriv,
    show -α * (1 / 2 : ℝ) = -(α / 2) by ring, show α * (1 / 2 : ℝ) = α / 2 by ring,
    Real.exp_neg, exp_eq_sq_half α]
  field_simp [hα, (Real.exp_pos (α / 2)).ne']; ring

/-- First outer boundary condition at `r = 1`: `R_{α,2}(1) = 1`. -/
theorem R2_3D_one (α : ℝ) : r2ThreeD α 1 = 1 := by
  rw [R2_3D_def]; simp

/-- Second outer boundary condition at `r = 1`: `R'_{α,2}(1) = -1` for `α ≠ 0`. -/
theorem deriv_R2_3D_one {α : ℝ} (hα : α ≠ 0) : deriv (r2ThreeD α) 1 = -1 := by
  rw [R2_3D_eq_radialModel α, (hasDerivAt_radialModel _ _ _ _ _ _ _ one_ne_zero).deriv,
    rho3D_of_ne_zero hα]
  simp only [mul_one, one_pow, div_one]
  rw [exp_eq_sq_half α]; field_simp [hα, (denom3D_pos hα).ne']; ring

/-! ### Part 4: Zero-value functionals `φ_α` and `ψ_α` -/

/-- Zero-value functional `φ_α = G_{3, ω_α}(0)` (extended continuously by `φ_0 = 2 / (3 π)`). -/
def phi3D (α : ℝ) : ℝ :=
  if α = 0 then 2 / (3 * Real.pi)
  else (α / (2 * Real.pi)) * (Real.exp α * (α - 3) + 4 * Real.exp (α / 2) - 1) /
    ((Real.exp (α / 2) * (α - 2) + 2) ^ 2)

/-- Defining equation for `phi3D`. -/
theorem phi3D_def (α : ℝ) :
    phi3D α =
      if α = 0 then 2 / (3 * Real.pi)
      else (α / (2 * Real.pi)) * (Real.exp α * (α - 3) + 4 * Real.exp (α / 2) - 1) /
        ((Real.exp (α / 2) * (α - 2) + 2) ^ 2) := by
  rw [phi3D]

/-- Value of `phi3D` at `α = 0`. -/
@[simp]
theorem phi3D_zero : phi3D 0 = 2 / (3 * Real.pi) := by
  rw [phi3D_def]; simp

/-- Value of `phi3D` for `α ≠ 0`. -/
theorem phi3D_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    phi3D α = (α / (2 * Real.pi)) * (Real.exp α * (α - 3) + 4 * Real.exp (α / 2) - 1) /
      ((Real.exp (α / 2) * (α - 2) + 2) ^ 2) := by
  rw [phi3D_def]; simp [hα]

/-- Squared `L²`-norm / zero-Laplacian functional `ψ_α = ‖ω_α‖_{L²(ℝ³)}²` (extended continuously
by `ψ_0 = 8 / π`). -/
def psi3D (α : ℝ) : ℝ :=
  if α = 0 then 8 / Real.pi
  else (α ^ 3 / (2 * Real.pi)) * (Real.exp α - 1) /
    ((Real.exp (α / 2) * (α - 2) + 2) ^ 2)

/-- Defining equation for `psi3D`. -/
theorem psi3D_def (α : ℝ) :
    psi3D α =
      if α = 0 then 8 / Real.pi
      else (α ^ 3 / (2 * Real.pi)) * (Real.exp α - 1) /
        ((Real.exp (α / 2) * (α - 2) + 2) ^ 2) := by
  rw [psi3D]

/-- Value of `psi3D` at `α = 0`. -/
@[simp]
theorem psi3D_zero : psi3D 0 = 8 / Real.pi := by
  rw [psi3D_def]; simp

/-- Value of `psi3D` for `α ≠ 0`. -/
theorem psi3D_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    psi3D α = (α ^ 3 / (2 * Real.pi)) * (Real.exp α - 1) /
      ((Real.exp (α / 2) * (α - 2) + 2) ^ 2) := by
  rw [psi3D_def]; simp [hα]

private theorem tendsto_one_sub_exp_div_zero (c : ℝ) :
    Tendsto (fun r : ℝ ↦ (1 - Real.exp (c * r)) / r) (𝓝[>] 0) (𝓝 (-c)) := by
  have hd : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (c * r)) (-c) 0 := by
    simpa using (hasDerivAt_exp_mul c 0).const_sub 1
  simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right

private theorem tendsto_radialModel_zero (C a b c d α : ℝ) :
    Tendsto (radialModel C a b c d 0 α) (𝓝[>] 0) (𝓝 (C + b * α - c * α + d)) := by
  have h0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun r : ℝ ↦ (1 - Real.exp (-α * r)) / r) (𝓝[>] 0) (𝓝 α) := by
    simpa using tendsto_one_sub_exp_div_zero (-α)
  have h3 : Tendsto (fun r : ℝ ↦ Real.exp (α * r)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (α * r)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim := (((tendsto_const_nhds (x := C)).add (h0.const_mul a)).add (h1.const_mul b)).add
    ((tendsto_one_sub_exp_div_zero α).const_mul c) |>.add (h3.const_mul d)
  rw [show radialModel C a b c d 0 α = fun r ↦ C + a * r + b * ((1 - Real.exp (-α * r)) / r) +
      c * ((1 - Real.exp (α * r)) / r) + d * Real.exp (α * r) by
    ext r; dsimp only [radialModel]; ring]
  convert hlim using 2; ring

/-- Right limit at `r = 0` of the closed-form potential `(4 π)⁻¹ R_{α,1}(r)` equals `φ_α`. -/
theorem tendsto_R1_3D_zero {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun r ↦ (4 * Real.pi)⁻¹ * r1ThreeD α r) (𝓝[>] 0) (𝓝 (phi3D α)) := by
  rw [R1_3D_eq_radialModel α, phi3D_of_ne_zero hα]
  convert (tendsto_radialModel_zero _ _ _ _ _ α).const_mul (4 * Real.pi)⁻¹ using 2
  rw [rho3D_of_ne_zero hα, show -α / 2 = -(α / 2) by ring, Real.exp_neg, exp_eq_sq_half α]
  have hd' : Real.exp (α / 2) * (α - 2) + 2 ≠ 0 := by linarith [denom3D_pos hα]
  field_simp [hα, (denom3D_pos hα).ne', hd', (Real.exp_pos (α / 2)).ne', Real.pi_pos.ne']; ring

/-- Right limit at `r = 0` of `(4 π)⁻¹ A_3 R_{α,1}(r)` equals `ψ_α`. -/
theorem tendsto_lapR1_3D_zero (α : ℝ) :
    Tendsto (fun r ↦ (4 * Real.pi)⁻¹ * lapR1ThreeD α r) (𝓝[>] 0) (𝓝 (psi3D α)) := by
  by_cases hα : α = 0
  · subst hα; rw [psi3D_zero]
    rw [show (fun r ↦ (4 * Real.pi)⁻¹ * lapR1ThreeD 0 r) =
        fun r ↦ (4 * Real.pi)⁻¹ * (32 - 48 * r) by ext r; rw [lapR1_3D_def]; simp]
    convert (((by fun_prop : Continuous fun r : ℝ ↦ (4 * Real.pi)⁻¹ * (32 - 48 * r)).tendsto
      0).mono_left nhdsWithin_le_nhds) using 2
    field_simp [Real.pi_pos.ne']; ring
  · rw [psi3D_of_ne_zero hα]
    have hev : (fun r ↦ (4 * Real.pi)⁻¹ * lapR1ThreeD α r) =ᶠ[𝓝[>] 0] fun r ↦
        (4 * Real.pi)⁻¹ * (2 * (rho3D α) ^ 2 / α ^ 2) *
          (Real.exp α * ((1 - Real.exp (-α * r)) / r) - α * Real.exp (α * r)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [lapR1_3D_def]; simp only [hα, ↓reduceIte]
      rw [show Real.exp (α * (1 - r)) = Real.exp α * Real.exp (-α * r) by
        rw [← Real.exp_add]; congr 1; ring]
      field_simp [hα, hr.ne', Real.pi_pos.ne']
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun r : ℝ ↦ (1 - Real.exp (-α * r)) / r) (𝓝[>] 0) (𝓝 α) := by
      simpa using tendsto_one_sub_exp_div_zero (-α)
    have h2 : Tendsto (fun r : ℝ ↦ Real.exp (α * r)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (α * r)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    convert (((h1.const_mul (Real.exp α)).sub (h2.const_mul α)).const_mul
      ((4 * Real.pi)⁻¹ * (2 * (rho3D α) ^ 2 / α ^ 2))) using 2
    rw [rho3D_of_ne_zero hα]
    have hd' : Real.exp (α / 2) * (α - 2) + 2 ≠ 0 := by linarith [denom3D_pos hα]
    field_simp [hα, (denom3D_pos hα).ne', hd', Real.pi_pos.ne']; ring

private theorem continuousWithinAt_Icc_zero_of_Ioi {f : ℝ → ℝ} {a L : ℝ}
    (hf0 : f 0 = L) (hlim : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    ContinuousWithinAt f (Icc 0 a) 0 := by
  rw [ContinuousWithinAt, hf0, Metric.tendsto_nhds]; intro ε hε
  have h1 := Metric.tendsto_nhds.mp hlim ε hε
  rw [eventually_nhdsWithin_iff] at h1 ⊢
  filter_upwards [h1] with u hu hu_icc
  by_cases hu0 : u = 0
  · subst hu0; simpa [hf0] using hε
  · exact hu (lt_of_le_of_ne hu_icc.1 (Ne.symm hu0))

private theorem continuousOn_greenZeroVal2_integrand (α : ℝ) :
    ContinuousOn
      (fun s : ℝ ↦ s ^ (-2 : ℝ) * (∫ t in (0 : ℝ)..s, t ^ 2 * expKernel3D α t) ^ 2)
      (Icc 0 (1 / 2)) := by
  by_cases hα : α = 0
  · subst hα
    refine (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 / Real.pi ^ 2).continuousOn.congr ?_
    intro s hs; dsimp only
    rw [integral_sq_expKernel3D 0 hs.1 hs.2, integral_mul_exp_Icc]
    simp only [↓reduceIte, rho3D_zero]
    by_cases hs0 : s = 0
    · subst hs0; simp
    · rw [rpow_neg_two hs.1]; field_simp [hs0, Real.pi_pos.ne']; ring
  · set g : ℝ → ℝ := fun s ↦ (rho3D α / (2 * Real.pi * α ^ 2)) ^ 2 *
      (s ^ (-2 : ℝ) * ((α * s - 1) * Real.exp (α * s) + 1) ^ 2)
    have hcongr :
        EqOn (fun s : ℝ ↦ s ^ (-2 : ℝ) * (∫ t in (0 : ℝ)..s, t ^ 2 * expKernel3D α t) ^ 2)
          g (Icc 0 (1 / 2)) := fun s hs ↦ by
      dsimp only [g]; rw [integral_sq_expKernel3D α hs.1 hs.2, integral_mul_exp_Icc]
      simp only [hα, ↓reduceIte]; ring
    refine (show ContinuousOn g (Icc 0 (1 / 2)) from fun s _ ↦ ?_).congr hcongr
    by_cases hs0 : s = 0
    · subst hs0
      refine continuousWithinAt_Icc_zero_of_Ioi (L := 0) (by simp [g]) ?_
      have hd : HasDerivAt (fun u : ℝ ↦ (α * u - 1) * Real.exp (α * u) + 1) 0 0 :=
        ((((((hasDerivAt_id' (0 : ℝ)).const_mul α).sub_const 1).congr_deriv (by ring)).mul
          (hasDerivAt_exp_mul α 0)).add_const 1).congr_deriv (by simp)
      have hq : Tendsto (fun u : ℝ ↦ ((α * u - 1) * Real.exp (α * u) + 1) / u)
          (𝓝[>] 0) (𝓝 0) := by
        simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
      refine (show Tendsto (fun u : ℝ ↦ (rho3D α / (2 * Real.pi * α ^ 2)) ^ 2 *
          (((α * u - 1) * Real.exp (α * u) + 1) / u) ^ 2) (𝓝[>] 0) (𝓝 0) by
        simpa using (hq.pow 2).const_mul ((rho3D α / (2 * Real.pi * α ^ 2)) ^ 2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      dsimp only [g]; rw [rpow_neg_two hu.le]; field_simp [hu.ne']
    · exact (continuousAt_const.mul ((continuousAt_id.rpow_const (Or.inl hs0)).mul
        ((by fun_prop : Continuous fun u : ℝ ↦
          ((α * u - 1) * Real.exp (α * u) + 1) ^ 2).continuousAt))).continuousWithinAt

/-- Evaluation of the second zero-value functional: `I_2[ω_α] = φ_α`. -/
theorem greenZeroVal2_expKernel3D (α : ℝ) : greenZeroVal2 3 (expKernel3D α) = phi3D α := by
  rw [greenZeroVal2_def, fundamentalSolution_three (by norm_num), sphereArea_three,
    show (4 * Real.pi * (1 / 2 : ℝ))⁻¹ = (2 * Real.pi)⁻¹ by field_simp [Real.pi_pos.ne']; ring,
    show (1 : ℝ) - ((3 : ℕ) : ℝ) = -2 by norm_num, show (3 : ℕ) - 1 = 2 by decide]
  by_cases hα : α = 0
  · subst hα; rw [phi3D_zero]
    have hcongr : ∫ s in (0 : ℝ)..(1 / 2),
          s ^ (-2 : ℝ) * (∫ t in (0 : ℝ)..s, t ^ 2 * expKernel3D 0 t) ^ 2 =
        ∫ s in (0 : ℝ)..(1 / 2), s ^ 2 / Real.pi ^ 2 := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
      rw [integral_sq_expKernel3D 0 hs.1.le hs.2, integral_mul_exp_Icc, rpow_neg_two hs.1.le]
      simp only [↓reduceIte, rho3D_zero]; field_simp [hs.1.ne', Real.pi_pos.ne']; ring
    rw [hcongr, intervalIntegral.integral_div, integral_pow]; field_simp [Real.pi_pos.ne']; ring
  · rw [phi3D_of_ne_zero hα]
    set C : ℝ := (rho3D α / (2 * Real.pi * α ^ 2)) ^ 2
    set F : ℝ → ℝ := fun s ↦
      if s = 0 then α / 2 else (α / 2) * Real.exp (2 * α * s) - (Real.exp (α * s) - 1) ^ 2 / s
    have hF_cont : ContinuousOn F (Icc 0 (1 / 2)) := fun s _ ↦ by
      by_cases hs0 : s = 0
      · subst hs0
        refine continuousWithinAt_Icc_zero_of_Ioi (L := α / 2) (by simp [F]) ?_
        have h1 : Tendsto (fun u : ℝ ↦ (α / 2) * Real.exp (2 * α * u)) (𝓝[>] 0) (𝓝 (α / 2)) := by
          simpa using ((by fun_prop : Continuous fun u : ℝ ↦ (α / 2) * Real.exp (2 * α * u))
            |>.tendsto 0).mono_left nhdsWithin_le_nhds
        have ha : Tendsto (fun u : ℝ ↦ (Real.exp (α * u) - 1) / u) (𝓝[>] 0) (𝓝 α) := by
          have h := (tendsto_one_sub_exp_div_zero α).neg; rw [neg_neg] at h
          exact h.congr fun u ↦ by ring
        have hb : Tendsto (fun u : ℝ ↦ Real.exp (α * u) - 1) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (α * u) - 1).tendsto
            0).mono_left nhdsWithin_le_nhds
        have hlim : Tendsto
            (fun u : ℝ ↦ (α / 2) * Real.exp (2 * α * u) - (Real.exp (α * u) - 1) ^ 2 / u)
            (𝓝[>] 0) (𝓝 (α / 2)) := by
          have hsub := h1.sub (ha.mul hb); simp only [mul_zero, sub_zero] at hsub
          exact hsub.congr fun u ↦ by ring
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu; simp [F, hu.ne']
      · refine (((by fun_prop : Continuous fun u : ℝ ↦ (α / 2) * Real.exp (2 * α * u))
            |>.continuousAt.sub
            ((by fun_prop : Continuous fun u : ℝ ↦ (Real.exp (α * u) - 1) ^ 2).continuousAt.div
              continuousAt_id hs0)).continuousWithinAt).congr_of_eventuallyEq ?_
          (by simp [F, hs0])
        filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs0)] with u hu; simp [F, hu]
    have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
        HasDerivAt (fun u ↦ C * F u)
          (s ^ (-2 : ℝ) * (∫ t in (0 : ℝ)..s, t ^ 2 * expKernel3D α t) ^ 2) s := by
      intro s hs; have hs0 : s ≠ 0 := hs.1.ne'
      have hev : F =ᶠ[𝓝 s] fun u ↦
          (α / 2) * Real.exp (2 * α * u) - (Real.exp (α * u) - 1) ^ 2 / u := by
        filter_upwards [eventually_ne_nhds hs0] with u hu; simp [F, hu]
      have hdF : HasDerivAt F (((α * s - 1) * Real.exp (α * s) + 1) ^ 2 / s ^ 2) s := by
        refine ((((hasDerivAt_exp_mul (2 * α) s).const_mul (α / 2)).sub
          ((((hasDerivAt_exp_mul α s).sub_const 1).pow 2).div (hasDerivAt_id' s) hs0))
          |>.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [show 2 * α * s = 2 * (α * s) by ring, exp_two_mul]
        simp only [Pi.pow_apply]; field_simp [hs0]; ring
      refine (hdF.const_mul C).congr_deriv ?_
      rw [integral_sq_expKernel3D α hs.1.le hs.2.le, integral_mul_exp_Icc, rpow_neg_two hs.1.le]
      simp only [hα, ↓reduceIte]; dsimp only [C]; field_simp [hs0, hα, Real.pi_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) (hF_cont.const_mul C)
      hF_deriv ((continuousOn_greenZeroVal2_integrand α).intervalIntegrable_of_Icc (by norm_num))]
    dsimp only [C, F]; simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    rw [rho3D_of_ne_zero hα, show 2 * α * (1 / 2 : ℝ) = α by ring,
      show α * (1 / 2 : ℝ) = α / 2 by ring, exp_eq_sq_half α]
    have hd' : Real.exp (α / 2) * (α - 2) + 2 ≠ 0 := by linarith [denom3D_pos hα]
    field_simp [hα, (denom3D_pos hα).ne', hd', Real.pi_pos.ne']; ring

/-- Evaluation of the squared `L²`-norm of `expKernel3D α`: `S_2 ∫_Ω t² ω_α(t)² dt = ψ_α`. -/
theorem l2_sq_expKernel3D (α : ℝ) :
    sphereArea 3 * ∫ t in radialDomain, t ^ 2 * (expKernel3D α t) ^ 2 = psi3D α := by
  have hcongr : ∫ t in (0 : ℝ)..(1 / 2), t ^ 2 * (expKernel3D α t) ^ 2 =
      (rho3D α / (2 * Real.pi)) ^ 2 * ∫ t in (0 : ℝ)..(1 / 2), Real.exp (2 * α * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 by rw [ae_iff]; simp] with t htne ht
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    rw [expKernel3D_of_mem (mem_radialDomain.mpr ⟨ht.1, lt_of_le_of_ne ht.2 htne⟩),
      show 2 * α * t = 2 * (α * t) by ring, exp_two_mul]
    field_simp [ht.1.ne', Real.pi_pos.ne']
  rw [setIntegral_radialDomain_eq, hcongr, sphereArea_three]
  by_cases hα : α = 0
  · subst hα; simp only [mul_zero, zero_mul, Real.exp_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_zero, rho3D_zero, psi3D_zero]
    field_simp [Real.pi_pos.ne']; ring
  · rw [psi3D_of_ne_zero hα, integral_exp_mul (mul_ne_zero two_ne_zero hα), rho3D_of_ne_zero hα]
    simp only [mul_zero, Real.exp_zero, show 2 * α * (1 / 2 : ℝ) = α by ring]
    have hd' : Real.exp (α / 2) * (α - 2) + 2 ≠ 0 := by linarith [denom3D_pos hα]
    field_simp [hα, (denom3D_pos hα).ne', hd', Real.pi_pos.ne']; ring

/-- Strict antitonicity of `φ_α` on `ℝ`, proved via monotonicity of the cumulative mass profile
`s ↦ ∫_0^s t² ω_α(t) dt`. -/
theorem strictAnti_phi3D : StrictAnti phi3D := by
  intro α β hαβ
  rw [← greenZeroVal2_expKernel3D α, ← greenZeroVal2_expKernel3D β, greenZeroVal2_def,
    greenZeroVal2_def, show (3 : ℕ) - 1 = 2 by decide,
    show (1 : ℝ) - ((3 : ℕ) : ℝ) = -2 by norm_num]
  have htot_eq : ∀ γ : ℝ, ∫ t in (0 : ℝ)..(1 / 2), t ^ 2 * expKernel3D γ t = (4 * Real.pi)⁻¹ := by
    intro γ; have hn := expKernel3D_norm_L1 γ
    rw [setIntegral_radialDomain_eq, sphereArea_three] at hn
    field_simp [Real.pi_pos.ne'] at hn ⊢; linarith
  have hM_lt : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      0 < ∫ t in (0 : ℝ)..s, t ^ 2 * expKernel3D β t ∧
      ∫ t in (0 : ℝ)..s, t ^ 2 * expKernel3D β t <
        ∫ t in (0 : ℝ)..s, t ^ 2 * expKernel3D α t := by
    intro s hs
    have hnorm : ∀ γ : ℝ, ∫ t in (0 : ℝ)..s, t ^ 2 * expKernel3D γ t =
        (4 * Real.pi)⁻¹ * ((∫ t in (0 : ℝ)..s, t * Real.exp (γ * (t - s))) /
          ((∫ t in (0 : ℝ)..s, t * Real.exp (γ * (t - s))) +
            ∫ t in s..(1 / 2), t * Real.exp (γ * (t - s)))) := by
      intro γ; have htot := htot_eq γ
      rw [integral_sq_expKernel3D γ (by norm_num) le_rfl] at htot
      have hsplit : ∫ t in (0 : ℝ)..(1 / 2), t * Real.exp (γ * t) =
          (∫ t in (0 : ℝ)..s, t * Real.exp (γ * t)) + ∫ t in s..(1 / 2), t * Real.exp (γ * t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous fun t ↦ t * Real.exp (γ * t)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t ↦ t * Real.exp (γ * t)).intervalIntegrable _ _)).symm
      have hfac : ∀ a b : ℝ, ∫ t in a..b, t * Real.exp (γ * t) =
          Real.exp (γ * s) * ∫ t in a..b, t * Real.exp (γ * (t - s)) := fun a b ↦ by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [show Real.exp (γ * t) = Real.exp (γ * s) * Real.exp (γ * (t - s)) by
          rw [← Real.exp_add]; congr 1; ring]; ring
      rw [integral_sq_expKernel3D γ hs.1.le hs.2.le, hfac 0 s]
      rw [hsplit, hfac 0 s, hfac s (1 / 2), ← mul_add] at htot
      have hsum_pos := add_pos (integral_t_exp_pos le_rfl hs.1 γ s)
        (integral_t_exp_pos hs.1.le hs.2 γ s)
      rw [eq_div_of_mul_eq (mul_ne_zero (Real.exp_pos _).ne' hsum_pos.ne') htot]
      field_simp [(Real.exp_pos _).ne', hsum_pos.ne', Real.pi_pos.ne']
    have hAβ_pos := integral_t_exp_pos le_rfl hs.1 β s
    have hBα_pos := integral_t_exp_pos hs.1.le hs.2 α s
    have hA_lt : ∫ t in (0 : ℝ)..s, t * Real.exp (β * (t - s)) <
        ∫ t in (0 : ℝ)..s, t * Real.exp (α * (t - s)) :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs.1
        (by fun_prop : Continuous fun t ↦ t * Real.exp (β * (t - s))).continuousOn
        (by fun_prop : Continuous fun t ↦ t * Real.exp (α * (t - s))).continuousOn
        (fun t ht ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) ht.1.le)
        ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.1]⟩,
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hs.1])) (by linarith [hs.1])⟩
    have hB_lt : ∫ t in s..(1 / 2), t * Real.exp (α * (t - s)) <
        ∫ t in s..(1 / 2), t * Real.exp (β * (t - s)) :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs.2
        (by fun_prop : Continuous fun t ↦ t * Real.exp (α * (t - s))).continuousOn
        (by fun_prop : Continuous fun t ↦ t * Real.exp (β * (t - s))).continuousOn
        (fun t ht ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1]))
          (by linarith [hs.1, ht.1]))
        ⟨(s + 1 / 2) / 2, ⟨by linarith [hs.2], by linarith [hs.2]⟩,
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hs.2]))
            (by linarith [hs.1, hs.2])⟩
    rw [hnorm α, hnorm β]
    exact ⟨mul_pos (by positivity) (div_pos hAβ_pos (by linarith)),
      mul_lt_mul_of_pos_left ((div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith))
        (by positivity)⟩
  have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1 / 2)
    (continuousOn_greenZeroVal2_integrand β) (continuousOn_greenZeroVal2_integrand α)
    (fun s hs ↦ by
      by_cases hs1 : s = 1 / 2
      · subst hs1; rw [htot_eq α, htot_eq β]
      · have hlt := hM_lt s ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
        exact mul_le_mul_of_nonneg_left (by nlinarith [hlt.1, hlt.2])
          (Real.rpow_nonneg hs.1.le _))
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, by
      have hlt := hM_lt (1 / 4) ⟨by norm_num, by norm_num⟩
      exact mul_lt_mul_of_pos_left (by nlinarith [hlt.1, hlt.2])
        (Real.rpow_pos_of_pos (by norm_num) _)⟩
  linarith [mul_lt_mul_of_pos_left hint_lt (sphereArea_pos 3)]

private theorem tendsto_pow_mul_exp_atBot_zero (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun α : ℝ ↦ α ^ k * Real.exp (c * α)) atBot (𝓝 0) := by
  have hscaled := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr hc))).const_mul ((-c) ^ k)⁻¹
  simp only [mul_zero] at hscaled
  refine hscaled.congr fun α ↦ ?_
  simp only [Function.comp_apply, id_eq]; rw [show -(-c * α) = c * α by ring, mul_pow]
  field_simp [pow_ne_zero k (neg_ne_zero.mpr hc.ne')]

private theorem tendsto_denom3D_sq_atBot :
    Tendsto (fun α : ℝ ↦ (2 + α * Real.exp (α / 2) - 2 * Real.exp (α / 2)) ^ 2) atBot (𝓝 4) := by
  have he1 : Tendsto (fun α : ℝ ↦ Real.exp (α / 2)) atBot (𝓝 0) := by
    simpa [div_eq_inv_mul] using tendsto_pow_mul_exp_atBot_zero 0 (c := 1 / 2) (by norm_num)
  have hxe1 : Tendsto (fun α : ℝ ↦ α * Real.exp (α / 2)) atBot (𝓝 0) := by
    simpa [div_eq_inv_mul] using tendsto_pow_mul_exp_atBot_zero 1 (c := 1 / 2) (by norm_num)
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    (((tendsto_const_nhds (x := (2 : ℝ))).add hxe1).sub (he1.const_mul 2)).pow 2

private theorem tendsto_exp_neg_half_atTop :
    Tendsto (fun α : ℝ ↦ Real.exp (-(α / 2))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const two_pos))

private theorem tendsto_denom3D_norm_atTop :
    Tendsto (fun α : ℝ ↦ 1 - 2 * α⁻¹ + 2 * Real.exp (-(α / 2)) * α⁻¹) atTop (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul 2)).add
    ((tendsto_exp_neg_half_atTop.const_mul 2).mul tendsto_inv_atTop_zero)

private theorem denom3D_eq_factor {α : ℝ} (hα : α ≠ 0) :
    Real.exp (α / 2) * (α - 2) + 2 =
      α * Real.exp (α / 2) * (1 - 2 * α⁻¹ + 2 * Real.exp (-(α / 2)) * α⁻¹) := by
  rw [Real.exp_neg]; field_simp [hα, (Real.exp_pos (α / 2)).ne']

/-- Limit of `φ_α` as `α → -∞`: `φ_α → +∞`. -/
theorem tendsto_phi3D_atBot : Tendsto phi3D atBot atTop := by
  have hev : phi3D =ᶠ[atBot] fun α ↦ (-α / (2 * Real.pi)) *
      ((1 - 4 * Real.exp (α / 2) - α * Real.exp α + 3 * Real.exp α) /
        (2 + α * Real.exp (α / 2) - 2 * Real.exp (α / 2)) ^ 2) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα; rw [phi3D_of_ne_zero hα.ne]; ring
  rw [tendsto_congr' hev]
  have he1 : Tendsto (fun α : ℝ ↦ Real.exp (α / 2)) atBot (𝓝 0) := by
    simpa [div_eq_inv_mul] using tendsto_pow_mul_exp_atBot_zero 0 (c := 1 / 2) (by norm_num)
  have he2 : Tendsto (fun α : ℝ ↦ Real.exp α) atBot (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_atBot_zero 0 (c := 1) one_pos
  have hxe2 : Tendsto (fun α : ℝ ↦ α * Real.exp α) atBot (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_atBot_zero 1 (c := 1) one_pos
  have hnum : Tendsto (fun α : ℝ ↦ 1 - 4 * Real.exp (α / 2) - α * Real.exp α + 3 * Real.exp α)
      atBot (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (he1.const_mul 4)).sub hxe2).add
      (he2.const_mul 3)
  exact (tendsto_neg_atBot_atTop.atTop_div_const (by positivity : (0 : ℝ) < 2 * Real.pi))
    |>.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 4)
      (hnum.div tendsto_denom3D_sq_atBot (by norm_num))

/-- Limit of `φ_α` as `α → +∞`: `φ_α → G_3(1/2) = 1 / (2 π)`. -/
theorem tendsto_phi3D_atTop : Tendsto phi3D atTop (𝓝 (fundamentalSolution 3 (1 / 2))) := by
  rw [fundamentalSolution_three (by norm_num)]
  have hev : phi3D =ᶠ[atTop] fun α ↦ (2 * Real.pi)⁻¹ *
      ((1 - 3 * α⁻¹ + 4 * Real.exp (-(α / 2)) * α⁻¹ - Real.exp (-α) * α⁻¹) /
        (1 - 2 * α⁻¹ + 2 * Real.exp (-(α / 2)) * α⁻¹) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [phi3D_of_ne_zero hα.ne', denom3D_eq_factor hα.ne']
    have hnum : Real.exp α * (α - 3) + 4 * Real.exp (α / 2) - 1 =
        α * Real.exp α * (1 - 3 * α⁻¹ + 4 * Real.exp (-(α / 2)) * α⁻¹ - Real.exp (-α) * α⁻¹) := by
      rw [Real.exp_neg, Real.exp_neg, exp_eq_sq_half α]
      field_simp [hα.ne', (Real.exp_pos (α / 2)).ne']
    rw [hnum, mul_pow, mul_pow, exp_eq_sq_half α]
    field_simp [hα.ne', (Real.exp_pos (α / 2)).ne', Real.pi_pos.ne']
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun α : ℝ ↦
        1 - 3 * α⁻¹ + 4 * Real.exp (-(α / 2)) * α⁻¹ - Real.exp (-α) * α⁻¹) atTop (𝓝 1) := by
    have hinv : Tendsto (fun α : ℝ ↦ α⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 3)).add
      ((tendsto_exp_neg_half_atTop.const_mul 4).mul hinv)).sub
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul hinv)
  have hden : Tendsto (fun α : ℝ ↦ (1 - 2 * α⁻¹ + 2 * Real.exp (-(α / 2)) * α⁻¹) ^ 2)
      atTop (𝓝 1) := by simpa using tendsto_denom3D_norm_atTop.pow 2
  convert ((hnum.div hden one_ne_zero).const_mul (2 * Real.pi)⁻¹) using 2
  field_simp [Real.pi_pos.ne']; ring

/-- Strict positivity of `ψ_α` for all `α : ℝ`. -/
theorem psi3D_pos (α : ℝ) : 0 < psi3D α := by
  by_cases hα : α = 0
  · rw [hα, psi3D_zero]; positivity
  · rw [psi3D_of_ne_zero hα, div_mul_eq_mul_div, div_div]
    have hnum : 0 < α ^ 3 * (Real.exp α - 1) := by
      rcases lt_or_gt_of_ne hα with hlt | hgt
      · exact mul_pos_of_neg_of_neg (Odd.pow_neg (by decide) hlt)
          (sub_neg.mpr (Real.exp_lt_one_iff.mpr hlt))
      · exact mul_pos (pow_pos hgt 3) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt))
    exact div_pos hnum (mul_pos (by positivity)
      (sq_pos_of_ne_zero (by linarith [denom3D_pos hα])))

/-- Continuity of `psi3D` on all of `ℝ` (including at `α = 0`). -/
theorem continuous_psi3D : Continuous psi3D := by
  have heq : psi3D = fun α ↦ (2 / Real.pi) * (∫ x in (0 : ℝ)..1, Real.exp (α * x)) /
      (∫ x in (0 : ℝ)..1, x * Real.exp ((α / 2) * x)) ^ 2 := by
    ext α; rw [integral_mul_exp_Icc]
    by_cases hα : α = 0
    · subst hα; simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul,
        mul_one, sub_zero, zero_div, ↓reduceIte, psi3D_zero]; ring
    · have hh : α / 2 ≠ 0 := div_ne_zero hα two_ne_zero
      simp only [hh, ↓reduceIte, mul_one]; rw [psi3D_of_ne_zero hα, integral_exp_mul hα]
      simp only [mul_one, mul_zero, Real.exp_zero]
      have hd : Real.exp (α / 2) * (α - 2) + 2 ≠ 0 := by linarith [denom3D_pos hα]
      have hd2 : (α / 2 - 1) * Real.exp (α / 2) + 1 ≠ 0 := by linarith [denom3D_pos hα]
      field_simp [hα, hh, hd, hd2, Real.pi_pos.ne']
  rw [heq]
  refine (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop : Continuous (Function.uncurry fun α x : ℝ ↦ Real.exp (α * x))) 0 1)).div
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous (Function.uncurry fun α x : ℝ ↦ x * Real.exp ((α / 2) * x)))
      0 1).pow 2)
    fun α ↦ pow_ne_zero 2 (by simpa using (integral_t_exp_pos le_rfl zero_lt_one (α / 2) 0).ne')

/-- Limit of `ψ_α` as `α → -∞`: `ψ_α → +∞`. -/
theorem tendsto_psi3D_atBot : Tendsto psi3D atBot atTop := by
  have hev : psi3D =ᶠ[atBot] fun α ↦ ((-α) ^ 3 / (2 * Real.pi)) *
      ((1 - Real.exp α) / (2 + α * Real.exp (α / 2) - 2 * Real.exp (α / 2)) ^ 2) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα; rw [psi3D_of_ne_zero hα.ne]; ring
  rw [tendsto_congr' hev]
  have he2 : Tendsto (fun α : ℝ ↦ Real.exp α) atBot (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_atBot_zero 0 (c := 1) one_pos
  have hnum : Tendsto (fun α : ℝ ↦ 1 - Real.exp α) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he2
  exact (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_neg_atBot_atTop).atTop_div_const
      (by positivity : (0 : ℝ) < 2 * Real.pi)).atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 4)
    (hnum.div tendsto_denom3D_sq_atBot (by norm_num))

/-- Limit of `ψ_α` as `α → +∞`: `ψ_α → +∞`. -/
theorem tendsto_psi3D_atTop : Tendsto psi3D atTop atTop := by
  have hev : psi3D =ᶠ[atTop] fun α ↦ (α / (2 * Real.pi)) *
      ((1 - Real.exp (-α)) / (1 - 2 * α⁻¹ + 2 * Real.exp (-(α / 2)) * α⁻¹) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [psi3D_of_ne_zero hα.ne', denom3D_eq_factor hα.ne',
      show Real.exp α - 1 = Real.exp α * (1 - Real.exp (-α)) by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos α).ne'],
      mul_pow, mul_pow, exp_eq_sq_half α]
    field_simp [hα.ne', (Real.exp_pos (α / 2)).ne', Real.pi_pos.ne']
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun α : ℝ ↦ 1 - Real.exp (-α)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hden : Tendsto (fun α : ℝ ↦ (1 - 2 * α⁻¹ + 2 * Real.exp (-(α / 2)) * α⁻¹) ^ 2)
      atTop (𝓝 1) := by simpa using tendsto_denom3D_norm_atTop.pow 2
  exact (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * Real.pi)).atTop_mul_pos one_pos
    (by simpa [Pi.div_def] using hnum.div hden one_ne_zero)

/-! ### Part 4b: Unique critical point `α_c ≈ 3.72` and monotonicity of `ψ_α` -/

private def psiCritQ (u : ℝ) : ℝ :=
  (u - 3) * Real.exp (3 * u) + (2 * u + 3) * Real.exp (2 * u) +
    (2 * u ^ 2 - 3 * u + 3) * Real.exp u - 3

private theorem hasDerivAt_psi3D {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt psi3D
      ((1 / (2 * Real.pi)) *
        ((α / 2) ^ 2 / ((α / 2 - 1) * Real.exp (α / 2) + 1) ^ 3) * psiCritQ (α / 2)) α := by
  have hu : α / 2 ≠ 0 := div_ne_zero hα two_ne_zero
  have hD_ne : (α / 2 - 1) * Real.exp (α / 2) + 1 ≠ 0 := by linarith [denom3D_pos hα]
  have hev : (fun v ↦ psi3D (2 * v)) =ᶠ[𝓝 (α / 2)]
      fun v ↦ (1 / Real.pi) * (v ^ 3 * (Real.exp (2 * v) - 1) /
        ((v - 1) * Real.exp v + 1) ^ 2) := by
    filter_upwards [eventually_ne_nhds hu] with v hv
    rw [psi3D_of_ne_zero (mul_ne_zero two_ne_zero hv), show 2 * v / 2 = v by ring]
    have hdp : 0 < (2 * v - 2) * Real.exp v + 2 := by
      have := denom3D_pos (mul_ne_zero two_ne_zero hv); rwa [show 2 * v / 2 = v by ring] at this
    have hd1 : Real.exp v * (2 * v - 2) + 2 ≠ 0 := by rw [mul_comm]; exact hdp.ne'
    have hd2 : (v - 1) * Real.exp v + 1 ≠ 0 := by linarith
    field_simp [hd1, hd2, Real.pi_pos.ne']
  have hnum : HasDerivAt (fun v : ℝ ↦ v ^ 3 * (Real.exp (2 * v) - 1))
      (3 * (α / 2) ^ 2 * (Real.exp (2 * (α / 2)) - 1) +
        (α / 2) ^ 3 * (2 * Real.exp (2 * (α / 2)))) (α / 2) :=
    ((hasDerivAt_pow 3 (α / 2)).mul ((hasDerivAt_exp_mul 2 (α / 2)).sub_const 1)).congr_deriv
      (by ring)
  have hden : HasDerivAt (fun v : ℝ ↦ ((v - 1) * Real.exp v + 1) ^ 2)
      (2 * ((α / 2 - 1) * Real.exp (α / 2) + 1) * ((α / 2) * Real.exp (α / 2))) (α / 2) :=
    (((((hasDerivAt_id' (α / 2)).sub_const 1).mul (Real.hasDerivAt_exp (α / 2))).add_const 1).pow
      2).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have h2u : HasDerivAt (fun v ↦ psi3D (2 * v))
      ((1 / Real.pi) * ((α / 2) ^ 2 / ((α / 2 - 1) * Real.exp (α / 2) + 1) ^ 3) *
        psiCritQ (α / 2)) (α / 2) := by
    refine (((hnum.div hden (pow_ne_zero 2 hD_ne)).const_mul (1 / Real.pi)).congr_of_eventuallyEq
      hev).congr_deriv ?_
    dsimp only [psiCritQ]; rw [exp_two_mul, exp_three_mul]
    field_simp [hD_ne, Real.pi_pos.ne']; ring
  have hcomp := h2u.comp α ((hasDerivAt_id' α).div_const 2)
  rw [show ((fun v ↦ psi3D (2 * v)) ∘ fun x : ℝ ↦ x / 2) = psi3D by ext x; simp [mul_div_cancel₀]]
    at hcomp
  exact hcomp.congr_deriv (by ring)

private theorem hasSum_exp_real (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private theorem hasSum_mul_exp_real (c x : ℝ) :
    HasSum (fun k : ℕ ↦ if k = 0 then 0 else ((k : ℝ) * c ^ (k - 1) / (k.factorial : ℝ)) * x ^ k)
      (x * Real.exp (c * x)) := by
  rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, ↓reduceIte, sub_zero]
  refine ((hasSum_exp_real (c * x)).mul_left x).congr_fun fun k ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
  field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0), (by positivity : (k.factorial : ℝ) ≠ 0)]

private theorem hasSum_sq_mul_exp_real (c x : ℝ) :
    HasSum (fun k : ℕ ↦ if k < 2 then 0
        else ((k : ℝ) * ((k : ℝ) - 1) * c ^ (k - 2) / (k.factorial : ℝ)) * x ^ k)
      (x ^ 2 * Real.exp (c * x)) := by
  rw [← hasSum_nat_add_iff' 2, show ∑ i ∈ Finset.range 2, (if i < 2 then (0 : ℝ) else
      ((i : ℝ) * ((i : ℝ) - 1) * c ^ (i - 2) / (i.factorial : ℝ)) * x ^ i) = 0 by
    simp [Finset.sum_range_succ], sub_zero]
  refine ((hasSum_exp_real (c * x)).mul_left (x ^ 2)).congr_fun fun k ↦ ?_
  rw [ite_eq_right (by omega : ¬ (k + 2 < 2)), show k + 2 - 2 = k by omega,
    show ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring, mul_pow, pow_add]
  push_cast
  field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0), (by positivity : ((k : ℝ) + 2) ≠ 0),
    (by positivity : (k.factorial : ℝ) ≠ 0)]
  ring

private def qCoeff (k : ℕ) : ℝ :=
  if k < 4 then 0
  else ((k : ℝ) - 9) * (3 : ℝ) ^ (k - 1) + ((k : ℝ) + 3) * (2 : ℝ) ^ k +
    (2 * (k : ℝ) ^ 2 - 5 * (k : ℝ) + 3)

private theorem hasSum_psiCritQ (u : ℝ) :
    HasSum (fun k : ℕ ↦ (qCoeff k / (k.factorial : ℝ)) * u ^ k) (psiCritQ u) := by
  have hsum := (((((((hasSum_mul_exp_real 3 u).add ((hasSum_exp_real (3 * u)).mul_left (-3))).add
    ((hasSum_mul_exp_real 2 u).mul_left 2)).add ((hasSum_exp_real (2 * u)).mul_left 3)).add
    ((hasSum_sq_mul_exp_real 1 u).mul_left 2)).add ((hasSum_mul_exp_real 1 u).mul_left (-3))).add
    ((hasSum_exp_real u).mul_left 3)).add (hasSum_ite_eq 0 (-3 : ℝ))
  rw [show u * Real.exp (3 * u) + -3 * Real.exp (3 * u) + 2 * (u * Real.exp (2 * u)) +
      3 * Real.exp (2 * u) + 2 * (u ^ 2 * Real.exp (1 * u)) + -3 * (u * Real.exp (1 * u)) +
      3 * Real.exp u + -3 = psiCritQ u by
    dsimp only [psiCritQ]; simp only [one_mul]; ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_; dsimp only [qCoeff]
  match k with
  | 0 => simp
  | 1 => simp; ring
  | 2 | 3 => norm_num [Nat.factorial]; ring
  | n + 4 =>
    simp only [show ¬ (n + 4 < 4) by omega, show n + 4 ≠ 0 by omega, show ¬ (n + 4 < 2) by omega,
      ↓reduceIte, one_pow, mul_one, mul_pow]
    rw [show n + 4 - 1 = n + 3 by omega,
      show (3 : ℝ) ^ (n + 4) = 3 * (3 : ℝ) ^ (n + 3) by rw [pow_succ]; ring,
      show (2 : ℝ) ^ (n + 4) = 2 * (2 : ℝ) ^ (n + 3) by rw [pow_succ]; ring]
    push_cast; ring

private theorem qCoeff_pos {k : ℕ} (hk : 8 ≤ k) : 0 < qCoeff k := by
  dsimp only [qCoeff]; rw [ite_eq_right (by omega : ¬ (k < 4))]
  by_cases hk8 : k = 8
  · subst hk8; norm_num
  · have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 9 ≤ k)
    have h1 : (0 : ℝ) ≤ ((k : ℝ) - 9) * (3 : ℝ) ^ (k - 1) :=
      mul_nonneg (by linarith) (by positivity)
    have h2 : (0 : ℝ) < ((k : ℝ) + 3) * (2 : ℝ) ^ k := by positivity
    nlinarith

private theorem strictMonoOn_psiCritQ_div_pow :
    StrictMonoOn (fun u ↦ psiCritQ u / u ^ 7) (Ioi 0) := by
  have hdecomp : ∀ u : ℝ, 0 < u → psiCritQ u / u ^ 7 =
      -(1 / 3) * (u ^ 3)⁻¹ - (1 / 3) * (u ^ 2)⁻¹ - (3 / 20) * u⁻¹ - 1 / 45 +
        ∑' m : ℕ, (qCoeff (m + 8) / ((m + 8).factorial : ℝ)) * u ^ (m + 1) := by
    intro u hu; have hs := hasSum_psiCritQ u
    have hsplit := hs.summable.sum_add_tsum_nat_add 8; rw [hs.tsum_eq] at hsplit
    have hhead : ∑ k ∈ Finset.range 8, (qCoeff k / (k.factorial : ℝ)) * u ^ k =
        -(1 / 3) * u ^ 4 - (1 / 3) * u ^ 5 - (3 / 20) * u ^ 6 - (1 / 45) * u ^ 7 := by
      simp [Finset.sum_range_succ, qCoeff, Nat.factorial]; ring
    have htail_div :
        (∑' m : ℕ, (qCoeff (m + 8) / ((m + 8).factorial : ℝ)) * u ^ (m + 8)) / u ^ 7 =
        ∑' m : ℕ, (qCoeff (m + 8) / ((m + 8).factorial : ℝ)) * u ^ (m + 1) := by
      rw [div_eq_mul_inv, ← tsum_mul_right]; congr 1; ext m
      rw [mul_assoc, show m + 8 = (m + 1) + 7 by omega, pow_add, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 7 hu.ne'), mul_one]
    rw [← hsplit, hhead, add_div, htail_div]; congr 1; field_simp [hu.ne']
  intro a ha b hb hab; dsimp only; rw [hdecomp a ha, hdecomp b hb]
  have h1 := inv_strictAnti₀ (pow_pos ha 3) (pow_lt_pow_left₀ hab ha.le (by decide))
  have h2 := inv_strictAnti₀ (pow_pos ha 2) (pow_lt_pow_left₀ hab ha.le (by decide))
  have h3 := inv_strictAnti₀ ha hab
  have hsum_b : Summable (fun m : ℕ ↦
      (qCoeff (m + 8) / ((m + 8).factorial : ℝ)) * b ^ (m + 1)) := by
    refine (((hasSum_psiCritQ b).summable.comp_injective (add_left_injective 8)).mul_right
      (b ^ 7)⁻¹).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [mul_assoc, show m + 8 = (m + 1) + 7 by omega, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 7 hb.ne'), mul_one]
  have htail := hsum_b.tsum_lt_tsum_of_nonneg (i := 0)
    (fun m ↦ mul_nonneg (div_nonneg (qCoeff_pos (by omega)).le (by positivity))
      (pow_nonneg ha.le _))
    (fun m ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab.le _)
      (div_nonneg (qCoeff_pos (by omega)).le (by positivity)))
    (mul_lt_mul_of_pos_left (by simpa using hab)
      (div_pos (qCoeff_pos (by omega)) (by positivity)))
  linarith

private theorem psiCritQ_neg_of_neg {u : ℝ} (hu : u < 0) : psiCritQ u < 0 := by
  suffices hmain : ∀ w : ℝ, 0 < w → psiCritQ (-w) < 0 by simpa using hmain (-u) (neg_pos.mpr hu)
  intro v hv
  let pCoeff : ℕ → ℝ := fun k ↦ if k < 4 then 0 else
    (3 : ℝ) ^ (k + 1) - ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 6) * (2 : ℝ) ^ (k - 1) + (2 * (k : ℝ) - 3)
  have hp_pos : ∀ k : ℕ, 4 ≤ k → 0 < pCoeff k := fun k hk ↦ by
    dsimp only [pCoeff]; rw [ite_eq_right (by omega : ¬ (k < 4))]
    have hpow : ∀ n : ℕ, 4 ≤ n → ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 6) * (2 : ℝ) ^ (n - 1) <
        (3 : ℝ) ^ (n + 1) := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hstep := mul_le_mul_of_nonneg_right
          (show 2 * (((m : ℝ) + 1) ^ 2 + 2 * ((m : ℝ) + 1) + 6) ≤
            3 * ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 6) by nlinarith)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1))
        rw [show (2 : ℝ) ^ (m + 1 - 1) = 2 * (2 : ℝ) ^ (m - 1) by
            rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]; ring,
          show (3 : ℝ) ^ (m + 1 + 1) = 3 * (3 : ℝ) ^ (m + 1) by rw [pow_succ]; ring]
        push_cast; linarith
    have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [hpow k hk]
  have hsum : HasSum (fun k : ℕ ↦ (pCoeff k / (k.factorial : ℝ)) * v ^ k)
      (-(Real.exp (3 * v) * psiCritQ (-v))) := by
    have htot := ((((((((hasSum_exp_real (3 * v)).mul_left 3).add
      ((hasSum_sq_mul_exp_real 2 v).mul_left (-2))).add
      ((hasSum_mul_exp_real 2 v).mul_left (-3))).add
      ((hasSum_exp_real (2 * v)).mul_left (-3))).add
      ((hasSum_mul_exp_real 1 v).mul_left 2)).add
      ((hasSum_exp_real v).mul_left (-3))).add (hasSum_ite_eq 1 v)).add (hasSum_ite_eq 0 (3 : ℝ))
    rw [show 3 * Real.exp (3 * v) + -2 * (v ^ 2 * Real.exp (2 * v)) +
        -3 * (v * Real.exp (2 * v)) + -3 * Real.exp (2 * v) + 2 * (v * Real.exp (1 * v)) +
        -3 * Real.exp v + v + 3 = -(Real.exp (3 * v) * psiCritQ (-v)) by
      dsimp only [psiCritQ]
      rw [show (3 : ℝ) * -v = -(3 * v) by ring, show (2 : ℝ) * -v = -(2 * v) by ring,
        Real.exp_neg, Real.exp_neg, Real.exp_neg, exp_two_mul, exp_three_mul]
      simp only [one_mul]; field_simp [(Real.exp_pos v).ne']; ring] at htot
    refine htot.congr_fun fun k ↦ ?_; dsimp only [pCoeff]
    match k with
    | 0 => simp
    | 1 => simp; ring
    | 2 | 3 => norm_num [Nat.factorial]; ring
    | n + 4 =>
      simp only [show ¬ (n + 4 < 4) by omega, show n + 4 ≠ 0 by omega, show n + 4 ≠ 1 by omega,
        show ¬ (n + 4 < 2) by omega, ↓reduceIte, one_pow, mul_one, mul_pow]
      rw [show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
        show (3 : ℝ) ^ (n + 4 + 1) = 3 * (3 : ℝ) ^ (n + 4) by rw [pow_succ]; ring,
        show (2 : ℝ) ^ (n + 4) = 4 * (2 : ℝ) ^ (n + 2) by
          rw [show n + 4 = (n + 2) + 2 by omega, pow_add]; ring,
        show (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) by rw [pow_succ]; ring]
      push_cast; ring
  have hpos : 0 < -(Real.exp (3 * v) * psiCritQ (-v)) := by
    rw [← hsum.tsum_eq]
    simpa using hsum.summable.tsum_lt_tsum_of_nonneg (f := fun _ ↦ (0 : ℝ)) (i := 4)
      (fun _ ↦ le_rfl) (fun k ↦ by
        by_cases hk : k < 4
        · simp [pCoeff, hk]
        · exact mul_nonneg (div_nonneg (hp_pos k (by omega)).le (by positivity))
            (pow_nonneg hv.le _))
      (mul_pos (div_pos (hp_pos 4 le_rfl) (by positivity)) (pow_pos hv 4))
  by_contra h; push Not at h; linarith [mul_nonneg (Real.exp_pos (3 * v)).le h]

private theorem exp_ge_of_quarter {u b B : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hsum : b ≤ ∑ i ∈ Finset.range 5, (u / 4) ^ i / (i.factorial : ℝ)) (hpow : B ≤ b ^ 4) :
    B ≤ Real.exp u := by
  have hp := pow_le_pow_left₀ hb (hsum.trans (Real.sum_le_exp_of_nonneg (by linarith) 5)) 4
  rw [← Real.exp_nat_mul, show (4 : ℕ) * (u / 4) = u by ring] at hp
  exact hpow.trans hp

private theorem psiCritQ_lo_neg : psiCritQ (371 / 200) < 0 := by
  have hE : (6388 / 1000 : ℝ) ≤ Real.exp (371 / 200) :=
    exp_ge_of_quarter (b := 15898 / 10000) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
  set E := Real.exp (371 / 200); set d := E - 6388 / 1000
  have hd : 0 ≤ d := sub_nonneg.mpr hE
  dsimp only [psiCritQ]; rw [exp_two_mul, exp_three_mul]
  rw [show (371 / 200 - 3) * E ^ 3 + (2 * (371 / 200) + 3) * E ^ 2 +
      (2 * (371 / 200) ^ 2 - 3 * (371 / 200) + 3) * E - 3 =
      ((371 / 200 - 3) * (6388 / 1000) ^ 3 + (2 * (371 / 200) + 3) * (6388 / 1000) ^ 2 +
        (2 * (371 / 200) ^ 2 - 3 * (371 / 200) + 3) * (6388 / 1000) - 3) +
      (3 * (371 / 200 - 3) * (6388 / 1000) ^ 2 + 2 * (2 * (371 / 200) + 3) * (6388 / 1000) +
        (2 * (371 / 200) ^ 2 - 3 * (371 / 200) + 3)) * d +
      (3 * (371 / 200 - 3) * (6388 / 1000) + (2 * (371 / 200) + 3)) * d ^ 2 +
      (371 / 200 - 3) * d ^ 3 by dsimp only [d]; ring]
  nlinarith [sq_nonneg d, pow_nonneg hd 3]

private theorem psiCritQ_hi_pos : 0 < psiCritQ (373 / 200) := by
  have hE_lo : (6 : ℝ) ≤ Real.exp (373 / 200) :=
    exp_ge_of_quarter (b := 159 / 100) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
  have hE_hi : Real.exp (373 / 200) ≤ 646 / 100 := by
    have hhi : Real.exp (373 / 800) ≤ 15941 / 10000 := by
      have hbd := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 373 / 800) (by norm_num) (n := 5)
        (by decide)
      have hval : (∑ m ∈ Finset.range 5, (373 / 800 : ℝ) ^ m / (m.factorial : ℝ)) +
          (373 / 800 : ℝ) ^ 5 * ((5 : ℕ) + 1) / ((5 : ℕ).factorial * (5 : ℕ)) ≤
          15941 / 10000 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      linarith
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le hhi 4
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (373 / 800 : ℝ) = 373 / 200 by norm_num] at hp
    linarith [show (15941 / 10000 : ℝ) ^ 4 ≤ 646 / 100 by norm_num]
  set E := Real.exp (373 / 200)
  dsimp only [psiCritQ]; rw [exp_two_mul, exp_three_mul]
  rw [show (373 / 200 - 3) * E ^ 3 + (2 * (373 / 200) + 3) * E ^ 2 +
      (2 * (373 / 200) ^ 2 - 3 * (373 / 200) + 3) * E - 3 =
      ((373 / 200 - 3) * (646 / 100) ^ 3 + (2 * (373 / 200) + 3) * (646 / 100) ^ 2 +
        (2 * (373 / 200) ^ 2 - 3 * (373 / 200) + 3) * (646 / 100) - 3) +
      (646 / 100 - E) * ((3 - 373 / 200) * (E ^ 2 + 646 / 100 * E + (646 / 100) ^ 2) -
        (2 * (373 / 200) + 3) * (E + 646 / 100) - (2 * (373 / 200) ^ 2 - 3 * (373 / 200) + 3)) by
    ring]
  have hquad : 0 < (3 - 373 / 200) * (E ^ 2 + 646 / 100 * E + (646 / 100) ^ 2) -
      (2 * (373 / 200) + 3) * (E + 646 / 100) - (2 * (373 / 200) ^ 2 - 3 * (373 / 200) + 3) := by
    nlinarith
  nlinarith [sub_nonneg.mpr hE_hi]

/-- Existence, uniqueness, monotonicity, and numerical enclosure `α_c ∈ (3.71, 3.73)` of the
critical point of `ψ_α`. -/
theorem exists_unique_crit_psi3D :
    ∃! α_c : ℝ, 0 < α_c ∧ deriv psi3D α_c = 0 ∧
      StrictAntiOn psi3D (Iic α_c) ∧ StrictMonoOn psi3D (Ici α_c) ∧
      3.71 < α_c ∧ α_c < 3.73 := by
  obtain ⟨u_c, ⟨hu_lo, hu_hi⟩, hu_root⟩ := intermediate_value_Icc
    (by norm_num : (371 / 200 : ℝ) ≤ 373 / 200)
    (show Continuous psiCritQ by unfold psiCritQ; fun_prop).continuousOn
    ⟨psiCritQ_lo_neg.le, psiCritQ_hi_pos.le⟩
  have hu_lt_lo : 371 / 200 < u_c :=
    lt_of_le_of_ne hu_lo fun h ↦ by rw [← h] at hu_root; linarith [psiCritQ_lo_neg]
  have hu_lt_hi : u_c < 373 / 200 :=
    lt_of_le_of_ne hu_hi fun h ↦ by rw [h] at hu_root; linarith [psiCritQ_hi_pos]
  have hu_pos : 0 < u_c := by linarith
  set α_c : ℝ := 2 * u_c; have hα_pos : 0 < α_c := by positivity
  have hderiv_sign : ∀ α : ℝ, α ≠ 0 → deriv psi3D α = (1 / (2 * Real.pi)) *
      ((α / 2) ^ 2 / ((α / 2 - 1) * Real.exp (α / 2) + 1) ^ 3) * psiCritQ (α / 2) :=
    fun α hα ↦ (hasDerivAt_psi3D hα).deriv
  have hfac_pos : ∀ α : ℝ, α ≠ 0 →
      0 < (1 / (2 * Real.pi)) * ((α / 2) ^ 2 / ((α / 2 - 1) * Real.exp (α / 2) + 1) ^ 3) :=
    fun α hα ↦ mul_pos (by positivity) (div_pos (sq_pos_of_ne_zero (div_ne_zero hα two_ne_zero))
      (pow_pos (by linarith [denom3D_pos hα]) 3))
  have hanti_neg : StrictAntiOn psi3D (Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0) continuous_psi3D.continuousOn fun x hx ↦ by
      rw [interior_Iic, mem_Iio] at hx; rw [hderiv_sign x hx.ne]
      exact mul_neg_of_pos_of_neg (hfac_pos x hx.ne) (psiCritQ_neg_of_neg (by linarith))
  have hanti_pos : StrictAntiOn psi3D (Icc 0 α_c) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 α_c) continuous_psi3D.continuousOn fun x hx ↦ by
      rw [interior_Icc, mem_Ioo] at hx; rw [hderiv_sign x hx.1.ne']
      have hdiv := strictMonoOn_psiCritQ_div_pow (by linarith : (0 : ℝ) < x / 2) hu_pos
        (by linarith [hx.2] : x / 2 < u_c)
      dsimp only at hdiv; rw [hu_root, zero_div] at hdiv
      exact mul_neg_of_pos_of_neg (hfac_pos x hx.1.ne')
        ((div_neg_iff.mp hdiv).resolve_left
          (fun h ↦ by linarith [pow_pos (by linarith [hx.1] : (0 : ℝ) < x / 2) 7])).1
  have hanti : StrictAntiOn psi3D (Iic α_c) := fun x _ y hy hxy ↦ by
    rcases le_or_gt y 0 with hy0 | hy0
    · exact hanti_neg (le_trans hxy.le hy0) hy0 hxy
    · rcases le_or_gt 0 x with hx0 | hx0
      · exact hanti_pos ⟨hx0, le_trans hxy.le hy⟩ ⟨hy0.le, hy⟩ hxy
      · exact lt_trans (hanti_pos ⟨le_rfl, hα_pos.le⟩ ⟨hy0.le, hy⟩ hy0)
          (hanti_neg hx0.le le_rfl hx0)
  have hmono : StrictMonoOn psi3D (Ici α_c) :=
    strictMonoOn_of_deriv_pos (convex_Ici α_c) continuous_psi3D.continuousOn fun x hx ↦ by
      rw [interior_Ici, mem_Ioi] at hx
      have hx0 : 0 < x := lt_trans hα_pos hx; rw [hderiv_sign x hx0.ne']
      have hdiv := strictMonoOn_psiCritQ_div_pow hu_pos (by linarith : (0 : ℝ) < x / 2)
        (by linarith : u_c < x / 2)
      dsimp only at hdiv; rw [hu_root, zero_div] at hdiv
      exact mul_pos (hfac_pos x hx0.ne') ((div_pos_iff.mp hdiv).resolve_right
        (fun h ↦ by linarith [pow_pos (by linarith : (0 : ℝ) < x / 2) 7])).1
  refine ⟨α_c, ⟨hα_pos, by rw [hderiv_sign α_c hα_pos.ne', show α_c / 2 = u_c by ring, hu_root,
    mul_zero], hanti, hmono, by linarith, by linarith⟩, ?_⟩
  intro α' ⟨hα'_pos, hα'_deriv, _, _, _, _⟩
  rw [hderiv_sign α' hα'_pos.ne'] at hα'_deriv
  have hQ' : psiCritQ (α' / 2) = 0 :=
    (mul_eq_zero.mp hα'_deriv).resolve_left (hfac_pos α' hα'_pos.ne').ne'
  have heq_u : α' / 2 = u_c :=
    strictMonoOn_psiCritQ_div_pow.injOn (by linarith : (0 : ℝ) < α' / 2) hu_pos
      (show psiCritQ (α' / 2) / (α' / 2) ^ 7 = psiCritQ u_c / u_c ^ 7 by
        rw [hQ', hu_root, zero_div, zero_div])
  linarith

/-! ### Part 5: Large-`α` asymptotic of `ω_α(t)` -/

/-- Large-`α` asymptotic of the analytic formula `ρ_α e^{α t} / (2 π t)` for every `t > 0`
(including the upper endpoint `t = 1/2`):
`(ρ_α e^{α t} / (2 π t)) / (α e^{α (t - 1/2)} / (2 π t)) → 1` as `α → +∞`. -/
theorem tendsto_expKernel3D_formula_asymptotic {t : ℝ} (ht0 : 0 < t) :
    Tendsto
      (fun α ↦ (rho3D α * Real.exp (α * t) / (2 * Real.pi * t)) /
        (α * Real.exp (α * (t - 1 / 2)) / (2 * Real.pi * t)))
      atTop (𝓝 1) := by
  have hev : (fun α ↦ (rho3D α * Real.exp (α * t) / (2 * Real.pi * t)) /
        (α * Real.exp (α * (t - 1 / 2)) / (2 * Real.pi * t))) =ᶠ[atTop]
      fun α ↦ (1 - 2 * α⁻¹ + 2 * Real.exp (-(α / 2)) * α⁻¹)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [rho3D_of_ne_zero hα.ne']
    have he1 : Real.exp (α * t) = Real.exp (α * (t - 1 / 2)) * Real.exp (α / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hden : (α - 2) * Real.exp (α / 2) + 2 =
        α * Real.exp (α / 2) * (1 - 2 * α⁻¹ + 2 * Real.exp (-(α / 2)) * α⁻¹) := by
      rw [mul_comm (α - 2)]; exact denom3D_eq_factor hα.ne'
    have hbr : 1 - 2 * α⁻¹ + 2 * Real.exp (-(α / 2)) * α⁻¹ ≠ 0 := fun h0 ↦ by
      have := denom3D_pos hα.ne'; rw [hden, h0, mul_zero] at this; exact lt_irrefl 0 this
    rw [he1, hden]; field_simp [hα.ne', ht0.ne', Real.pi_pos.ne', (Real.exp_pos _).ne', hbr]
  rw [tendsto_congr' hev]
  simpa using tendsto_denom3D_norm_atTop.inv₀ one_ne_zero

/-- Large-`α` asymptotic of `expKernel3D α t` on `Ω = (0, 1/2)`:
`ω_α(t) / (α e^{α (t - 1/2)} / (2 π t)) → 1` as `α → +∞`. -/
theorem tendsto_expKernel3D_asymptotic {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    Tendsto
      (fun α ↦ expKernel3D α t / (α * Real.exp (α * (t - 1 / 2)) / (2 * Real.pi * t)))
      atTop (𝓝 1) := by
  simpa only [expKernel3D_of_mem (mem_radialDomain.mpr ⟨ht0, ht1⟩)] using
    tendsto_expKernel3D_formula_asymptotic ht0

/-- Exponential decay of `expKernel3D α t → 0` as `α → +∞` for every fixed `t ∈ (0, 1/2)`. -/
theorem tendsto_expKernel3D_atTop_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    Tendsto (fun α ↦ expKernel3D α t) atTop (𝓝 0) := by
  have hc : 0 < 1 / 2 - t := sub_pos.mpr ht1
  have hmain : Tendsto (fun α : ℝ ↦ α * Real.exp (α * (t - 1 / 2)) / (2 * Real.pi * t))
      atTop (𝓝 0) := by
    have hscaled := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)).const_mul (1 / 2 - t)⁻¹).div_const (2 * Real.pi * t)
    simp only [mul_zero, zero_div] at hscaled
    refine hscaled.congr fun α ↦ ?_
    simp only [Function.comp_apply, id_eq, pow_one]
    rw [show -((1 / 2 - t) * α) = α * (t - 1 / 2) by ring]
    have hne : (1 - 2 * t : ℝ) ≠ 0 := by linarith
    field_simp [hc.ne', hne, ht0.ne', Real.pi_pos.ne']
  have hmul := (tendsto_expKernel3D_asymptotic ht0 ht1).mul hmain
  simp only [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact div_mul_cancel₀ _ (div_ne_zero (mul_ne_zero hα.ne' (Real.exp_pos _).ne') (by positivity))

end Papers.arxiv_2603_28235
