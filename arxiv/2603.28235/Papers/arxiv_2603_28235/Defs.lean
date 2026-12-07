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

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Core Definitions for Quasi-Local Probability Averaging of Fundamental Solutions

Defines the Euclidean fundamental solutions `G_n(r)` of the negative Laplacian `A_n = -Δ`,
the unit sphere surface area `S_{n-1}`, the double spherical average kernel `k_n(r, s, t)` and
its integral remainder `g_n(r, s, t)` and derivative profile `h_n(r; s, t)`, the quasi-locally
averaged fundamental solutions `G_{n, ω}^Λ` and `G_{n, ω}`, the radial weight parameterization
`ω(t) = t^(-(n - δ_{1n})/2 + ν) w(t)`, and the zero-value functionals `I_1` and `I_2`.

All definitions are stated directly on canonical `Mathlib` and `TauCeti` carriers
(`EuclideanSpace ℝ (Fin n)`, `TauCeti.roundSphereVolume`,
`TauCeti.Probability.uniformSphereMeasure`, `TauCeti.newtonianKernel`,
`TauCeti.planarNewtonianKernel`, and `InnerProductSpace.laplacian`).
All proofs in this module use only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.28235».sphereArea`: area `S_{n-1} = 2 π^{n/2} / Γ(n/2)` of `S^{n-1} ⊆ ℝⁿ`.
* `Papers.«arxiv-2603.28235».fundamentalSolution`: radial fundamental solution `G_n(r)`.
* `Papers.«arxiv-2603.28235».negLaplacian`: negative Euclidean Laplacian `A_n = -Δ`.
* `Papers.«arxiv-2603.28235».sphereDoubleAvg` and `Papers.«arxiv-2603.28235».sphereKernel`:
  double spherical average `k_n(r, s, t)` over `S^{n-1} × S^{n-1}`.
* `Papers.«arxiv-2603.28235».sphereKernelGap` and
  `Papers.«arxiv-2603.28235».sphereKernelDerivProfile`:
  integral remainder `g_n(r, s, t)` and profile `h_n(r; s, t)`.
* `Papers.«arxiv-2603.28235».deformedGreenLambda` and `Papers.«arxiv-2603.28235».deformedGreen`:
  quasi-locally averaged fundamental solutions `G_{n, ω}^Λ` and `G_{n, ω}`.
* `Papers.«arxiv-2603.28235».kernelOfWeight`,
  `Papers.«arxiv-2603.28235».IsNormalizedRadialWeight`,
  `Papers.«arxiv-2603.28235».greenZeroVal1`, `Papers.«arxiv-2603.28235».greenZeroVal2`,
  `Papers.«arxiv-2603.28235».radialDeformAux`.

## Source correspondence

Formalizes the definitions and scaling properties from Sections 1 and 2 of
`35-eng.tex` (`arXiv:2603.28235v1`, Eqs. (1),
Eq. (2), Eq. (3), Eq. (4), Eq. (5), Eq. (6),
Eq. (7), Eq. (9), Eq. (33), Eq. (17), Eq. (18)).

## Formalization notes

In `35-eng.tex` (`arXiv:2603.28235v1`), Eq. (4) (line 123) writes the scaling
factor for `n ≠ 2` as `Λ^{2 - n}` instead of `Λ^{n - 2}`, and line 181 writes `g_1(r, s, t) =
(r - t - s) / 2` instead of `(t + s - r) / 4`. Both repaired forms are used here; explicit
counterexamples are recorded in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-- The unit sphere area `S_{n-1} = 2 π^{n/2} / Γ(n/2)` in `ℝⁿ` for `n ≥ 1`, realized directly via
`TauCeti.roundSphereVolume (n - 1)`. -/
def sphereArea (n : ℕ) : ℝ :=
  TauCeti.roundSphereVolume (n - 1)

/-- Defining equation for `sphereArea`. -/
theorem sphereArea_def (n : ℕ) :
    sphereArea n = TauCeti.roundSphereVolume (n - 1) := by
  rw [sphereArea]

/-- Explicit Gamma-function formula `S_{n-1} = 2 π^{n/2} / Γ(n/2)` for `n ≥ 1`. -/
theorem sphereArea_eq_gamma {n : ℕ} (hn : 1 ≤ n) :
    sphereArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  rw [sphereArea_def, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub hn]; ring
  rw [hcast]

/-- The unit sphere area `S_{n-1}` is strictly positive. -/
theorem sphereArea_pos (n : ℕ) : 0 < sphereArea n :=
  TauCeti.roundSphereVolume_pos (n - 1)

/-- The unit sphere area `S_{n-1}` is nonzero. -/
theorem sphereArea_ne_zero (n : ℕ) : sphereArea n ≠ 0 :=
  (sphereArea_pos n).ne'

/-- `S_0 = 2` for `n = 1`. -/
@[simp]
theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea_eq_gamma (by decide)]
  rw [show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- `S_1 = 2 π` for `n = 2`. -/
@[simp]
theorem sphereArea_two : sphereArea 2 = 2 * Real.pi := by
  rw [sphereArea_eq_gamma (by decide)]
  norm_num [Real.Gamma_one]

/-- `S_2 = 4 π` for `n = 3`. -/
@[simp]
theorem sphereArea_three : sphereArea 3 = 4 * Real.pi := by
  rw [sphereArea_eq_gamma (by decide)]
  have hG : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hpi : Real.pi ^ (3 / 2 : ℝ) = Real.pi * √Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num, hG, hpi]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  ring

/-- `S_3 = 2 π^2` for `n = 4`. -/
@[simp]
theorem sphereArea_four : sphereArea 4 = 2 * Real.pi ^ 2 := by
  rw [sphereArea_eq_gamma (by decide)]
  have hG : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num, hG, div_one, Real.rpow_two]

/-- Relation between `sphereArea n` and the volume of the Euclidean unit ball:
`S_{n-1} = n * vol(B_1^n)` for `n ≥ 1`. -/
theorem sphereArea_eq_mul_volume_ball {n : ℕ} (hn : 1 ≤ n) :
    sphereArea n = (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ENNReal.ofReal (sphereArea n) := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, sphereArea_eq_gamma hn]
  have h2 : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      (n : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
  have h3 := congrArg ENNReal.toReal (h1.symm.trans h2)
  rw [ENNReal.toReal_ofReal (sphereArea_pos n).le, ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at h3
  exact h3

/-- The radial fundamental solution `G_n(r)` of the negative Laplacian `A_n = -Δ` on `ℝⁿ`:
`G_2(r) = -log(r) / (2π)` and `G_n(r) = r^(2 - n) / ((n - 2) S_{n-1})` for `n ≠ 2`. -/
def fundamentalSolution (n : ℕ) (r : ℝ) : ℝ :=
  if n = 2 then -(Real.log r) / (2 * Real.pi)
  else r ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * sphereArea n)

/-- Defining equation for `fundamentalSolution`. -/
theorem fundamentalSolution_def (n : ℕ) (r : ℝ) :
    fundamentalSolution n r =
      if n = 2 then -(Real.log r) / (2 * Real.pi)
      else r ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * sphereArea n) := by
  rw [fundamentalSolution]

/-- Explicit formula for `G_1(r) = -r / 2`. -/
@[simp]
theorem fundamentalSolution_one (r : ℝ) :
    fundamentalSolution 1 r = -r / 2 := by
  rw [fundamentalSolution_def]
  simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.cast_one, sphereArea_one]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  ring

/-- Explicit formula for `G_2(r) = -log(r) / (2π)`. -/
@[simp]
theorem fundamentalSolution_two (r : ℝ) :
    fundamentalSolution 2 r = -(Real.log r) / (2 * Real.pi) := by
  rw [fundamentalSolution_def]; simp

/-- Explicit formula for `G_3(r) = (4 π r)⁻¹` on `r > 0`. -/
theorem fundamentalSolution_three {r : ℝ} (hr : 0 < r) :
    fundamentalSolution 3 r = (4 * Real.pi * r)⁻¹ := by
  rw [fundamentalSolution_def]
  simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, sphereArea_three]
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one]
  field_simp [Real.pi_pos.ne', hr.ne']
  ring

/-- Explicit formula for `G_n(r)` when `n ≠ 2`. -/
theorem fundamentalSolution_of_ne_two {n : ℕ} (hn : n ≠ 2) (r : ℝ) :
    fundamentalSolution n r = r ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * sphereArea n) := by
  rw [fundamentalSolution_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hn h).elim

/-- For `n ≥ 1` with `n ≠ 2`, `G_n(‖x‖)` agrees identically with `TauCeti.newtonianKernel n x`. -/
theorem fundamentalSolution_eq_newtonianKernel {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≠ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    fundamentalSolution n ‖x‖ = TauCeti.newtonianKernel n x := by
  rw [fundamentalSolution_of_ne_two hn2, TauCeti.newtonianKernel_def,
    sphereArea_eq_mul_volume_ball hn]
  ring

/-- In dimension two, `G_2(‖z‖)` agrees identically with `TauCeti.planarNewtonianKernel z`. -/
theorem fundamentalSolution_two_eq_planarNewtonianKernel (z : ℂ) :
    fundamentalSolution 2 ‖z‖ = TauCeti.planarNewtonianKernel z := by
  rw [fundamentalSolution_two, TauCeti.planarNewtonianKernel_def]
  ring

/-- For `n ≥ 3` and `r > 0`, `G_n(r) > 0`. -/
theorem fundamentalSolution_pos {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < fundamentalSolution n r := by
  have hn2 : n ≠ 2 := by omega
  rw [fundamentalSolution_of_ne_two hn2]
  have hsub : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact div_pos (Real.rpow_pos_of_pos hr _) (mul_pos hsub (sphereArea_pos n))

/-- Scaling property of `G_2`: `G_2(r / Λ) = G_2(r) + log(Λ) / (2π)` for `r > 0, Λ > 0`. -/
theorem fundamentalSolution_two_div {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) :
    fundamentalSolution 2 (r / Λ) = fundamentalSolution 2 r + Real.log Λ / (2 * Real.pi) := by
  rw [fundamentalSolution_two, fundamentalSolution_two, Real.log_div hr.ne' hΛ.ne']
  ring

/-- Scaling property of `G_n` for `n ≠ 2`: `G_n(r / Λ) = Λ^(n - 2) * G_n(r)` for `r > 0, Λ > 0`. -/
theorem fundamentalSolution_div {n : ℕ} (hn : n ≠ 2) {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) :
    fundamentalSolution n (r / Λ) = Λ ^ ((n : ℝ) - 2) * fundamentalSolution n r := by
  rw [fundamentalSolution_of_ne_two hn, fundamentalSolution_of_ne_two hn,
    Real.div_rpow hr.le hΛ.le]
  have hpow : Λ ^ (2 - (n : ℝ)) = (Λ ^ ((n : ℝ) - 2))⁻¹ := by
    rw [← Real.rpow_neg hΛ.le, neg_sub]
  rw [hpow]
  have hΛp : Λ ^ ((n : ℝ) - 2) ≠ 0 := (Real.rpow_pos_of_pos hΛ _).ne'
  field_simp [hΛp]

/-- Radial derivative of `G_n(r)` for all `n ≥ 1` and `r > 0`:
`G_n'(r) = -(r^(1 - n) / S_{n-1})`. -/
theorem hasDerivAt_fundamentalSolution {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fundamentalSolution n) (-(r ^ (1 - (n : ℝ)) / sphereArea n)) r := by
  by_cases hn2 : n = 2
  · subst hn2
    have heq : fundamentalSolution 2 = fun u ↦ -(Real.log u) / (2 * Real.pi) :=
      funext fundamentalSolution_two
    rw [heq, sphereArea_two]
    have hlog : HasDerivAt (fun u ↦ -(Real.log u) / (2 * Real.pi))
        (-(r⁻¹) / (2 * Real.pi)) r :=
      ((Real.hasDerivAt_log hr.ne').neg).div_const (2 * Real.pi)
    convert hlog using 1
    rw [show (1 : ℝ) - (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    ring
  · have heq : fundamentalSolution n =
        fun u ↦ u ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * sphereArea n) :=
      funext (fundamentalSolution_of_ne_two hn2)
    rw [heq]
    have hpow : HasDerivAt (fun u ↦ u ^ (2 - (n : ℝ)))
        ((2 - (n : ℝ)) * r ^ ((2 - (n : ℝ)) - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hd := hpow.div_const (((n : ℝ) - 2) * sphereArea n)
    convert hd using 1
    have hsub : (n : ℝ) - 2 ≠ 0 := by
      intro h
      apply hn2
      have : (n : ℝ) = 2 := by linarith
      exact_mod_cast this
    have hexp : (2 - (n : ℝ)) - 1 = 1 - (n : ℝ) := by ring
    rw [hexp]
    have hneg : 2 - (n : ℝ) = -((n : ℝ) - 2) := by ring
    rw [hneg]
    field_simp [hsub, sphereArea_ne_zero n]

/-- `G_n` is continuous on `(0, +∞)` for all `n ≥ 1`. -/
theorem continuousOn_fundamentalSolution {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (fundamentalSolution n) (Ioi 0) :=
  fun _ hr ↦ (hasDerivAt_fundamentalSolution hn hr).continuousAt.continuousWithinAt

/-- `G_n` is strictly decreasing on `(0, +∞)` for all `n ≥ 1`. -/
theorem strictAntiOn_fundamentalSolution {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fundamentalSolution n) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_fundamentalSolution hn) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_fundamentalSolution hn hx).deriv]
  exact neg_lt_zero.mpr (div_pos (Real.rpow_pos_of_pos hx _) (sphereArea_pos n))

/-- Fundamental theorem of calculus form for `G_n`: for `0 < a ≤ b`,
`G_n(a) - G_n(b) = (1 / S_{n-1}) * ∫ u in a..b, u^(1 - n)`. -/
theorem fundamentalSolution_sub_eq_integral {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    fundamentalSolution n a - fundamentalSolution n b =
      (sphereArea n)⁻¹ * ∫ u in a..b, u ^ (1 - (n : ℝ)) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fundamentalSolution n) (-(x ^ (1 - (n : ℝ)) / sphereArea n)) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact hasDerivAt_fundamentalSolution hn (lt_of_lt_of_le ha hx.1)
  have hint : IntervalIntegrable (fun x : ℝ ↦ -(x ^ (1 - (n : ℝ)) / sphereArea n)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le ha hx.1).ne'
    exact ((continuousAt_id.rpow_const (Or.inl hx0)).div_const _).neg.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlhs : ∫ u in a..b, -(u ^ (1 - (n : ℝ)) / sphereArea n) =
      -((sphereArea n)⁻¹ * ∫ u in a..b, u ^ (1 - (n : ℝ))) := by
    rw [intervalIntegral.integral_neg]
    simp_rw [div_eq_inv_mul]
    rw [intervalIntegral.integral_const_mul]
  linarith

/-- The negative Euclidean Laplacian `A_n(x) f(x) = -Δ f(x)` on `ℝⁿ`. -/
def negLaplacian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(Δ f x)

/-- Defining equation for `negLaplacian`. -/
theorem negLaplacian_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    negLaplacian f x = -(Δ f x) := by
  rw [negLaplacian]

/-- The first standard unit basis vector `e_0` in `EuclideanSpace ℝ (Fin n)` for `n ≥ 1`. -/
def firstBasisVec (n : ℕ) (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, hn⟩ 1

/-- The first basis vector has unit norm. -/
@[simp]
theorem norm_firstBasisVec {n : ℕ} (hn : 1 ≤ n) : ‖firstBasisVec n hn‖ = 1 := by
  simp [firstBasisVec]

/-- The double spherical average integral `k_n` at a vector `x ∈ ℝⁿ` and radii `s, t ∈ ℝ`:
`∫_{S^{n-1}} ∫_{S^{n-1}} G_n(‖x + s y + t z‖) dμ(z) dμ(y)`,
where `μ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))` is the normalized
surface measure on `S^{n-1}` (which at `n = 1` averages equally over `{±e_0}`). -/
def sphereDoubleAvg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (s t : ℝ) : ℝ :=
  ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∫ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      fundamentalSolution n ‖x + s • (y : EuclideanSpace ℝ (Fin n)) +
        t • (z : EuclideanSpace ℝ (Fin n))‖
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Defining equation for `sphereDoubleAvg`. -/
theorem sphereDoubleAvg_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    sphereDoubleAvg n x s t =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          fundamentalSolution n ‖x + s • (y : EuclideanSpace ℝ (Fin n)) +
            t • (z : EuclideanSpace ℝ (Fin n))‖
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [sphereDoubleAvg]

/-- The radial double spherical average kernel `k_n(r, s, t)` evaluated along `r • e_0`.
Rotational invariance (`sphereDoubleAvg n x s t = sphereKernel n ‖x‖ s t`) is established in
`SphereKernel.lean`. -/
def sphereKernel (n : ℕ) (r s t : ℝ) : ℝ :=
  if hn : 1 ≤ n then sphereDoubleAvg n (r • firstBasisVec n hn) s t else 0

/-- Defining equation for `sphereKernel` when `1 ≤ n`. -/
theorem sphereKernel_def {n : ℕ} (hn : 1 ≤ n) (r s t : ℝ) :
    sphereKernel n r s t = sphereDoubleAvg n (r • firstBasisVec n hn) s t := by
  rw [sphereKernel]
  split_ifs
  rfl

/-- The incomplete-Beta profile function `h_n(r; s, t)` appearing in `∂_r k_n`:
`(2^(n-2) S_{n-2} / S_{n-1}) ∫_0^((r^2 - (t-s)^2) / (4ts)) p^((n-3)/2) (1-p)^((n-3)/2) dp`. -/
def sphereKernelDerivProfile (n : ℕ) (r s t : ℝ) : ℝ :=
  ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n) *
    ∫ p in (0 : ℝ)..((r ^ 2 - (t - s) ^ 2) / (4 * t * s)),
      p ^ (((n : ℝ) - 3) / 2) * (1 - p) ^ (((n : ℝ) - 3) / 2)

/-- Defining equation for `sphereKernelDerivProfile`. -/
theorem sphereKernelDerivProfile_def (n : ℕ) (r s t : ℝ) :
    sphereKernelDerivProfile n r s t =
      ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n) *
        ∫ p in (0 : ℝ)..((r ^ 2 - (t - s) ^ 2) / (4 * t * s)),
          p ^ (((n : ℝ) - 3) / 2) * (1 - p) ^ (((n : ℝ) - 3) / 2) := by
  rw [sphereKernelDerivProfile]

/-- The remainder term `g_n(r, s, t)` in the piecewise representation of `k_n(r, s, t)`:
for `n > 1`, `(1 / S_{n-1}) ∫_r^(t+s) u^(1 - n) h_n(u; s, t) du`, and for `n = 1`,
`(t + s - r) / 4`. -/
def sphereKernelGap (n : ℕ) (r s t : ℝ) : ℝ :=
  if n = 1 then (t + s - r) / 4
  else ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / (sphereArea n) ^ 2) *
    ∫ u in r..(t + s), u ^ (1 - (n : ℝ)) *
      ∫ p in (0 : ℝ)..((u ^ 2 - (t - s) ^ 2) / (4 * t * s)),
        p ^ (((n : ℝ) - 3) / 2) * (1 - p) ^ (((n : ℝ) - 3) / 2)

/-- Defining equation for `sphereKernelGap` when `n = 1`. -/
@[simp]
theorem sphereKernelGap_one (r s t : ℝ) :
    sphereKernelGap 1 r s t = (t + s - r) / 4 := by
  rw [sphereKernelGap]
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Defining equation for `sphereKernelGap` when `n > 1`. -/
theorem sphereKernelGap_of_two_le {n : ℕ} (hn : 2 ≤ n) (r s t : ℝ) :
    sphereKernelGap n r s t =
      ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / (sphereArea n) ^ 2) *
        ∫ u in r..(t + s), u ^ (1 - (n : ℝ)) *
          ∫ p in (0 : ℝ)..((u ^ 2 - (t - s) ^ 2) / (4 * t * s)),
            p ^ (((n : ℝ) - 3) / 2) * (1 - p) ^ (((n : ℝ) - 3) / 2) := by
  rw [sphereKernelGap]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Relation between `sphereKernelGap` and `sphereKernelDerivProfile` for `n ≥ 2`. -/
theorem sphereKernelGap_eq_integral_profile {n : ℕ} (hn : 2 ≤ n) (r s t : ℝ) :
    sphereKernelGap n r s t =
      (sphereArea n)⁻¹ *
        ∫ u in r..(t + s), u ^ (1 - (n : ℝ)) * sphereKernelDerivProfile n u s t := by
  rw [sphereKernelGap_of_two_le hn]
  set c : ℝ := (2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n
  have hrew : (fun u : ℝ ↦ u ^ (1 - (n : ℝ)) * sphereKernelDerivProfile n u s t) =
      fun u : ℝ ↦ c * (u ^ (1 - (n : ℝ)) *
        ∫ p in (0 : ℝ)..((u ^ 2 - (t - s) ^ 2) / (4 * t * s)),
          p ^ (((n : ℝ) - 3) / 2) * (1 - p) ^ (((n : ℝ) - 3) / 2)) := by
    ext u
    rw [sphereKernelDerivProfile_def]
    dsimp only [c]
    ring
  rw [hrew, intervalIntegral.integral_const_mul]
  dsimp only [c]
  ring

/-- The punctured non-negative octant `ℝ_3 = [0, ∞)^3 \ {(0, 0, 0)}`. -/
def nonnegTripleDomain : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ (p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2 ≠ 0)}

/-- Membership characterization for `nonnegTripleDomain`. -/
@[simp]
theorem mem_nonnegTripleDomain {p : ℝ × ℝ × ℝ} :
    p ∈ nonnegTripleDomain ↔
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ (p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) :=
  Iff.rfl

/-- The punctured non-negative quadrant `[0, ∞)^2 \ {(0, 0)}`. -/
def nonnegPairDomain : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0)}

/-- Membership characterization for `nonnegPairDomain`. -/
@[simp]
theorem mem_nonnegPairDomain {p : ℝ × ℝ} :
    p ∈ nonnegPairDomain ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0) :=
  Iff.rfl

/-- Quasi-locally averaged fundamental solution `G_{n, ω}^Λ(x)` with regularization scale `Λ > 0`:
`∫_{ℝⁿ} ∫_{ℝⁿ} G_n(‖x + Λ⁻¹ • y + Λ⁻¹ • z‖) ω(‖y‖) ω(‖z‖) dz dy`. -/
def deformedGreenLambda (n : ℕ) (ω : ℝ → ℝ) (Λ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n),
    ∫ z : EuclideanSpace ℝ (Fin n),
      fundamentalSolution n ‖x + Λ⁻¹ • y + Λ⁻¹ • z‖ * ω ‖y‖ * ω ‖z‖

/-- Defining equation for `deformedGreenLambda`. -/
theorem deformedGreenLambda_def (n : ℕ) (ω : ℝ → ℝ) (Λ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    deformedGreenLambda n ω Λ x =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ∫ z : EuclideanSpace ℝ (Fin n),
          fundamentalSolution n ‖x + Λ⁻¹ • y + Λ⁻¹ • z‖ * ω ‖y‖ * ω ‖z‖ := by
  rw [deformedGreenLambda]

/-- Unit-scale (`Λ = 1`) quasi-locally averaged fundamental solution `G_{n, ω}(x)`:
`∫_{ℝⁿ} ∫_{ℝⁿ} G_n(‖x + y + z‖) ω(‖y‖) ω(‖z‖) dz dy`. -/
def deformedGreen (n : ℕ) (ω : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deformedGreenLambda n ω 1 x

/-- Defining equation for `deformedGreen`. -/
theorem deformedGreen_def (n : ℕ) (ω : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deformedGreen n ω x =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ∫ z : EuclideanSpace ℝ (Fin n),
          fundamentalSolution n ‖x + y + z‖ * ω ‖y‖ * ω ‖z‖ := by
  simp [deformedGreen, deformedGreenLambda]

/-- Radial evaluation `G_{n, ω}(r)` along `r • e_0`. -/
def deformedGreenRadial (n : ℕ) (ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  if hn : 1 ≤ n then deformedGreen n ω (r • firstBasisVec n hn) else 0

/-- Defining equation for `deformedGreenRadial` when `1 ≤ n`. -/
theorem deformedGreenRadial_def {n : ℕ} (hn : 1 ≤ n) (ω : ℝ → ℝ) (r : ℝ) :
    deformedGreenRadial n ω r = deformedGreen n ω (r • firstBasisVec n hn) := by
  rw [deformedGreenRadial]
  split_ifs
  rfl

/-- The radial interval `Ω = (0, 1/2)`. -/
def radialDomain : Set ℝ :=
  Ioo 0 (1 / 2)

/-- Membership characterization for `radialDomain`. -/
@[simp]
theorem mem_radialDomain {t : ℝ} : t ∈ radialDomain ↔ 0 < t ∧ t < 1 / 2 :=
  Iff.rfl

/-- Kronecker delta `δ_{1n}` as a real number: `1` if `n = 1` and `0` otherwise. -/
def kroneckerOne (n : ℕ) : ℝ :=
  if n = 1 then 1 else 0

/-- `kroneckerOne 1 = 1`. -/
@[simp]
theorem kroneckerOne_one : kroneckerOne 1 = 1 := by
  rw [kroneckerOne]
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- `kroneckerOne n = 0` for `n ≠ 1`. -/
@[simp]
theorem kroneckerOne_of_ne_one {n : ℕ} (hn : n ≠ 1) : kroneckerOne n = 0 := by
  rw [kroneckerOne]
  exact ite_eq_right_iff.mpr fun h ↦ (hn h).elim

/-- Radial averaging kernel `ω(t) = t^(-(n - δ_{1n})/2 + ν) w(t)` supported on `Ω = (0, 1/2)`,
extended by zero outside `(0, 1/2)`. -/
def kernelOfWeight (n : ℕ) (ν : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  radialDomain.indicator (fun u ↦ u ^ (-(((n : ℝ) - kroneckerOne n) / 2) + ν) * w u) t

/-- Defining equation for `kernelOfWeight`. -/
theorem kernelOfWeight_def (n : ℕ) (ν : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    kernelOfWeight n ν w t =
      radialDomain.indicator (fun u ↦ u ^ (-(((n : ℝ) - kroneckerOne n) / 2) + ν) * w u) t := by
  rw [kernelOfWeight]

/-- Value of `kernelOfWeight` inside `(0, 1/2)`. -/
theorem kernelOfWeight_of_mem {n : ℕ} {ν : ℝ} {w : ℝ → ℝ} {t : ℝ} (ht : t ∈ radialDomain) :
    kernelOfWeight n ν w t = t ^ (-(((n : ℝ) - kroneckerOne n) / 2) + ν) * w t := by
  rw [kernelOfWeight_def, Set.indicator_of_mem ht]

/-- Value of `kernelOfWeight` outside `(0, 1/2)`. -/
theorem kernelOfWeight_of_notMem {n : ℕ} {ν : ℝ} {w : ℝ → ℝ} {t : ℝ} (ht : t ∉ radialDomain) :
    kernelOfWeight n ν w t = 0 := by
  rw [kernelOfWeight_def, Set.indicator_of_notMem ht]

/-- A non-negative `L¹` radial weight `w ∈ L_{1,+}(0, 1/2)` producing a normalized probabilistic
averaging kernel `ω` on `ℝⁿ` (`∫_{ℝⁿ} ω(‖x‖) dx = 1`). -/
def IsNormalizedRadialWeight (n : ℕ) (ν : ℝ) (w : ℝ → ℝ) : Prop :=
  IntegrableOn w radialDomain volume ∧
    (∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) ∧
    sphereArea n * ∫ t in radialDomain, t ^ (n - 1) * kernelOfWeight n ν w t = 1

/-- Unfolding characterization of `IsNormalizedRadialWeight`. -/
theorem isNormalizedRadialWeight_iff {n : ℕ} {ν : ℝ} {w : ℝ → ℝ} :
    IsNormalizedRadialWeight n ν w ↔
      IntegrableOn w radialDomain volume ∧
        (∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) ∧
        sphereArea n * ∫ t in radialDomain, t ^ (n - 1) * kernelOfWeight n ν w t = 1 :=
  Iff.rfl

/-- First integral functional `I_1[ω]` for the value at the origin:
`2 S_{n-1}^2 ∫_0^{1/2} s^(n-1) G_n(s) ω(s) (∫_0^s t^(n-1) ω(t) dt) ds`. -/
def greenZeroVal1 (n : ℕ) (ω : ℝ → ℝ) : ℝ :=
  2 * (sphereArea n) ^ 2 *
    ∫ s in (0 : ℝ)..(1 / 2),
      s ^ (n - 1) * fundamentalSolution n s * ω s *
        ∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω t

/-- Defining equation for `greenZeroVal1`. -/
theorem greenZeroVal1_def (n : ℕ) (ω : ℝ → ℝ) :
    greenZeroVal1 n ω =
      2 * (sphereArea n) ^ 2 *
        ∫ s in (0 : ℝ)..(1 / 2),
          s ^ (n - 1) * fundamentalSolution n s * ω s *
            ∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω t := by
  rw [greenZeroVal1]

/-- Second integral functional `I_2[ω]` for the value at the origin:
`G_n(1/2) + S_{n-1} ∫_0^{1/2} s^(1-n) (∫_0^s t^(n-1) ω(t) dt)^2 ds`. -/
def greenZeroVal2 (n : ℕ) (ω : ℝ → ℝ) : ℝ :=
  fundamentalSolution n (1 / 2) +
    sphereArea n *
      ∫ s in (0 : ℝ)..(1 / 2),
        s ^ (1 - (n : ℝ)) * (∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω t) ^ 2

/-- Defining equation for `greenZeroVal2`. -/
theorem greenZeroVal2_def (n : ℕ) (ω : ℝ → ℝ) :
    greenZeroVal2 n ω =
      fundamentalSolution n (1 / 2) +
        sphereArea n *
          ∫ s in (0 : ℝ)..(1 / 2),
            s ^ (1 - (n : ℝ)) * (∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω t) ^ 2 := by
  rw [greenZeroVal2]

/-- Auxiliary radial deformation function `f_n(u)` representing the deviation of `G_{n, ω}` from
the clamped fundamental solution inside the unit ball: `f_n(u) = G_{n, ω}(√u) - G_n(1)` for
`u ≤ 1` and `0` for `u > 1`. -/
def radialDeformAux (n : ℕ) (ω : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 1 then deformedGreenRadial n ω (√u) - fundamentalSolution n 1 else 0

/-- Defining equation for `radialDeformAux`. -/
theorem radialDeformAux_def (n : ℕ) (ω : ℝ → ℝ) (u : ℝ) :
    radialDeformAux n ω u =
      if u ≤ 1 then deformedGreenRadial n ω (√u) - fundamentalSolution n 1 else 0 := by
  rw [radialDeformAux]

end Papers.arxiv_2603_28235
