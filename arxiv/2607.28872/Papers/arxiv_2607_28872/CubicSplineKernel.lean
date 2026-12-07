module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shujiro Fujioka, Kumpei Tsuji, Naoto
   Mitsume, Mitsuteru Asai, "A generalized vertical coordinate transformation based on SPH(2)
   for efficient free surface flow simulations", arXiv:2607.28872,
   https://arxiv.org/abs/2607.28872, DOI: https://doi.org/10.1016/j.jcp.2025.114407. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cubic B-Spline Smoothing Kernel and Partition of Unity

This module formalizes the cubic B-spline smoothing kernel used in Smoothed Particle Hydrodynamics
(SPH), its radial derivative, global $C^2(\mathbb{R})$ regularity, exact one-dimensional radial
moments, two- and three-dimensional normalization constants, and exact Lebesgue
partition-of-unity integrals over $\mathbb{R}^2$ and $\mathbb{R}^3$, proved under standard Lean
axioms.

## Main declarations

- **Cubic B-spline shape and radial regularity**:
  - `Papers.arxiv_2607_28872.cubicSplineShape`,
    `Papers.arxiv_2607_28872.cubicSplineShapeDeriv`: dimensionless piecewise cubic B-spline
    kernel shape and its radial derivative on $[0, \infty)$.
  - `Papers.arxiv_2607_28872.cubicSplineShape_nonneg`,
    `Papers.arxiv_2607_28872.cubicSplineShape_pos_of_mem_Ico`,
    `Papers.arxiv_2607_28872.cubicSplineShapeDeriv_neg_of_mem_Ioo`,
    `Papers.arxiv_2607_28872.strictAntiOn_cubicSplineShape`: positivity, compact support on
    $[0, 2)$, and strict antitonicity on $[0, 2]$.
  - `Papers.arxiv_2607_28872.hasDerivAt_cubicSplineShape_abs`,
    `Papers.arxiv_2607_28872.contDiff_two_cubicSplineShape_abs`: exact one-dimensional derivative
    across all knots $0, \pm 1, \pm 2$ and global $C^2(\mathbb{R})$ regularity of
    $s \mapsto \sigma(|s|)$.
- **2D and 3D radial kernels, moments, and Lebesgue unity integrals**:
  - `Papers.arxiv_2607_28872.cubicSplineNorm2D`,
    `Papers.arxiv_2607_28872.cubicSplineNorm3D`,
    `Papers.arxiv_2607_28872.cubicSplineKernel2D`,
    `Papers.arxiv_2607_28872.cubicSplineKernel3D`.
  - `Papers.arxiv_2607_28872.integral_cubicSplineShape_mul_id`,
    `Papers.arxiv_2607_28872.integral_cubicSplineShape_mul_sq`: exact one-dimensional radial
    moments $\int_0^2 \sigma(q) q \, \mathrm{d}q = 7/20$ and
    $\int_0^2 \sigma(q) q^2 \, \mathrm{d}q = 1/4$.
  - `Papers.arxiv_2607_28872.integrable_cubicSplineKernel2D`,
    `Papers.arxiv_2607_28872.integral_cubicSplineKernel2D_eq_one`,
    `Papers.arxiv_2607_28872.integrable_cubicSplineKernel3D`,
    `Papers.arxiv_2607_28872.integral_cubicSplineKernel3D_eq_one`: Lebesgue integrability and
    exact partition-of-unity integrals over $\mathbb{R}^2$ and $\mathbb{R}^3$.

## Source correspondence

- `main.tex`, Section 3.1.1 (lines 422–438):
  - Continuous kernel integral (Eq. (14), lines 424–429) and cubic B-spline kernel
    with two- and three-dimensional unity normalizations (lines 430–438).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_28872

open MeasureTheory Set
open scoped Real

/-! ### Dimensionless cubic B-spline shape and radial derivative -/

/-- Dimensionless cubic B-spline kernel shape function on $[0, \infty)$, extended by $0$ on
$(-\infty, 0)$ and $[2, \infty)$. -/
@[expose] def cubicSplineShape (q : ℝ) : ℝ :=
  if q < 0 then 0
  else if q < 1 then 1 - 3 / 2 * q ^ 2 + 3 / 4 * q ^ 3
  else if q < 2 then 1 / 4 * (2 - q) ^ 3
  else 0

theorem cubicSplineShape_def (q : ℝ) :
    cubicSplineShape q =
      if q < 0 then 0
      else if q < 1 then 1 - 3 / 2 * q ^ 2 + 3 / 4 * q ^ 3
      else if q < 2 then 1 / 4 * (2 - q) ^ 3
      else 0 :=
  rfl

/-- Dimensionless radial derivative of `cubicSplineShape` on $(0, \infty)$, equal to $0$ on
$(-\infty, 0]$ and $[2, \infty)$. -/
@[expose] def cubicSplineShapeDeriv (q : ℝ) : ℝ :=
  if q ≤ 0 then 0
  else if q < 1 then -3 * q + 9 / 4 * q ^ 2
  else if q < 2 then -3 / 4 * (2 - q) ^ 2
  else 0

theorem cubicSplineShapeDeriv_def (q : ℝ) :
    cubicSplineShapeDeriv q =
      if q ≤ 0 then 0
      else if q < 1 then -3 * q + 9 / 4 * q ^ 2
      else if q < 2 then -3 / 4 * (2 - q) ^ 2
      else 0 :=
  rfl

/-- At the origin $q = 0$, the cubic B-spline shape takes value $1$. -/
@[simp]
theorem cubicSplineShape_zero : cubicSplineShape 0 = 1 := by
  norm_num [cubicSplineShape]

/-- On $(-\infty, 0)$, `cubicSplineShape` vanishes. -/
theorem cubicSplineShape_of_neg {q : ℝ} (hq : q < 0) : cubicSplineShape q = 0 := by
  simp [cubicSplineShape, hq]

/-- On the closed inner interval $[0, 1]$, `cubicSplineShape q` equals
$1 - \frac{3}{2} q^2 + \frac{3}{4} q^3$ (including continuously at $q = 1$). -/
theorem cubicSplineShape_of_mem_Icc_zero_one {q : ℝ} (hq : q ∈ Icc 0 1) :
    cubicSplineShape q = 1 - 3 / 2 * q ^ 2 + 3 / 4 * q ^ 3 := by
  rcases hq with ⟨hq0, hq1⟩
  rw [cubicSplineShape]
  split_ifs with h0 h1 h2
  · linarith
  · rfl
  · have hq_eq : q = 1 := le_antisymm hq1 (not_lt.mp h1)
    subst hq_eq
    norm_num
  · linarith

/-- On the closed outer interval $[1, 2]$, `cubicSplineShape q` equals $\frac{1}{4} (2 - q)^3$
(including continuously at $q = 1$ and $q = 2$). -/
theorem cubicSplineShape_of_mem_Icc_one_two {q : ℝ} (hq : q ∈ Icc 1 2) :
    cubicSplineShape q = 1 / 4 * (2 - q) ^ 3 := by
  rcases hq with ⟨hq1, hq2⟩
  rw [cubicSplineShape]
  split_ifs with h0 h1 h2
  · linarith
  · have hq_eq : q = 1 := le_antisymm (le_of_lt h1) hq1
    subst hq_eq
    norm_num
  · rfl
  · have hq_eq : q = 2 := le_antisymm hq2 (not_lt.mp h2)
    subst hq_eq
    norm_num

/-- For $q \ge 2$, `cubicSplineShape q` vanishes identically. -/
theorem cubicSplineShape_eq_zero_of_two_le {q : ℝ} (hq : 2 ≤ q) : cubicSplineShape q = 0 := by
  rw [cubicSplineShape]
  split_ifs <;> linarith

/-- On the half-open support $[0, 2)$, `cubicSplineShape` is strictly positive. -/
theorem cubicSplineShape_pos_of_mem_Ico {q : ℝ} (hq : q ∈ Ico 0 2) :
    0 < cubicSplineShape q := by
  rcases hq with ⟨hq0, hq2⟩
  rw [cubicSplineShape]
  split_ifs with h0 h1
  · linarith
  · have hprod : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith)
    have hfac : 1 - 3 / 2 * q ^ 2 + 3 / 4 * q ^ 3 =
        1 / 4 + 3 / 4 * (1 - q) * (1 + q * (1 - q)) := by ring
    have h1' : 0 ≤ (1 - q) * (1 + q * (1 - q)) := mul_nonneg (by linarith) (by linarith)
    linarith
  · positivity

/-- `cubicSplineShape` is everywhere nonnegative on $\mathbb{R}$. -/
theorem cubicSplineShape_nonneg (q : ℝ) : 0 ≤ cubicSplineShape q := by
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · simp [cubicSplineShape_of_neg hneg]
  · simp
  · rcases lt_or_ge q 2 with hlt2 | hge2
    · exact (cubicSplineShape_pos_of_mem_Ico ⟨hpos.le, hlt2⟩).le
    · simp [cubicSplineShape_eq_zero_of_two_le hge2]

@[simp]
theorem cubicSplineShapeDeriv_zero : cubicSplineShapeDeriv 0 = 0 := by
  simp [cubicSplineShapeDeriv]

/-- For $q \le 0$, `cubicSplineShapeDeriv q` vanishes. -/
theorem cubicSplineShapeDeriv_eq_zero_of_nonpos {q : ℝ} (hq : q ≤ 0) :
    cubicSplineShapeDeriv q = 0 := by
  simp [cubicSplineShapeDeriv, hq]

/-- For $q \ge 2$, `cubicSplineShapeDeriv q` vanishes. -/
theorem cubicSplineShapeDeriv_eq_zero_of_two_le {q : ℝ} (hq : 2 ≤ q) :
    cubicSplineShapeDeriv q = 0 := by
  rw [cubicSplineShapeDeriv]
  split_ifs <;> linarith

/-- On the open support $(0, 2)$, `cubicSplineShapeDeriv` is strictly negative. -/
theorem cubicSplineShapeDeriv_neg_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 2) :
    cubicSplineShapeDeriv q < 0 := by
  rcases hq with ⟨hq0, hq2⟩
  rw [cubicSplineShapeDeriv]
  split_ifs with h0 h1
  · linarith
  · have hfac : -3 * q + 9 / 4 * q ^ 2 = -(3 / 4 * q * (4 - 3 * q)) := by ring
    rw [hfac, neg_lt_zero]
    exact mul_pos (by positivity) (by linarith)
  · have hsub : 0 < 2 - q := by linarith
    have hsq : 0 < (2 - q) ^ 2 := sq_pos_of_pos hsub
    linarith

/-- `cubicSplineShapeDeriv` is everywhere nonpositive on $\mathbb{R}$. -/
theorem cubicSplineShapeDeriv_nonpos (q : ℝ) : cubicSplineShapeDeriv q ≤ 0 := by
  rcases le_or_gt q 0 with hle0 | hgt0
  · simp [cubicSplineShapeDeriv_eq_zero_of_nonpos hle0]
  · rcases lt_or_ge q 2 with hlt2 | hge2
    · exact (cubicSplineShapeDeriv_neg_of_mem_Ioo ⟨hgt0, hlt2⟩).le
    · simp [cubicSplineShapeDeriv_eq_zero_of_two_le hge2]

/-! ### B-spline truncated-power decomposition, 1D derivative, and $C^2$ regularity -/

private lemma cubicSplineShape_abs_eq_sum_abs_cube (s : ℝ) :
    cubicSplineShape |s| =
      1 / 8 * (|s + 2| ^ 3 - 4 * |s + 1| ^ 3 + 6 * |s| ^ 3 - 4 * |s - 1| ^ 3 + |s - 2| ^ 3) := by
  suffices hnonneg : ∀ u : ℝ, 0 ≤ u →
      cubicSplineShape |u| =
        1 / 8 * (|u + 2| ^ 3 - 4 * |u + 1| ^ 3 + 6 * |u| ^ 3 - 4 * |u - 1| ^ 3 + |u - 2| ^ 3) by
    rcases le_total 0 s with hs | hs
    · exact hnonneg s hs
    · have h := hnonneg (-s) (by linarith)
      have h1 : |-s + 2| = |s - 2| := by rw [← abs_neg]; ring_nf
      have h2 : |-s + 1| = |s - 1| := by rw [← abs_neg]; ring_nf
      have h3 : |-s - 1| = |s + 1| := by rw [← abs_neg]; ring_nf
      have h4 : |-s - 2| = |s + 2| := by rw [← abs_neg]; ring_nf
      rw [abs_neg, h1, h2, h3, h4] at h
      linarith
  intro u hu
  rw [abs_of_nonneg hu, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  rcases lt_or_ge u 1 with hu1 | hu1
  · rw [cubicSplineShape_of_mem_Icc_zero_one ⟨hu, hu1.le⟩,
      abs_of_neg (by linarith), abs_of_neg (by linarith)]
    ring
  · rcases lt_or_ge u 2 with hu2 | hu2
    · rw [cubicSplineShape_of_mem_Icc_one_two ⟨hu1, hu2.le⟩,
        abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
      ring
    · rw [cubicSplineShape_eq_zero_of_two_le hu2,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring

private lemma sign_mul_cubicSplineShapeDeriv_abs_eq (s : ℝ) :
    Real.sign s * cubicSplineShapeDeriv |s| =
      1 / 8 * (3 * (s + 2) * |s + 2| - 12 * (s + 1) * |s + 1| + 18 * s * |s| -
        12 * (s - 1) * |s - 1| + 3 * (s - 2) * |s - 2|) := by
  suffices hpos : ∀ u : ℝ, 0 < u →
      Real.sign u * cubicSplineShapeDeriv |u| =
        1 / 8 * (3 * (u + 2) * |u + 2| - 12 * (u + 1) * |u + 1| + 18 * u * |u| -
          12 * (u - 1) * |u - 1| + 3 * (u - 2) * |u - 2|) by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have h := hpos (-s) (by linarith)
      have h1 : |-s + 2| = |s - 2| := by rw [← abs_neg]; ring_nf
      have h2 : |-s + 1| = |s - 1| := by rw [← abs_neg]; ring_nf
      have h3 : |-s - 1| = |s + 1| := by rw [← abs_neg]; ring_nf
      have h4 : |-s - 2| = |s + 2| := by rw [← abs_neg]; ring_nf
      rw [Real.sign_of_pos (by linarith), abs_neg] at h
      rw [Real.sign_of_neg hs]
      rw [h1, h2, h3, h4] at h
      linarith
    · norm_num
    · exact hpos s hs
  intro u hu
  rw [Real.sign_of_pos hu, one_mul, abs_of_pos hu,
    abs_of_pos (by linarith), abs_of_pos (by linarith)]
  rw [cubicSplineShapeDeriv]
  split_ifs with h0 h1 h2
  · linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

private lemma hasDerivAt_mul_abs (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |u|) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : (fun t : ℝ ↦ t * |t|) =ᶠ[nhds u] (fun t : ℝ ↦ -(t ^ 2)) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      rw [mem_Iio] at ht
      rw [abs_of_neg ht]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    convert ((hasDerivAt_pow 2 u).neg) using 1
    rw [abs_of_neg hu]
    ring
  · rw [hasDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun x' : ℝ ↦ |x'|) (fun x' ↦ by positivity) (fun x' ↦ ?_) ?_
    · simp only [sub_zero, abs_zero, mul_zero, smul_zero, Real.norm_eq_abs, abs_mul, abs_abs]
      by_cases hx : x' = 0
      · simp [hx]
      · have hpos : |x'| ≠ 0 := abs_ne_zero.mpr hx
        exact le_of_eq (inv_mul_cancel_left₀ hpos |x'|)
    · simpa using continuous_abs.tendsto (0 : ℝ)
  · have heq : (fun t : ℝ ↦ t * |t|) =ᶠ[nhds u] (fun t : ℝ ↦ t ^ 2) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      rw [mem_Ioi] at ht
      rw [abs_of_pos ht]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    convert (hasDerivAt_pow 2 u) using 1
    rw [abs_of_pos hu]
    ring

private lemma contDiff_one_mul_abs : ContDiff ℝ 1 (fun t : ℝ ↦ t * |t|) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_mul_abs u).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ t * |t|) = fun u : ℝ ↦ 2 * |u| :=
    funext fun u ↦ (hasDerivAt_mul_abs u).deriv
  rw [hderiv]
  exact continuous_const.mul continuous_abs

private lemma hasDerivAt_abs_cube (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ 3) (3 * u * |u|) u := by
  have hfun : (fun t : ℝ ↦ |t| ^ 3) = fun t : ℝ ↦ t * (t * |t|) := by
    ext t
    calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
      _ = t ^ 2 * |t| := by rw [sq_abs]
      _ = t * (t * |t|) := by ring
  rw [hfun]
  convert (hasDerivAt_id' u).mul (hasDerivAt_mul_abs u) using 1
  ring

private lemma contDiff_two_abs_cube : ContDiff ℝ 2 (fun t : ℝ ↦ |t| ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_abs_cube u).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ |t| ^ 3) = fun u : ℝ ↦ 3 * (u * |u|) := by
    ext u
    rw [(hasDerivAt_abs_cube u).deriv]
    ring
  rw [hderiv]
  exact contDiff_const.mul contDiff_one_mul_abs

private lemma hasDerivAt_shift_abs_cube (c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t + c| ^ 3) (3 * (s + c) * |s + c|) s := by
  simpa [Function.comp_def] using
    (hasDerivAt_abs_cube (s + c)).comp s ((hasDerivAt_id s).add_const c)

private lemma contDiff_two_shift_abs_cube (c : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ |t + c| ^ 3) :=
  contDiff_two_abs_cube.comp (contDiff_id.add contDiff_const)

/-- Exact one-dimensional derivative of $t \mapsto \text{cubicSplineShape}(|t|)$ at every
$s \in \mathbb{R}$, including across the spline knots $0, \pm 1, \pm 2$. -/
theorem hasDerivAt_cubicSplineShape_abs (s : ℝ) :
    HasDerivAt (fun t ↦ cubicSplineShape |t|)
      (Real.sign s * cubicSplineShapeDeriv |s|) s := by
  have hfun : (fun t ↦ cubicSplineShape |t|) =
      fun t : ℝ ↦ 1 / 8 * (|t + 2| ^ 3 - 4 * |t + 1| ^ 3 + 6 * |t + 0| ^ 3 -
        4 * |t + (-1)| ^ 3 + |t + (-2)| ^ 3) := by
    ext t
    rw [cubicSplineShape_abs_eq_sum_abs_cube]
    ring_nf
  rw [hfun, sign_mul_cubicSplineShapeDeriv_abs_eq]
  have h1 := hasDerivAt_shift_abs_cube 2 s
  have h2 := (hasDerivAt_shift_abs_cube 1 s).const_mul 4
  have h3 := (hasDerivAt_shift_abs_cube 0 s).const_mul 6
  have h4 := (hasDerivAt_shift_abs_cube (-1) s).const_mul 4
  have h5 := hasDerivAt_shift_abs_cube (-2) s
  convert (((h1.sub h2).add h3).sub h4 |>.add h5).const_mul (1 / 8 : ℝ) using 1
  ring_nf

/-- Pointwise `deriv` formula for $t \mapsto \text{cubicSplineShape}(|t|)$ on all of
$\mathbb{R}$. -/
theorem deriv_cubicSplineShape_abs (s : ℝ) :
    deriv (fun t ↦ cubicSplineShape |t|) s = Real.sign s * cubicSplineShapeDeriv |s| :=
  (hasDerivAt_cubicSplineShape_abs s).deriv

/-- The symmetric one-dimensional cubic B-spline $s \mapsto \text{cubicSplineShape}(|s|)$ is
globally $C^2$ on $\mathbb{R}$. -/
theorem contDiff_two_cubicSplineShape_abs :
    ContDiff ℝ 2 (fun s : ℝ ↦ cubicSplineShape |s|) := by
  have hfun : (fun s : ℝ ↦ cubicSplineShape |s|) =
      fun t : ℝ ↦ 1 / 8 * (|t + 2| ^ 3 - 4 * |t + 1| ^ 3 + 6 * |t + 0| ^ 3 -
        4 * |t + (-1)| ^ 3 + |t + (-2)| ^ 3) := by
    ext t
    rw [cubicSplineShape_abs_eq_sum_abs_cube]
    ring_nf
  rw [hfun]
  refine contDiff_const.mul ?_
  refine ((((contDiff_two_shift_abs_cube 2).sub
      (contDiff_const.mul (contDiff_two_shift_abs_cube 1))).add
      (contDiff_const.mul (contDiff_two_shift_abs_cube 0))).sub
      (contDiff_const.mul (contDiff_two_shift_abs_cube (-1)))).add
      (contDiff_two_shift_abs_cube (-2))

/-- `cubicSplineShape` is strictly decreasing on its active closed radial interval $[0, 2]$. -/
theorem strictAntiOn_cubicSplineShape : StrictAntiOn cubicSplineShape (Icc 0 2) := by
  have hanti : StrictAntiOn (fun q : ℝ ↦ cubicSplineShape |q|) (Icc 0 2) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 2)
      contDiff_two_cubicSplineShape_abs.continuous.continuousOn ?_
    rw [interior_Icc]
    intro q hq
    rw [deriv_cubicSplineShape_abs, Real.sign_of_pos hq.1, one_mul, abs_of_pos hq.1]
    exact cubicSplineShapeDeriv_neg_of_mem_Ioo hq
  exact hanti.congr fun q hq ↦ by dsimp only; rw [abs_of_nonneg hq.1]

/-! ### 2D and 3D cubic B-spline kernels, radial moments, and Lebesgue unity integrals -/

/-- Two-dimensional cubic B-spline normalization factor $\alpha_2^c = 10 / (7 \pi l^2)$. -/
@[expose] def cubicSplineNorm2D (l : ℝ) : ℝ :=
  10 / (7 * Real.pi * l ^ 2)

theorem cubicSplineNorm2D_def (l : ℝ) :
    cubicSplineNorm2D l = 10 / (7 * Real.pi * l ^ 2) :=
  rfl

@[simp]
theorem cubicSplineNorm2D_zero : cubicSplineNorm2D 0 = 0 := by
  simp [cubicSplineNorm2D]

/-- For $l > 0$, `cubicSplineNorm2D l` is strictly positive. -/
theorem cubicSplineNorm2D_pos {l : ℝ} (hl : 0 < l) : 0 < cubicSplineNorm2D l := by
  rw [cubicSplineNorm2D_def]
  positivity

/-- Three-dimensional cubic B-spline normalization factor $\alpha_3^c = 1 / (\pi l^3)$. -/
@[expose] def cubicSplineNorm3D (l : ℝ) : ℝ :=
  1 / (Real.pi * l ^ 3)

theorem cubicSplineNorm3D_def (l : ℝ) :
    cubicSplineNorm3D l = 1 / (Real.pi * l ^ 3) :=
  rfl

@[simp]
theorem cubicSplineNorm3D_zero : cubicSplineNorm3D 0 = 0 := by
  simp [cubicSplineNorm3D]

/-- For $l > 0$, `cubicSplineNorm3D l` is strictly positive. -/
theorem cubicSplineNorm3D_pos {l : ℝ} (hl : 0 < l) : 0 < cubicSplineNorm3D l := by
  rw [cubicSplineNorm3D_def]
  positivity

/-- Two-dimensional radial cubic B-spline smoothing kernel $w(r, l) = \alpha_2^c \sigma(r / l)$. -/
@[expose] def cubicSplineKernel2D (l r : ℝ) : ℝ :=
  cubicSplineNorm2D l * cubicSplineShape (r / l)

theorem cubicSplineKernel2D_def (l r : ℝ) :
    cubicSplineKernel2D l r = cubicSplineNorm2D l * cubicSplineShape (r / l) :=
  rfl

@[simp]
theorem cubicSplineKernel2D_zero_left (r : ℝ) : cubicSplineKernel2D 0 r = 0 := by
  simp [cubicSplineKernel2D]

@[simp]
theorem cubicSplineKernel2D_zero_right (l : ℝ) :
    cubicSplineKernel2D l 0 = cubicSplineNorm2D l := by
  simp [cubicSplineKernel2D]

/-- For $l \ge 0$, `cubicSplineKernel2D l r` is nonnegative for all $r \in \mathbb{R}$. -/
theorem cubicSplineKernel2D_nonneg {l : ℝ} (hl : 0 ≤ l) (r : ℝ) :
    0 ≤ cubicSplineKernel2D l r := by
  rcases eq_or_lt_of_le hl with rfl | hpos
  · simp
  · exact mul_nonneg (cubicSplineNorm2D_pos hpos).le (cubicSplineShape_nonneg _)

/-- For $l > 0$ and $r \ge 2 l$, `cubicSplineKernel2D l r` vanishes. -/
theorem cubicSplineKernel2D_eq_zero_of_two_mul_le {l r : ℝ} (hl : 0 < l) (hr : 2 * l ≤ r) :
    cubicSplineKernel2D l r = 0 := by
  rw [cubicSplineKernel2D_def, cubicSplineShape_eq_zero_of_two_le ((le_div_iff₀ hl).mpr hr),
    mul_zero]

/-- Three-dimensional radial cubic B-spline smoothing kernel
$w(r, l) = \alpha_3^c \sigma(r / l)$. -/
@[expose] def cubicSplineKernel3D (l r : ℝ) : ℝ :=
  cubicSplineNorm3D l * cubicSplineShape (r / l)

theorem cubicSplineKernel3D_def (l r : ℝ) :
    cubicSplineKernel3D l r = cubicSplineNorm3D l * cubicSplineShape (r / l) :=
  rfl

@[simp]
theorem cubicSplineKernel3D_zero_left (r : ℝ) : cubicSplineKernel3D 0 r = 0 := by
  simp [cubicSplineKernel3D]

@[simp]
theorem cubicSplineKernel3D_zero_right (l : ℝ) :
    cubicSplineKernel3D l 0 = cubicSplineNorm3D l := by
  simp [cubicSplineKernel3D]

/-- For $l \ge 0$, `cubicSplineKernel3D l r` is nonnegative for all $r \in \mathbb{R}$. -/
theorem cubicSplineKernel3D_nonneg {l : ℝ} (hl : 0 ≤ l) (r : ℝ) :
    0 ≤ cubicSplineKernel3D l r := by
  rcases eq_or_lt_of_le hl with rfl | hpos
  · simp
  · exact mul_nonneg (cubicSplineNorm3D_pos hpos).le (cubicSplineShape_nonneg _)

/-- For $l > 0$ and $r \ge 2 l$, `cubicSplineKernel3D l r` vanishes. -/
theorem cubicSplineKernel3D_eq_zero_of_two_mul_le {l r : ℝ} (hl : 0 < l) (hr : 2 * l ≤ r) :
    cubicSplineKernel3D l r = 0 := by
  rw [cubicSplineKernel3D_def, cubicSplineShape_eq_zero_of_two_le ((le_div_iff₀ hl).mpr hr),
    mul_zero]

private lemma continuousOn_cubicSplineShape_Ici :
    ContinuousOn cubicSplineShape (Ici 0) :=
  contDiff_two_cubicSplineShape_abs.continuous.continuousOn.congr fun q hq ↦ by
    dsimp only
    rw [abs_of_nonneg hq]

/-- Exact first radial moment $\int_0^2 \sigma(q) q \, \mathrm{d}q = 7 / 20$ of the cubic
B-spline shape, governing two-dimensional kernel normalization. -/
theorem integral_cubicSplineShape_mul_id :
    (∫ q in (0 : ℝ)..2, cubicSplineShape q * q) = 7 / 20 := by
  have hcont : ContinuousOn (fun q : ℝ ↦ cubicSplineShape q * q) (Ici 0) :=
    continuousOn_cubicSplineShape_Ici.mul continuousOn_id
  have hint01 : IntervalIntegrable (fun q : ℝ ↦ cubicSplineShape q * q) volume 0 1 :=
    (hcont.mono (by intro x hx; rw [uIcc_of_le zero_le_one] at hx; exact hx.1)).intervalIntegrable
  have hint12 : IntervalIntegrable (fun q : ℝ ↦ cubicSplineShape q * q) volume 1 2 :=
    (hcont.mono (by
      intro x hx; rw [uIcc_of_le one_le_two] at hx; exact mem_Ici.mpr (by linarith [hx.1])
    )).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint12]
  have h1 : (∫ q in (0 : ℝ)..1, cubicSplineShape q * q) =
      ∫ q in (0 : ℝ)..1, (1 - 3 / 2 * q ^ 2 + 3 / 4 * q ^ 3) * q := by
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [uIcc_of_le zero_le_one] at hq
    rw [cubicSplineShape_of_mem_Icc_zero_one hq]
  have h2 : (∫ q in (1 : ℝ)..2, cubicSplineShape q * q) =
      ∫ q in (1 : ℝ)..2, 1 / 4 * (2 - q) ^ 3 * q := by
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [uIcc_of_le one_le_two] at hq
    rw [cubicSplineShape_of_mem_Icc_one_two hq]
  rw [h1, h2]
  have hd1 : ∀ q ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 1 / 2 * x ^ 2 - 3 / 8 * x ^ 4 + 3 / 20 * x ^ 5)
        ((1 - 3 / 2 * q ^ 2 + 3 / 4 * q ^ 3) * q) q := by
    intro q _
    convert (((hasDerivAt_pow 2 q).const_mul (1 / 2 : ℝ)).sub
      ((hasDerivAt_pow 4 q).const_mul (3 / 8 : ℝ)) |>.add
      ((hasDerivAt_pow 5 q).const_mul (3 / 20 : ℝ))) using 1
    ring
  have hd2 : ∀ q ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun x : ℝ ↦ x ^ 2 - x ^ 3 + 3 / 8 * x ^ 4 - 1 / 20 * x ^ 5)
        (1 / 4 * (2 - q) ^ 3 * q) q := by
    intro q _
    convert (((hasDerivAt_pow 2 q).sub (hasDerivAt_pow 3 q)).add
      ((hasDerivAt_pow 4 q).const_mul (3 / 8 : ℝ)) |>.sub
      ((hasDerivAt_pow 5 q).const_mul (1 / 20 : ℝ))) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
        (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- Exact second radial moment $\int_0^2 \sigma(q) q^2 \, \mathrm{d}q = 1 / 4$ of the cubic
B-spline shape, governing three-dimensional kernel normalization. -/
theorem integral_cubicSplineShape_mul_sq :
    (∫ q in (0 : ℝ)..2, cubicSplineShape q * q ^ 2) = 1 / 4 := by
  have hcont : ContinuousOn (fun q : ℝ ↦ cubicSplineShape q * q ^ 2) (Ici 0) :=
    continuousOn_cubicSplineShape_Ici.mul (continuousOn_id.pow 2)
  have hint01 : IntervalIntegrable (fun q : ℝ ↦ cubicSplineShape q * q ^ 2) volume 0 1 :=
    (hcont.mono (by intro x hx; rw [uIcc_of_le zero_le_one] at hx; exact hx.1)).intervalIntegrable
  have hint12 : IntervalIntegrable (fun q : ℝ ↦ cubicSplineShape q * q ^ 2) volume 1 2 :=
    (hcont.mono (by
      intro x hx; rw [uIcc_of_le one_le_two] at hx; exact mem_Ici.mpr (by linarith [hx.1])
    )).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint12]
  have h1 : (∫ q in (0 : ℝ)..1, cubicSplineShape q * q ^ 2) =
      ∫ q in (0 : ℝ)..1, (1 - 3 / 2 * q ^ 2 + 3 / 4 * q ^ 3) * q ^ 2 := by
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [uIcc_of_le zero_le_one] at hq
    rw [cubicSplineShape_of_mem_Icc_zero_one hq]
  have h2 : (∫ q in (1 : ℝ)..2, cubicSplineShape q * q ^ 2) =
      ∫ q in (1 : ℝ)..2, 1 / 4 * (2 - q) ^ 3 * q ^ 2 := by
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [uIcc_of_le one_le_two] at hq
    rw [cubicSplineShape_of_mem_Icc_one_two hq]
  rw [h1, h2]
  have hd1 : ∀ q ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 1 / 3 * x ^ 3 - 3 / 10 * x ^ 5 + 1 / 8 * x ^ 6)
        ((1 - 3 / 2 * q ^ 2 + 3 / 4 * q ^ 3) * q ^ 2) q := by
    intro q _
    convert (((hasDerivAt_pow 3 q).const_mul (1 / 3 : ℝ)).sub
      ((hasDerivAt_pow 5 q).const_mul (3 / 10 : ℝ)) |>.add
      ((hasDerivAt_pow 6 q).const_mul (1 / 8 : ℝ))) using 1
    ring
  have hd2 : ∀ q ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun x : ℝ ↦ 2 / 3 * x ^ 3 - 3 / 4 * x ^ 4 + 3 / 10 * x ^ 5 - 1 / 24 * x ^ 6)
        (1 / 4 * (2 - q) ^ 3 * q ^ 2) q := by
    intro q _
    convert (((hasDerivAt_pow 3 q).const_mul (2 / 3 : ℝ)).sub
      ((hasDerivAt_pow 4 q).const_mul (3 / 4 : ℝ)) |>.add
      ((hasDerivAt_pow 5 q).const_mul (3 / 10 : ℝ)) |>.sub
      ((hasDerivAt_pow 6 q).const_mul (1 / 24 : ℝ))) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
        (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

private lemma integrable_radial_cubicSplineShape {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [ProperSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    {l : ℝ} (hl : 0 < l) (c : ℝ) (r_i : E) :
    Integrable (fun ξ : E ↦ c * cubicSplineShape (‖ξ - r_i‖ / l)) := by
  have hcont : Continuous (fun ξ : E ↦ c * cubicSplineShape (‖ξ - r_i‖ / l)) := by
    have heq : (fun ξ : E ↦ c * cubicSplineShape (‖ξ - r_i‖ / l)) =
        fun ξ : E ↦ c * cubicSplineShape |‖ξ - r_i‖ / l| := by
      ext ξ
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hl.le)]
    rw [heq]
    exact continuous_const.mul
      (contDiff_two_cubicSplineShape_abs.continuous.comp
        (((continuous_id.sub continuous_const).norm).div_const l))
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall r_i (2 * l)) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hlt
  push Not at hlt
  apply hξ
  rw [cubicSplineShape_eq_zero_of_two_le ((le_div_iff₀ hl).mpr hlt.le), mul_zero]

private lemma setIntegral_Ioi_pow_mul_cubicSplineShape {l : ℝ} (hl : 0 < l) (c : ℝ) (k : ℕ) :
    (∫ y in Ioi (0 : ℝ), y ^ k • (c * cubicSplineShape (y / l))) =
      c * l ^ (k + 1) * ∫ q in (0 : ℝ)..2, cubicSplineShape q * q ^ k := by
  have htrunc : (∫ y in Ioi (0 : ℝ), y ^ k • (c * cubicSplineShape (y / l))) =
      ∫ y in Ioc (0 : ℝ) (2 * l), y ^ k * (c * cubicSplineShape (y / l)) := by
    have hcongr : EqOn (fun y : ℝ ↦ y ^ k • (c * cubicSplineShape (y / l)))
        ((Ioc (0 : ℝ) (2 * l)).indicator
          (fun y : ℝ ↦ y ^ k * (c * cubicSplineShape (y / l)))) (Ioi 0) := by
      intro y hy
      rw [mem_Ioi] at hy
      dsimp only
      by_cases hle : y ≤ 2 * l
      · rw [indicator_of_mem (s := Ioc (0 : ℝ) (2 * l)) ⟨hy, hle⟩, smul_eq_mul]
      · push Not at hle
        rw [indicator_of_notMem (s := Ioc (0 : ℝ) (2 * l)) (fun h ↦ hle.not_ge h.2), smul_eq_mul,
          cubicSplineShape_eq_zero_of_two_le ((le_div_iff₀ hl).mpr hle.le), mul_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self]
  rw [htrunc, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * l)]
  have hbound : (2 * l : ℝ) = l * 2 := by ring
  have hzero : (0 : ℝ) = l * 0 := by ring
  rw [hzero, hbound,
    ← intervalIntegral.smul_integral_comp_mul_left
      (fun y : ℝ ↦ y ^ k * (c * cubicSplineShape (y / l))) l]
  simp only [smul_eq_mul, mul_div_cancel_left₀ _ hl.ne']
  have hpull : (fun x : ℝ ↦ (l * x) ^ k * (c * cubicSplineShape x)) =
      fun x : ℝ ↦ (c * l ^ k) * (cubicSplineShape x * x ^ k) := by
    ext x; ring
  rw [hpull, intervalIntegral.integral_const_mul]
  ring

/-- For any positive smoothing length $l > 0$ and center $\bm{r}_i \in \mathbb{R}^2$, the
two-dimensional cubic B-spline kernel $\bm{\xi} \mapsto w(\|\bm{\xi} - \bm{r}_i\|, l)$ is Lebesgue
integrable on $\mathbb{R}^2$. -/
theorem integrable_cubicSplineKernel2D {l : ℝ} (hl : 0 < l)
    (r_i : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ cubicSplineKernel2D l ‖ξ - r_i‖) :=
  integrable_radial_cubicSplineShape hl (cubicSplineNorm2D l) r_i

/-- Exact two-dimensional Lebesgue partition-of-unity identity
$\int_{\mathbb{R}^2} w(\|\bm{\xi} - \bm{r}_i\|, l) \, \mathrm{d}\bm{\xi} = 1$ for $l > 0$. -/
theorem integral_cubicSplineKernel2D_eq_one {l : ℝ} (hl : 0 < l)
    (r_i : EuclideanSpace ℝ (Fin 2)) :
    (∫ ξ : EuclideanSpace ℝ (Fin 2), cubicSplineKernel2D l ‖ξ - r_i‖) = 1 := by
  rw [integral_sub_right_eq_self (fun x : EuclideanSpace ℝ (Fin 2) ↦ cubicSplineKernel2D l ‖x‖)
      r_i,
    integral_fun_norm_addHaar volume (cubicSplineKernel2D l)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_nonneg]
  rw [hdim, hball]
  change (2 : ℕ) • Real.pi •
    (∫ y in Ioi (0 : ℝ), y ^ 1 • (cubicSplineNorm2D l * cubicSplineShape (y / l))) = 1
  rw [setIntegral_Ioi_pow_mul_cubicSplineShape hl (cubicSplineNorm2D l) 1]
  simp only [pow_one]
  rw [integral_cubicSplineShape_mul_id, cubicSplineNorm2D_def]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlne : l ≠ 0 := hl.ne'
  field_simp
  ring

/-- For any positive smoothing length $l > 0$ and center $\bm{r}_i \in \mathbb{R}^3$, the
three-dimensional cubic B-spline kernel $\bm{\xi} \mapsto w(\|\bm{\xi} - \bm{r}_i\|, l)$ is Lebesgue
integrable on $\mathbb{R}^3$. -/
theorem integrable_cubicSplineKernel3D {l : ℝ} (hl : 0 < l)
    (r_i : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ cubicSplineKernel3D l ‖ξ - r_i‖) :=
  integrable_radial_cubicSplineShape hl (cubicSplineNorm3D l) r_i

/-- Exact three-dimensional Lebesgue partition-of-unity identity
$\int_{\mathbb{R}^3} w(\|\bm{\xi} - \bm{r}_i\|, l) \, \mathrm{d}\bm{\xi} = 1$ for $l > 0$. -/
theorem integral_cubicSplineKernel3D_eq_one {l : ℝ} (hl : 0 < l)
    (r_i : EuclideanSpace ℝ (Fin 3)) :
    (∫ ξ : EuclideanSpace ℝ (Fin 3), cubicSplineKernel3D l ‖ξ - r_i‖) = 1 := by
  rw [integral_sub_right_eq_self (fun x : EuclideanSpace ℝ (Fin 3) ↦ cubicSplineKernel3D l ‖x‖)
      r_i,
    integral_fun_norm_addHaar volume (cubicSplineKernel3D l)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = Real.pi * 4 / 3 := by
    have hpos : 0 ≤ Real.pi * 4 / 3 := by positivity
    simp [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_ofReal hpos]
  rw [hdim, hball]
  change (3 : ℕ) • (Real.pi * 4 / 3) •
    (∫ y in Ioi (0 : ℝ), y ^ 2 • (cubicSplineNorm3D l * cubicSplineShape (y / l))) = 1
  rw [setIntegral_Ioi_pow_mul_cubicSplineShape hl (cubicSplineNorm3D l) 2,
    integral_cubicSplineShape_mul_sq, cubicSplineNorm3D_def]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlne : l ≠ 0 := hl.ne'
  field_simp
  ring

end Papers.arxiv_2607_28872
end
