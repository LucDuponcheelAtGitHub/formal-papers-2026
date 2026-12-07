module
/- Source paper attribution (adapted work):
   Adapted from: O. O. Pokutnyi, R. R. Salimov, M. V. Stefanchuk,
   "Extremal problem of area approximation", arXiv:2607.24828 (v2),
   https://arxiv.org/abs/2607.24828. Copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2607_24828.Preliminaries

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Power Function Approximation: Area Formula and Critical Point System

This module formalizes Section 3 (*"The case $x^m$"*) of O. O. Pokutnyi, R. R. Salimov, and
M. V. Stefanchuk, *"Extremal problem of area approximation"* (`arXiv:2607.24828v2`), analyzing
the planar area enclosed between a power function $f(x) = x^m$ on $[a, b] \subseteq [0, \infty)$
and an inscribed polygonal interpolant with $n$ interior nodes:

1. **Secant line and single-cell secant area for $x^m$**: explicit slope-intercept formula for
   `PiecewiseLinear.secantLine (fun t ↦ t ^ m) p q`, closed-form and piecewise formulas for
   `PiecewiseLinear.secantArea (fun t ↦ t ^ m) p q` over $[p, q] \subseteq [0, \infty)$, and strict
   positivity when $2 \le m$ and $0 \le p < q$.
2. **Smooth polynomial area functional and subdivision sum**: the polynomial functional
   `PiecewiseLinear.powerAreaSum` on `EuclideanSpace ℝ (Fin n)`, its $C^\infty$ regularity and
   low-node specializations ($n \in \{0, 1, 2\}$), and equality with `PiecewiseLinear.polygonalArea`
   and `PiecewiseLinear.interiorPolygonalArea` on `PiecewiseLinear.openPartitionDomain`.
3. **Partial derivatives, Hessian transfer, and critical-point system**: coordinate partial
   derivatives of `PiecewiseLinear.powerAreaSum` and `PiecewiseLinear.interiorPolygonalArea`,
   local germ identification of gradients and Hessian matrices on
   `PiecewiseLinear.openPartitionDomain`, and the nonlinear secant-slope system characterizing
   critical partitions $\nabla S(u) = 0$.

## Main declarations

- `PiecewiseLinear.secantLine_pow`
- `PiecewiseLinear.secantArea_pow`, `PiecewiseLinear.secantArea_pow_zero_left`,
  `PiecewiseLinear.secantArea_pow_piecewise`, `PiecewiseLinear.secantArea_pow_pos`
- `PiecewiseLinear.powerAreaSum`, `PiecewiseLinear.powerAreaSum_def`,
  `PiecewiseLinear.powerAreaSum_zero`, `PiecewiseLinear.powerAreaSum_one`,
  `PiecewiseLinear.powerAreaSum_two`, `PiecewiseLinear.powerAreaSum_three_zero_two`,
  `PiecewiseLinear.contDiff_powerAreaSum`, `PiecewiseLinear.differentiable_powerAreaSum`
- `PiecewiseLinear.polygonalArea_pow`, `PiecewiseLinear.interiorPolygonalArea_pow`,
  `PiecewiseLinear.eventuallyEq_interiorPolygonalArea_pow`,
  `PiecewiseLinear.contDiffOn_interiorPolygonalArea_pow`
- `PiecewiseLinear.partialDeriv_powerAreaSum`, `PiecewiseLinear.partialDeriv_powerAreaSum_one`,
  `PiecewiseLinear.partialDeriv_powerAreaSum_three_zero_two_zero`,
  `PiecewiseLinear.partialDeriv_powerAreaSum_three_zero_two_one`,
  `PiecewiseLinear.partialDeriv_interiorPolygonalArea_pow`,
  `PiecewiseLinear.gradient_interiorPolygonalArea_pow_eq_gradient_powerAreaSum`,
  `PiecewiseLinear.hessianMatrix_interiorPolygonalArea_pow_eq_hessianMatrix_powerAreaSum`
- `PiecewiseLinear.gradient_interiorPolygonalArea_pow_eq_zero_iff`,
  `PiecewiseLinear.criticalPoint_system_pow_of_gradient_eq_zero`

## Source correspondence

- **Lemma 3.1 (`\label{lemma6}`, `arxivPSS.tex:398–404`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.secantLine_pow`.
- **Lemma 3.2 (`\label{lemma7}`, `arxivPSS.tex:418–429`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.secantArea_pow`, `PiecewiseLinear.secantArea_pow_zero_left`,
  `PiecewiseLinear.secantArea_pow_piecewise`, and `PiecewiseLinear.secantArea_pow_pos`.
- **Lemma 3.3 (`\label{lemma8}`, `arxivPSS.tex:472–495`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.powerAreaSum`, `PiecewiseLinear.polygonalArea_pow`, and
  `PiecewiseLinear.interiorPolygonalArea_pow`.
- **Theorem 3.1 (`\label{theorem2}`, `arxivPSS.tex:534–546`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.partialDeriv_powerAreaSum`,
  `PiecewiseLinear.partialDeriv_interiorPolygonalArea_pow`,
  `PiecewiseLinear.gradient_interiorPolygonalArea_pow_eq_zero_iff`, and
  `PiecewiseLinear.criticalPoint_system_pow_of_gradient_eq_zero`.
-/

public section

open Filter Set MeasureTheory
open scoped Gradient Topology

namespace Papers.arxiv_2607_24828

namespace PiecewiseLinear

/-! ### Secant line and single-subinterval enclosed area for `x ↦ x ^ m` -/

section SecantPow

/-- For `m : ℕ` and `p < q`, the secant line to `t ↦ t ^ m` through `(p, p ^ m)` and `(q, q ^ m)`
is given in slope-intercept form by
`((q ^ m - p ^ m) / (q - p)) * x + (q * p ^ m - p * q ^ m) / (q - p)`. -/
theorem secantLine_pow (m : ℕ) {p q : ℝ} (hpq : p < q) (x : ℝ) :
    secantLine (fun t : ℝ ↦ t ^ m) p q x =
      (q ^ m - p ^ m) / (q - p) * x + (q * p ^ m - p * q ^ m) / (q - p) := by
  have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
  rw [secantLine_def]
  field_simp [hne]
  ring

private lemma intervalIntegral_pow_eq (m : ℕ) (p q : ℝ) :
    (∫ x in p..q, x ^ m) = (q ^ (m + 1) - p ^ (m + 1)) / ((m : ℝ) + 1) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc p q,
      HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / ((m : ℝ) + 1)) (x ^ m) x := fun x _ ↦ by
    have h := (hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)
    push_cast at h
    exact h.congr_deriv (by field_simp [hm1])
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ m) volume p q :=
    (continuous_pow m).intervalIntegrable p q
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- For `m : ℕ` and `0 ≤ p < q`, the planar area between `t ↦ t ^ m` and its secant line on
`[p, q]` equals
`(p ^ m * q - q ^ m * p) / 2 + ((m - 1) / (2 * (m + 1))) * (q ^ (m + 1) - p ^ (m + 1))`. -/
theorem secantArea_pow (m : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    secantArea (fun t : ℝ ↦ t ^ m) p q =
      (p ^ m * q - q ^ m * p) / 2 +
        ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * (q ^ (m + 1) - p ^ (m + 1)) := by
  have hq : (q : ℝ) ∈ Set.Ici (0 : ℝ) := hp.trans hpq.le
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [secantArea_eq_sub_integral_of_convexOn (convexOn_pow m) hp hq hpq
      (continuous_pow m).continuousOn,
    intervalIntegral_pow_eq m p q]
  have hp_succ : p ^ (m + 1) = p ^ m * p := pow_succ p m
  have hq_succ : q ^ (m + 1) = q ^ m * q := pow_succ q m
  field_simp [hm1]
  linear_combination ((m : ℝ) + 1) * q * hp_succ - ((m : ℝ) + 1) * p * hq_succ - 2 * hp_succ +
    2 * hq_succ

/-- For `2 ≤ m` and `0 < q`, the planar area between `t ↦ t ^ m` and its secant line on `[0, q]`
equals `((m - 1) / (2 * (m + 1))) * q ^ (m + 1)`. -/
theorem secantArea_pow_zero_left {m : ℕ} (hm : 2 ≤ m) {q : ℝ} (hq : 0 < q) :
    secantArea (fun t : ℝ ↦ t ^ m) 0 q =
      ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * q ^ (m + 1) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hm)
  rw [secantArea_pow m le_rfl hq, zero_pow hm0, zero_pow (Nat.succ_ne_zero m)]
  ring

/-- Two-branch piecewise representation of the secant area of `t ↦ t ^ m` on `[p, q]` for `2 ≤ m`
and `0 ≤ p < q`, separating the interior case `0 < p` from the boundary case `p = 0`. -/
theorem secantArea_pow_piecewise {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    secantArea (fun t : ℝ ↦ t ^ m) p q =
      if 0 < p then
        (p ^ m * q - q ^ m * p) / 2 +
          ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * (q ^ (m + 1) - p ^ (m + 1))
      else
        ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * q ^ (m + 1) := by
  rcases lt_or_eq_of_le hp with hp_pos | rfl
  · rw [ite_eq_left hp_pos]
    exact secantArea_pow m hp_pos.le hpq
  · rw [ite_eq_right (lt_irrefl (0 : ℝ))]
    exact secantArea_pow_zero_left hm hpq

/-- For `2 ≤ m` and `0 ≤ p < q`, the enclosed area between `t ↦ t ^ m` and its secant line over
`[p, q]` is strictly positive. -/
theorem secantArea_pow_pos {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    0 < secantArea (fun t : ℝ ↦ t ^ m) p q := by
  have hq : (q : ℝ) ∈ Set.Ici (0 : ℝ) := hp.trans hpq.le
  have hle : ∀ x ∈ Set.Icc p q, x ^ m ≤ secantLine (fun t : ℝ ↦ t ^ m) p q x :=
    fun x hx ↦ le_secantLine_of_convexOn (convexOn_pow m) hp hq hpq hx
  rw [secantArea_def,
    enclosedArea_eq_intervalIntegral_sub_of_le hpq.le (continuous_pow m).continuousOn
      (continuousOn_secantLine (fun t : ℝ ↦ t ^ m) p q (Set.Icc p q)) hle,
    sub_pos]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpq
    (continuous_pow m).continuousOn
    (continuousOn_secantLine (fun t : ℝ ↦ t ^ m) p q (Set.Icc p q))
    (fun x hx ↦ hle x (Set.Ioc_subset_Icc_self hx)) ?_
  refine ⟨(p + q) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  have hstrict := (strictConvexOn_pow hm).2 hp hq hpq.ne
    (show (0 : ℝ) < 1 / 2 by positivity) (show (0 : ℝ) < 1 / 2 by positivity) (by norm_num)
  have hmid_lhs : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) = (p + q) / 2 := by
    simp only [smul_eq_mul]; ring
  have hmid_rhs : (1 / 2 : ℝ) • p ^ m + (1 / 2 : ℝ) • q ^ m =
      secantLine (fun t : ℝ ↦ t ^ m) p q ((p + q) / 2) := by
    have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
    rw [secantLine_def]
    simp only [smul_eq_mul]
    field_simp [hne]
    ring
  rwa [hmid_lhs, hmid_rhs] at hstrict

end SecantPow

/-! ### Polynomial area functional and total polygonal area formula for `x ↦ x ^ m` -/

section PolygonalAreaPow

/-- Smooth polynomial functional on `EuclideanSpace ℝ (Fin n)` expressing the polygonal deviation
area of `t ↦ t ^ m` on `[a, b]` across all `u ∈ openPartitionDomain n a b` when `0 ≤ a`:
`(1 / 2) * ∑ i, (x_i ^ m * x_{i + 1} - x_{i + 1} ^ m * x_i)` plus
`((m - 1) / (2 * (m + 1))) * (b ^ (m + 1) - a ^ (m + 1))`, for `x = extendPartition a b u.ofLp`. -/
noncomputable def powerAreaSum (m : ℕ) (a b : ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) *
      (∑ i : Fin (n + 1),
        (extendPartition a b u.ofLp i.castSucc ^ m * extendPartition a b u.ofLp i.succ -
          extendPartition a b u.ofLp i.succ ^ m * extendPartition a b u.ofLp i.castSucc)) +
    ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * (b ^ (m + 1) - a ^ (m + 1))

theorem powerAreaSum_def (m : ℕ) (a b : ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    powerAreaSum m a b u =
      (1 / 2 : ℝ) *
          (∑ i : Fin (n + 1),
            (extendPartition a b u.ofLp i.castSucc ^ m * extendPartition a b u.ofLp i.succ -
              extendPartition a b u.ofLp i.succ ^ m * extendPartition a b u.ofLp i.castSucc)) +
        ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * (b ^ (m + 1) - a ^ (m + 1)) := by rfl

@[simp, grind =]
theorem powerAreaSum_zero (m : ℕ) (a b : ℝ) (u : EuclideanSpace ℝ (Fin 0)) :
    powerAreaSum m a b u =
      (1 / 2 : ℝ) * (a ^ m * b - b ^ m * a) +
        ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * (b ^ (m + 1) - a ^ (m + 1)) := by
  rw [powerAreaSum_def, Fin.sum_univ_one]
  simp only [Fin.castSucc_zero, extendPartition_zero,
    show (0 : Fin 1).succ = Fin.last 1 from rfl, extendPartition_last]

/-- Explicit expansion of `powerAreaSum m a b` for one interior node (`n = 1`). -/
theorem powerAreaSum_one (m : ℕ) (a b : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    powerAreaSum m a b u =
      (1 / 2 : ℝ) *
          (a ^ m * u.ofLp 0 - (u.ofLp 0) ^ m * a +
            (u.ofLp 0) ^ m * b - b ^ m * u.ofLp 0) +
        ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * (b ^ (m + 1) - a ^ (m + 1)) := by
  rw [powerAreaSum_def, Fin.sum_univ_two,
    show extendPartition a b u.ofLp (0 : Fin 2).castSucc = a from extendPartition_zero a b u.ofLp,
    show extendPartition a b u.ofLp (0 : Fin 2).succ = u.ofLp 0 from
      extendPartition_castSucc_succ a b u.ofLp 0,
    show extendPartition a b u.ofLp (1 : Fin 2).castSucc = u.ofLp 0 from
      extendPartition_castSucc_succ a b u.ofLp 0,
    show extendPartition a b u.ofLp (1 : Fin 2).succ = b from extendPartition_last a b u.ofLp]
  ring

/-- Explicit expansion of `powerAreaSum m a b` for two interior nodes (`n = 2`). -/
theorem powerAreaSum_two (m : ℕ) (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    powerAreaSum m a b u =
      (1 / 2 : ℝ) *
          (a ^ m * u.ofLp 0 - (u.ofLp 0) ^ m * a +
            (u.ofLp 0) ^ m * u.ofLp 1 - (u.ofLp 1) ^ m * u.ofLp 0 +
            (u.ofLp 1) ^ m * b - b ^ m * u.ofLp 1) +
        ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * (b ^ (m + 1) - a ^ (m + 1)) := by
  rw [powerAreaSum_def, Fin.sum_univ_three,
    show extendPartition a b u.ofLp (0 : Fin 3).castSucc = a from extendPartition_zero a b u.ofLp,
    show extendPartition a b u.ofLp (0 : Fin 3).succ = u.ofLp 0 from
      extendPartition_castSucc_succ a b u.ofLp 0,
    show extendPartition a b u.ofLp (1 : Fin 3).castSucc = u.ofLp 0 from
      extendPartition_castSucc_succ a b u.ofLp 0,
    show extendPartition a b u.ofLp (1 : Fin 3).succ = u.ofLp 1 from
      extendPartition_castSucc_succ a b u.ofLp 1,
    show extendPartition a b u.ofLp (2 : Fin 3).castSucc = u.ofLp 1 from
      extendPartition_castSucc_succ a b u.ofLp 1,
    show extendPartition a b u.ofLp (2 : Fin 3).succ = b from extendPartition_last a b u.ofLp]
  ring

/-- Specialization of `powerAreaSum` to the cubic parabola (`m = 3`) on `[0, b]` with two interior
nodes (`n = 2`). -/
theorem powerAreaSum_three_zero_two (b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    powerAreaSum 3 0 b u =
      (1 / 2 : ℝ) *
          ((u.ofLp 0) ^ 3 * u.ofLp 1 - (u.ofLp 1) ^ 3 * u.ofLp 0 +
            (u.ofLp 1) ^ 3 * b - b ^ 3 * u.ofLp 1) +
        (1 / 4 : ℝ) * b ^ 4 := by
  rw [powerAreaSum_two]
  ring

/-- `powerAreaSum m a b` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_powerAreaSum (m : ℕ) (a b : ℝ) {n : ℕ} :
    ContDiff ℝ ⊤ (powerAreaSum m a b : EuclideanSpace ℝ (Fin n) → ℝ) := by
  unfold powerAreaSum
  refine (contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)).add contDiff_const
  exact (((contDiff_extendPartition_coord a b i.castSucc).pow m).mul
      (contDiff_extendPartition_coord a b i.succ)).sub
    (((contDiff_extendPartition_coord a b i.succ).pow m).mul
      (contDiff_extendPartition_coord a b i.castSucc))

/-- `powerAreaSum m a b` is differentiable everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_powerAreaSum (m : ℕ) (a b : ℝ) {n : ℕ} :
    Differentiable ℝ (powerAreaSum m a b : EuclideanSpace ℝ (Fin n) → ℝ) :=
  (contDiff_powerAreaSum m a b).differentiable (by simp)

private lemma sum_fin_succ_sub_castSucc {N : ℕ} (g : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, (g i.succ - g i.castSucc)) = g (Fin.last N) - g 0 := by
  induction N with
  | zero => simp [show Fin.last 0 = (0 : Fin 1) from rfl]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih fun j ↦ g j.castSucc]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Closed-form formula for the planar area enclosed between `t ↦ t ^ m` and its inscribed
polygonal interpolant along any strictly increasing `(n + 2)`-node partition `x` of `[a, b]` with
`0 ≤ a`, `x 0 = a`, and `x (Fin.last (n + 1)) = b`. -/
theorem polygonalArea_pow (m : ℕ) {n : ℕ} {a b : ℝ} {x : Fin (n + 2) → ℝ}
    (ha : 0 ≤ a) (hx0 : x 0 = a) (hxl : x (Fin.last (n + 1)) = b) (hx : StrictMono x) :
    polygonalArea (fun t : ℝ ↦ t ^ m) x =
      (1 / 2 : ℝ) *
          (∑ i : Fin (n + 1), (x i.castSucc ^ m * x i.succ - x i.succ ^ m * x i.castSucc)) +
        ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * (b ^ (m + 1) - a ^ (m + 1)) := by
  rw [polygonalArea_eq_sum_secantArea hx (continuous_pow m).continuousOn]
  have hcell : ∀ i : Fin (n + 1),
      secantArea (fun t : ℝ ↦ t ^ m) (x i.castSucc) (x i.succ) =
        (1 / 2 : ℝ) * (x i.castSucc ^ m * x i.succ - x i.succ ^ m * x i.castSucc) +
          ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) *
            (x i.succ ^ (m + 1) - x i.castSucc ^ (m + 1)) := fun i ↦ by
    have hxi : 0 ≤ x i.castSucc :=
      ha.trans (hx0 ▸ hx.monotone (Fin.zero_le i.castSucc))
    rw [secantArea_pow m hxi (hx i.castSucc_lt_succ)]
    ring
  simp_rw [hcell]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_fin_succ_sub_castSucc (fun j ↦ x j ^ (m + 1)), hxl, hx0]

/-- On `openPartitionDomain n a b` with `0 ≤ a`, `interiorPolygonalArea (fun t ↦ t ^ m) a b` agrees
pointwise with the smooth polynomial functional `powerAreaSum m a b`. -/
theorem interiorPolygonalArea_pow (m : ℕ) {n : ℕ} {a b : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (ha : 0 ≤ a) (hu : u ∈ openPartitionDomain n a b) :
    interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b u = powerAreaSum m a b u := by
  rw [interiorPolygonalArea_apply, powerAreaSum_def]
  exact polygonalArea_pow m ha (extendPartition_zero a b u.ofLp)
    (extendPartition_last a b u.ofLp) (mem_openPartitionDomain_iff.mp hu)

/-- Around any point `u ∈ openPartitionDomain n a b` with `0 ≤ a`,
`interiorPolygonalArea (fun t ↦ t ^ m) a b` and `powerAreaSum m a b` have the same germ at `𝓝 u`. -/
theorem eventuallyEq_interiorPolygonalArea_pow (m : ℕ) {n : ℕ} {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (ha : 0 ≤ a) (hu : u ∈ openPartitionDomain n a b) :
    interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b =ᶠ[𝓝 u] powerAreaSum m a b := by
  filter_upwards [(isOpen_openPartitionDomain n a b).mem_nhds hu] with v hv
    using interiorPolygonalArea_pow m ha hv

/-- For `0 ≤ a`, `interiorPolygonalArea (fun t ↦ t ^ m) a b` is smooth (`C^∞`) on the open domain
`openPartitionDomain n a b`. -/
theorem contDiffOn_interiorPolygonalArea_pow (m : ℕ) {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) :
    ContDiffOn ℝ ⊤ (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b)
      (openPartitionDomain n a b) :=
  (contDiff_powerAreaSum m a b).contDiffOn.congr fun _ hv ↦ interiorPolygonalArea_pow m ha hv

end PolygonalAreaPow

/-! ### Partial derivatives, Hessian transfer, and critical-point equations -/

section CriticalPointsPow

private lemma hasFDerivAt_extendPartition_coord_pow {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) {n : ℕ}
    (j : Fin (n + 2)) (u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ extendPartition a b v.ofLp j ^ m)
      (((m : ℝ) * extendPartition a b u.ofLp j ^ (m - 1)) • extendPartitionCoordCLM j) u := by
  cases m with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
  | succ d =>
    simpa only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
      (hasFDerivAt_extendPartition_coord a b j u).pow (d + 1)

/-- For `1 ≤ m`, the `k`-th partial derivative of `powerAreaSum m a b` at `u` equals
`(1 / 2) * (x_{k - 1} ^ m - x_{k + 1} ^ m + m * u_k ^ (m - 1) * (x_{k + 1} - x_{k - 1}))`, where
`x = extendPartition a b u.ofLp`. -/
theorem partialDeriv_powerAreaSum {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) {n : ℕ} (k : Fin n)
    (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.partialDeriv k (powerAreaSum m a b) u =
      (1 / 2 : ℝ) *
        (extendPartition a b u.ofLp k.castSucc.castSucc ^ m -
          extendPartition a b u.ofLp k.succ.succ ^ m +
          (m : ℝ) * (u.ofLp k) ^ (m - 1) *
            (extendPartition a b u.ofLp k.succ.succ -
              extendPartition a b u.ofLp k.castSucc.castSucc)) := by
  let x : Fin (n + 2) → ℝ := extendPartition a b u.ofLp
  let term : Fin (n + 1) → EuclideanSpace ℝ (Fin n) → ℝ := fun i v ↦
    extendPartition a b v.ofLp i.castSucc ^ m * extendPartition a b v.ofLp i.succ -
      extendPartition a b v.ofLp i.succ ^ m * extendPartition a b v.ofLp i.castSucc
  let L : Fin (n + 1) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦
    (x i.castSucc ^ m • extendPartitionCoordCLM i.succ +
        x i.succ • (((m : ℝ) * x i.castSucc ^ (m - 1)) • extendPartitionCoordCLM i.castSucc)) -
      (x i.succ ^ m • extendPartitionCoordCLM i.castSucc +
        x i.castSucc • (((m : ℝ) * x i.succ ^ (m - 1)) • extendPartitionCoordCLM i.succ))
  have hterm : ∀ i : Fin (n + 1), HasFDerivAt (term i) (L i) u := fun i ↦
    ((hasFDerivAt_extendPartition_coord_pow hm a b i.castSucc u).mul
      (hasFDerivAt_extendPartition_coord a b i.succ u)).sub
    ((hasFDerivAt_extendPartition_coord_pow hm a b i.succ u).mul
      (hasFDerivAt_extendPartition_coord a b i.castSucc u))
  have hsum : HasFDerivAt (fun v ↦ ∑ i : Fin (n + 1), term i v)
      (∑ i : Fin (n + 1), L i) u := HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hpas : HasFDerivAt (powerAreaSum m a b)
      ((1 / 2 : ℝ) • ∑ i : Fin (n + 1), L i) u := by
    rw [show powerAreaSum m a b = fun v ↦
        (1 / 2 : ℝ) * (∑ i : Fin (n + 1), term i v) +
          ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * (b ^ (m + 1) - a ^ (m + 1)) from
      funext (powerAreaSum_def m a b)]
    simpa only [add_zero] using
      (hsum.const_mul (1 / 2 : ℝ)).fun_add
        (hasFDerivAt_const (((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * (b ^ (m + 1) - a ^ (m + 1))) u)
  rw [EuclideanSpace.partialDeriv_of_hasFDerivAt hpas k]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  have hL_eval : ∀ i : Fin (n + 1),
      L i (EuclideanSpace.single k 1) =
        (if i = k.castSucc then x i.castSucc ^ m - x i.castSucc * ((m : ℝ) * x i.succ ^ (m - 1))
          else 0) +
          (if i = k.succ then x i.succ * ((m : ℝ) * x i.castSucc ^ (m - 1)) - x i.succ ^ m
            else 0) := fun i ↦ by
    have hcast : (i.castSucc = k.castSucc.succ) ↔ (i = k.succ) := by
      rw [Fin.succ_castSucc k, Fin.castSucc_inj]
    have hsucc : (i.succ = k.castSucc.succ) ↔ (i = k.castSucc) := Fin.succ_inj
    simp only [L, sub_apply, add_apply, smul_apply, smul_eq_mul,
      extendPartitionCoordCLM_apply_single, hcast, hsucc]
    split_ifs <;> ring
  simp_rw [hL_eval]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k.castSucc,
    Finset.sum_ite_eq' Finset.univ k.succ]
  simp only [Finset.mem_univ, ↓reduceIte, x, extendPartition_castSucc_succ,
    extendPartition_succ_castSucc]
  ring

/-- Partial derivative of `powerAreaSum m a b` for a single interior node (`n = 1`, `1 ≤ m`). -/
theorem partialDeriv_powerAreaSum_one {m : ℕ} (hm : 1 ≤ m) (a b : ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.partialDeriv 0 (powerAreaSum m a b) u =
      (1 / 2 : ℝ) * (a ^ m - b ^ m + (m : ℝ) * (u.ofLp 0) ^ (m - 1) * (b - a)) := by
  rw [partialDeriv_powerAreaSum hm a b 0 u,
    show extendPartition a b u.ofLp (0 : Fin 1).castSucc.castSucc = a from
      extendPartition_zero a b u.ofLp,
    show extendPartition a b u.ofLp (0 : Fin 1).succ.succ = b from
      extendPartition_last a b u.ofLp]

/-- First coordinate partial derivative of `powerAreaSum 3 0 b` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem partialDeriv_powerAreaSum_three_zero_two_zero (b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.partialDeriv 0 (powerAreaSum 3 0 b) u =
      (1 / 2 : ℝ) * (3 * (u.ofLp 0) ^ 2 * u.ofLp 1 - (u.ofLp 1) ^ 3) := by
  rw [partialDeriv_powerAreaSum (by decide : 1 ≤ 3) 0 b 0 u,
    show extendPartition 0 b u.ofLp (0 : Fin 2).castSucc.castSucc = 0 from
      extendPartition_zero 0 b u.ofLp,
    show extendPartition 0 b u.ofLp (0 : Fin 2).succ.succ = u.ofLp 1 from
      extendPartition_castSucc_succ 0 b u.ofLp 1]
  ring

/-- Second coordinate partial derivative of `powerAreaSum 3 0 b` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem partialDeriv_powerAreaSum_three_zero_two_one (b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.partialDeriv 1 (powerAreaSum 3 0 b) u =
      (1 / 2 : ℝ) *
        ((u.ofLp 0) ^ 3 - 3 * u.ofLp 0 * (u.ofLp 1) ^ 2 + 3 * (u.ofLp 1) ^ 2 * b - b ^ 3) := by
  rw [partialDeriv_powerAreaSum (by decide : 1 ≤ 3) 0 b 1 u,
    show extendPartition 0 b u.ofLp (1 : Fin 2).castSucc.castSucc = u.ofLp 0 from
      extendPartition_castSucc_succ 0 b u.ofLp 0,
    show extendPartition 0 b u.ofLp (1 : Fin 2).succ.succ = b from
      extendPartition_last 0 b u.ofLp]
  ring

/-- For `1 ≤ m`, `0 ≤ a`, and `u ∈ openPartitionDomain n a b`, the `k`-th partial derivative of
`interiorPolygonalArea (fun t ↦ t ^ m) a b` at `u` equals
`(1 / 2) * (x_{k - 1} ^ m - x_{k + 1} ^ m + m * u_k ^ (m - 1) * (x_{k + 1} - x_{k - 1}))`. -/
theorem partialDeriv_interiorPolygonalArea_pow {m : ℕ} (hm : 1 ≤ m) {n : ℕ} {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (ha : 0 ≤ a) (hu : u ∈ openPartitionDomain n a b)
    (k : Fin n) :
    EuclideanSpace.partialDeriv k (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) u =
      (1 / 2 : ℝ) *
        (extendPartition a b u.ofLp k.castSucc.castSucc ^ m -
          extendPartition a b u.ofLp k.succ.succ ^ m +
          (m : ℝ) * (u.ofLp k) ^ (m - 1) *
            (extendPartition a b u.ofLp k.succ.succ -
              extendPartition a b u.ofLp k.castSucc.castSucc)) := by
  rw [EuclideanSpace.partialDeriv_congr_nhds k (eventuallyEq_interiorPolygonalArea_pow m ha hu)]
  exact partialDeriv_powerAreaSum hm a b k u

/-- At any `u ∈ openPartitionDomain n a b` with `0 ≤ a`, the gradient of
`interiorPolygonalArea (fun t ↦ t ^ m) a b` coincides with the gradient of `powerAreaSum m a b`. -/
theorem gradient_interiorPolygonalArea_pow_eq_gradient_powerAreaSum (m : ℕ) {n : ℕ} {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (ha : 0 ≤ a) (hu : u ∈ openPartitionDomain n a b) :
    ∇ (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) u = ∇ (powerAreaSum m a b) u :=
  EuclideanSpace.gradient_congr_nhds (eventuallyEq_interiorPolygonalArea_pow m ha hu)

/-- At any `u ∈ openPartitionDomain n a b` with `0 ≤ a`, the Hessian matrix of
`interiorPolygonalArea (fun t ↦ t ^ m) a b` coincides with the Hessian matrix of
`powerAreaSum m a b`. -/
theorem hessianMatrix_interiorPolygonalArea_pow_eq_hessianMatrix_powerAreaSum (m : ℕ) {n : ℕ}
    {a b : ℝ} {u : EuclideanSpace ℝ (Fin n)} (ha : 0 ≤ a) (hu : u ∈ openPartitionDomain n a b) :
    EuclideanSpace.hessianMatrix (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) u =
      EuclideanSpace.hessianMatrix (powerAreaSum m a b) u :=
  EuclideanSpace.hessianMatrix_congr_nhds (eventuallyEq_interiorPolygonalArea_pow m ha hu)

/-- Necessary and sufficient secant-slope condition for `u ∈ openPartitionDomain n a b` (`0 ≤ a`,
`1 ≤ m`) to be a critical point of `interiorPolygonalArea (fun t ↦ t ^ m) a b`:
`∇ S u = 0` if and only if
`(x_{k + 1} ^ m - x_{k - 1} ^ m) / (x_{k + 1} - x_{k - 1}) = m * u_k ^ (m - 1)`
for every `k : Fin n`, where `x = extendPartition a b u.ofLp`. -/
theorem gradient_interiorPolygonalArea_pow_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) {n : ℕ} {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (ha : 0 ≤ a) (hu : u ∈ openPartitionDomain n a b) :
    ∇ (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) u = 0 ↔
      ∀ k : Fin n,
        (extendPartition a b u.ofLp k.succ.succ ^ m -
            extendPartition a b u.ofLp k.castSucc.castSucc ^ m) /
          (extendPartition a b u.ofLp k.succ.succ -
            extendPartition a b u.ofLp k.castSucc.castSucc) =
          (m : ℝ) * (u.ofLp k) ^ (m - 1) := by
  rw [EuclideanSpace.gradient_eq_zero_iff_forall_partialDeriv]
  refine forall_congr' fun k ↦ ?_
  rw [partialDeriv_interiorPolygonalArea_pow hm ha hu k]
  have hk_lt : k.castSucc.castSucc < k.succ.succ :=
    (k.castSucc.castSucc_lt_succ).trans (Fin.succ_lt_succ_iff.mpr k.castSucc_lt_succ)
  have hsub_ne :
      extendPartition a b u.ofLp k.succ.succ -
          extendPartition a b u.ofLp k.castSucc.castSucc ≠ 0 :=
    sub_ne_zero.mpr ((mem_openPartitionDomain_iff.mp hu) hk_lt).ne'
  rw [div_eq_iff hsub_ne]
  constructor <;> intro h <;> linarith

/-- Every critical partition `u ∈ openPartitionDomain n a b` (`0 ≤ a`, `1 ≤ m`) of
`interiorPolygonalArea (fun t ↦ t ^ m) a b` satisfies the coupled secant-slope equations
`(x_{k + 1} ^ m - x_{k - 1} ^ m) / (x_{k + 1} - x_{k - 1}) = m * u_k ^ (m - 1)` for `k : Fin n`. -/
theorem criticalPoint_system_pow_of_gradient_eq_zero {m : ℕ} (hm : 1 ≤ m) {n : ℕ} {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (ha : 0 ≤ a) (hu : u ∈ openPartitionDomain n a b)
    (hgrad : ∇ (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) u = 0) (k : Fin n) :
    (extendPartition a b u.ofLp k.succ.succ ^ m -
        extendPartition a b u.ofLp k.castSucc.castSucc ^ m) /
      (extendPartition a b u.ofLp k.succ.succ -
        extendPartition a b u.ofLp k.castSucc.castSucc) =
      (m : ℝ) * (u.ofLp k) ^ (m - 1) :=
  (gradient_interiorPolygonalArea_pow_eq_zero_iff hm ha hu).mp hgrad k

end CriticalPointsPow

end PiecewiseLinear

end Papers.arxiv_2607_24828
