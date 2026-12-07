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

public import Papers.arxiv_2607_24828.PowerFunction
public import Papers.arxiv_2607_24828.QuadraticParabola

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Optimal Piecewise Linear Approximation of a Cubic Parabola

This module formalizes Section 4 (*"Optimal piecewise linear approximation of a cubic parabola"*)
together with the Section 1 comparison of $y = x^2$ and $y = x^3$ on $[0, 1]$ of O. O. Pokutnyi,
R. R. Salimov, and M. V. Stefanchuk, *"Extremal problem of area approximation"*
(`arXiv:2607.24828v2`):

1. **Optimal two-node coordinates and minimum enclosed area**: exact radical expressions for the
   interior partition nodes `PiecewiseLinear.cubicOptNode1`, `PiecewiseLinear.cubicOptNode2`, the
   interior node vector `PiecewiseLinear.cubicOptVec`, and the minimum enclosed area
   `PiecewiseLinear.cubicTwoNodeMinArea` on $[0, b]$ ($b > 0$).
2. **Admissibility, critical-point uniqueness, and Sylvester positive definiteness**: the scaling
   relation $x_2^* = \sqrt{3}\,x_1^*$, strict ordering $0 < x_1^* < x_2^* < b$, unique solution of
   the nonlinear critical-point system $\nabla S(u) = 0$ on `PiecewiseLinear.openPartitionDomain`,
   and explicit $2 \times 2$ Hessian evaluation, determinant formula
   $\det H = 9 (x_1^*)^3 (3b - 4x_1^*) > 0$, and positive definiteness at `cubicOptVec b`.
3. **Global optimality, boundedness on the partition simplex, and comparison with the uniform
   partition**: exact sum-of-squares algebraic decomposition proving strict global optimality and
   uniqueness on `openPartitionDomain 2 0 b` and across all four-node partitions of $[0, b]$,
   uniform upper bound $S(x_1, x_2) < b^4 / 4$ on `openPartitionDomain 2 0 b`, the unit-interval
   uniform-partition benchmark $S_{\mathrm{unif}} = 1 / 36$ with $> 10.5\%$ relative area
   reduction, and non-coincidence of the optimal two-node partitions for $y = x^2$ and $y = x^3$ on
   $[0, 1]$.

## Main declarations

- `PiecewiseLinear.cubicOptNode1`, `PiecewiseLinear.cubicOptNode2`,
  `PiecewiseLinear.cubicOptVec`, `PiecewiseLinear.cubicTwoNodeMinArea`
- `PiecewiseLinear.cubicOptNode2_eq_sqrt_three_mul`, `PiecewiseLinear.cubicOptNode1_pos`,
  `PiecewiseLinear.cubicOptNode1_lt_cubicOptNode2`, `PiecewiseLinear.cubicOptNode2_lt`,
  `PiecewiseLinear.four_mul_cubicOptNode1_lt_three_mul`,
  `PiecewiseLinear.cubicOptVec_mem_openPartitionDomain`,
  `PiecewiseLinear.gradient_interiorPolygonalArea_cubic_two_eq_zero_iff`
- `PiecewiseLinear.hessianMatrix_powerAreaSum_three_zero_two`,
  `PiecewiseLinear.hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec`,
  `PiecewiseLinear.hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec_zero_zero_pos`,
  `PiecewiseLinear.det_hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec`,
  `PiecewiseLinear.det_hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec_pos`,
  `PiecewiseLinear.posDef_hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec`
- `PiecewiseLinear.powerAreaSum_three_zero_two_cubicOptVec`,
  `PiecewiseLinear.interiorPolygonalArea_cubic_cubicOptVec`,
  `PiecewiseLinear.cubicTwoNodeMinArea_pos`,
  `PiecewiseLinear.isUniqueGlobalMinOn_interiorPolygonalArea_cubic_two`,
  `PiecewiseLinear.cubicTwoNodeMinArea_le_polygonalArea_cubic`,
  `PiecewiseLinear.polygonalArea_cubic_eq_cubicTwoNodeMinArea_iff`,
  `PiecewiseLinear.isLeast_polygonalArea_cubic_two`,
  `PiecewiseLinear.sInf_polygonalArea_cubic_two`
- `PiecewiseLinear.powerAreaSum_three_zero_two_le_quarter_pow_four`,
  `PiecewiseLinear.interiorPolygonalArea_cubic_two_lt_quarter_pow_four`,
  `PiecewiseLinear.bddAbove_image_interiorPolygonalArea_cubic_two`
- `PiecewiseLinear.interiorPolygonalArea_cubic_uniform_unit`,
  `PiecewiseLinear.cubicTwoNodeMinArea_unit_lt_uniform`,
  `PiecewiseLinear.cubicTwoNode_relative_reduction_gt`,
  `PiecewiseLinear.cubicOptVec_unit_ne_uniformInteriorVec`,
  `PiecewiseLinear.not_exists_common_minOn_sq_and_cube_unit`

## Source correspondence

- **Theorem 4.1 (`\label{theorem3}`, `arxivPSS.tex:593–607`)** and its proof
  (`arxivPSS.tex:609–655`, equations `\eqref{pr1th3}`–`\eqref{pr3th3}`) of `arXiv:2607.24828v2`:
  `PiecewiseLinear.cubicOptNode1`, `PiecewiseLinear.cubicOptNode2`, `PiecewiseLinear.cubicOptVec`,
  `PiecewiseLinear.cubicTwoNodeMinArea`, `PiecewiseLinear.cubicOptVec_mem_openPartitionDomain`,
  `PiecewiseLinear.gradient_interiorPolygonalArea_cubic_two_eq_zero_iff`,
  `PiecewiseLinear.det_hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec`,
  `PiecewiseLinear.posDef_hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec`,
  `PiecewiseLinear.interiorPolygonalArea_cubic_cubicOptVec`,
  `PiecewiseLinear.isUniqueGlobalMinOn_interiorPolygonalArea_cubic_two`,
  `PiecewiseLinear.cubicTwoNodeMinArea_le_polygonalArea_cubic`,
  `PiecewiseLinear.polygonalArea_cubic_eq_cubicTwoNodeMinArea_iff`,
  `PiecewiseLinear.isLeast_polygonalArea_cubic_two`, and
  `PiecewiseLinear.sInf_polygonalArea_cubic_two`.
- **Remark 4.1 (`arxivPSS.tex:657–671`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.interiorPolygonalArea_cubic_uniform_unit`,
  `PiecewiseLinear.cubicTwoNodeMinArea_unit_lt_uniform`, and
  `PiecewiseLinear.cubicTwoNode_relative_reduction_gt`.
- **Section 1 comparison of $y = x^2$ vs. $y = x^3$ on $[0, 1]$ (`arxivPSS.tex:103`)** of
  `arXiv:2607.24828v2`:
  `PiecewiseLinear.cubicOptVec_unit_ne_uniformInteriorVec` and
  `PiecewiseLinear.not_exists_common_minOn_sq_and_cube_unit`.
-/

public section

open Filter Set MeasureTheory
open scoped Topology Gradient Matrix

namespace Papers.arxiv_2607_24828

namespace PiecewiseLinear

/-! ### Optimal two-node coordinates and minimum enclosed area -/

/-- First optimal interior node `((1 + √33) / 16) * b` for piecewise-linear area approximation of
`x ↦ x ^ 3` on `[0, b]` with two interior nodes. -/
noncomputable def cubicOptNode1 (b : ℝ) : ℝ :=
  (1 + Real.sqrt 33) / 16 * b

theorem cubicOptNode1_def (b : ℝ) :
    cubicOptNode1 b = (1 + Real.sqrt 33) / 16 * b := by rfl

/-- Second optimal interior node `((√3 + 3√11) / 16) * b` for piecewise-linear area approximation
of `x ↦ x ^ 3` on `[0, b]` with two interior nodes. -/
noncomputable def cubicOptNode2 (b : ℝ) : ℝ :=
  (Real.sqrt 3 + 3 * Real.sqrt 11) / 16 * b

theorem cubicOptNode2_def (b : ℝ) :
    cubicOptNode2 b = (Real.sqrt 3 + 3 * Real.sqrt 11) / 16 * b := by rfl

/-- Optimal interior node vector `![cubicOptNode1 b, cubicOptNode2 b]` in
`EuclideanSpace ℝ (Fin 2)` for `x ↦ x ^ 3` on `[0, b]`. -/
noncomputable def cubicOptVec (b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![cubicOptNode1 b, cubicOptNode2 b]

theorem cubicOptVec_def (b : ℝ) :
    cubicOptVec b = WithLp.toLp 2 ![cubicOptNode1 b, cubicOptNode2 b] := by rfl

@[simp, grind =]
theorem cubicOptVec_zero_apply (b : ℝ) :
    (cubicOptVec b).ofLp 0 = cubicOptNode1 b := by rfl

@[simp, grind =]
theorem cubicOptVec_one_apply (b : ℝ) :
    (cubicOptVec b).ofLp 1 = cubicOptNode2 b := by rfl

/-- Minimum polygonal enclosed area `((2048 - 117√3 - 495√11) / 8192) * b ^ 4` between `x ↦ x ^ 3`
and an inscribed polygonal line with two interior nodes on `[0, b]` (`0 < b`). -/
noncomputable def cubicTwoNodeMinArea (b : ℝ) : ℝ :=
  (2048 - 117 * Real.sqrt 3 - 495 * Real.sqrt 11) / 8192 * b ^ 4

theorem cubicTwoNodeMinArea_def (b : ℝ) :
    cubicTwoNodeMinArea b = (2048 - 117 * Real.sqrt 3 - 495 * Real.sqrt 11) / 8192 * b ^ 4 := by
  rfl

/-! ### Radical bounds, admissibility, and critical-point uniqueness -/

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by positivity)

private lemma sq_sqrt_eleven : Real.sqrt 11 ^ 2 = 11 :=
  Real.sq_sqrt (by positivity)

private lemma sq_sqrt_thirty_three : Real.sqrt 33 ^ 2 = 33 :=
  Real.sq_sqrt (by positivity)

private lemma sqrt_thirty_three_eq : Real.sqrt 33 = Real.sqrt 3 * Real.sqrt 11 := by
  calc
    Real.sqrt 33 = Real.sqrt (3 * 11) := by norm_num
    _ = Real.sqrt 3 * Real.sqrt 11 := Real.sqrt_mul (by positivity) 11

private lemma sqrt_three_gt : (265 / 153 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 265 / 153)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_three_lt : Real.sqrt 3 < 7 / 4 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_eleven_gt : (660 / 199 : ℝ) < Real.sqrt 11 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 660 / 199)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_eleven_lt : Real.sqrt 11 < 7 / 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_thirty_three_gt_five : (5 : ℝ) < Real.sqrt 33 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_thirty_three_lt_six : Real.sqrt 33 < 6 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The optimal interior nodes satisfy `cubicOptNode2 b = √3 * cubicOptNode1 b` for every
`b : ℝ`. -/
theorem cubicOptNode2_eq_sqrt_three_mul (b : ℝ) :
    cubicOptNode2 b = Real.sqrt 3 * cubicOptNode1 b := by
  rw [cubicOptNode2_def, cubicOptNode1_def, sqrt_thirty_three_eq]
  linear_combination -(Real.sqrt 11 * b / 16) * sq_sqrt_three

/-- For `0 < b`, `cubicOptNode1 b` is strictly positive. -/
theorem cubicOptNode1_pos {b : ℝ} (hb : 0 < b) : 0 < cubicOptNode1 b := by
  rw [cubicOptNode1_def]
  positivity

/-- For `0 < b`, `cubicOptNode1 b < cubicOptNode2 b`. -/
theorem cubicOptNode1_lt_cubicOptNode2 {b : ℝ} (hb : 0 < b) :
    cubicOptNode1 b < cubicOptNode2 b := by
  rw [cubicOptNode2_eq_sqrt_three_mul]
  have h1 : 0 < cubicOptNode1 b := cubicOptNode1_pos hb
  have h3 : (1 : ℝ) < Real.sqrt 3 := by linarith [sqrt_three_gt]
  nlinarith

/-- For `0 < b`, `cubicOptNode2 b < b`. -/
theorem cubicOptNode2_lt {b : ℝ} (hb : 0 < b) : cubicOptNode2 b < b := by
  rw [cubicOptNode2_def]
  have h3 := sqrt_three_lt
  have h11 := sqrt_eleven_lt
  nlinarith

/-- For `0 < b`, `4 * cubicOptNode1 b < 3 * b` (and in particular `cubicOptNode1 b < b`). -/
theorem four_mul_cubicOptNode1_lt_three_mul {b : ℝ} (hb : 0 < b) :
    4 * cubicOptNode1 b < 3 * b := by
  rw [cubicOptNode1_def]
  have h33 := sqrt_thirty_three_lt_six
  nlinarith

/-- For `0 < b`, the optimal interior node vector `cubicOptVec b` belongs to
`openPartitionDomain 2 0 b`. -/
theorem cubicOptVec_mem_openPartitionDomain {b : ℝ} (hb : 0 < b) :
    cubicOptVec b ∈ openPartitionDomain 2 0 b := by
  rw [mem_openPartitionDomain_two_iff, cubicOptVec_zero_apply, cubicOptVec_one_apply]
  exact ⟨cubicOptNode1_pos hb, cubicOptNode1_lt_cubicOptNode2 hb, cubicOptNode2_lt hb⟩

/-- On `openPartitionDomain 2 0 b`, `cubicOptVec b` is the unique critical point of
`interiorPolygonalArea (fun t ↦ t ^ 3) 0 b`. -/
theorem gradient_interiorPolygonalArea_cubic_two_eq_zero_iff {b : ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ openPartitionDomain 2 0 b) :
    ∇ (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b) u = 0 ↔ u = cubicOptVec b := by
  rw [gradient_interiorPolygonalArea_pow_eq_gradient_powerAreaSum 3 le_rfl hu,
    EuclideanSpace.gradient_eq_zero_iff_forall_partialDeriv, Fin.forall_fin_two,
    partialDeriv_powerAreaSum_three_zero_two_zero, partialDeriv_powerAreaSum_three_zero_two_one]
  obtain ⟨hx₁_pos, hx₁₂, hx₂b⟩ := mem_openPartitionDomain_two_iff.mp hu
  have hx₂_pos : 0 < u.ofLp 1 := hx₁_pos.trans hx₁₂
  have hb_pos : 0 < b := hx₂_pos.trans hx₂b
  constructor
  · rintro ⟨h0, h1⟩
    have hsq2 : (u.ofLp 1) ^ 2 = 3 * (u.ofLp 0) ^ 2 := by
      have hfac : u.ofLp 1 * (3 * (u.ofLp 0) ^ 2 - (u.ofLp 1) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hx₂0 | hsub
      · linarith
      · linarith
    have hx₂_eq : u.ofLp 1 = Real.sqrt 3 * u.ofLp 0 := by
      have hprod : (u.ofLp 1 - Real.sqrt 3 * u.ofLp 0) *
          (u.ofLp 1 + Real.sqrt 3 * u.ofLp 0) = 0 := by
        linear_combination hsq2 - (u.ofLp 0) ^ 2 * sq_sqrt_three
      have hsum_pos : 0 < u.ofLp 1 + Real.sqrt 3 * u.ofLp 0 := by positivity
      rcases mul_eq_zero.mp hprod with hdiff | hsum
      · linarith
      · linarith
    have hquad : 8 * (u.ofLp 0) ^ 2 - b * u.ofLp 0 - b ^ 2 = 0 := by
      have hcub : (u.ofLp 0 - b) * (8 * (u.ofLp 0) ^ 2 - b * u.ofLp 0 - b ^ 2) = 0 := by
        linear_combination -2 * h1 - 3 * (u.ofLp 0 - b) * hsq2
      have hneb : u.ofLp 0 - b ≠ 0 := sub_ne_zero.mpr (hx₁₂.trans hx₂b).ne
      exact (mul_eq_zero.mp hcub).resolve_left hneb
    have hx₁_eq : u.ofLp 0 = cubicOptNode1 b := by
      have hdiff_sq : (16 * u.ofLp 0 - b - Real.sqrt 33 * b) *
          (16 * u.ofLp 0 - b + Real.sqrt 33 * b) = 0 := by
        linear_combination 32 * hquad - b ^ 2 * sq_sqrt_thirty_three
      have hpos_fac : 0 < 16 * u.ofLp 0 - b + Real.sqrt 33 * b := by
        have h33 := sqrt_thirty_three_gt_five
        nlinarith
      rcases mul_eq_zero.mp hdiff_sq with hleft | hright
      · rw [cubicOptNode1_def]
        linarith
      · linarith
    ext i
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨by simpa only [cubicOptVec_zero_apply] using hx₁_eq,
      by simpa only [cubicOptVec_one_apply, cubicOptNode2_eq_sqrt_three_mul] using
        hx₂_eq.trans (congrArg (Real.sqrt 3 * ·) hx₁_eq)⟩
  · rintro rfl
    rw [cubicOptVec_zero_apply, cubicOptVec_one_apply, cubicOptNode2_eq_sqrt_three_mul]
    have hquad1 : 8 * cubicOptNode1 b ^ 2 - b * cubicOptNode1 b - b ^ 2 = 0 := by
      rw [cubicOptNode1_def]
      linear_combination (b ^ 2 / 32) * sq_sqrt_thirty_three
    constructor
    · linear_combination -(Real.sqrt 3 * cubicOptNode1 b ^ 3 / 2) * sq_sqrt_three
    · linear_combination
        -((cubicOptNode1 b - b) / 2) * hquad1 +
          (3 * (b - cubicOptNode1 b) * cubicOptNode1 b ^ 2 / 2) * sq_sqrt_three

/-! ### Hessian matrix, Sylvester criterion, and positive definiteness -/

/-- Explicit `2 × 2` Hessian matrix of `powerAreaSum 3 0 b` at any
`u : EuclideanSpace ℝ (Fin 2)`. -/
theorem hessianMatrix_powerAreaSum_three_zero_two (b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.hessianMatrix (powerAreaSum 3 0 b) u =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then 3 * u.ofLp 0 * u.ofLp 1
          else (3 / 2 : ℝ) * ((u.ofLp 0) ^ 2 - (u.ofLp 1) ^ 2)
        else
          if j = 0 then (3 / 2 : ℝ) * ((u.ofLp 0) ^ 2 - (u.ofLp 1) ^ 2)
          else 3 * u.ofLp 1 * (b - u.ofLp 0) := by
  have hp0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hpd0_eq : EuclideanSpace.partialDeriv 0 (powerAreaSum 3 0 b) =
      fun v : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (3 * (v.ofLp 0) ^ 2 * v.ofLp 1 - (v.ofLp 1) ^ 3) :=
    funext (partialDeriv_powerAreaSum_three_zero_two_zero b)
  have hpd1_eq : EuclideanSpace.partialDeriv 1 (powerAreaSum 3 0 b) =
      fun v : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) *
          ((v.ofLp 0) ^ 3 - 3 * v.ofLp 0 * (v.ofLp 1) ^ 2 + 3 * (v.ofLp 1) ^ 2 * b - b ^ 3) :=
    funext (partialDeriv_powerAreaSum_three_zero_two_one b)
  have hpd0 :=
    ((HasFDerivAt.fun_mul ((hp0.pow 2).const_mul (3 : ℝ)) hp1).fun_sub (hp1.pow 3)).const_mul
      (1 / 2 : ℝ)
  rw [← hpd0_eq] at hpd0
  have hpd1 :=
    (((((hp0.pow 3).fun_sub (HasFDerivAt.fun_mul (hp0.const_mul (3 : ℝ)) (hp1.pow 2))).fun_add
      (((hp1.pow 2).const_mul (3 : ℝ)).mul_const b)).fun_sub
        (hasFDerivAt_const (b ^ 3) u)).const_mul (1 / 2 : ℝ))
  rw [← hpd1_eq] at hpd1
  ext i j
  revert i j
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [EuclideanSpace.hessianMatrix_apply_of_hasFDerivAt hpd0 0]
    simp only [Matrix.of_apply, ↓reduceIte, smul_apply, sub_apply, add_apply,
      EuclideanSpace.coe_proj, PiLp.single_apply, Fin.isValue, one_ne_zero, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul]
    ring
  · rw [EuclideanSpace.hessianMatrix_apply_of_hasFDerivAt hpd0 1]
    simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, smul_apply, sub_apply,
      add_apply, EuclideanSpace.coe_proj, PiLp.single_apply, zero_ne_one, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul]
    ring
  · rw [EuclideanSpace.hessianMatrix_apply_of_hasFDerivAt hpd1 0]
    simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, smul_apply, sub_apply,
      add_apply, zero_apply, EuclideanSpace.coe_proj, PiLp.single_apply, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul]
    ring
  · rw [EuclideanSpace.hessianMatrix_apply_of_hasFDerivAt hpd1 1]
    simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, smul_apply, sub_apply,
      add_apply, zero_apply, EuclideanSpace.coe_proj, PiLp.single_apply, zero_ne_one,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring

/-- Explicit `2 × 2` Hessian matrix of `interiorPolygonalArea (fun t ↦ t ^ 3) 0 b` at the critical
point `cubicOptVec b` for `0 < b`. -/
theorem hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec {b : ℝ} (hb : 0 < b) :
    EuclideanSpace.hessianMatrix
        (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b) (cubicOptVec b) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then 3 * Real.sqrt 3 * cubicOptNode1 b ^ 2
          else -3 * cubicOptNode1 b ^ 2
        else
          if j = 0 then -3 * cubicOptNode1 b ^ 2
          else 3 * Real.sqrt 3 * cubicOptNode1 b * (b - cubicOptNode1 b) := by
  rw [hessianMatrix_interiorPolygonalArea_pow_eq_hessianMatrix_powerAreaSum 3 le_rfl
      (cubicOptVec_mem_openPartitionDomain hb),
    hessianMatrix_powerAreaSum_three_zero_two]
  ext i j
  revert i j
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [Matrix.of_apply, ↓reduceIte, cubicOptVec_zero_apply, cubicOptVec_one_apply,
      cubicOptNode2_eq_sqrt_three_mul]
    ring
  · simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, cubicOptVec_zero_apply,
      cubicOptVec_one_apply, cubicOptNode2_eq_sqrt_three_mul]
    linear_combination -(3 * cubicOptNode1 b ^ 2 / 2) * sq_sqrt_three
  · simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, cubicOptVec_zero_apply,
      cubicOptVec_one_apply, cubicOptNode2_eq_sqrt_three_mul]
    linear_combination -(3 * cubicOptNode1 b ^ 2 / 2) * sq_sqrt_three
  · simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, cubicOptVec_zero_apply,
      cubicOptVec_one_apply, cubicOptNode2_eq_sqrt_three_mul]
    ring

/-- For `0 < b`, the top-left entry of the Hessian matrix of
`interiorPolygonalArea (fun t ↦ t ^ 3) 0 b` at `cubicOptVec b` is strictly positive. -/
theorem hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec_zero_zero_pos {b : ℝ} (hb : 0 < b) :
    0 < EuclideanSpace.hessianMatrix
      (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b) (cubicOptVec b) 0 0 := by
  rw [hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec hb]
  simp only [Matrix.of_apply, ↓reduceIte]
  have h1 : 0 < cubicOptNode1 b := cubicOptNode1_pos hb
  positivity

/-- For `0 < b`, the determinant of the Hessian matrix of
`interiorPolygonalArea (fun t ↦ t ^ 3) 0 b` at `cubicOptVec b` equals
`9 * cubicOptNode1 b ^ 3 * (3 * b - 4 * cubicOptNode1 b)`. -/
theorem det_hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec {b : ℝ} (hb : 0 < b) :
    (EuclideanSpace.hessianMatrix
        (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b) (cubicOptVec b)).det =
      9 * cubicOptNode1 b ^ 3 * (3 * b - 4 * cubicOptNode1 b) := by
  rw [hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec hb, Matrix.det_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
  linear_combination 9 * cubicOptNode1 b ^ 3 * (b - cubicOptNode1 b) * sq_sqrt_three

/-- For `0 < b`, the determinant of the Hessian matrix of
`interiorPolygonalArea (fun t ↦ t ^ 3) 0 b` at `cubicOptVec b` is strictly positive. -/
theorem det_hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec_pos {b : ℝ} (hb : 0 < b) :
    0 < (EuclideanSpace.hessianMatrix
      (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b) (cubicOptVec b)).det := by
  rw [det_hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec hb]
  have h1 : 0 < cubicOptNode1 b := cubicOptNode1_pos hb
  have hsub : 0 < 3 * b - 4 * cubicOptNode1 b :=
    sub_pos.mpr (four_mul_cubicOptNode1_lt_three_mul hb)
  positivity

/-- For `0 < b`, the Hessian matrix of `interiorPolygonalArea (fun t ↦ t ^ 3) 0 b` at
`cubicOptVec b` is positive definite. -/
theorem posDef_hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec {b : ℝ} (hb : 0 < b) :
    (EuclideanSpace.hessianMatrix
      (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b) (cubicOptVec b)).PosDef := by
  set H := EuclideanSpace.hessianMatrix
    (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b) (cubicOptVec b)
  have hHerm : H.IsHermitian := by
    rw [show H = EuclideanSpace.hessianMatrix (powerAreaSum 3 0 b) (cubicOptVec b) from
      hessianMatrix_interiorPolygonalArea_pow_eq_hessianMatrix_powerAreaSum 3 le_rfl
        (cubicOptVec_mem_openPartitionDomain hb)]
    exact EuclideanSpace.hessianMatrix_isHermitian
      ((contDiff_powerAreaSum 3 0 b).of_le le_top).contDiffAt
  have hsymm : H 1 0 = H 0 1 := by
    have hs := hHerm.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    exact congrArg (fun M ↦ M 0 1) hs
  have h00_pos : 0 < H 0 0 :=
    hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec_zero_zero_pos hb
  have hdet_pos : 0 < H.det :=
    det_hessianMatrix_interiorPolygonalArea_cubic_cubicOptVec_pos hb
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hquad : H 0 0 * (star v ⬝ᵥ (H *ᵥ v)) =
      (H 0 0 * v 0 + H 0 1 * v 1) ^ 2 + H.det * (v 1) ^ 2 := by
    rw [Matrix.det_fin_two, hsymm]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, hsymm]
    ring
  have hrhs_pos : 0 < (H 0 0 * v 0 + H 0 1 * v 1) ^ 2 + H.det * (v 1) ^ 2 := by
    rcases eq_or_ne (v 1) 0 with hv1 | hv1
    · have hv0 : v 0 ≠ 0 := by
        intro hv0
        apply hv
        ext i
        revert i
        rw [Fin.forall_fin_two]
        exact ⟨hv0, hv1⟩
      rw [hv1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero h00_pos.ne' hv0)
    · have hdet_term : 0 < H.det * (v 1) ^ 2 := mul_pos hdet_pos (sq_pos_of_ne_zero hv1)
      linarith [sq_nonneg (H 0 0 * v 0 + H 0 1 * v 1)]
  nlinarith

/-! ### Exact value and global optimality on the partition simplex -/

private lemma powerAreaSum_cubic_sub_cubicTwoNodeMinArea_eq (b : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    powerAreaSum 3 0 b u - cubicTwoNodeMinArea b =
      (1 / 2 : ℝ) * u.ofLp 1 * (u.ofLp 0 - Real.sqrt 3 / 3 * u.ofLp 1) ^ 2 *
          (u.ofLp 0 + 2 * Real.sqrt 3 / 3 * u.ofLp 1) +
        (u.ofLp 1 - cubicOptNode2 b) ^ 2 *
          (-(Real.sqrt 3 / 9) * (u.ofLp 1) ^ 2 +
            (11 - Real.sqrt 3 * Real.sqrt 11) / 24 * b * u.ofLp 1 +
            (21 * Real.sqrt 11 - 9 * Real.sqrt 3) / 128 * b ^ 2) := by
  set x₁ : ℝ := u.ofLp 0
  set x₂ : ℝ := u.ofLp 1
  set s3 : ℝ := Real.sqrt 3
  set s11 : ℝ := Real.sqrt 11
  have hs3 : s3 ^ 2 = 3 := sq_sqrt_three
  have hs11 : s11 ^ 2 = 11 := sq_sqrt_eleven
  have hid1 : (1 / 2 : ℝ) * (x₁ ^ 3 * x₂ - x₂ ^ 3 * x₁) =
      (1 / 2 : ℝ) * x₂ * (x₁ - s3 / 3 * x₂) ^ 2 * (x₁ + 2 * s3 / 3 * x₂) -
        (s3 / 9) * x₂ ^ 4 := by
    linear_combination ((1 / 6 : ℝ) * x₁ * x₂ ^ 3 - (1 / 27 : ℝ) * s3 * x₂ ^ 4) * hs3
  have hid2 : -(s3 / 9) * x₂ ^ 4 + (1 / 2 : ℝ) * (x₂ ^ 3 * b - b ^ 3 * x₂) +
        (1 / 4 : ℝ) * b ^ 4 - cubicTwoNodeMinArea b =
      (x₂ - cubicOptNode2 b) ^ 2 *
        (-(s3 / 9) * x₂ ^ 2 + (11 - s3 * s11) / 24 * b * x₂ +
          (21 * s11 - 9 * s3) / 128 * b ^ 2) := by
    rw [cubicTwoNodeMinArea_def, cubicOptNode2_def]
    change -(s3 / 9) * x₂ ^ 4 + (1 / 2 : ℝ) * (x₂ ^ 3 * b - b ^ 3 * x₂) +
        (1 / 4 : ℝ) * b ^ 4 - (2048 - 117 * s3 - 495 * s11) / 8192 * b ^ 4 =
      (x₂ - (s3 + 3 * s11) / 16 * b) ^ 2 *
        (-(s3 / 9) * x₂ ^ 2 + (11 - s3 * s11) / 24 * b * x₂ +
          (21 * s11 - 9 * s3) / 128 * b ^ 2)
    linear_combination
      ((-65 / 6144 : ℝ) * x₂ * b ^ 3 + (-1 / 72 : ℝ) * x₂ ^ 3 * b +
          (33 / 32768 : ℝ) * s11 * b ^ 4 + (-1 / 384 : ℝ) * s11 * x₂ ^ 2 * b ^ 2 +
          (1 / 1024 : ℝ) * s11 ^ 2 * x₂ * b ^ 3 + (9 / 32768 : ℝ) * s3 * b ^ 4 +
          (1 / 2304 : ℝ) * s3 * x₂ ^ 2 * b ^ 2 +
          (1 / 6144 : ℝ) * s3 * s11 * x₂ * b ^ 3) * hs3 +
        ((99 / 2048 : ℝ) * x₂ * b ^ 3 + (-189 / 32768 : ℝ) * s11 * b ^ 4 +
          (-45 / 32768 : ℝ) * s3 * b ^ 4 + (-3 / 256 : ℝ) * s3 * x₂ ^ 2 * b ^ 2 +
          (3 / 2048 : ℝ) * s3 * s11 * x₂ * b ^ 3) * hs11
  rw [powerAreaSum_three_zero_two]
  change (1 / 2 : ℝ) * (x₁ ^ 3 * x₂ - x₂ ^ 3 * x₁ + x₂ ^ 3 * b - b ^ 3 * x₂) +
      (1 / 4 : ℝ) * b ^ 4 - cubicTwoNodeMinArea b =
    (1 / 2 : ℝ) * x₂ * (x₁ - s3 / 3 * x₂) ^ 2 * (x₁ + 2 * s3 / 3 * x₂) +
      (x₂ - cubicOptNode2 b) ^ 2 *
        (-(s3 / 9) * x₂ ^ 2 + (11 - s3 * s11) / 24 * b * x₂ +
          (21 * s11 - 9 * s3) / 128 * b ^ 2)
  linear_combination hid1 + hid2

private lemma cubic_quartic_cofactor_pos {b x₂ : ℝ} (hb : 0 < b) (hx₂0 : 0 ≤ x₂) (hx₂b : x₂ ≤ b) :
    0 < -(Real.sqrt 3 / 9) * x₂ ^ 2 +
      (11 - Real.sqrt 3 * Real.sqrt 11) / 24 * b * x₂ +
      (21 * Real.sqrt 11 - 9 * Real.sqrt 3) / 128 * b ^ 2 := by
  have hdecomp : -(Real.sqrt 3 / 9) * x₂ ^ 2 +
      (11 - Real.sqrt 3 * Real.sqrt 11) / 24 * b * x₂ +
      (21 * Real.sqrt 11 - 9 * Real.sqrt 3) / 128 * b ^ 2 =
      (Real.sqrt 3 / 9) * ((b - x₂) * (b + x₂)) +
        (11 - Real.sqrt 3 * Real.sqrt 11) / 24 * (b * x₂) +
        (189 * Real.sqrt 11 - 209 * Real.sqrt 3) / 1152 * b ^ 2 := by ring
  rw [hdecomp]
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hterm1 : 0 ≤ (Real.sqrt 3 / 9) * ((b - x₂) * (b + x₂)) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hx₂b) (by linarith))
  have hq1_pos : 0 < (11 - Real.sqrt 3 * Real.sqrt 11) / 24 := by
    rw [← sqrt_thirty_three_eq]
    linarith [sqrt_thirty_three_lt_six]
  have hterm2 : 0 ≤ (11 - Real.sqrt 3 * Real.sqrt 11) / 24 * (b * x₂) :=
    mul_nonneg hq1_pos.le (mul_nonneg hb.le hx₂0)
  have hq02_pos : 0 < (189 * Real.sqrt 11 - 209 * Real.sqrt 3) / 1152 := by
    linarith [sqrt_eleven_gt, sqrt_three_lt]
  have hterm3 : 0 < (189 * Real.sqrt 11 - 209 * Real.sqrt 3) / 1152 * b ^ 2 :=
    mul_pos hq02_pos (sq_pos_of_pos hb)
  linarith

/-- At `cubicOptVec b`, `powerAreaSum 3 0 b` evaluates identically to `cubicTwoNodeMinArea b` for
every `b : ℝ`. -/
theorem powerAreaSum_three_zero_two_cubicOptVec (b : ℝ) :
    powerAreaSum 3 0 b (cubicOptVec b) = cubicTwoNodeMinArea b := by
  have h := powerAreaSum_cubic_sub_cubicTwoNodeMinArea_eq b (cubicOptVec b)
  rw [cubicOptVec_zero_apply, cubicOptVec_one_apply, sub_self, zero_pow two_ne_zero, zero_mul,
    add_zero] at h
  have hrel : cubicOptNode1 b - Real.sqrt 3 / 3 * cubicOptNode2 b = 0 := by
    rw [cubicOptNode2_eq_sqrt_three_mul]
    linear_combination -(cubicOptNode1 b / 3) * sq_sqrt_three
  rw [hrel, zero_pow two_ne_zero, mul_zero, zero_mul] at h
  exact sub_eq_zero.mp h

/-- For `0 < b`, the polygonal enclosed area of `x ↦ x ^ 3` on `[0, b]` at `cubicOptVec b` equals
`cubicTwoNodeMinArea b`. -/
theorem interiorPolygonalArea_cubic_cubicOptVec {b : ℝ} (hb : 0 < b) :
    interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b (cubicOptVec b) = cubicTwoNodeMinArea b := by
  rw [interiorPolygonalArea_pow 3 le_rfl (cubicOptVec_mem_openPartitionDomain hb)]
  exact powerAreaSum_three_zero_two_cubicOptVec b

/-- For `0 < b`, `cubicTwoNodeMinArea b` is strictly positive. -/
theorem cubicTwoNodeMinArea_pos {b : ℝ} (hb : 0 < b) : 0 < cubicTwoNodeMinArea b := by
  rw [cubicTwoNodeMinArea_def]
  have hcoef : 0 < (2048 - 117 * Real.sqrt 3 - 495 * Real.sqrt 11) / 8192 := by
    linarith [sqrt_three_lt, sqrt_eleven_lt]
  exact mul_pos hcoef (pow_pos hb 4)

/-- For `0 < b`, `cubicOptVec b` is the unique global minimizer of
`interiorPolygonalArea (fun t ↦ t ^ 3) 0 b` on `openPartitionDomain 2 0 b`, attaining the minimum
value `cubicTwoNodeMinArea b`. -/
theorem isUniqueGlobalMinOn_interiorPolygonalArea_cubic_two {b : ℝ} (hb : 0 < b) :
    IsMinOn (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b) (openPartitionDomain 2 0 b)
        (cubicOptVec b) ∧
      ∀ u ∈ openPartitionDomain 2 0 b,
        interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b u ≤ cubicTwoNodeMinArea b →
          u = cubicOptVec b := by
  have hval := interiorPolygonalArea_cubic_cubicOptVec hb
  have hnonneg : ∀ u ∈ openPartitionDomain 2 0 b,
      cubicTwoNodeMinArea b ≤ interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b u ∧
        (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b u ≤ cubicTwoNodeMinArea b →
          u = cubicOptVec b) := by
    intro u hu
    rw [interiorPolygonalArea_pow 3 le_rfl hu]
    obtain ⟨hx₁_pos, hx₁₂, hx₂b⟩ := mem_openPartitionDomain_two_iff.mp hu
    have hx₂_pos : 0 < u.ofLp 1 := hx₁_pos.trans hx₁₂
    have hlin_pos : 0 < u.ofLp 0 + 2 * Real.sqrt 3 / 3 * u.ofLp 1 := by positivity
    have hq_pos : 0 < -(Real.sqrt 3 / 9) * (u.ofLp 1) ^ 2 +
        (11 - Real.sqrt 3 * Real.sqrt 11) / 24 * b * u.ofLp 1 +
        (21 * Real.sqrt 11 - 9 * Real.sqrt 3) / 128 * b ^ 2 :=
      cubic_quartic_cofactor_pos hb hx₂_pos.le hx₂b.le
    have hid := powerAreaSum_cubic_sub_cubicTwoNodeMinArea_eq b u
    have ht1 : 0 ≤ (1 / 2 : ℝ) * u.ofLp 1 * (u.ofLp 0 - Real.sqrt 3 / 3 * u.ofLp 1) ^ 2 *
        (u.ofLp 0 + 2 * Real.sqrt 3 / 3 * u.ofLp 1) :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hlin_pos.le
    have ht2 : 0 ≤ (u.ofLp 1 - cubicOptNode2 b) ^ 2 *
        (-(Real.sqrt 3 / 9) * (u.ofLp 1) ^ 2 +
          (11 - Real.sqrt 3 * Real.sqrt 11) / 24 * b * u.ofLp 1 +
          (21 * Real.sqrt 11 - 9 * Real.sqrt 3) / 128 * b ^ 2) :=
      mul_nonneg (sq_nonneg _) hq_pos.le
    refine ⟨by linarith, fun hle ↦ ?_⟩
    have ht2_zero : (u.ofLp 1 - cubicOptNode2 b) ^ 2 *
        (-(Real.sqrt 3 / 9) * (u.ofLp 1) ^ 2 +
          (11 - Real.sqrt 3 * Real.sqrt 11) / 24 * b * u.ofLp 1 +
          (21 * Real.sqrt 11 - 9 * Real.sqrt 3) / 128 * b ^ 2) = 0 := by linarith
    have ht1_zero : (1 / 2 : ℝ) * u.ofLp 1 * (u.ofLp 0 - Real.sqrt 3 / 3 * u.ofLp 1) ^ 2 *
        (u.ofLp 0 + 2 * Real.sqrt 3 / 3 * u.ofLp 1) = 0 := by linarith
    have hx₂_eq : u.ofLp 1 = cubicOptNode2 b :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2_zero).resolve_right hq_pos.ne'))
    have hsq1_zero : (u.ofLp 0 - Real.sqrt 3 / 3 * u.ofLp 1) ^ 2 = 0 := by
      have hmul1 : (1 / 2 : ℝ) * u.ofLp 1 *
          (u.ofLp 0 - Real.sqrt 3 / 3 * u.ofLp 1) ^ 2 = 0 :=
        (mul_eq_zero.mp ht1_zero).resolve_right hlin_pos.ne'
      exact (mul_eq_zero.mp hmul1).resolve_left (by positivity)
    have hx₁_eq : u.ofLp 0 = cubicOptNode1 b := by
      have hrel := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1_zero)
      rw [hx₂_eq, cubicOptNode2_eq_sqrt_three_mul] at hrel
      linear_combination hrel + (cubicOptNode1 b / 3) * sq_sqrt_three
    ext i
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨by simpa only [cubicOptVec_zero_apply] using hx₁_eq,
      by simpa only [cubicOptVec_one_apply] using hx₂_eq⟩
  refine ⟨fun u hu ↦ ?_, fun u hu hle ↦ (hnonneg u hu).2 hle⟩
  rw [hval]
  exact (hnonneg u hu).1

/-- For any strictly increasing four-node partition `x : Fin 4 → ℝ` with `x 0 = 0` and `x 3 = b`,
`cubicTwoNodeMinArea b ≤ polygonalArea (fun t ↦ t ^ 3) x`. -/
theorem cubicTwoNodeMinArea_le_polygonalArea_cubic {b : ℝ} {x : Fin 4 → ℝ}
    (hx0 : x 0 = 0) (hx3 : x 3 = b) (hx : StrictMono x) :
    cubicTwoNodeMinArea b ≤ polygonalArea (fun t : ℝ ↦ t ^ 3) x := by
  have hu : WithLp.toLp 2 (interiorNodes x) ∈ openPartitionDomain 2 0 b :=
    interiorNodes_toLp_mem_openPartitionDomain hx0 hx3 hx
  have hb : 0 < b := lt_of_mem_openPartitionDomain hu
  have hle : interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b (cubicOptVec b) ≤
      interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b (WithLp.toLp 2 (interiorNodes x)) :=
    (isUniqueGlobalMinOn_interiorPolygonalArea_cubic_two hb).1 hu
  rwa [interiorPolygonalArea_cubic_cubicOptVec hb,
    ← polygonalArea_eq_interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) hx0 hx3] at hle

/-- For any strictly increasing four-node partition `x : Fin 4 → ℝ` with `x 0 = 0` and `x 3 = b`,
the polygonal enclosed area of `t ↦ t ^ 3` equals `cubicTwoNodeMinArea b` if and only if
`x 1 = cubicOptNode1 b` and `x 2 = cubicOptNode2 b`. -/
theorem polygonalArea_cubic_eq_cubicTwoNodeMinArea_iff {b : ℝ} {x : Fin 4 → ℝ}
    (hx0 : x 0 = 0) (hx3 : x 3 = b) (hx : StrictMono x) :
    polygonalArea (fun t : ℝ ↦ t ^ 3) x = cubicTwoNodeMinArea b ↔
      x 1 = cubicOptNode1 b ∧ x 2 = cubicOptNode2 b := by
  have hu : WithLp.toLp 2 (interiorNodes x) ∈ openPartitionDomain 2 0 b :=
    interiorNodes_toLp_mem_openPartitionDomain hx0 hx3 hx
  have hb : 0 < b := lt_of_mem_openPartitionDomain hu
  rw [polygonalArea_eq_interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) hx0 hx3]
  constructor
  · intro heq
    have hu_eq :=
      (isUniqueGlobalMinOn_interiorPolygonalArea_cubic_two hb).2 _ hu heq.le
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hu_eq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hu_eq
    rw [WithLp.ofLp_toLp, interiorNodes_apply, cubicOptVec_zero_apply] at h0
    rw [WithLp.ofLp_toLp, interiorNodes_apply, cubicOptVec_one_apply] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨hx1, hx2⟩
    have hu_eq : WithLp.toLp 2 (interiorNodes x) = cubicOptVec b := by
      ext i
      revert i
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [WithLp.ofLp_toLp, interiorNodes_apply, cubicOptVec_zero_apply]
        exact hx1
      · rw [WithLp.ofLp_toLp, interiorNodes_apply, cubicOptVec_one_apply]
        exact hx2
    rw [hu_eq]
    exact interiorPolygonalArea_cubic_cubicOptVec hb

/-- For `0 < b`, `cubicTwoNodeMinArea b` is the least element of the set of polygonal enclosed
areas of `t ↦ t ^ 3` over all strictly increasing four-node partitions of `[0, b]`. -/
theorem isLeast_polygonalArea_cubic_two {b : ℝ} (hb : 0 < b) :
    IsLeast
      (polygonalArea (fun t : ℝ ↦ t ^ 3) ''
        {x : Fin 4 → ℝ | x 0 = 0 ∧ x 3 = b ∧ StrictMono x})
      (cubicTwoNodeMinArea b) := by
  refine ⟨⟨extendPartition 0 b (cubicOptVec b).ofLp,
      ⟨extendPartition_zero 0 b (cubicOptVec b).ofLp,
        extendPartition_last 0 b (cubicOptVec b).ofLp,
        mem_openPartitionDomain_iff.mp (cubicOptVec_mem_openPartitionDomain hb)⟩,
      (interiorPolygonalArea_apply (fun t : ℝ ↦ t ^ 3) 0 b (cubicOptVec b)).symm.trans
        (interiorPolygonalArea_cubic_cubicOptVec hb)⟩, ?_⟩
  rintro _ ⟨x, ⟨hx0, hx3, hx⟩, rfl⟩
  exact cubicTwoNodeMinArea_le_polygonalArea_cubic hx0 hx3 hx

/-- For `0 < b`, the infimum of `polygonalArea (fun t ↦ t ^ 3)` over all strictly increasing
four-node partitions of `[0, b]` equals `cubicTwoNodeMinArea b`. -/
theorem sInf_polygonalArea_cubic_two {b : ℝ} (hb : 0 < b) :
    sInf
      (polygonalArea (fun t : ℝ ↦ t ^ 3) ''
        {x : Fin 4 → ℝ | x 0 = 0 ∧ x 3 = b ∧ StrictMono x}) =
      cubicTwoNodeMinArea b :=
  (isLeast_polygonalArea_cubic_two hb).csInf_eq

/-! ### Uniform upper bound on the partition simplex -/

/-- On the closed triangle `0 ≤ u₀ ≤ u₁ ≤ b`, the polynomial area functional `powerAreaSum 3 0 b`
is bounded above by `b ^ 4 / 4`. -/
theorem powerAreaSum_three_zero_two_le_quarter_pow_four {b : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : 0 ≤ u.ofLp 0) (hu01 : u.ofLp 0 ≤ u.ofLp 1) (hu1b : u.ofLp 1 ≤ b) :
    powerAreaSum 3 0 b u ≤ b ^ 4 / 4 := by
  have hu1 : 0 ≤ u.ofLp 1 := hu0.trans hu01
  have hb : 0 ≤ b := hu1.trans hu1b
  have hfac1 : 0 ≤ u.ofLp 0 * u.ofLp 1 * (u.ofLp 1 - u.ofLp 0) * (u.ofLp 1 + u.ofLp 0) :=
    mul_nonneg (mul_nonneg (mul_nonneg hu0 hu1) (sub_nonneg.mpr hu01)) (add_nonneg hu1 hu0)
  have hfac2 : 0 ≤ u.ofLp 1 * b * (b - u.ofLp 1) * (b + u.ofLp 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hu1 hb) (sub_nonneg.mpr hu1b)) (add_nonneg hb hu1)
  rw [powerAreaSum_three_zero_two]
  linarith [show (u.ofLp 0) ^ 3 * u.ofLp 1 - (u.ofLp 1) ^ 3 * u.ofLp 0 +
      (u.ofLp 1) ^ 3 * b - b ^ 3 * u.ofLp 1 =
    -(u.ofLp 0 * u.ofLp 1 * (u.ofLp 1 - u.ofLp 0) * (u.ofLp 1 + u.ofLp 0) +
      u.ofLp 1 * b * (b - u.ofLp 1) * (b + u.ofLp 1)) by ring]

/-- For every `u ∈ openPartitionDomain 2 0 b`, `interiorPolygonalArea (fun t ↦ t ^ 3) 0 b u` is
strictly bounded above by `b ^ 4 / 4` (showing in particular that the objective remains bounded up
to the boundary of `openPartitionDomain 2 0 b`). -/
theorem interiorPolygonalArea_cubic_two_lt_quarter_pow_four {b : ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ openPartitionDomain 2 0 b) :
    interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b u < b ^ 4 / 4 := by
  rw [interiorPolygonalArea_pow 3 le_rfl hu, powerAreaSum_three_zero_two]
  obtain ⟨hx₁_pos, hx₁₂, hx₂b⟩ := mem_openPartitionDomain_two_iff.mp hu
  have hx₂_pos : 0 < u.ofLp 1 := hx₁_pos.trans hx₁₂
  have hb_pos : 0 < b := hx₂_pos.trans hx₂b
  have hfac1 : 0 < u.ofLp 0 * u.ofLp 1 * (u.ofLp 1 - u.ofLp 0) * (u.ofLp 1 + u.ofLp 0) :=
    mul_pos (mul_pos (mul_pos hx₁_pos hx₂_pos) (sub_pos.mpr hx₁₂)) (add_pos hx₂_pos hx₁_pos)
  have hfac2 : 0 < u.ofLp 1 * b * (b - u.ofLp 1) * (b + u.ofLp 1) :=
    mul_pos (mul_pos (mul_pos hx₂_pos hb_pos) (sub_pos.mpr hx₂b)) (add_pos hb_pos hx₂_pos)
  linarith [show (u.ofLp 0) ^ 3 * u.ofLp 1 - (u.ofLp 1) ^ 3 * u.ofLp 0 +
      (u.ofLp 1) ^ 3 * b - b ^ 3 * u.ofLp 1 =
    -(u.ofLp 0 * u.ofLp 1 * (u.ofLp 1 - u.ofLp 0) * (u.ofLp 1 + u.ofLp 0) +
      u.ofLp 1 * b * (b - u.ofLp 1) * (b + u.ofLp 1)) by ring]

/-- The image of `openPartitionDomain 2 0 b` under `interiorPolygonalArea (fun t ↦ t ^ 3) 0 b` is
bounded above for every `b : ℝ`. -/
theorem bddAbove_image_interiorPolygonalArea_cubic_two (b : ℝ) :
    BddAbove (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 b '' openPartitionDomain 2 0 b) := by
  refine ⟨b ^ 4 / 4, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (interiorPolygonalArea_cubic_two_lt_quarter_pow_four hu).le

/-! ### Unit-interval uniform partition benchmark and comparison with `y = x ^ 2` -/

/-- On `[0, 1]` with `n = 2` interior nodes, the uniform partition `(1 / 3, 2 / 3)` encloses area
`1 / 36` with the cubic parabola `t ↦ t ^ 3`. -/
theorem interiorPolygonalArea_cubic_uniform_unit :
    interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 1 (uniformInteriorVec 0 1 2) = 1 / 36 := by
  rw [interiorPolygonalArea_pow 3 le_rfl (uniformInteriorVec_mem_openPartitionDomain zero_lt_one 2),
    powerAreaSum_three_zero_two]
  obtain ⟨hu1, hu2, _⟩ := uniformPartition_unit_two_nodes
  have hc0 : (uniformInteriorVec 0 1 2).ofLp 0 = 1 / 3 := by
    rw [← extendPartition_castSucc_succ 0 1 (uniformInteriorVec 0 1 2).ofLp 0,
      extendPartition_uniformInteriorVec]
    exact hu1
  have hc1 : (uniformInteriorVec 0 1 2).ofLp 1 = 2 / 3 := by
    rw [← extendPartition_castSucc_succ 0 1 (uniformInteriorVec 0 1 2).ofLp 1,
      extendPartition_uniformInteriorVec]
    exact hu2
  rw [hc0, hc1]
  norm_num

/-- Relative to the uniform two-node partition area `1 / 36` on `[0, 1]`, the optimal two-node
partition for `t ↦ t ^ 3` reduces the enclosed area by strictly more than `10.5%` (`105 / 1000`). -/
theorem cubicTwoNode_relative_reduction_gt :
    (1 / 36 - cubicTwoNodeMinArea 1) / (1 / 36) > 105 / 1000 := by
  rw [cubicTwoNodeMinArea_def]
  linarith [sqrt_three_gt, sqrt_eleven_gt]

/-- On `[0, 1]`, the minimum two-node enclosed area `cubicTwoNodeMinArea 1` for `t ↦ t ^ 3` is
strictly smaller than the uniform-partition enclosed area `1 / 36`. -/
theorem cubicTwoNodeMinArea_unit_lt_uniform :
    cubicTwoNodeMinArea 1 < 1 / 36 := by
  linarith [cubicTwoNode_relative_reduction_gt]

/-- On `[0, 1]`, the optimal interior two-node vector `cubicOptVec 1` for `t ↦ t ^ 3` differs from
the uniform interior two-node vector `uniformInteriorVec 0 1 2` (which is optimal for
`t ↦ t ^ 2`). -/
theorem cubicOptVec_unit_ne_uniformInteriorVec :
    cubicOptVec 1 ≠ uniformInteriorVec 0 1 2 := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  have hc0 : (uniformInteriorVec 0 1 2).ofLp 0 = 1 / 3 := by
    rw [← extendPartition_castSucc_succ 0 1 (uniformInteriorVec 0 1 2).ofLp 0,
      extendPartition_uniformInteriorVec]
    exact uniformPartition_unit_two_nodes.1
  rw [cubicOptVec_zero_apply, cubicOptNode1_def, hc0] at h0
  linarith [sqrt_thirty_three_gt_five]

/-- No two-interior-node partition in `openPartitionDomain 2 0 1` simultaneously minimizes the
enclosed polygonal deviation area of both `t ↦ t ^ 2` and `t ↦ t ^ 3` on `[0, 1]`. -/
theorem not_exists_common_minOn_sq_and_cube_unit :
    ¬ ∃ u ∈ openPartitionDomain 2 0 1,
      IsMinOn (interiorPolygonalArea (fun t : ℝ ↦ t ^ 2) 0 1) (openPartitionDomain 2 0 1) u ∧
        IsMinOn (interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 1) (openPartitionDomain 2 0 1) u := by
  rintro ⟨u, hu, hmin2, hmin3⟩
  have hfn2 : (fun t : ℝ ↦ t ^ 2) = quadParabola 1 0 0 := by
    ext t
    rw [quadParabola_apply]
    ring
  rw [hfn2] at hmin2
  have hle2 : interiorPolygonalArea (quadParabola 1 0 0) 0 1 u ≤ quadMinArea 1 0 1 2 := by
    calc
      interiorPolygonalArea (quadParabola 1 0 0) 0 1 u ≤
          interiorPolygonalArea (quadParabola 1 0 0) 0 1 (uniformInteriorVec 0 1 2) :=
        hmin2 (uniformInteriorVec_mem_openPartitionDomain zero_lt_one 2)
      _ = quadMinArea 1 0 1 2 :=
        interiorPolygonalArea_quadParabola_uniformInteriorVec 1 0 0 zero_lt_one 2
  have hu2 : u = uniformInteriorVec 0 1 2 :=
    (isUniqueGlobalMinOn_interiorPolygonalArea_quadParabola 0 0 one_ne_zero zero_lt_one).2
      u hu hle2
  have hle3 : interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 1 u ≤ cubicTwoNodeMinArea 1 := by
    calc
      interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 1 u ≤
          interiorPolygonalArea (fun t : ℝ ↦ t ^ 3) 0 1 (cubicOptVec 1) :=
        hmin3 (cubicOptVec_mem_openPartitionDomain zero_lt_one)
      _ = cubicTwoNodeMinArea 1 := interiorPolygonalArea_cubic_cubicOptVec zero_lt_one
  have hu3 : u = cubicOptVec 1 :=
    (isUniqueGlobalMinOn_interiorPolygonalArea_cubic_two zero_lt_one).2 u hu hle3
  exact cubicOptVec_unit_ne_uniformInteriorVec (hu3.symm.trans hu2)

end PiecewiseLinear

end Papers.arxiv_2607_24828
