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

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Approximation of a Power Function with One Interior Node

This module formalizes Section 5 (*"Optimal approximation of a power function with one interior
node"*) of O. O. Pokutnyi, R. R. Salimov, and M. V. Stefanchuk, *"Extremal problem of area
approximation"* (`arXiv:2607.24828v2`), solving the planar enclosed-area minimization problem for
$f(x) = x^m$ ($m \in \mathbb{N}$, $m \ge 2$) on $[a, b] \subseteq [0, \infty)$ over two-segment
inscribed polygonal interpolants ($a = x_0 < x_1 < x_2 = b$):

1. **Closed-form optimal interior node and minimum enclosed area**: definitions of
   `PiecewiseLinear.powerOneNodeOpt`, `PiecewiseLinear.powerOneNodeOptVec`, and
   `PiecewiseLinear.powerOneNodeMinArea`, exact $(m - 1)$-st and $m$-th power identities, and
   strict admissibility $a < x_1^* < b$.
2. **Critical point uniqueness, positive-definite Hessian, and global optimality**: equivalence of
   $\nabla S(x_1) = 0$ with $x_1 = x_1^*$, positivity of the second derivative
   $\frac{\partial^2 S}{\partial x_1^2} = \frac{1}{2} m (m - 1) x_1^{m - 2} (b - a) > 0$ and
   positive definiteness of `EuclideanSpace.hessianMatrix`, strict convexity on
   `PiecewiseLinear.openPartitionDomain 1 a b`, and unique global minimization in both
   interior-vector and full-partition (`Fin 3 → ℝ`) formulations.
3. **Cubic parabola on $[0, b]$ and rightward displacement of the optimal node**: specialization to
   $m = 3$ on $[0, b]$ yielding $x_1^* = \frac{b \sqrt{3}}{3}$ and
   $S_{\min} = \frac{9 - 4 \sqrt{3}}{36} b^4$, uniform midpoint optimality $x_1^* = \frac{a + b}{2}$
   for $m = 2$, and the strict integral inequality
   $\left(\frac{a + b}{2}\right)^{m - 1} < \frac{b^m - a^m}{m (b - a)}$ implying
   $\frac{a + b}{2} < x_1^*$ for every $m > 2$.

## Main declarations

- `PiecewiseLinear.powerOneNodeOpt`, `PiecewiseLinear.powerOneNodeOpt_def`,
  `PiecewiseLinear.powerOneNodeOptVec`, `PiecewiseLinear.powerOneNodeOptVec_def`,
  `PiecewiseLinear.powerOneNodeOptVec_zero_apply`, `PiecewiseLinear.powerOneNodeMinArea`,
  `PiecewiseLinear.powerOneNodeMinArea_def`
- `PiecewiseLinear.powerOneNodeOpt_pos`, `PiecewiseLinear.powerOneNodeOpt_pow_pred`,
  `PiecewiseLinear.powerOneNodeOpt_pow`, `PiecewiseLinear.powerOneNodeOpt_mem_Ioo`,
  `PiecewiseLinear.powerOneNodeOptVec_mem_openPartitionDomain`
- `PiecewiseLinear.gradient_interiorPolygonalArea_pow_one_eq_zero_iff`,
  `PiecewiseLinear.gradient_interiorPolygonalArea_pow_powerOneNodeOptVec`,
  `PiecewiseLinear.hessianMatrix_powerAreaSum_one_apply`,
  `PiecewiseLinear.hessianMatrix_interiorPolygonalArea_pow_one_apply`,
  `PiecewiseLinear.posDef_hessianMatrix_interiorPolygonalArea_pow_one`,
  `PiecewiseLinear.strictConvexOn_interiorPolygonalArea_pow_one`,
  `PiecewiseLinear.interiorPolygonalArea_pow_powerOneNodeOptVec`
- `PiecewiseLinear.isUniqueGlobalMinOn_interiorPolygonalArea_pow_one`,
  `PiecewiseLinear.powerOneNodeMinArea_le_polygonalArea_pow`,
  `PiecewiseLinear.polygonalArea_pow_eq_powerOneNodeMinArea_iff`,
  `PiecewiseLinear.isLeast_polygonalArea_pow_one`,
  `PiecewiseLinear.sInf_polygonalArea_pow_one`
- `PiecewiseLinear.powerOneNodeOpt_three_zero`, `PiecewiseLinear.powerOneNodeMinArea_three_zero`,
  `PiecewiseLinear.cubicOneNodeMinArea_le_polygonalArea`,
  `PiecewiseLinear.polygonalArea_cubic_one_eq_iff`
- `PiecewiseLinear.powerOneNodeOpt_two`, `PiecewiseLinear.midpoint_pow_lt_mean_pow`,
  `PiecewiseLinear.midpoint_lt_powerOneNodeOpt`

## Source correspondence

- **Theorem 5.1 (`\label{theorem4}`, `arxivPSS.tex:679–717`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.powerOneNodeOpt`, `PiecewiseLinear.powerOneNodeMinArea`,
  `PiecewiseLinear.powerOneNodeOpt_mem_Ioo`,
  `PiecewiseLinear.gradient_interiorPolygonalArea_pow_one_eq_zero_iff`,
  `PiecewiseLinear.hessianMatrix_interiorPolygonalArea_pow_one_apply`,
  `PiecewiseLinear.posDef_hessianMatrix_interiorPolygonalArea_pow_one`,
  `PiecewiseLinear.strictConvexOn_interiorPolygonalArea_pow_one`,
  `PiecewiseLinear.interiorPolygonalArea_pow_powerOneNodeOptVec`,
  `PiecewiseLinear.isUniqueGlobalMinOn_interiorPolygonalArea_pow_one`,
  `PiecewiseLinear.powerOneNodeMinArea_le_polygonalArea_pow`,
  `PiecewiseLinear.polygonalArea_pow_eq_powerOneNodeMinArea_iff`,
  `PiecewiseLinear.isLeast_polygonalArea_pow_one`, and
  `PiecewiseLinear.sInf_polygonalArea_pow_one`.
- **Corollary 5.1 (`arxivPSS.tex:719–725`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.powerOneNodeOpt_three_zero`, `PiecewiseLinear.powerOneNodeMinArea_three_zero`,
  `PiecewiseLinear.cubicOneNodeMinArea_le_polygonalArea`, and
  `PiecewiseLinear.polygonalArea_cubic_one_eq_iff`.
- **Remark 5.1 (`arxivPSS.tex:729–759`, `\eqref{pr1rem2}`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.powerOneNodeOpt_two`, `PiecewiseLinear.midpoint_pow_lt_mean_pow`, and
  `PiecewiseLinear.midpoint_lt_powerOneNodeOpt`.
-/

public section

open Filter Set MeasureTheory
open scoped Gradient Matrix Topology

namespace Papers.arxiv_2607_24828

namespace PiecewiseLinear

/-! ### Optimal single interior node, minimum enclosed area, and interval admissibility -/

section OptimalSingleNode

/-- Optimal single interior node `((b ^ m - a ^ m) / (m * (b - a))) ^ (1 / (m - 1))` minimizing the
planar enclosed area between `t ↦ t ^ m` and an inscribed two-segment polygonal line on `[a, b]`. -/
noncomputable def powerOneNodeOpt (m : ℕ) (a b : ℝ) : ℝ :=
  ((b ^ m - a ^ m) / ((m : ℝ) * (b - a))) ^ (1 / ((m : ℝ) - 1))

theorem powerOneNodeOpt_def (m : ℕ) (a b : ℝ) :
    powerOneNodeOpt m a b =
      ((b ^ m - a ^ m) / ((m : ℝ) * (b - a))) ^ (1 / ((m : ℝ) - 1)) := by rfl

/-- One-coordinate vector in `EuclideanSpace ℝ (Fin 1)` with entry `powerOneNodeOpt m a b`. -/
noncomputable def powerOneNodeOptVec (m : ℕ) (a b : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![powerOneNodeOpt m a b]

theorem powerOneNodeOptVec_def (m : ℕ) (a b : ℝ) :
    powerOneNodeOptVec m a b = WithLp.toLp 2 ![powerOneNodeOpt m a b] := by rfl

@[simp, grind =]
theorem powerOneNodeOptVec_zero_apply (m : ℕ) (a b : ℝ) :
    (powerOneNodeOptVec m a b).ofLp 0 = powerOneNodeOpt m a b := by rfl

/-- Minimum planar enclosed area between `t ↦ t ^ m` and a two-segment inscribed polygonal line on
`[a, b]`. -/
noncomputable def powerOneNodeMinArea (m : ℕ) (a b : ℝ) : ℝ :=
  ((m : ℝ) - 1) / 2 *
    ((b ^ (m + 1) - a ^ (m + 1)) / ((m : ℝ) + 1) -
      (b - a) * ((b ^ m - a ^ m) / ((m : ℝ) * (b - a))) ^ ((m : ℝ) / ((m : ℝ) - 1)))

theorem powerOneNodeMinArea_def (m : ℕ) (a b : ℝ) :
    powerOneNodeMinArea m a b =
      ((m : ℝ) - 1) / 2 *
        ((b ^ (m + 1) - a ^ (m + 1)) / ((m : ℝ) + 1) -
          (b - a) *
            ((b ^ m - a ^ m) / ((m : ℝ) * (b - a))) ^ ((m : ℝ) / ((m : ℝ) - 1))) := by rfl

private lemma mean_pow_quot_pos {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < (b ^ m - a ^ m) / ((m : ℝ) * (b - a)) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : a ^ m < b ^ m := pow_lt_pow_left₀ hab ha hm0
  exact div_pos (sub_pos.mpr hpow) (mul_pos hm_pos (sub_pos.mpr hab))

private lemma one_div_sub_one_eq_inv_natCast {m : ℕ} (hm : 1 ≤ m) :
    1 / ((m : ℝ) - 1) = (((m - 1 : ℕ) : ℝ))⁻¹ := by
  rw [Nat.cast_sub hm, Nat.cast_one, one_div]

private lemma inv_sub_one_pos {m : ℕ} (hm : 2 ≤ m) : 0 < 1 / ((m : ℝ) - 1) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_pos one_pos (by linarith)

/-- For `2 ≤ m` and `0 ≤ a < b`, `powerOneNodeOpt m a b` is strictly positive. -/
theorem powerOneNodeOpt_pos {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < powerOneNodeOpt m a b := by
  rw [powerOneNodeOpt_def]
  exact Real.rpow_pos_of_pos (mean_pow_quot_pos (by omega) ha hab) _

/-- For `2 ≤ m` and `0 ≤ a < b`, raising `powerOneNodeOpt m a b` to the `(m - 1)`-st power recovers
`(b ^ m - a ^ m) / (m * (b - a))`. -/
theorem powerOneNodeOpt_pow_pred {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (powerOneNodeOpt m a b) ^ (m - 1) = (b ^ m - a ^ m) / ((m : ℝ) * (b - a)) := by
  have hpos : 0 < (b ^ m - a ^ m) / ((m : ℝ) * (b - a)) := mean_pow_quot_pos (by omega) ha hab
  rw [powerOneNodeOpt_def, one_div_sub_one_eq_inv_natCast (by omega)]
  exact Real.rpow_inv_natCast_pow hpos.le (by omega)

/-- For `2 ≤ m` and `0 ≤ a < b`, `(powerOneNodeOpt m a b) ^ m` equals
`((b ^ m - a ^ m) / (m * (b - a))) ^ (m / (m - 1))`. -/
theorem powerOneNodeOpt_pow {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (powerOneNodeOpt m a b) ^ m =
      ((b ^ m - a ^ m) / ((m : ℝ) * (b - a))) ^ ((m : ℝ) / ((m : ℝ) - 1)) := by
  have hpos : 0 < (b ^ m - a ^ m) / ((m : ℝ) * (b - a)) := mean_pow_quot_pos (by omega) ha hab
  rw [powerOneNodeOpt_def, ← Real.rpow_mul_natCast hpos.le, one_div_mul_eq_div]

/-- For `2 ≤ m` and `0 ≤ a < b`, the optimal node `powerOneNodeOpt m a b` lies strictly inside
`(a, b)`. -/
theorem powerOneNodeOpt_mem_Ioo {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    powerOneNodeOpt m a b ∈ Set.Ioo a b := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgeom : (b ^ m - a ^ m) / (b - a) =
      ∑ k ∈ Finset.range m, b ^ k * a ^ (m - 1 - k) := by
    rw [div_eq_iff hsub_pos.ne', mul_comm]
    exact ((Commute.all b a).mul_geom_sum₂ m).symm
  have hquot_eq : (b ^ m - a ^ m) / ((m : ℝ) * (b - a)) =
      (∑ k ∈ Finset.range m, b ^ k * a ^ (m - 1 - k)) / (m : ℝ) := by
    rw [div_mul_eq_div_div_swap, hgeom]
  have hsum_gt : (m : ℝ) * a ^ (m - 1) < ∑ k ∈ Finset.range m, b ^ k * a ^ (m - 1 - k) := by
    have hconst : (m : ℝ) * a ^ (m - 1) = ∑ _k ∈ Finset.range m, a ^ (m - 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
    · have hk_lt : k < m := Finset.mem_range.mp hk
      calc
        a ^ (m - 1) = a ^ k * a ^ (m - 1 - k) := by
          rw [← pow_add, show k + (m - 1 - k) = m - 1 by omega]
        _ ≤ b ^ k * a ^ (m - 1 - k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab.le k) (pow_nonneg ha _)
    · rw [Nat.sub_self, pow_zero, mul_one]
      exact pow_lt_pow_left₀ hab ha (by omega)
  have hsum_lt : (∑ k ∈ Finset.range m, b ^ k * a ^ (m - 1 - k)) < (m : ℝ) * b ^ (m - 1) := by
    have hconst : (m : ℝ) * b ^ (m - 1) = ∑ _k ∈ Finset.range m, b ^ (m - 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · have hk_lt : k < m := Finset.mem_range.mp hk
      calc
        b ^ k * a ^ (m - 1 - k) ≤ b ^ k * b ^ (m - 1 - k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le _) (pow_nonneg hb _)
        _ = b ^ (m - 1) := by rw [← pow_add, show k + (m - 1 - k) = m - 1 by omega]
    · rw [pow_zero, one_mul, Nat.sub_zero]
      exact pow_lt_pow_left₀ hab ha (by omega)
  have hleft_pow : a ^ (m - 1) < (b ^ m - a ^ m) / ((m : ℝ) * (b - a)) := by
    rw [hquot_eq, lt_div_iff₀ hm_pos, mul_comm]
    exact hsum_gt
  have hright_pow : (b ^ m - a ^ m) / ((m : ℝ) * (b - a)) < b ^ (m - 1) := by
    rw [hquot_eq, div_lt_iff₀ hm_pos, mul_comm]
    exact hsum_lt
  have hexp_pos : 0 < 1 / ((m : ℝ) - 1) := inv_sub_one_pos hm
  refine ⟨?_, ?_⟩
  · have hlt := Real.rpow_lt_rpow (pow_nonneg ha (m - 1)) hleft_pow hexp_pos
    rwa [one_div_sub_one_eq_inv_natCast (by omega),
      Real.pow_rpow_inv_natCast ha (by omega), ← one_div_sub_one_eq_inv_natCast (by omega),
      ← powerOneNodeOpt_def] at hlt
  · have hpos := mean_pow_quot_pos (by omega : 1 ≤ m) ha hab
    have hlt := Real.rpow_lt_rpow hpos.le hright_pow hexp_pos
    rwa [← powerOneNodeOpt_def, one_div_sub_one_eq_inv_natCast (by omega),
      Real.pow_rpow_inv_natCast hb (by omega)] at hlt

/-- For `2 ≤ m` and `0 ≤ a < b`, `powerOneNodeOptVec m a b` belongs to
`openPartitionDomain 1 a b`. -/
theorem powerOneNodeOptVec_mem_openPartitionDomain {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    powerOneNodeOptVec m a b ∈ openPartitionDomain 1 a b := by
  rw [mem_openPartitionDomain_one_iff, powerOneNodeOptVec_zero_apply]
  exact powerOneNodeOpt_mem_Ioo hm ha hab

end OptimalSingleNode

/-! ### Critical point characterization, positive-definite Hessian, and global optimality -/

section GlobalOptimality

/-- For `2 ≤ m`, `0 ≤ a`, and `u ∈ openPartitionDomain 1 a b`, the gradient of
`interiorPolygonalArea (fun t ↦ t ^ m) a b` vanishes at `u` if and only if
`u = powerOneNodeOptVec m a b`. -/
theorem gradient_interiorPolygonalArea_pow_one_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin 1)} (ha : 0 ≤ a) (hu : u ∈ openPartitionDomain 1 a b) :
    ∇ (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) u = 0 ↔
      u = powerOneNodeOptVec m a b := by
  have hab : a < b := lt_of_mem_openPartitionDomain hu
  have hu_Ioo : a < u.ofLp 0 ∧ u.ofLp 0 < b := mem_openPartitionDomain_one_iff.mp hu
  have hu0_nonneg : 0 ≤ u.ofLp 0 := ha.trans hu_Ioo.1.le
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gradient_interiorPolygonalArea_pow_eq_zero_iff (by omega) ha hu, Fin.forall_fin_one,
    show extendPartition a b u.ofLp (0 : Fin 1).castSucc.castSucc = a from
      extendPartition_zero a b u.ofLp,
    show extendPartition a b u.ofLp (0 : Fin 1).succ.succ = b from
      extendPartition_last a b u.ofLp]
  constructor
  · intro hslope
    have hpow : (u.ofLp 0) ^ (m - 1) = (b ^ m - a ^ m) / ((m : ℝ) * (b - a)) := by
      rw [div_mul_eq_div_div_swap, hslope, mul_div_cancel_left₀ _ hm_ne]
    have hu_eq : u.ofLp 0 = powerOneNodeOpt m a b := by
      rw [powerOneNodeOpt_def, ← hpow, one_div_sub_one_eq_inv_natCast (by omega),
        Real.pow_rpow_inv_natCast hu0_nonneg (by omega)]
    ext i
    rw [Fin.eq_zero i, powerOneNodeOptVec_zero_apply]
    exact hu_eq
  · rintro rfl
    rw [powerOneNodeOptVec_zero_apply, powerOneNodeOpt_pow_pred hm ha hab]
    have hsub_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp [hm_ne, hsub_ne]

/-- For `2 ≤ m` and `0 ≤ a < b`, `powerOneNodeOptVec m a b` is a critical point of
`interiorPolygonalArea (fun t ↦ t ^ m) a b`. -/
theorem gradient_interiorPolygonalArea_pow_powerOneNodeOptVec {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    ∇ (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) (powerOneNodeOptVec m a b) = 0 :=
  (gradient_interiorPolygonalArea_pow_one_eq_zero_iff hm ha
    (powerOneNodeOptVec_mem_openPartitionDomain hm ha hab)).mpr rfl

/-- Second derivative entry `(0, 0)` of the Hessian matrix of `powerAreaSum m a b` on
`EuclideanSpace ℝ (Fin 1)` (`2 ≤ m`):
`(1 / 2) * m * (m - 1) * (u.ofLp 0) ^ (m - 2) * (b - a)`. -/
theorem hessianMatrix_powerAreaSum_one_apply {m : ℕ} (hm : 2 ≤ m) (a b : ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.hessianMatrix (powerAreaSum m a b) u 0 0 =
      (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) * (u.ofLp 0) ^ (m - 2) * (b - a) := by
  have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) u := by
    simpa using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have hpow : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ (v.ofLp 0) ^ (m - 1))
      (((m - 1 : ℕ) • (u.ofLp 0) ^ (m - 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) u := by
    simpa only [show m - 1 - 1 = m - 2 by omega] using hproj.pow (m - 1)
  have hpd_eq : EuclideanSpace.partialDeriv 0 (powerAreaSum m a b) =
      fun v : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * (a ^ m - b ^ m + ((m : ℝ) * (b - a)) * (v.ofLp 0) ^ (m - 1)) := by
    ext v
    rw [partialDeriv_powerAreaSum_one (by omega) a b v]
    ring
  have hpd : HasFDerivAt (EuclideanSpace.partialDeriv 0 (powerAreaSum m a b))
      ((1 / 2 : ℝ) •
        (0 + ((m : ℝ) * (b - a)) •
          (((m - 1 : ℕ) • (u.ofLp 0) ^ (m - 2)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))) u := by
    rw [hpd_eq]
    exact ((hasFDerivAt_const (a ^ m - b ^ m) u).fun_add
      (hpow.const_mul ((m : ℝ) * (b - a)))).const_mul (1 / 2 : ℝ)
  rw [EuclideanSpace.hessianMatrix_apply_of_hasFDerivAt hpd 0]
  simp only [FunLike.coe_smul, FunLike.coe_add, FunLike.coe_zero, Pi.smul_apply, Pi.add_apply,
    Pi.zero_apply, EuclideanSpace.coe_proj, PiLp.single_apply, ↓reduceIte, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  ring

/-- For `2 ≤ m`, `0 ≤ a`, and `u ∈ openPartitionDomain 1 a b`, the `(0, 0)`-entry of the Hessian
matrix of `interiorPolygonalArea (fun t ↦ t ^ m) a b` at `u` equals
`(1 / 2) * m * (m - 1) * (u.ofLp 0) ^ (m - 2) * (b - a)`. -/
theorem hessianMatrix_interiorPolygonalArea_pow_one_apply {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin 1)} (ha : 0 ≤ a) (hu : u ∈ openPartitionDomain 1 a b) :
    EuclideanSpace.hessianMatrix (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) u 0 0 =
      (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) * (u.ofLp 0) ^ (m - 2) * (b - a) := by
  rw [hessianMatrix_interiorPolygonalArea_pow_eq_hessianMatrix_powerAreaSum m ha hu]
  exact hessianMatrix_powerAreaSum_one_apply hm a b u

/-- For `2 ≤ m`, `0 ≤ a`, and `u ∈ openPartitionDomain 1 a b`, the Hessian matrix of
`interiorPolygonalArea (fun t ↦ t ^ m) a b` at `u` is positive definite. -/
theorem posDef_hessianMatrix_interiorPolygonalArea_pow_one {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin 1)} (ha : 0 ≤ a) (hu : u ∈ openPartitionDomain 1 a b) :
    (EuclideanSpace.hessianMatrix (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) u).PosDef := by
  let H := EuclideanSpace.hessianMatrix (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) u
  have hHerm : H.IsHermitian := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
  have hquad : star v ⬝ᵥ (H *ᵥ v) = H 0 0 * (v 0) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
    ring
  rw [hquad]
  have hu_Ioo := mem_openPartitionDomain_one_iff.mp hu
  have hu0_pos : 0 < u.ofLp 0 := lt_of_le_of_lt ha hu_Ioo.1
  have hab : a < b := lt_of_mem_openPartitionDomain hu
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hH00 : 0 < H 0 0 := by
    dsimp only [H]
    rw [hessianMatrix_interiorPolygonalArea_pow_one_apply hm ha hu]
    exact mul_pos
      (mul_pos (mul_pos (mul_pos (by positivity) hm_pos) hm1_pos) (pow_pos hu0_pos (m - 2)))
      (sub_pos.mpr hab)
  exact mul_pos hH00 (sq_pos_of_ne_zero hv0)

/-- For `2 ≤ m` and `0 ≤ a`, `interiorPolygonalArea (fun t ↦ t ^ m) a b` is strictly convex on
`openPartitionDomain 1 a b`. -/
theorem strictConvexOn_interiorPolygonalArea_pow_one {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) :
    StrictConvexOn ℝ (openPartitionDomain 1 a b)
      (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) :=
  EuclideanSpace.strictConvexOn_of_posDef_hessianMatrix
    (convex_openPartitionDomain 1 a b)
    (isOpen_openPartitionDomain 1 a b)
    ((contDiffOn_interiorPolygonalArea_pow m ha).of_le le_top)
    (fun _ hu ↦ posDef_hessianMatrix_interiorPolygonalArea_pow_one hm ha hu)

/-- For `2 ≤ m` and `0 ≤ a < b`, evaluating `interiorPolygonalArea (fun t ↦ t ^ m) a b` at
`powerOneNodeOptVec m a b` yields `powerOneNodeMinArea m a b`. -/
theorem interiorPolygonalArea_pow_powerOneNodeOptVec {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b (powerOneNodeOptVec m a b) =
      powerOneNodeMinArea m a b := by
  rw [interiorPolygonalArea_pow m ha (powerOneNodeOptVec_mem_openPartitionDomain hm ha hab),
    powerAreaSum_one, powerOneNodeOptVec_zero_apply, powerOneNodeMinArea_def,
    ← powerOneNodeOpt_pow hm ha hab]
  set x₁ : ℝ := powerOneNodeOpt m a b
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hpred := powerOneNodeOpt_pow_pred hm ha hab
  have hbm : b ^ m - a ^ m = (m : ℝ) * (b - a) * x₁ ^ (m - 1) := by
    have hmul_ne : (m : ℝ) * (b - a) ≠ 0 := mul_ne_zero hm_ne hsub_ne
    exact ((div_eq_iff hmul_ne).mp hpred.symm).trans (mul_comm _ _)
  have hpow_succ : x₁ ^ (m - 1) * x₁ = x₁ ^ m := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  field_simp [hm1_ne]
  linear_combination
    -((m : ℝ) + 1) * x₁ * hbm - ((m : ℝ) + 1) * (m : ℝ) * (b - a) * hpow_succ

/-- For `2 ≤ m` and `0 ≤ a < b`, `powerOneNodeOptVec m a b` is the unique global minimizer of
`interiorPolygonalArea (fun t ↦ t ^ m) a b` on `openPartitionDomain 1 a b`, attaining
`powerOneNodeMinArea m a b`. -/
theorem isUniqueGlobalMinOn_interiorPolygonalArea_pow_one {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    IsMinOn (interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b) (openPartitionDomain 1 a b)
      (powerOneNodeOptVec m a b) ∧
      ∀ u ∈ openPartitionDomain 1 a b,
        interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b u ≤ powerOneNodeMinArea m a b →
          u = powerOneNodeOptVec m a b := by
  have hmin := EuclideanSpace.isUniqueGlobalMinOn_of_gradient_eq_zero_of_posDef_hessianMatrix
    (convex_openPartitionDomain 1 a b)
    (isOpen_openPartitionDomain 1 a b)
    ((contDiffOn_interiorPolygonalArea_pow m ha).of_le le_top)
    (powerOneNodeOptVec_mem_openPartitionDomain hm ha hab)
    (gradient_interiorPolygonalArea_pow_powerOneNodeOptVec hm ha hab)
    (fun _ hu ↦ posDef_hessianMatrix_interiorPolygonalArea_pow_one hm ha hu)
  refine ⟨hmin.1, fun u hu hle ↦ hmin.2 u hu ?_⟩
  rwa [interiorPolygonalArea_pow_powerOneNodeOptVec hm ha hab]

/-- For `2 ≤ m`, `0 ≤ a`, and any strictly increasing three-node partition `x : Fin 3 → ℝ` with
`x 0 = a` and `x 2 = b`, `powerOneNodeMinArea m a b ≤ polygonalArea (fun t ↦ t ^ m) x`. -/
theorem powerOneNodeMinArea_le_polygonalArea_pow {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    {x : Fin 3 → ℝ} (ha : 0 ≤ a) (hx0 : x 0 = a) (hx2 : x 2 = b) (hx : StrictMono x) :
    powerOneNodeMinArea m a b ≤ polygonalArea (fun t : ℝ ↦ t ^ m) x := by
  have hu : WithLp.toLp 2 (interiorNodes x) ∈ openPartitionDomain 1 a b :=
    interiorNodes_toLp_mem_openPartitionDomain hx0 hx2 hx
  have hab : a < b := lt_of_mem_openPartitionDomain hu
  have hle :
      interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b (powerOneNodeOptVec m a b) ≤
        interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b (WithLp.toLp 2 (interiorNodes x)) :=
    (isUniqueGlobalMinOn_interiorPolygonalArea_pow_one hm ha hab).1 hu
  rwa [interiorPolygonalArea_pow_powerOneNodeOptVec hm ha hab,
    ← polygonalArea_eq_interiorPolygonalArea (fun t : ℝ ↦ t ^ m) hx0 hx2] at hle

/-- For `2 ≤ m`, `0 ≤ a`, and any strictly increasing three-node partition `x : Fin 3 → ℝ` with
`x 0 = a` and `x 2 = b`, the polygonal enclosed area equals `powerOneNodeMinArea m a b` if and only
if the interior node `x 1` equals `powerOneNodeOpt m a b`. -/
theorem polygonalArea_pow_eq_powerOneNodeMinArea_iff {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    {x : Fin 3 → ℝ} (ha : 0 ≤ a) (hx0 : x 0 = a) (hx2 : x 2 = b) (hx : StrictMono x) :
    polygonalArea (fun t : ℝ ↦ t ^ m) x = powerOneNodeMinArea m a b ↔
      x 1 = powerOneNodeOpt m a b := by
  have hu : WithLp.toLp 2 (interiorNodes x) ∈ openPartitionDomain 1 a b :=
    interiorNodes_toLp_mem_openPartitionDomain hx0 hx2 hx
  have hab : a < b := lt_of_mem_openPartitionDomain hu
  constructor
  · intro heq
    have hle : interiorPolygonalArea (fun t : ℝ ↦ t ^ m) a b (WithLp.toLp 2 (interiorNodes x)) ≤
        powerOneNodeMinArea m a b := by
      rw [← polygonalArea_eq_interiorPolygonalArea (fun t : ℝ ↦ t ^ m) hx0 hx2, heq]
    have hu_eq := (isUniqueGlobalMinOn_interiorPolygonalArea_pow_one hm ha hab).2 _ hu hle
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hu_eq
    simpa only [WithLp.ofLp_toLp, interiorNodes_apply,
      show (0 : Fin 1).castSucc.succ = (1 : Fin 3) from rfl,
      powerOneNodeOptVec_zero_apply] using h0
  · intro hx1
    have hu_eq : WithLp.toLp 2 (interiorNodes x) = powerOneNodeOptVec m a b := by
      ext i
      rw [Fin.eq_zero i, WithLp.ofLp_toLp, interiorNodes_apply,
        show (0 : Fin 1).castSucc.succ = (1 : Fin 3) from rfl,
        powerOneNodeOptVec_zero_apply, hx1]
    rw [polygonalArea_eq_interiorPolygonalArea (fun t : ℝ ↦ t ^ m) hx0 hx2, hu_eq,
      interiorPolygonalArea_pow_powerOneNodeOptVec hm ha hab]

/-- For `2 ≤ m` and `0 ≤ a < b`, `powerOneNodeMinArea m a b` is the least element of the set of
polygonal enclosed areas of `t ↦ t ^ m` over all strictly increasing three-node partitions of
`[a, b]`. -/
theorem isLeast_polygonalArea_pow_one {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    IsLeast
      (polygonalArea (fun t : ℝ ↦ t ^ m) ''
        {x : Fin 3 → ℝ | x 0 = a ∧ x 2 = b ∧ StrictMono x})
      (powerOneNodeMinArea m a b) := by
  let xStar : Fin 3 → ℝ := extendPartition a b (powerOneNodeOptVec m a b).ofLp
  have hxStar_mem : StrictMono xStar :=
    mem_openPartitionDomain_iff.mp (powerOneNodeOptVec_mem_openPartitionDomain hm ha hab)
  refine ⟨⟨xStar, ⟨extendPartition_zero a b _, extendPartition_last a b _, hxStar_mem⟩, ?_⟩, ?_⟩
  · rw [← interiorPolygonalArea_apply]
    exact interiorPolygonalArea_pow_powerOneNodeOptVec hm ha hab
  · rintro _ ⟨x, ⟨hx0, hx2, hx⟩, rfl⟩
    exact powerOneNodeMinArea_le_polygonalArea_pow hm ha hx0 hx2 hx

/-- For `2 ≤ m` and `0 ≤ a < b`, the infimum of `polygonalArea (fun t ↦ t ^ m)` over all strictly
increasing three-node partitions of `[a, b]` equals `powerOneNodeMinArea m a b`. -/
theorem sInf_polygonalArea_pow_one {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    sInf
      (polygonalArea (fun t : ℝ ↦ t ^ m) ''
        {x : Fin 3 → ℝ | x 0 = a ∧ x 2 = b ∧ StrictMono x}) =
      powerOneNodeMinArea m a b :=
  (isLeast_polygonalArea_pow_one hm ha hab).csInf_eq

end GlobalOptimality

/-! ### Specialization to the cubic parabola on `[0, b]` -/

section CubicCorollary

/-- For `0 < b`, the optimal single interior node for `t ↦ t ^ 3` on `[0, b]` equals
`b * Real.sqrt 3 / 3`. -/
theorem powerOneNodeOpt_three_zero {b : ℝ} (hb : 0 < b) :
    powerOneNodeOpt 3 0 b = b * Real.sqrt 3 / 3 := by
  have hb_ne : b ≠ 0 := hb.ne'
  have hquot : (b ^ 3 - (0 : ℝ) ^ 3) / ((3 : ℝ) * (b - 0)) = b ^ 2 / 3 := by
    field_simp [hb_ne]
    ring
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [powerOneNodeOpt_def]
  push_cast
  rw [hquot, show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg b), Real.sqrt_sq hb.le]
  field_simp [hsqrt3_ne]
  rw [sq, Real.mul_self_sqrt (by norm_num)]

/-- For `0 < b`, the minimum polygonal enclosed area for `t ↦ t ^ 3` on `[0, b]` with one interior
node equals `(9 - 4 * Real.sqrt 3) / 36 * b ^ 4`. -/
theorem powerOneNodeMinArea_three_zero {b : ℝ} (hb : 0 < b) :
    powerOneNodeMinArea 3 0 b = (9 - 4 * Real.sqrt 3) / 36 * b ^ 4 := by
  rw [← interiorPolygonalArea_pow_powerOneNodeOptVec (by decide : 2 ≤ 3) le_rfl hb,
    interiorPolygonalArea_pow 3 le_rfl
      (powerOneNodeOptVec_mem_openPartitionDomain (by decide : 2 ≤ 3) le_rfl hb),
    powerAreaSum_one, powerOneNodeOptVec_zero_apply, powerOneNodeOpt_three_zero hb]
  linear_combination
    (1 / 54 : ℝ) * Real.sqrt 3 * b ^ 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- For any strictly increasing three-node partition `x : Fin 3 → ℝ` of `[0, b]` (`x 0 = 0`,
`x 2 = b`), `(9 - 4 * Real.sqrt 3) / 36 * b ^ 4 ≤ polygonalArea (fun t ↦ t ^ 3) x`. -/
theorem cubicOneNodeMinArea_le_polygonalArea {b : ℝ} {x : Fin 3 → ℝ}
    (hx0 : x 0 = 0) (hx2 : x 2 = b) (hx : StrictMono x) :
    (9 - 4 * Real.sqrt 3) / 36 * b ^ 4 ≤ polygonalArea (fun t : ℝ ↦ t ^ 3) x := by
  have hb : 0 < b := by simpa only [hx0, hx2] using hx (by decide : (0 : Fin 3) < 2)
  rw [← powerOneNodeMinArea_three_zero hb]
  exact powerOneNodeMinArea_le_polygonalArea_pow (by decide : 2 ≤ 3) le_rfl hx0 hx2 hx

/-- For any strictly increasing three-node partition `x : Fin 3 → ℝ` of `[0, b]` (`x 0 = 0`,
`x 2 = b`), the polygonal enclosed area of `t ↦ t ^ 3` equals `(9 - 4 * Real.sqrt 3) / 36 * b ^ 4`
if and only if `x 1 = b * Real.sqrt 3 / 3`. -/
theorem polygonalArea_cubic_one_eq_iff {b : ℝ} {x : Fin 3 → ℝ}
    (hx0 : x 0 = 0) (hx2 : x 2 = b) (hx : StrictMono x) :
    polygonalArea (fun t : ℝ ↦ t ^ 3) x = (9 - 4 * Real.sqrt 3) / 36 * b ^ 4 ↔
      x 1 = b * Real.sqrt 3 / 3 := by
  have hb : 0 < b := by simpa only [hx0, hx2] using hx (by decide : (0 : Fin 3) < 2)
  rw [← powerOneNodeMinArea_three_zero hb, ← powerOneNodeOpt_three_zero hb]
  exact polygonalArea_pow_eq_powerOneNodeMinArea_iff (by decide : 2 ≤ 3) le_rfl hx0 hx2 hx

end CubicCorollary

/-! ### Uniform midpoint node for `m = 2` and rightward node displacement for `m > 2` -/

section NodeDisplacement

/-- For `a < b`, the optimal single interior node `powerOneNodeOpt 2 a b` for the quadratic power
function equals the midpoint `(a + b) / 2`. -/
theorem powerOneNodeOpt_two {a b : ℝ} (hab : a < b) :
    powerOneNodeOpt 2 a b = (a + b) / 2 := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [powerOneNodeOpt_def]
  push_cast
  rw [show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.rpow_one]
  field_simp [hsub]
  ring

/-- Strict integral inequality for `2 < m` and `0 ≤ a < b`:
`((a + b) / 2) ^ (m - 1) < (b ^ m - a ^ m) / (m * (b - a))`. -/
theorem midpoint_pow_lt_mean_pow {m : ℕ} (hm : 2 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    ((a + b) / 2) ^ (m - 1) < (b ^ m - a ^ m) / ((m : ℝ) * (b - a)) := by
  set k : ℕ := m - 1
  have hk : 2 ≤ k := by omega
  have hkm : k + 1 = m := by omega
  have hb : 0 ≤ b := ha.trans hab.le
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  have hle : ∀ x ∈ Set.Icc a b, ((a + b) / 2) ^ k ≤ (x ^ k + (a + b - x) ^ k) / 2 := by
    intro x hx
    have hx_nonneg : (x : ℝ) ∈ Set.Ici (0 : ℝ) := ha.trans hx.1
    have hrefl_nonneg : a + b - x ∈ Set.Ici (0 : ℝ) := by
      change 0 ≤ a + b - x
      linarith [hx.2]
    have hconv := (convexOn_pow k).2 hx_nonneg hrefl_nonneg
      (show (0 : ℝ) ≤ 1 / 2 by positivity) (show (0 : ℝ) ≤ 1 / 2 by positivity) (by norm_num)
    have hlhs : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + b - x) = (a + b) / 2 := by
      simp only [smul_eq_mul]; ring
    have hrhs : (1 / 2 : ℝ) • x ^ k + (1 / 2 : ℝ) • (a + b - x) ^ k =
        (x ^ k + (a + b - x) ^ k) / 2 := by
      simp only [smul_eq_mul]; ring
    rwa [hlhs, hrhs] at hconv
  have hlt_b : ((a + b) / 2) ^ k < (b ^ k + (a + b - b) ^ k) / 2 := by
    have hstrict := (strictConvexOn_pow hk).2 hb ha hab.ne'
      (show (0 : ℝ) < 1 / 2 by positivity) (show (0 : ℝ) < 1 / 2 by positivity) (by norm_num)
    have hlhs : (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • a = (a + b) / 2 := by
      simp only [smul_eq_mul]; ring
    have hrhs : (1 / 2 : ℝ) • b ^ k + (1 / 2 : ℝ) • a ^ k = (b ^ k + (a + b - b) ^ k) / 2 := by
      simp only [smul_eq_mul, add_sub_cancel_right]; ring
    rwa [hlhs, hrhs] at hstrict
  have hint_lt : (∫ _x in a..b, ((a + b) / 2) ^ k) <
      ∫ x in a..b, (x ^ k + (a + b - x) ^ k) / 2 :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      continuousOn_const
      (by fun_prop : Continuous fun x : ℝ ↦ (x ^ k + (a + b - x) ^ k) / 2).continuousOn
      (fun x hx ↦ hle x (Set.Ioc_subset_Icc_self hx))
      ⟨b, ⟨hab.le, le_rfl⟩, hlt_b⟩
  have hint_lhs : (∫ _x in a..b, ((a + b) / 2) ^ k) = (b - a) * ((a + b) / 2) ^ k := by
    simp [smul_eq_mul]
  let F : ℝ → ℝ := fun x ↦ (x ^ m - (a + b - x) ^ m) / (2 * (m : ℝ))
  have hF_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt F ((x ^ k + (a + b - x) ^ k) / 2) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ m) ((m : ℝ) * x ^ k) x := by
      simpa only [← hkm, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hasDerivAt_pow m x
    have hrefl : HasDerivAt (fun t : ℝ ↦ a + b - t) (-1) x :=
      ((hasDerivAt_const x (a + b)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (a + b - t) ^ m) (-(m : ℝ) * (a + b - x) ^ k) x := by
      have hpow := hrefl.pow m
      rw [show m - 1 = k from rfl] at hpow
      exact hpow.congr_deriv (by ring)
    exact ((hd1.fun_sub hd2).div_const (2 * (m : ℝ))).congr_deriv (by field_simp [hm_ne]; ring)
  have hint_rhs : (∫ x in a..b, (x ^ k + (a + b - x) ^ k) / 2) = (b ^ m - a ^ m) / (m : ℝ) := by
    have hint_int : IntervalIntegrable (fun x : ℝ ↦ (x ^ k + (a + b - x) ^ k) / 2) volume a b :=
      (by fun_prop : Continuous fun x : ℝ ↦ (x ^ k + (a + b - x) ^ k) / 2).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_int]
    dsimp only [F]
    rw [add_sub_cancel_right, add_sub_cancel_left]
    field_simp [hm_ne]
    ring
  rw [hint_lhs, hint_rhs] at hint_lt
  rw [lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) hsub_pos)]
  have hmul : (m : ℝ) * ((b - a) * ((a + b) / 2) ^ k) < b ^ m - a ^ m := by
    rwa [lt_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm] at hint_lt
  linarith

/-- For `2 < m` and `0 ≤ a < b`, the optimal single interior node shifts strictly to the right of
the interval midpoint: `(a + b) / 2 < powerOneNodeOpt m a b`. -/
theorem midpoint_lt_powerOneNodeOpt {m : ℕ} (hm : 2 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    (a + b) / 2 < powerOneNodeOpt m a b := by
  have hmid_nonneg : 0 ≤ (a + b) / 2 := by linarith
  have hexp_pos : 0 < 1 / ((m : ℝ) - 1) := inv_sub_one_pos (by omega)
  have hlt := Real.rpow_lt_rpow (pow_nonneg hmid_nonneg (m - 1))
    (midpoint_pow_lt_mean_pow hm ha hab) hexp_pos
  rwa [one_div_sub_one_eq_inv_natCast (by omega),
    Real.pow_rpow_inv_natCast hmid_nonneg (by omega), ← one_div_sub_one_eq_inv_natCast (by omega),
    ← powerOneNodeOpt_def] at hlt

end NodeDisplacement

end PiecewiseLinear

end Papers.arxiv_2607_24828
