module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya,
   Xuemei Liu, "A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator",
   arXiv:2606.06756, https://arxiv.org/abs/2606.06756. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06756.ExactPenalty

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Behaviour of the Constraint Functions and Piecewise-Linear Trajectories

Formalization of Section 3.2 ("Behaviour of the constraint functions", including
`\eqref{eq:z_P1}`, Tables 4--7, and the worked Region I trajectory from `(1, 1)`) of
Regina S. Burachik, C. Yalçın Kaya, and Xuemei Liu,
*A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*,
`arXiv:2606.06756v2`.

## Main declarations

* `zTraj`, `zTraj_eq_diH_diMinimizer`, `continuousOn_zTraj`, `zTraj_eq_zero_of_cBar_le`,
  `zTraj_cBar`, `zTraj_eq_zero_iff`, `zTraj_zero_zero`: constraint residual trajectory
  $z : \mathbb{R}_+ \to \mathbb{R}^2$, continuity on $[0, \infty)$, terminal feasibility at and
  above $\bar{c}(r_1, r_2)$, and stationary origin trajectory when $(r_1, r_2) = (0, 0)$.
* `zTraj_eq_of_mem_VSet`, `zTraj_eq_of_mem_V1`--`zTraj_eq_of_mem_V9`: closed-form parametric
  expressions for $(z_1(c), z_2(c))$ across Cases 1--9.
* `zTraj_line_of_mem_V1_union_V4`, `zTraj_line_of_mem_V1_union_V4_or_zero`,
  `zTraj_line_of_mem_V2_union_V3`, `zTraj_line_of_mem_V2_union_V3_or_zero`,
  `zTraj_fst_eq_zero_of_mem_V5_union_V6`, `zTraj_snd_eq_zero_of_mem_V7_union_V8`: Cartesian line
  equations in the $z_1 z_2$-plane across all nine cases.
* `onLineSegment`, `zTraj_junctions_of_mem_I`--`zTraj_junctions_of_mem_VIII`,
  `zTraj_segments_of_mem_I`--`zTraj_segments_of_mem_VIII`,
  `zTraj_trajectory_of_mem_IX`--`zTraj_trajectory_of_mem_XII`,
  `zTraj_segment_of_mem_single_ray`: exact switching/terminal junction points and line-segment
  parameterizations across Regions `I`--`XII`.
* `zTraj_one_one`, `zTraj_one_one_junctions`, `zTraj_one_one_segments`,
  `zTraj_one_one_of_mem_Ioo_zero_two_thirds`, `zTraj_one_one_of_mem_Ico_two_thirds_six`,
  `zTraj_one_one_of_six_le`: worked example $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$ with
  $(r_1, r_2) = (1, 1)$ and sign/dual transitions across $(0, 2/3)$, $[2/3, 6)$, and $[6, \infty)$.

## Source correspondence

* Equation `\eqref{eq:z_P1}`: `zTraj`, `zTraj_eq_diH_diMinimizer`,
  `continuousOn_zTraj`, `zTraj_eq_zero_of_cBar_le`, `zTraj_cBar`, `zTraj_eq_zero_iff`,
  `zTraj_zero_zero`, `zTraj_eq_zero_of_mem_XIII`.
* Table 4 and Table 5:
  `onLineSegment`, `zTraj_junctions_of_mem_I`--`zTraj_junctions_of_mem_VIII`,
  `zTraj_segments_of_mem_I`--`zTraj_segments_of_mem_VIII`,
  `zTraj_trajectory_of_mem_IX`--`zTraj_trajectory_of_mem_XII`,
  `zTraj_segment_of_mem_single_ray`.
* Table 6: `zTraj_eq_of_mem_VSet`,
  `zTraj_eq_of_mem_V1`--`zTraj_eq_of_mem_V9`.
* Table 7: `zTraj_line_of_mem_V1_union_V4`,
  `zTraj_line_of_mem_V1_union_V4_or_zero`, `zTraj_line_of_mem_V2_union_V3`,
  `zTraj_line_of_mem_V2_union_V3_or_zero`, `zTraj_fst_eq_zero_of_mem_V5_union_V6`,
  `zTraj_snd_eq_zero_of_mem_V7_union_V8`.
* Worked Region I trajectory (`PDP_DI.tex`, Section 3.2): `r1_r2_one_one`, `zTraj_one_one`,
  `zTraj_one_one_junctions`, `zTraj_one_one_segments`,
  `zTraj_one_one_of_mem_Ioo_zero_two_thirds`, `zTraj_one_one_of_mem_Ico_two_thirds_six`,
  `zTraj_one_one_of_six_le`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2606_06756

/-! ### 1. Constraint residual trajectory `zTraj` and global properties -/

/-- Constraint residual trajectory $z : \mathbb{R} \to \mathbb{R}^2$ mapping $0 \mapsto (r_1, r_2)$
and $c \mapsto (h_1(u_c), h_2(u_c))$ for $c \ne 0$. -/
noncomputable def zTraj (r₁ r₂ c : ℝ) : ℝ × ℝ :=
  if c = 0 then (r₁, r₂) else diH r₁ r₂ (diMinimizer r₁ r₂ c)

/-- Definitional formula for `zTraj`. -/
theorem zTraj_def (r₁ r₂ c : ℝ) :
    zTraj r₁ r₂ c = if c = 0 then (r₁, r₂) else diH r₁ r₂ (diMinimizer r₁ r₂ c) := by rfl

@[simp]
theorem zTraj_zero (r₁ r₂ : ℝ) : zTraj r₁ r₂ 0 = (r₁, r₂) := by simp [zTraj]

/-- For every nonzero parameter $c \ne 0$, `zTraj r₁ r₂ c` evaluates `diH` at `diMinimizer`. -/
theorem zTraj_of_ne_zero (r₁ r₂ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    zTraj r₁ r₂ c = diH r₁ r₂ (diMinimizer r₁ r₂ c) := by simp [zTraj, hc]

/-- For every positive penalty parameter $c > 0$, `zTraj r₁ r₂ c` equals
`diH r₁ r₂ (diMinimizer r₁ r₂ c)`. -/
theorem zTraj_of_pos (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    zTraj r₁ r₂ c = diH r₁ r₂ (diMinimizer r₁ r₂ c) :=
  zTraj_of_ne_zero r₁ r₂ hc.ne'

/-- On $[0, \infty)$, `zTraj r₁ r₂ c` agrees everywhere with `diH r₁ r₂ (diMinimizer r₁ r₂ c)`
because `diMinimizer r₁ r₂ 0 = 0` and `diH r₁ r₂ 0 = (r₁, r₂)`. -/
theorem zTraj_eq_diH_diMinimizer (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    zTraj r₁ r₂ c = diH r₁ r₂ (diMinimizer r₁ r₂ c) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [diH_def, diH1_def, diH2_def, diLambda1_eq_inner_gammaL2, diLambda2_eq_inner_oneL2]
  · exact zTraj_of_pos r₁ r₂ hcpos

/-- The constraint trajectory `c ↦ zTraj r₁ r₂ c` is continuous on $[0, \infty)$. -/
theorem continuousOn_zTraj (r₁ r₂ : ℝ) : ContinuousOn (zTraj r₁ r₂) (Set.Ici 0) :=
  (continuousOn_diH_diMinimizer r₁ r₂).congr fun _ hc ↦ zTraj_eq_diH_diMinimizer r₁ r₂ hc

/-- Terminal feasibility: for every penalty parameter $c \ge \bar{c}(r_1, r_2)$, the constraint
trajectory vanishes (`zTraj r₁ r₂ c = (0, 0)`). -/
theorem zTraj_eq_zero_of_cBar_le (r₁ r₂ : ℝ) {c : ℝ} (hc : cBar r₁ r₂ ≤ c) :
    zTraj r₁ r₂ c = (0, 0) := by
  have hc0 : 0 ≤ c := (cBar_nonneg r₁ r₂).trans hc
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · obtain ⟨rfl, rfl⟩ := (cBar_eq_zero_iff r₁ r₂).mp (le_antisymm hc (cBar_nonneg r₁ r₂))
    exact zTraj_zero 0 0
  · have hv : (r₁, r₂, c) ∈ VSet 8 := by
      rw [VSet_eight, mem_V9_iff_cBar]
      exact ⟨hcpos, hc⟩
    rw [zTraj_of_pos r₁ r₂ hcpos, (diMinimizer_eq_of_mem_VSet hv).2.2.1, caseZTraj_eight]

/-- At the least exact penalty parameter $\bar{c}(r_1, r_2)$, the constraint trajectory reaches
the origin $(0, 0)$. -/
theorem zTraj_cBar (r₁ r₂ : ℝ) : zTraj r₁ r₂ (cBar r₁ r₂) = (0, 0) :=
  zTraj_eq_zero_of_cBar_le r₁ r₂ le_rfl

/-- Exact feasibility characterization along `zTraj`: for $c \ge 0$, `zTraj r₁ r₂ c = (0, 0)` holds
if and only if $c \ge \bar{c}(r_1, r_2)$. -/
theorem zTraj_eq_zero_iff (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    zTraj r₁ r₂ c = (0, 0) ↔ cBar r₁ r₂ ≤ c := by
  constructor
  · intro hz
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · rw [zTraj_zero, Prod.mk.injEq] at hz
      rw [(cBar_eq_zero_iff r₁ r₂).mpr hz]
    · rw [zTraj_of_pos r₁ r₂ hcpos, diH_def, Prod.mk.injEq] at hz
      have hs :
          (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)),
            signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) = caseSign 8 := by
        simp [caseSign_eight, hz.1, hz.2]
      have hv := (caseSign_eq_imp_control_vset_dual hcpos hs).2.1
      rw [VSet_eight, mem_V9_iff_cBar] at hv
      exact hv.2
  · exact zTraj_eq_zero_of_cBar_le r₁ r₂

/-- When $(r_1, r_2) = (0, 0)$, the constraint trajectory stays at the origin $(0, 0)$ for all
$c \ge 0$. -/
theorem zTraj_zero_zero {c : ℝ} (hc : 0 ≤ c) : zTraj 0 0 c = (0, 0) :=
  zTraj_eq_zero_of_cBar_le 0 0 (by rw [cBar_zero_zero]; exact hc)

/-- In Region `XIII` ($(r_1, r_2) = (0, 0)$), `zTraj r₁ r₂ c = (0, 0)` for all $c \ge 0$. -/
theorem zTraj_eq_zero_of_mem_XIII {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .XIII) (hc : 0 ≤ c) :
    zTraj r₁ r₂ c = (0, 0) := by
  rw [mem_regionSet_iff] at h
  rw [h.1, h.2]
  exact zTraj_zero_zero hc

/-! ### 2. Parametric expressions across Cases 1--9 -/

/-- Whenever $(r_1, r_2, c) \in V^{i+1}$, `zTraj r₁ r₂ c` coincides with the closed-form residual
formula `caseZTraj i r₁ r₂ c`. -/
theorem zTraj_eq_of_mem_VSet {i : Fin 9} {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ VSet i) :
    zTraj r₁ r₂ c = caseZTraj i r₁ r₂ c := by
  rw [zTraj_of_pos r₁ r₂ (VSet_subset_pos hv), (diMinimizer_eq_of_mem_VSet hv).2.2.1]

/-- Closed-form parametric expression for `zTraj` in Case 1 (`(r₁, r₂, c) ∈ V1`). -/
theorem zTraj_eq_of_mem_V1 {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V1) :
    zTraj r₁ r₂ c = (-(5 / 6 : ℝ) * c + r₁, -(3 / 2 : ℝ) * c + r₂) := by
  rw [← VSet_zero] at hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_zero]

/-- Closed-form parametric expression for `zTraj` in Case 2 (`(r₁, r₂, c) ∈ V2`). -/
theorem zTraj_eq_of_mem_V2 {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V2) :
    zTraj r₁ r₂ c = ((1 / 6 : ℝ) * c + r₁, (1 / 2 : ℝ) * c + r₂) := by
  rw [← VSet_one] at hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_one]

/-- Closed-form parametric expression for `zTraj` in Case 3 (`(r₁, r₂, c) ∈ V3`). -/
theorem zTraj_eq_of_mem_V3 {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V3) :
    zTraj r₁ r₂ c = (-(1 / 6 : ℝ) * c + r₁, -(1 / 2 : ℝ) * c + r₂) := by
  rw [← VSet_two] at hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_two]

/-- Closed-form parametric expression for `zTraj` in Case 4 (`(r₁, r₂, c) ∈ V4`). -/
theorem zTraj_eq_of_mem_V4 {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V4) :
    zTraj r₁ r₂ c = ((5 / 6 : ℝ) * c + r₁, (3 / 2 : ℝ) * c + r₂) := by
  rw [← VSet_three] at hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_three]

/-- Closed-form parametric expression for `zTraj` in Case 5 (`(r₁, r₂, c) ∈ V5`). -/
theorem zTraj_eq_of_mem_V5 {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V5) :
    zTraj r₁ r₂ c = (0, -(1 / 4 : ℝ) * c - (3 / 2 : ℝ) * r₁ + r₂) := by
  rw [← VSet_four] at hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_four]

/-- Closed-form parametric expression for `zTraj` in Case 6 (`(r₁, r₂, c) ∈ V6`). -/
theorem zTraj_eq_of_mem_V6 {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V6) :
    zTraj r₁ r₂ c = (0, (1 / 4 : ℝ) * c - (3 / 2 : ℝ) * r₁ + r₂) := by
  rw [← VSet_five] at hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_five]

/-- Closed-form parametric expression for `zTraj` in Case 7 (`(r₁, r₂, c) ∈ V7`). -/
theorem zTraj_eq_of_mem_V7 {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V7) :
    zTraj r₁ r₂ c = (-(1 / 12 : ℝ) * c + r₁ - (1 / 2 : ℝ) * r₂, 0) := by
  rw [← VSet_six] at hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_six]

/-- Closed-form parametric expression for `zTraj` in Case 8 (`(r₁, r₂, c) ∈ V8`). -/
theorem zTraj_eq_of_mem_V8 {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V8) :
    zTraj r₁ r₂ c = ((1 / 12 : ℝ) * c + r₁ - (1 / 2 : ℝ) * r₂, 0) := by
  rw [← VSet_seven] at hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_seven]

/-- Closed-form parametric expression for `zTraj` in Case 9 (`(r₁, r₂, c) ∈ V9`). -/
theorem zTraj_eq_of_mem_V9 {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V9) :
    zTraj r₁ r₂ c = (0, 0) := by
  rw [← VSet_eight] at hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_eight]

/-! ### 3. Cartesian line equations in the $z_1 z_2$-plane -/

/-- In Cases 1 and 4 (`(r₁, r₂, c) ∈ V1 ∪ V4`), $(z_1, z_2) = z(c)$ lies on the line
$z_2 = \frac{9}{5} z_1 - \frac{9}{5} r_1 + r_2$. -/
theorem zTraj_line_of_mem_V1_union_V4 {r₁ r₂ c : ℝ} (h : (r₁, r₂, c) ∈ V1 ∪ V4) :
    (zTraj r₁ r₂ c).2 = (9 / 5 : ℝ) * (zTraj r₁ r₂ c).1 - (9 / 5 : ℝ) * r₁ + r₂ := by
  rcases h with hv | hv
  · rw [zTraj_eq_of_mem_V1 hv]; ring
  · rw [zTraj_eq_of_mem_V4 hv]; ring

/-- Including $c = 0$, every point in `V1 ∪ V4` or at $c = 0$ satisfies
$z_2 = \frac{9}{5} z_1 - \frac{9}{5} r_1 + r_2$. -/
theorem zTraj_line_of_mem_V1_union_V4_or_zero {r₁ r₂ c : ℝ}
    (h : (r₁, r₂, c) ∈ V1 ∪ V4 ∨ c = 0) :
    (zTraj r₁ r₂ c).2 = (9 / 5 : ℝ) * (zTraj r₁ r₂ c).1 - (9 / 5 : ℝ) * r₁ + r₂ := by
  rcases h with h | rfl
  · exact zTraj_line_of_mem_V1_union_V4 h
  · rw [zTraj_zero]; ring

/-- In Cases 2 and 3 (`(r₁, r₂, c) ∈ V2 ∪ V3`), $(z_1, z_2) = z(c)$ lies on the line
$z_2 = 3 z_1 - 3 r_1 + r_2$. -/
theorem zTraj_line_of_mem_V2_union_V3 {r₁ r₂ c : ℝ} (h : (r₁, r₂, c) ∈ V2 ∪ V3) :
    (zTraj r₁ r₂ c).2 = 3 * (zTraj r₁ r₂ c).1 - 3 * r₁ + r₂ := by
  rcases h with hv | hv
  · rw [zTraj_eq_of_mem_V2 hv]; ring
  · rw [zTraj_eq_of_mem_V3 hv]; ring

/-- Including $c = 0$, every point in `V2 ∪ V3` or at $c = 0$ satisfies
$z_2 = 3 z_1 - 3 r_1 + r_2$. -/
theorem zTraj_line_of_mem_V2_union_V3_or_zero {r₁ r₂ c : ℝ}
    (h : (r₁, r₂, c) ∈ V2 ∪ V3 ∨ c = 0) :
    (zTraj r₁ r₂ c).2 = 3 * (zTraj r₁ r₂ c).1 - 3 * r₁ + r₂ := by
  rcases h with h | rfl
  · exact zTraj_line_of_mem_V2_union_V3 h
  · rw [zTraj_zero]; ring

/-- In Cases 5 and 6 (`(r₁, r₂, c) ∈ V5 ∪ V6`), $(z_1, z_2) = z(c)$ lies on the $z_2$-axis
($z_1 = 0$). -/
theorem zTraj_fst_eq_zero_of_mem_V5_union_V6 {r₁ r₂ c : ℝ} (h : (r₁, r₂, c) ∈ V5 ∪ V6) :
    (zTraj r₁ r₂ c).1 = 0 := by
  rcases h with hv | hv
  · rw [zTraj_eq_of_mem_V5 hv]
  · rw [zTraj_eq_of_mem_V6 hv]

/-- In Cases 7 and 8 (`(r₁, r₂, c) ∈ V7 ∪ V8`), $(z_1, z_2) = z(c)$ lies on the $z_1$-axis
($z_2 = 0$). -/
theorem zTraj_snd_eq_zero_of_mem_V7_union_V8 {r₁ r₂ c : ℝ} (h : (r₁, r₂, c) ∈ V7 ∪ V8) :
    (zTraj r₁ r₂ c).2 = 0 := by
  rcases h with hv | hv
  · rw [zTraj_eq_of_mem_V7 hv]
  · rw [zTraj_eq_of_mem_V8 hv]

/-! ### 4. Key junction points and line-segment parameterizations across Regions `I`--`XII` -/

/-- Predicate asserting that `x ∈ ℝ × ℝ` lies on the closed Euclidean line segment from `p` to
`q`. -/
def onLineSegment (p q x : ℝ × ℝ) : Prop :=
  ∃ θ ∈ Set.Icc (0 : ℝ) 1,
    x = ((1 - θ) * p.1 + θ * q.1, (1 - θ) * p.2 + θ * q.2)

/-- Definitional formula for `onLineSegment`. -/
theorem onLineSegment_def (p q x : ℝ × ℝ) :
    onLineSegment p q x =
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        x = ((1 - θ) * p.1 + θ * q.1, (1 - θ) * p.2 + θ * q.2) := by rfl

@[simp, grind =]
theorem onLineSegment_iff (p q x : ℝ × ℝ) :
    onLineSegment p q x ↔
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        x = ((1 - θ) * p.1 + θ * q.1, (1 - θ) * p.2 + θ * q.2) := by rfl

/-- The starting endpoint `p` belongs to the segment from `p` to `q`. -/
theorem onLineSegment_left (p q : ℝ × ℝ) : onLineSegment p q p :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by ext <;> dsimp <;> ring⟩

/-- The terminal endpoint `q` belongs to the segment from `p` to `q`. -/
theorem onLineSegment_right (p q : ℝ × ℝ) : onLineSegment p q q :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by ext <;> dsimp <;> ring⟩

private lemma fin9_cases {P : Fin 9 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (i : Fin 9) : P i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
    rcases i with ⟨n, hn⟩
    rcases (by omega :
        n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fin.ext_iff] <;> decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma exists_affine_caseZTraj (i : Fin 9) (r₁ r₂ : ℝ) :
    ∃ m₁ k₁ m₂ k₂ : ℝ, ∀ c : ℝ, caseZTraj i r₁ r₂ c = (m₁ * c + k₁, m₂ * c + k₂) := by
  induction i using fin9_cases
  · exact ⟨-(5 / 6), r₁, -(3 / 2), r₂, fun c ↦ by rw [caseZTraj_zero]⟩
  · exact ⟨1 / 6, r₁, 1 / 2, r₂, fun c ↦ by rw [caseZTraj_one]⟩
  · exact ⟨-(1 / 6), r₁, -(1 / 2), r₂, fun c ↦ by rw [caseZTraj_two]⟩
  · exact ⟨5 / 6, r₁, 3 / 2, r₂, fun c ↦ by rw [caseZTraj_three]⟩
  · exact ⟨0, 0, -(1 / 4), -(3 / 2 : ℝ) * r₁ + r₂,
      fun c ↦ by rw [caseZTraj_four]; ext <;> dsimp <;> ring⟩
  · exact ⟨0, 0, 1 / 4, -(3 / 2 : ℝ) * r₁ + r₂,
      fun c ↦ by rw [caseZTraj_five]; ext <;> dsimp <;> ring⟩
  · exact ⟨-(1 / 12), r₁ - (1 / 2 : ℝ) * r₂, 0, 0,
      fun c ↦ by rw [caseZTraj_six]; ext <;> dsimp <;> ring⟩
  · exact ⟨1 / 12, r₁ - (1 / 2 : ℝ) * r₂, 0, 0,
      fun c ↦ by rw [caseZTraj_seven]; ext <;> dsimp <;> ring⟩
  · exact ⟨0, 0, 0, 0, fun c ↦ by rw [caseZTraj_eight]; ext <;> dsimp <;> ring⟩

private lemma eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ c ∈ Set.Ioo a b, f c = g c) :
    ∀ c ∈ Set.Icc a b, f c = g c := by
  intro x hx
  have hne : (𝓝[Set.Ioo a b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ hx)
  have hft : Filter.Tendsto f (𝓝[Set.Ioo a b] x) (𝓝 (f x)) :=
    (hf x hx).mono Set.Ioo_subset_Icc_self
  have hgt : Filter.Tendsto g (𝓝[Set.Ioo a b] x) (𝓝 (g x)) :=
    (hg x hx).mono Set.Ioo_subset_Icc_self
  exact tendsto_nhds_unique hft (hgt.congr' (eventually_nhdsWithin_iff.mpr
    (Filter.Eventually.of_forall fun y hy ↦ (hfg y hy).symm)))

private lemma onLineSegment_zTraj_Icc (i : Fin 9) {r₁ r₂ a b : ℝ} {p q : ℝ × ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hopen : ∀ c, a < c → c < b → (r₁, r₂, c) ∈ VSet i)
    (hp : caseZTraj i r₁ r₂ a = p)
    (hq : caseZTraj i r₁ r₂ b = q) :
    ∀ c ∈ Set.Icc a b, onLineSegment p q (zTraj r₁ r₂ c) := by
  obtain ⟨m₁, k₁, m₂, k₂, haff⟩ := exists_affine_caseZTraj i r₁ r₂
  have hcont_g : Continuous (caseZTraj i r₁ r₂) := by
    have heq : caseZTraj i r₁ r₂ = fun c ↦ (m₁ * c + k₁, m₂ * c + k₂) := funext haff
    rw [heq]; fun_prop
  have hcont_f : ContinuousOn (zTraj r₁ r₂) (Set.Icc a b) :=
    (continuousOn_zTraj r₁ r₂).mono fun c hc ↦ ha.trans hc.1
  have heq_Icc : ∀ c ∈ Set.Icc a b, zTraj r₁ r₂ c = caseZTraj i r₁ r₂ c :=
    eqOn_Icc_of_eqOn_Ioo hab hcont_f hcont_g.continuousOn fun c hc ↦
      zTraj_eq_of_mem_VSet (hopen c hc.1 hc.2)
  intro c hc
  rw [onLineSegment_iff, heq_Icc c hc, ← hp, ← hq, haff c, haff a, haff b]
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨(c - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hc.1) hba.le,
    (div_le_one hba).mpr (sub_le_sub_right hc.2 a)⟩, ?_⟩
  have hne : b - a ≠ 0 := hba.ne'
  ext <;> dsimp <;> field_simp [hne] <;> ring

/-- Key starting, switching, and terminal points of `zTraj` when $(r_1, r_2)$ lies in Region `I`. -/
theorem zTraj_junctions_of_mem_I {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .I) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ ((2 / 3 : ℝ) * r₂) = (r₁ - (5 / 9 : ℝ) * r₂, 0) ∧
      zTraj r₁ r₂ (12 * r₁ - 6 * r₂) = (0, 0) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, ?_, by rw [← cBar_eq_of_mem_I h, zTraj_cBar]⟩
  rw [zTraj_eq_of_mem_V7 ((mem_V7_iff_of_mem_I h _).mpr ⟨le_rfl, by linarith⟩), Prod.mk.injEq]
  constructor <;> ring

/-- Two-segment trajectory parameterization of `zTraj` when $(r_1, r_2)$ lies in Region `I`. -/
theorem zTraj_segments_of_mem_I {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .I) :
    (∀ c ∈ Set.Icc 0 ((2 / 3 : ℝ) * r₂),
      onLineSegment (r₁, r₂) (r₁ - (5 / 9 : ℝ) * r₂, 0) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc ((2 / 3 : ℝ) * r₂) (12 * r₁ - 6 * r₂),
      onLineSegment (r₁ - (5 / 9 : ℝ) * r₂, 0) (0, 0) (zTraj r₁ r₂ c)) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  exact ⟨onLineSegment_zTraj_Icc 0 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_I h 0 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_zero, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_zero, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 6 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_I h 6 c).mpr ⟨h1.le, h2⟩)
      (by rw [caseZTraj_six, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_six, Prod.mk.injEq]; constructor <;> ring)⟩

/-- Key starting, switching, and terminal points of `zTraj` when $(r_1, r_2)$ lies in Region `V`. -/
theorem zTraj_junctions_of_mem_V {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .V) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ (-(2 / 3 : ℝ) * r₂) = (r₁ - (5 / 9 : ℝ) * r₂, 0) ∧
      zTraj r₁ r₂ (-12 * r₁ + 6 * r₂) = (0, 0) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, ?_, by rw [← cBar_eq_of_mem_V h, zTraj_cBar]⟩
  rw [zTraj_eq_of_mem_V8 ((mem_V8_iff_of_mem_V h _).mpr ⟨le_rfl, by linarith⟩), Prod.mk.injEq]
  constructor <;> ring

/-- Two-segment trajectory parameterization of `zTraj` when $(r_1, r_2)$ lies in Region `V`. -/
theorem zTraj_segments_of_mem_V {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .V) :
    (∀ c ∈ Set.Icc 0 (-(2 / 3 : ℝ) * r₂),
      onLineSegment (r₁, r₂) (r₁ - (5 / 9 : ℝ) * r₂, 0) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc (-(2 / 3 : ℝ) * r₂) (-12 * r₁ + 6 * r₂),
      onLineSegment (r₁ - (5 / 9 : ℝ) * r₂, 0) (0, 0) (zTraj r₁ r₂ c)) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  exact ⟨onLineSegment_zTraj_Icc 3 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_V h 3 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_three, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_three, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 7 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_V h 7 c).mpr ⟨h1.le, h2⟩)
      (by rw [caseZTraj_seven, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_seven, Prod.mk.injEq]; constructor <;> ring)⟩

/-- Key starting, switching, and terminal points of `zTraj` when $(r_1, r_2)$ lies in Region
`II`. -/
theorem zTraj_junctions_of_mem_II {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .II) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ ((6 / 5 : ℝ) * r₁) = (0, -(9 / 5 : ℝ) * r₁ + r₂) ∧
      zTraj r₁ r₂ (-6 * r₁ + 4 * r₂) = (0, 0) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, ?_, by rw [← cBar_eq_of_mem_II h, zTraj_cBar]⟩
  rw [zTraj_eq_of_mem_V5 ((mem_V5_iff_of_mem_II h _).mpr ⟨le_rfl, by linarith⟩), Prod.mk.injEq]
  constructor <;> ring

/-- Two-segment trajectory parameterization of `zTraj` when $(r_1, r_2)$ lies in Region `II`. -/
theorem zTraj_segments_of_mem_II {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .II) :
    (∀ c ∈ Set.Icc 0 ((6 / 5 : ℝ) * r₁),
      onLineSegment (r₁, r₂) (0, -(9 / 5 : ℝ) * r₁ + r₂) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc ((6 / 5 : ℝ) * r₁) (-6 * r₁ + 4 * r₂),
      onLineSegment (0, -(9 / 5 : ℝ) * r₁ + r₂) (0, 0) (zTraj r₁ r₂ c)) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  exact ⟨onLineSegment_zTraj_Icc 0 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_II h 0 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_zero, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_zero, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 4 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_II h 4 c).mpr ⟨h1.le, h2⟩)
      (by rw [caseZTraj_four, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_four, Prod.mk.injEq]; constructor <;> ring)⟩

/-- Key starting, switching, and terminal points of `zTraj` when $(r_1, r_2)$ lies in Region
`VI`. -/
theorem zTraj_junctions_of_mem_VI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VI) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ (-(6 / 5 : ℝ) * r₁) = (0, -(9 / 5 : ℝ) * r₁ + r₂) ∧
      zTraj r₁ r₂ (6 * r₁ - 4 * r₂) = (0, 0) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, ?_, by rw [← cBar_eq_of_mem_VI h, zTraj_cBar]⟩
  rw [zTraj_eq_of_mem_V6 ((mem_V6_iff_of_mem_VI h _).mpr ⟨le_rfl, by linarith⟩), Prod.mk.injEq]
  constructor <;> ring

/-- Two-segment trajectory parameterization of `zTraj` when $(r_1, r_2)$ lies in Region `VI`. -/
theorem zTraj_segments_of_mem_VI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VI) :
    (∀ c ∈ Set.Icc 0 (-(6 / 5 : ℝ) * r₁),
      onLineSegment (r₁, r₂) (0, -(9 / 5 : ℝ) * r₁ + r₂) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc (-(6 / 5 : ℝ) * r₁) (6 * r₁ - 4 * r₂),
      onLineSegment (0, -(9 / 5 : ℝ) * r₁ + r₂) (0, 0) (zTraj r₁ r₂ c)) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  exact ⟨onLineSegment_zTraj_Icc 3 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_VI h 3 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_three, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_three, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 5 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_VI h 5 c).mpr ⟨h1.le, h2⟩)
      (by rw [caseZTraj_five, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_five, Prod.mk.injEq]; constructor <;> ring)⟩

/-- All five key starting, switching, and terminal points of `zTraj` when $(r_1, r_2)$ lies in
Region `III`. -/
theorem zTraj_junctions_of_mem_III {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .III) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ ((6 / 5 : ℝ) * r₁) = (0, -(9 / 5 : ℝ) * r₁ + r₂) ∧
      zTraj r₁ r₂ (6 * r₁) = (0, -3 * r₁ + r₂) ∧
      zTraj r₁ r₂ (2 * r₂) = (r₁ - (1 / 3 : ℝ) * r₂, 0) ∧
      zTraj r₁ r₂ (-12 * r₁ + 6 * r₂) = (0, 0) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, ?_, ?_, ?_, by rw [← cBar_eq_of_mem_III h, zTraj_cBar]⟩
  · rw [zTraj_eq_of_mem_V5 ((mem_V5_iff_of_mem_III h _).mpr ⟨le_rfl, by linarith⟩), Prod.mk.injEq]
    constructor <;> ring
  · rw [zTraj_eq_of_mem_V5 ((mem_V5_iff_of_mem_III h _).mpr ⟨by linarith, le_rfl⟩), Prod.mk.injEq]
    constructor <;> ring
  · rw [zTraj_eq_of_mem_V8 ((mem_V8_iff_of_mem_III h _).mpr ⟨le_rfl, by linarith⟩), Prod.mk.injEq]
    constructor <;> ring

/-- Four-segment trajectory parameterization of `zTraj` when $(r_1, r_2)$ lies in Region `III`. -/
theorem zTraj_segments_of_mem_III {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .III) :
    (∀ c ∈ Set.Icc 0 ((6 / 5 : ℝ) * r₁),
      onLineSegment (r₁, r₂) (0, -(9 / 5 : ℝ) * r₁ + r₂) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc ((6 / 5 : ℝ) * r₁) (6 * r₁),
      onLineSegment (0, -(9 / 5 : ℝ) * r₁ + r₂) (0, -3 * r₁ + r₂) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc (6 * r₁) (2 * r₂),
      onLineSegment (0, -3 * r₁ + r₂) (r₁ - (1 / 3 : ℝ) * r₂, 0) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc (2 * r₂) (-12 * r₁ + 6 * r₂),
      onLineSegment (r₁ - (1 / 3 : ℝ) * r₂, 0) (0, 0) (zTraj r₁ r₂ c)) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  exact ⟨onLineSegment_zTraj_Icc 0 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_III h 0 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_zero, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_zero, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 4 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_III h 4 c).mpr ⟨h1.le, h2.le⟩)
      (by rw [caseZTraj_four, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_four, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 2 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_III h 2 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_two, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_two, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 7 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_III h 7 c).mpr ⟨h1.le, h2⟩)
      (by rw [caseZTraj_seven, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_seven, Prod.mk.injEq]; constructor <;> ring)⟩

/-- All five key starting, switching, and terminal points of `zTraj` when $(r_1, r_2)$ lies in
Region `VII`. -/
theorem zTraj_junctions_of_mem_VII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VII) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ (-(6 / 5 : ℝ) * r₁) = (0, -(9 / 5 : ℝ) * r₁ + r₂) ∧
      zTraj r₁ r₂ (-6 * r₁) = (0, -3 * r₁ + r₂) ∧
      zTraj r₁ r₂ (-2 * r₂) = (r₁ - (1 / 3 : ℝ) * r₂, 0) ∧
      zTraj r₁ r₂ (12 * r₁ - 6 * r₂) = (0, 0) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, ?_, ?_, ?_, by rw [← cBar_eq_of_mem_VII h, zTraj_cBar]⟩
  · rw [zTraj_eq_of_mem_V6 ((mem_V6_iff_of_mem_VII h _).mpr ⟨le_rfl, by linarith⟩), Prod.mk.injEq]
    constructor <;> ring
  · rw [zTraj_eq_of_mem_V6 ((mem_V6_iff_of_mem_VII h _).mpr ⟨by linarith, le_rfl⟩), Prod.mk.injEq]
    constructor <;> ring
  · rw [zTraj_eq_of_mem_V7 ((mem_V7_iff_of_mem_VII h _).mpr ⟨le_rfl, by linarith⟩), Prod.mk.injEq]
    constructor <;> ring

/-- Four-segment trajectory parameterization of `zTraj` when $(r_1, r_2)$ lies in Region `VII`. -/
theorem zTraj_segments_of_mem_VII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VII) :
    (∀ c ∈ Set.Icc 0 (-(6 / 5 : ℝ) * r₁),
      onLineSegment (r₁, r₂) (0, -(9 / 5 : ℝ) * r₁ + r₂) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc (-(6 / 5 : ℝ) * r₁) (-6 * r₁),
      onLineSegment (0, -(9 / 5 : ℝ) * r₁ + r₂) (0, -3 * r₁ + r₂) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc (-6 * r₁) (-2 * r₂),
      onLineSegment (0, -3 * r₁ + r₂) (r₁ - (1 / 3 : ℝ) * r₂, 0) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc (-2 * r₂) (12 * r₁ - 6 * r₂),
      onLineSegment (r₁ - (1 / 3 : ℝ) * r₂, 0) (0, 0) (zTraj r₁ r₂ c)) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  exact ⟨onLineSegment_zTraj_Icc 3 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_VII h 3 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_three, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_three, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 5 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_VII h 5 c).mpr ⟨h1.le, h2.le⟩)
      (by rw [caseZTraj_five, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_five, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 1 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_VII h 1 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_one, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_one, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 6 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_VII h 6 c).mpr ⟨h1.le, h2⟩)
      (by rw [caseZTraj_six, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_six, Prod.mk.injEq]; constructor <;> ring)⟩

/-- Key starting, switching, and terminal points of `zTraj` when $(r_1, r_2)$ lies in Region
`IV`. -/
theorem zTraj_junctions_of_mem_IV {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IV) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ (2 * r₂) = (r₁ - (1 / 3 : ℝ) * r₂, 0) ∧
      zTraj r₁ r₂ (-12 * r₁ + 6 * r₂) = (0, 0) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, ?_, by rw [← cBar_eq_of_mem_IV h, zTraj_cBar]⟩
  rw [zTraj_eq_of_mem_V8 ((mem_V8_iff_of_mem_IV h _).mpr ⟨le_rfl, by linarith⟩), Prod.mk.injEq]
  constructor <;> ring

/-- Two-segment trajectory parameterization of `zTraj` when $(r_1, r_2)$ lies in Region `IV`. -/
theorem zTraj_segments_of_mem_IV {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IV) :
    (∀ c ∈ Set.Icc 0 (2 * r₂),
      onLineSegment (r₁, r₂) (r₁ - (1 / 3 : ℝ) * r₂, 0) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc (2 * r₂) (-12 * r₁ + 6 * r₂),
      onLineSegment (r₁ - (1 / 3 : ℝ) * r₂, 0) (0, 0) (zTraj r₁ r₂ c)) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  exact ⟨onLineSegment_zTraj_Icc 2 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_IV h 2 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_two, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_two, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 7 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_IV h 7 c).mpr ⟨h1.le, h2⟩)
      (by rw [caseZTraj_seven, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_seven, Prod.mk.injEq]; constructor <;> ring)⟩

/-- Key starting, switching, and terminal points of `zTraj` when $(r_1, r_2)$ lies in Region
`VIII`. -/
theorem zTraj_junctions_of_mem_VIII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VIII) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ (-2 * r₂) = (r₁ - (1 / 3 : ℝ) * r₂, 0) ∧
      zTraj r₁ r₂ (12 * r₁ - 6 * r₂) = (0, 0) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, ?_, by rw [← cBar_eq_of_mem_VIII h, zTraj_cBar]⟩
  rw [zTraj_eq_of_mem_V7 ((mem_V7_iff_of_mem_VIII h _).mpr ⟨le_rfl, by linarith⟩), Prod.mk.injEq]
  constructor <;> ring

/-- Two-segment trajectory parameterization of `zTraj` when $(r_1, r_2)$ lies in Region `VIII`. -/
theorem zTraj_segments_of_mem_VIII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VIII) :
    (∀ c ∈ Set.Icc 0 (-2 * r₂),
      onLineSegment (r₁, r₂) (r₁ - (1 / 3 : ℝ) * r₂, 0) (zTraj r₁ r₂ c)) ∧
    (∀ c ∈ Set.Icc (-2 * r₂) (12 * r₁ - 6 * r₂),
      onLineSegment (r₁ - (1 / 3 : ℝ) * r₂, 0) (0, 0) (zTraj r₁ r₂ c)) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  exact ⟨onLineSegment_zTraj_Icc 1 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_VIII h 1 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_one, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_one, Prod.mk.injEq]; constructor <;> ring),
    onLineSegment_zTraj_Icc 6 (by linarith) (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_VIII h 6 c).mpr ⟨h1.le, h2⟩)
      (by rw [caseZTraj_six, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_six, Prod.mk.injEq]; constructor <;> ring)⟩

/-- Single-segment trajectory from $(r_1, r_2)$ to $(0, 0)$ on $[0, \frac{6}{5} r_1]$ when
$(r_1, r_2)$ lies in Region `IX`. -/
theorem zTraj_trajectory_of_mem_IX {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IX) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ ((6 / 5 : ℝ) * r₁) = (0, 0) ∧
      ∀ c ∈ Set.Icc 0 ((6 / 5 : ℝ) * r₁), onLineSegment (r₁, r₂) (0, 0) (zTraj r₁ r₂ c) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, by rw [← cBar_eq_of_mem_IX h, zTraj_cBar],
    onLineSegment_zTraj_Icc 0 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_IX h 0 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_zero, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_zero, hr.2, Prod.mk.injEq]; constructor <;> ring)⟩

/-- Single-segment trajectory from $(r_1, r_2)$ to $(0, 0)$ on $[0, -\frac{6}{5} r_1]$ when
$(r_1, r_2)$ lies in Region `X`. -/
theorem zTraj_trajectory_of_mem_X {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .X) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ (-(6 / 5 : ℝ) * r₁) = (0, 0) ∧
      ∀ c ∈ Set.Icc 0 (-(6 / 5 : ℝ) * r₁), onLineSegment (r₁, r₂) (0, 0) (zTraj r₁ r₂ c) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, by rw [← cBar_eq_of_mem_X h, zTraj_cBar],
    onLineSegment_zTraj_Icc 3 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_X h 3 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_three, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_three, hr.2, Prod.mk.injEq]; constructor <;> ring)⟩

/-- Single-segment trajectory from $(r_1, r_2)$ to $(0, 0)$ on $[0, 12 r_1 - 6 r_2]$ when
$(r_1, r_2)$ lies in Region `XI`. -/
theorem zTraj_trajectory_of_mem_XI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XI) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ (12 * r₁ - 6 * r₂) = (0, 0) ∧
      ∀ c ∈ Set.Icc 0 (12 * r₁ - 6 * r₂), onLineSegment (r₁, r₂) (0, 0) (zTraj r₁ r₂ c) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, by rw [← cBar_eq_of_mem_XI h, zTraj_cBar],
    onLineSegment_zTraj_Icc 6 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_XI h 6 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_six, hr.2, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_six, Prod.mk.injEq]; constructor <;> ring)⟩

/-- Single-segment trajectory from $(r_1, r_2)$ to $(0, 0)$ on $[0, -12 r_1 + 6 r_2]$ when
$(r_1, r_2)$ lies in Region `XII`. -/
theorem zTraj_trajectory_of_mem_XII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XII) :
    zTraj r₁ r₂ 0 = (r₁, r₂) ∧
      zTraj r₁ r₂ (-12 * r₁ + 6 * r₂) = (0, 0) ∧
      ∀ c ∈ Set.Icc 0 (-12 * r₁ + 6 * r₂), onLineSegment (r₁, r₂) (0, 0) (zTraj r₁ r₂ c) := by
  have hr := h; simp only [mem_regionSet_iff] at hr
  refine ⟨zTraj_zero r₁ r₂, by rw [← cBar_eq_of_mem_XII h, zTraj_cBar],
    onLineSegment_zTraj_Icc 7 le_rfl (by linarith)
      (fun c h1 h2 ↦ (mem_VSet_iff_of_mem_XII h 7 c).mpr ⟨h1, h2⟩)
      (by rw [caseZTraj_seven, hr.2, Prod.mk.injEq]; constructor <;> ring)
      (by rw [caseZTraj_seven, Prod.mk.injEq]; constructor <;> ring)⟩

/-- Unified single-segment characterization across Regions `IX`, `X`, `XI`, and `XII`: for every
$c \in [0, \bar{c}(r_1, r_2)]$, `zTraj r₁ r₂ c` lies on the segment joining $(r_1, r_2)$ directly
to $(0, 0)$. -/
theorem zTraj_segment_of_mem_single_ray {r₁ r₂ : ℝ}
    (h : (r₁, r₂) ∈ regionSet .IX ∪ regionSet .X ∪ regionSet .XI ∪ regionSet .XII) :
    ∀ c ∈ Set.Icc 0 (cBar r₁ r₂), onLineSegment (r₁, r₂) (0, 0) (zTraj r₁ r₂ c) := by
  rcases h with ((h | h) | h) | h
  · rw [cBar_eq_of_mem_IX h]; exact (zTraj_trajectory_of_mem_IX h).2.2
  · rw [cBar_eq_of_mem_X h]; exact (zTraj_trajectory_of_mem_X h).2.2
  · rw [cBar_eq_of_mem_XI h]; exact (zTraj_trajectory_of_mem_XI h).2.2
  · rw [cBar_eq_of_mem_XII h]; exact (zTraj_trajectory_of_mem_XII h).2.2

/-! ### 5. Worked Region I example: $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$, $(r_1, r_2) = (1, 1)$ -/

private lemma one_one_mem_I : ((1 : ℝ), (1 : ℝ)) ∈ regionSet .I := by
  rw [mem_regionSet_iff]; norm_num

/-- Boundary data $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$ yields $(r_1, r_2) = (1, 1)$ in Region
`I`. -/
theorem r1_r2_one_one :
    (r1 0 0 1, r2 1 0) = ((1 : ℝ), (1 : ℝ)) ∧ ((1 : ℝ), (1 : ℝ)) ∈ regionSet .I := by
  refine ⟨?_, one_one_mem_I⟩
  rw [r1_def, r2_def]
  ext <;> norm_num

/-- Explicit three-piece trajectory formula for `zTraj 1 1 c` across $[0, 2/3)$, $[2/3, 6)$, and
$[6, \infty)$. -/
theorem zTraj_one_one {c : ℝ} (hc : 0 ≤ c) :
    zTraj 1 1 c =
      if c < (2 / 3 : ℝ) then (-(5 / 6 : ℝ) * c + 1, -(3 / 2 : ℝ) * c + 1)
      else if c < 6 then (-(1 / 12 : ℝ) * c + (1 / 2 : ℝ), 0)
      else (0, 0) := by
  split_ifs with h1 h2
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp
    · have hv : ((1 : ℝ), (1 : ℝ), c) ∈ V1 :=
        (mem_V1_iff_of_mem_I one_one_mem_I c).mpr ⟨hcpos, by linarith⟩
      exact zTraj_eq_of_mem_V1 hv
  · have hv : ((1 : ℝ), (1 : ℝ), c) ∈ V7 :=
      (mem_V7_iff_of_mem_I one_one_mem_I c).mpr ⟨by linarith [not_lt.mp h1], by linarith⟩
    rw [zTraj_eq_of_mem_V7 hv, Prod.mk.injEq]
    constructor <;> ring
  · have hv : ((1 : ℝ), (1 : ℝ), c) ∈ V9 :=
      (mem_V9_iff_of_mem_I one_one_mem_I c).mpr (by linarith [not_lt.mp h2])
    exact zTraj_eq_of_mem_V9 hv

/-- Key starting, switching, and terminal points `(1, 1)`, `(4/9, 0)`, and `(0, 0)` along the
worked trajectory `zTraj 1 1`. -/
theorem zTraj_one_one_junctions :
    zTraj 1 1 0 = (1, 1) ∧
      zTraj 1 1 (2 / 3 : ℝ) = ((4 / 9 : ℝ), 0) ∧
      zTraj 1 1 6 = (0, 0) := by
  obtain ⟨hz0, hz1, hz2⟩ := zTraj_junctions_of_mem_I one_one_mem_I
  have h23 : (2 / 3 : ℝ) * 1 = 2 / 3 := by norm_num
  have h49 : (1 : ℝ) - (5 / 9 : ℝ) * 1 = 4 / 9 := by norm_num
  have h6 : (12 : ℝ) * 1 - 6 * 1 = 6 := by norm_num
  rw [h23, h49] at hz1
  rw [h6] at hz2
  exact ⟨hz0, hz1, hz2⟩

/-- Line-segment parameterizations `(1, 1) → (4/9, 0)` on `[0, 2/3]` and `(4/9, 0) → (0, 0)` on
`[2/3, 6]` for `zTraj 1 1`. -/
theorem zTraj_one_one_segments :
    (∀ c ∈ Set.Icc (0 : ℝ) (2 / 3), onLineSegment (1, 1) ((4 / 9 : ℝ), 0) (zTraj 1 1 c)) ∧
    (∀ c ∈ Set.Icc (2 / 3 : ℝ) 6, onLineSegment ((4 / 9 : ℝ), 0) (0, 0) (zTraj 1 1 c)) := by
  obtain ⟨hs1, hs2⟩ := zTraj_segments_of_mem_I one_one_mem_I
  have h23 : (2 / 3 : ℝ) * 1 = 2 / 3 := by norm_num
  have h49 : (1 : ℝ) - (5 / 9 : ℝ) * 1 = 4 / 9 := by norm_num
  have h6 : (12 : ℝ) * 1 - 6 * 1 = 6 := by norm_num
  rw [h23, h49] at hs1
  rw [h23, h49, h6] at hs2
  exact ⟨hs1, hs2⟩

/-- First active regime $c \in (0, 2/3)$ for $(r_1, r_2) = (1, 1)$: both constraint components are
strictly positive (`sign = (1, 1)`) and the dual function follows Case 1 (`caseDual 0`). -/
theorem zTraj_one_one_of_mem_Ioo_zero_two_thirds {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) (2 / 3)) :
    0 < (zTraj 1 1 c).1 ∧ 0 < (zTraj 1 1 c).2 ∧
      (signFun (diH1 1 (diMinimizer 1 1 c)), signFun (diH2 1 (diMinimizer 1 1 c))) = (1, 1) ∧
      diDualFun 1 1 c = caseDual 0 1 1 c := by
  have hv : ((1 : ℝ), (1 : ℝ), c) ∈ VSet 0 :=
    (mem_VSet_iff_of_mem_I one_one_mem_I 0 c).mpr ⟨hc.1, by linarith [hc.2]⟩
  obtain ⟨hs, _, _, hq⟩ := diMinimizer_eq_of_mem_VSet hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_zero]
  rw [caseSign_zero] at hs
  exact ⟨by linarith [hc.2], by linarith [hc.2], hs, hq⟩

/-- Second active regime $c \in [2/3, 6)$ for $(r_1, r_2) = (1, 1)$: the first constraint component
is strictly positive while the second vanishes (`sign = (1, 0)`), and the dual function follows
Case 7 (`caseDual 6`). -/
theorem zTraj_one_one_of_mem_Ico_two_thirds_six {c : ℝ} (hc : c ∈ Set.Ico (2 / 3 : ℝ) 6) :
    0 < (zTraj 1 1 c).1 ∧ (zTraj 1 1 c).2 = 0 ∧
      (signFun (diH1 1 (diMinimizer 1 1 c)), signFun (diH2 1 (diMinimizer 1 1 c))) = (1, 0) ∧
      diDualFun 1 1 c = caseDual 6 1 1 c := by
  have hv : ((1 : ℝ), (1 : ℝ), c) ∈ VSet 6 :=
    (mem_VSet_iff_of_mem_I one_one_mem_I 6 c).mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨hs, _, _, hq⟩ := diMinimizer_eq_of_mem_VSet hv
  rw [zTraj_eq_of_mem_VSet hv, caseZTraj_six]
  rw [caseSign_six] at hs
  exact ⟨by linarith [hc.2], rfl, hs, hq⟩

/-- Terminal regime $c \ge 6$ for $(r_1, r_2) = (1, 1)$: both constraint components vanish
(`zTraj 1 1 c = (0, 0)`, `sign = (0, 0)`) and the dual function attains the optimal value
(`caseDual 8`). -/
theorem zTraj_one_one_of_six_le {c : ℝ} (hc : 6 ≤ c) :
    zTraj 1 1 c = (0, 0) ∧
      (signFun (diH1 1 (diMinimizer 1 1 c)), signFun (diH2 1 (diMinimizer 1 1 c))) = (0, 0) ∧
      diDualFun 1 1 c = caseDual 8 1 1 c := by
  have hv9 : ((1 : ℝ), (1 : ℝ), c) ∈ V9 :=
    (mem_V9_iff_of_mem_I one_one_mem_I c).mpr (by linarith)
  have hv : ((1 : ℝ), (1 : ℝ), c) ∈ VSet 8 := by rwa [VSet_eight]
  obtain ⟨hs, _, _, hq⟩ := diMinimizer_eq_of_mem_VSet hv
  rw [caseSign_eight] at hs
  exact ⟨zTraj_eq_of_mem_V9 hv9, hs, hq⟩

end Papers.arxiv_2606_06756
