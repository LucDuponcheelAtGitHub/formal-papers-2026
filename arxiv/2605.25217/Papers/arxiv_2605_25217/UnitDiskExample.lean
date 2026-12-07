module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, "Backstepping
   Control of First-Order Hyperbolic Equations in Arbitrary Dimensions with Non-Trapping
   Characteristics", arXiv:2605.25217 (v3), https://arxiv.org/abs/2605.25217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25217.Characteristics
public import Papers.arxiv_2605_25217.CharacteristicReduction
public import PaperLib.Analysis.PDE.BacksteppingKernel.Existence
public import PaperLib.Analysis.PDE.BacksteppingKernel.Stabilization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.PDE.BacksteppingKernel.Regularity
import PaperLib.Geometry.SmoothBoundary.C1Normals
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unit Disk Example, Finite-Time Compatibility Modifier, and Theorem 2 Errata

This module formalizes Section 5 ("Example", lines 856–1040) of Belhadjoudja
(`arXiv:2605.25217v3`) together with compiling counterexamples documenting two hypotheses omitted
from Theorem 2 (line 850) and the kernel regularity claim (lines 785–786).

## Main declarations

* `Papers.arxiv_2605_25217.unitDisk2D`, `Papers.arxiv_2605_25217.diagVel2D`,
  `Papers.arxiv_2605_25217.unitDiskNonTrapping2D`: unit disk domain $\Omega = B(0, 1)$,
  constant velocity $a = (1, 1)$, boundary decomposition $\Gamma^+, \Gamma^-, \Gamma^o$,
  closed-form entry/exit/transit times, $T_{\max} = T(0) = \sqrt{2}$, recirculation point
  $\rho(x)$, and upstream curve $C(z)$.
* `Papers.arxiv_2605_25217.unitDiskCharBacksteppingKernel`,
  `Papers.arxiv_2605_25217.unitDiskFeedbackK`,
  `Papers.arxiv_2605_25217.unitDiskFeedbackKernel`: closed-form exponential backstepping kernel
  $k(\bar{\sigma}, \bar{y}; \rho)$ and explicit feedback kernel $\mathcal{K}(z, y)$ for PDE
  Eq. (48).
* `Papers.arxiv_2605_25217.compatModifier`,
  `Papers.arxiv_2605_25217.compatModifier_zero`,
  `Papers.arxiv_2605_25217.compatModifier_eq_zero_of_le`,
  `Papers.arxiv_2605_25217.hasDerivAt_compatModifier`,
  `Papers.arxiv_2605_25217.uniform_finite_time_compat`: finite-time compatibility modifier
  $\varepsilon(z, t)$ solving $\partial_t \varepsilon = -m_1 \mathrm{sign}(\varepsilon)
  |\varepsilon|^{m_2}$ globally on $\mathbb{R}$.
* `Papers.arxiv_2605_25217.unitInterval1D`,
  `Papers.arxiv_2605_25217.compat_erratum_unitInterval`,
  `Papers.arxiv_2605_25217.compat_erratum_unitInterval_classical`,
  `Papers.arxiv_2605_25217.coeff_c1_erratum`: compiling errata counterexamples showing that
  Theorem 2 requires (i) first-order boundary compatibility at $\Gamma^+$ and (ii) $C^1$
  coefficient regularity along characteristics.

## Source correspondence

* `Paper_1.tex` (`arXiv:2605.25217v3`):
  - Section 5 (lines 856–987, Eq. (48)): `unitDisk2D`, `diagVel2D`,
    `unitDiskNonTrapping2D`, `unitDisk_maxTransitTime`, `unitDisk_recirculationPoint`,
    `unitDisk_upstreamCurve`, `unitDisk_backsteppingKernel_exp`, `unitDiskFeedbackKernel_exp`.
  - Section 5 (lines 989–1006): `compatModifier`, `compatModifier_zero`,
    `compatModifier_eq_zero_of_le`, `hasDerivAt_compatModifier`, `uniform_finite_time_compat`.
  - Theorem 2 (line 850) and lines 785–786: `compat_erratum_unitInterval`,
    `compat_erratum_unitInterval_classical`, `coeff_c1_erratum`.

## Formalization Notes

* Missing first-order compatibility at $\Gamma^+$ in Theorem 2 (line 850): on the 1D unit
  interval with $a = 1$, $\lambda = g = f = 0$, and $U = 0$, the smooth initial datum
  $v_o(x) = 1 - x$ satisfies zero-order compatibility $v_o(1) = 0 = U(v_o, 1)$ yet admits no
  characteristic (hence no classical) solution because $v_o'(1) = -1 \neq 0$ propagates a
  gradient discontinuity along $x + t = 1$ (`compat_erratum_unitInterval`).
* Missing $C^1$ regularity along characteristics for $(\lambda, g, f)$ (lines 785–786, 845, 850):
  under mere `ContinuousOn` regularity (Assumption 4), $G(\sigma) = |\sigma - 1/2|$ with $F = 0$
  yields a triangular backstepping kernel that fails to be $C^1$ on $\mathcal{T}$
  (`coeff_c1_erratum`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Real

namespace Papers.arxiv_2605_25217

open BacksteppingKernel

/-! ### 1. Unit Disk Geometry, Velocity, and Boundary Decomposition (Section 5) -/

section UnitDiskGeometry

/-- The open 2D unit disk $\Omega = \{x \in \mathbb{R}^2 : \|x\| < 1\}$ (Section 5, line 860). -/
@[nolint defsWithUnderscore]
def unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 1

/-- Definitional unfolding of `unitDisk2D`. -/
theorem unitDisk2D_def : unitDisk2D = Metric.ball 0 1 := by
  rw [unitDisk2D]

/-- Membership characterization for `unitDisk2D`. -/
@[simp, grind =]
theorem mem_unitDisk2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitDisk2D ↔ ‖x‖ < 1 := by
  rw [unitDisk2D_def, Metric.mem_ball, dist_zero_right]

/-- The constant diagonal velocity field $a(x) = (1, 1)$ on $\mathbb{R}^2$
(Section 5, line 868). -/
@[nolint defsWithUnderscore]
def diagVel2D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1

/-- Definitional unfolding of `diagVel2D`. -/
theorem diagVel2D_def :
    diagVel2D =
      fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1 := by
  funext _
  rw [diagVel2D]

/-- Evaluation formula for `diagVel2D`. -/
@[simp, grind =]
theorem diagVel2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    diagVel2D x = EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1 := by
  rw [diagVel2D_def]

/-- First coordinate of `diagVel2D x` equals `1`. -/
theorem diagVel2D_zero (x : EuclideanSpace ℝ (Fin 2)) : diagVel2D x 0 = 1 := by
  simp [diagVel2D_apply]

/-- Second coordinate of `diagVel2D x` equals `1`. -/
theorem diagVel2D_one (x : EuclideanSpace ℝ (Fin 2)) : diagVel2D x 1 = 1 := by
  simp [diagVel2D_apply]

private lemma norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean norm of the constant velocity field $a = (1, 1)$ is $\sqrt{2}$. -/
theorem norm_diagVel2D (x : EuclideanSpace ℝ (Fin 2)) :
    ‖diagVel2D x‖ = Real.sqrt 2 := by
  have hsq : ‖diagVel2D x‖ ^ 2 = 2 := by
    rw [norm_sq_euclid2, diagVel2D_zero, diagVel2D_one]
    norm_num
  have hnonneg : 0 ≤ ‖diagVel2D x‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnonneg, hsq]

/-- Reciprocal Euclidean norm $|a(x)|^{-1} = \sqrt{2}/2$ for `diagVel2D`. -/
theorem inv_norm_diagVel2D (x : EuclideanSpace ℝ (Fin 2)) :
    (‖diagVel2D x‖)⁻¹ = Real.sqrt 2 / 2 := by
  rw [norm_diagVel2D, inv_eq_one_div, div_eq_div_iff (Real.sqrt_ne_zero'.mpr zero_lt_two)
    (by norm_num)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Frontier characterization for `unitDisk2D`: `x ∈ frontier unitDisk2D ↔ ‖x‖ = 1`. -/
@[simp]
theorem mem_frontier_unitDisk2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ frontier unitDisk2D ↔ ‖x‖ = 1 := by
  rw [unitDisk2D_def, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
    Metric.mem_sphere, dist_zero_right]

/-- Closure characterization for `unitDisk2D`: `x ∈ closure unitDisk2D ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1`. -/
theorem mem_closure_unitDisk2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closure unitDisk2D ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [unitDisk2D_def, closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
    Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hx
    rw [← norm_sq_euclid2]
    nlinarith [norm_nonneg x]
  · intro hx
    rw [← norm_sq_euclid2] at hx
    nlinarith [norm_nonneg x]

/-- Outward unit normal on $\partial \Omega$ for the unit disk: $\nu(x) = x$ (Section 5, line 864).
-/
theorem unitDisk_boundaryOutwardUnitNormal {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier unitDisk2D) :
    TauCeti.PDE.boundaryOutwardUnitNormal unitDisk2D x = x := by
  rw [unitDisk2D_def] at hx ⊢
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] at hx
  simpa using EuclideanDomain.boundaryOutwardUnitNormal_ball_of_pos zero_lt_one hx

private lemma inner_unitDisk_diagVel (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x (diagVel2D x) = x 0 + x 1 := by
  rw [diagVel2D_apply, inner_add_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp

/-- Inflow boundary characterization for the unit disk with $a = (1, 1)$:
$\Gamma^+ = \{(x_1, x_2) \in \partial \Omega : x_1 > -x_2\}$ (Section 5, line 872). -/
theorem mem_inflowBoundary_unitDisk_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ inflowBoundary unitDisk2D diagVel2D ↔ ‖x‖ = 1 ∧ -x 1 < x 0 := by
  rw [mem_inflowBoundary_iff, mem_frontier_unitDisk2D_iff]
  constructor
  · rintro ⟨hx, hpos⟩
    have hxfr : x ∈ frontier unitDisk2D := mem_frontier_unitDisk2D_iff.mpr hx
    rw [unitDisk_boundaryOutwardUnitNormal hxfr, inner_unitDisk_diagVel] at hpos
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, hgt⟩
    have hxfr : x ∈ frontier unitDisk2D := mem_frontier_unitDisk2D_iff.mpr hx
    refine ⟨hx, ?_⟩
    rw [unitDisk_boundaryOutwardUnitNormal hxfr, inner_unitDisk_diagVel]
    linarith

/-- Outflow boundary characterization for the unit disk with $a = (1, 1)$:
$\Gamma^- = \{(x_1, x_2) \in \partial \Omega : x_1 < -x_2\}$ (Section 5, line 873). -/
theorem mem_outflowBoundary_unitDisk_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ outflowBoundary unitDisk2D diagVel2D ↔ ‖x‖ = 1 ∧ x 0 < -x 1 := by
  rw [mem_outflowBoundary_iff, mem_frontier_unitDisk2D_iff]
  constructor
  · rintro ⟨hx, hneg⟩
    have hxfr : x ∈ frontier unitDisk2D := mem_frontier_unitDisk2D_iff.mpr hx
    rw [unitDisk_boundaryOutwardUnitNormal hxfr, inner_unitDisk_diagVel] at hneg
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, hlt⟩
    have hxfr : x ∈ frontier unitDisk2D := mem_frontier_unitDisk2D_iff.mpr hx
    refine ⟨hx, ?_⟩
    rw [unitDisk_boundaryOutwardUnitNormal hxfr, inner_unitDisk_diagVel]
    linarith

/-- Tangential boundary characterization for the unit disk with $a = (1, 1)$:
$\Gamma^o = \{(x_1, x_2) \in \partial \Omega : x_1 = -x_2\}$ (Section 5, line 874). -/
theorem mem_tangentialBoundary_unitDisk_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ tangentialBoundary unitDisk2D diagVel2D ↔ ‖x‖ = 1 ∧ x 0 = -x 1 := by
  rw [mem_tangentialBoundary_iff, mem_frontier_unitDisk2D_iff]
  constructor
  · rintro ⟨hx, heq⟩
    have hxfr : x ∈ frontier unitDisk2D := mem_frontier_unitDisk2D_iff.mpr hx
    rw [unitDisk_boundaryOutwardUnitNormal hxfr, inner_unitDisk_diagVel] at heq
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, heq⟩
    have hxfr : x ∈ frontier unitDisk2D := mem_frontier_unitDisk2D_iff.mpr hx
    refine ⟨hx, ?_⟩
    rw [unitDisk_boundaryOutwardUnitNormal hxfr, inner_unitDisk_diagVel]
    linarith

/-- Explicit characteristic flow $\phi(s; x) = x + (s, s)$ for `diagVel2D`
(Section 5, line 884). -/
theorem unitDisk_charFlow (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    charFlow diagVel2D s x =
      x + s • (EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1) := by
  rw [charFlow_def]
  exact ODE.odeFlow_const _ s x

/-- First coordinate of $\phi(s; x)$ for `diagVel2D` is $x_1 + s$. -/
@[simp]
theorem unitDisk_charFlow_zero (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    charFlow diagVel2D s x 0 = x 0 + s := by
  rw [unitDisk_charFlow]
  simp

/-- Second coordinate of $\phi(s; x)$ for `diagVel2D` is $x_2 + s$. -/
@[simp]
theorem unitDisk_charFlow_one (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    charFlow diagVel2D s x 1 = x 1 + s := by
  rw [unitDisk_charFlow]
  simp

private lemma unitDisk_discriminant_eq (x : EuclideanSpace ℝ (Fin 2)) :
    (x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2) = 2 - (x 0 - x 1) ^ 2 := by
  ring

private lemma unitDisk_discriminant_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D) :
    0 < (x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2) := by
  have hcl : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := mem_closure_unitDisk2D_iff.mp hx.1
  rcases eq_or_lt_of_le hcl with hsq | hlt
  · have hnorm : ‖x‖ = 1 := by
      have h1 : ‖x‖ ^ 2 = 1 := by rw [norm_sq_euclid2, hsq]
      nlinarith [norm_nonneg x]
    have hne : x 0 + x 1 ≠ 0 := by
      intro h0
      exact hx.2 (mem_tangentialBoundary_unitDisk_iff.mpr ⟨hnorm, by linarith⟩)
    have hpos : 0 < (x 0 + x 1) ^ 2 := sq_pos_iff.mpr hne
    linarith
  · have hpos : 0 < 2 * (1 - x 0 ^ 2 - x 1 ^ 2) := by linarith
    linarith [sq_nonneg (x 0 + x 1)]

private lemma unitDisk_hit_norm_iff (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ‖charFlow diagVel2D s x‖ = 1 ↔
      (2 * s + (x 0 + x 1)) ^ 2 = (x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2) := by
  have hnsq : ‖charFlow diagVel2D s x‖ ^ 2 = (x 0 + s) ^ 2 + (x 1 + s) ^ 2 := by
    rw [norm_sq_euclid2, unitDisk_charFlow_zero, unitDisk_charFlow_one]
  constructor
  · intro hn; have h1 : ‖charFlow diagVel2D s x‖ ^ 2 = 1 := by rw [hn]; norm_num
    linarith
  · intro hq; have h1 : ‖charFlow diagVel2D s x‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (charFlow diagVel2D s x)]

private lemma unitDisk_inflow_hit_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D) :
    {s : ℝ | 0 ≤ s ∧ charFlow diagVel2D s x ∈ inflowBoundary unitDisk2D diagVel2D} =
      {(-(x 0 + x 1) + Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))) / 2} := by
  have hcl : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := mem_closure_unitDisk2D_iff.mp hx.1
  have hdisc := unitDisk_discriminant_pos hx
  set r : ℝ := Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc
  have hr_sq : r ^ 2 = (x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2) := Real.sq_sqrt hdisc.le
  have hsum_le_r : x 0 + x 1 ≤ r := by
    rcases le_or_gt (x 0 + x 1) 0 with hle | _
    · exact hle.trans hr_pos.le
    · have hsq : (x 0 + x 1) ^ 2 ≤ r ^ 2 := by linarith
      nlinarith
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_inflowBoundary_unitDisk_iff,
    unitDisk_charFlow_zero, unitDisk_charFlow_one, unitDisk_hit_norm_iff, ← hr_sq]
  constructor
  · rintro ⟨_, hquad, hgt⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with h1 | h2 <;> linarith
  · rintro rfl
    exact ⟨by linarith, by ring, by linarith⟩

private lemma unitDisk_outflow_hit_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D) :
    {s : ℝ | s ≤ 0 ∧ charFlow diagVel2D s x ∈ outflowBoundary unitDisk2D diagVel2D} =
      {(-(x 0 + x 1) - Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))) / 2} := by
  have hcl : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := mem_closure_unitDisk2D_iff.mp hx.1
  have hdisc := unitDisk_discriminant_pos hx
  set r : ℝ := Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc
  have hr_sq : r ^ 2 = (x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2) := Real.sq_sqrt hdisc.le
  have hneg_r_le_sum : -r ≤ x 0 + x 1 := by
    rcases le_or_gt 0 (x 0 + x 1) with _ | _
    · linarith
    · have hsq : (x 0 + x 1) ^ 2 ≤ r ^ 2 := by linarith
      nlinarith
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_outflowBoundary_unitDisk_iff,
    unitDisk_charFlow_zero, unitDisk_charFlow_one, unitDisk_hit_norm_iff, ← hr_sq]
  constructor
  · rintro ⟨_, hquad, hlt⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with h1 | h2 <;> linarith
  · rintro rfl
    exact ⟨by linarith, by ring, by linarith⟩

/-- Closed-form entry time $\tau^+(x)$ on the unit disk (Section 5, line 907). -/
theorem unitDisk_entryTime {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D) :
    entryTime unitDisk2D diagVel2D x =
      (-(x 0 + x 1) + Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))) / 2 := by
  rw [entryTime_def, unitDisk_inflow_hit_eq hx, csInf_singleton]

/-- Closed-form exit time $\tau^-(x)$ on the unit disk (Section 5, line 911). -/
theorem unitDisk_exitTime {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D) :
    exitTime unitDisk2D diagVel2D x =
      (-(x 0 + x 1) - Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))) / 2 := by
  rw [exitTime_def, unitDisk_outflow_hit_eq hx, csSup_singleton]

/-- Closed-form transit time $T(x) = \sqrt{2 - (x_1 - x_2)^2}$ on the unit disk
(Section 5, line 917). -/
theorem unitDisk_transitTime {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D) :
    transitTime unitDisk2D diagVel2D x = Real.sqrt (2 - (x 0 - x 1) ^ 2) := by
  rw [transitTime_def, unitDisk_entryTime hx, unitDisk_exitTime hx, unitDisk_discriminant_eq]
  ring

/-- The 2D unit disk with velocity $a = (1, 1)$ satisfies Assumptions 1, 2, and 4
(`NonTrappingDomain 2`) unconditionally (Section 5, lines 876, 919). -/
@[nolint defsWithUnderscore]
def unitDiskNonTrapping2D : NonTrappingDomain 2 where
  hn := by norm_num
  Ω := unitDisk2D
  a := diagVel2D
  lipschitzConst := 0
  hΩ := EuclideanDomain.isC1ConnectedDomain_ball 0 zero_lt_one
  ha := LipschitzWith.const _
  hNonTrapping := by
    refine ⟨fun x hx ↦ ?_, ⟨Real.sqrt 2, ?_⟩⟩
    · have hin_set := unitDisk_inflow_hit_eq hx
      have hout_set := unitDisk_outflow_hit_eq hx
      have hentry := unitDisk_entryTime hx
      have hexit := unitDisk_exitTime hx
      refine ⟨hin_set ▸ Set.singleton_nonempty _, hout_set ▸ Set.singleton_nonempty _, ?_, ?_, ?_⟩
      · rw [hentry]; exact (hin_set.symm.subset (Set.mem_singleton _)).2
      · rw [hexit]; exact (hout_set.symm.subset (Set.mem_singleton _)).2
      · intro s hs
        rw [hentry, hexit, Set.mem_Ioo] at hs
        have hdisc := unitDisk_discriminant_pos hx
        set r : ℝ := Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))
        have hr_sq : r ^ 2 = (x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2) := Real.sq_sqrt hdisc.le
        have hlt_sq : (2 * s + (x 0 + x 1)) ^ 2 < r ^ 2 := by nlinarith [hs.1, hs.2]
        have hnsq : ‖charFlow diagVel2D s x‖ ^ 2 < 1 := by
          rw [norm_sq_euclid2, unitDisk_charFlow_zero, unitDisk_charFlow_one]; linarith
        rw [mem_unitDisk2D_iff]
        nlinarith [norm_nonneg (charFlow diagVel2D s x)]
    · rintro T ⟨y, hy, rfl⟩
      rw [unitDisk_transitTime hy]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 0 - y 1)])

/-- Domain projection of `unitDiskNonTrapping2D` equals `unitDisk2D`. -/
@[simp]
theorem unitDiskNonTrapping2D_omega : unitDiskNonTrapping2D.Ω = unitDisk2D := by
  rw [unitDiskNonTrapping2D]

/-- Velocity projection of `unitDiskNonTrapping2D` equals `diagVel2D`. -/
@[simp]
theorem unitDiskNonTrapping2D_a : unitDiskNonTrapping2D.a = diagVel2D := by
  rw [unitDiskNonTrapping2D]

/-- Transit time at the origin equals $\sqrt{2}$. -/
theorem unitDisk_transitTime_zero :
    transitTime unitDisk2D diagVel2D 0 = Real.sqrt 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D :=
    mem_closure_sub_tangential_of_mem unitDiskNonTrapping2D (by simp)
  rw [unitDisk_transitTime h0]
  simp

/-- Maximum transit time for the unit disk with $a = (1, 1)$ is $T_{\max} = T(0) = \sqrt{2}$
(Section 5, line 921). -/
theorem unitDisk_maxTransitTime :
    maxTransitTime unitDiskNonTrapping2D = Real.sqrt 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D :=
    mem_closure_sub_tangential_of_mem unitDiskNonTrapping2D (by simp)
  have hle : maxTransitTime unitDiskNonTrapping2D ≤ Real.sqrt 2 := by
    rw [maxTransitTime_def]
    refine csSup_le ⟨Real.sqrt 2, 0, h0, unitDisk_transitTime_zero.symm⟩ ?_
    rintro T ⟨y, hy, rfl⟩
    rw [unitDiskNonTrapping2D_omega, unitDiskNonTrapping2D_a, unitDisk_transitTime hy]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 0 - y 1)])
  have hge : Real.sqrt 2 ≤ maxTransitTime unitDiskNonTrapping2D := by
    rw [← unitDisk_transitTime_zero]
    exact transitTime_le_maxTransitTime unitDiskNonTrapping2D h0
  exact le_antisymm hle hge

/-- First coordinate of the recirculation point $\rho(x)$ on the unit disk (Section 5, line 931).
-/
theorem unitDisk_recirculationPoint_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D) :
    recirculationPoint unitDisk2D diagVel2D x 0 =
      (x 0 - x 1 - Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))) / 2 := by
  rw [recirculationPoint_def, unitDisk_charFlow_zero, unitDisk_exitTime hx]
  ring

/-- Second coordinate of the recirculation point $\rho(x)$ on the unit disk
(Section 5, line 932). -/
theorem unitDisk_recirculationPoint_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D) :
    recirculationPoint unitDisk2D diagVel2D x 1 =
      (x 1 - x 0 - Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))) / 2 := by
  rw [recirculationPoint_def, unitDisk_charFlow_one, unitDisk_exitTime hx]
  ring

/-- Closed-form formula for the recirculation point $\rho(x)$ on the unit disk
(Section 5, lines 928–933). -/
theorem unitDisk_recirculationPoint {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D) :
    recirculationPoint unitDisk2D diagVel2D x =
      ((x 0 - x 1 - Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))) / 2) •
          EuclideanSpace.single (0 : Fin 2) 1 +
        ((x 1 - x 0 - Real.sqrt ((x 0 + x 1) ^ 2 + 2 * (1 - x 0 ^ 2 - x 1 ^ 2))) / 2) •
          EuclideanSpace.single (1 : Fin 2) 1 := by
  ext i
  fin_cases i
  · simpa using unitDisk_recirculationPoint_zero hx
  · simpa using unitDisk_recirculationPoint_one hx

/-- Closed-form formula for the upstream curve $C(z)$ on the unit disk
(Section 5, lines 936–938). -/
theorem unitDisk_upstreamCurve {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D) :
    upstreamCurve unitDisk2D diagVel2D z =
      (fun s : ℝ ↦ z + s •
        (EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1)) ''
        Set.Icc ((-(z 0 + z 1) -
          Real.sqrt ((z 0 + z 1) ^ 2 + 2 * (1 - z 0 ^ 2 - z 1 ^ 2))) / 2) 0 := by
  rw [upstreamCurve_def, unitDisk_exitTime hz]
  ext y
  simp only [Set.mem_image, unitDisk_charFlow]

/-- Simplified exit time $\tau^-(z) = -(z_1 + z_2)$ for inflow points $z \in \Gamma^+$. -/
theorem unitDisk_exitTime_of_mem_inflowBoundary {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ inflowBoundary unitDisk2D diagVel2D) :
    exitTime unitDisk2D diagVel2D z = -(z 0 + z 1) := by
  have hz' : z ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D :=
    ⟨frontier_subset_closure (mem_inflowBoundary_iff.mp hz).1,
      Set.disjoint_left.mp (inflowBoundary_disjoint_tangentialBoundary unitDisk2D diagVel2D) hz⟩
  obtain ⟨hnorm, hgt⟩ := mem_inflowBoundary_unitDisk_iff.mp hz
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by rw [← norm_sq_euclid2, hnorm, one_pow]
  rw [unitDisk_exitTime hz', show 1 - z 0 ^ 2 - z 1 ^ 2 = 0 by linarith, mul_zero, add_zero,
    Real.sqrt_sq (by linarith)]
  ring

/-- Simplified transit time $T(z) = z_1 + z_2$ for inflow points $z \in \Gamma^+$. -/
theorem unitDisk_transitTime_of_mem_inflowBoundary {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ inflowBoundary unitDisk2D diagVel2D) :
    transitTime unitDisk2D diagVel2D z = z 0 + z 1 := by
  have hent := entryTime_eq_zero_of_mem_inflowBoundary unitDiskNonTrapping2D (by simpa using hz)
  simp only [unitDiskNonTrapping2D_omega, unitDiskNonTrapping2D_a] at hent
  rw [transitTime_def, hent, unitDisk_exitTime_of_mem_inflowBoundary hz]
  ring

end UnitDiskGeometry

/-! ### 2. Closed-Form Backstepping Kernel and Feedback Gain for Eq. (48) -/

section UnitDiskBacksteppingKernel

/-- Normalized 1D backstepping kernel $k(\bar{\sigma}, \bar{y}; \rho)$ for the unit disk PDE with
$\lambda = 0$, $f = 0$, and recirculation coefficient $g$ (Section 5, lines 948–953). -/
@[nolint defsWithUnderscore]
def unitDiskCharBacksteppingKernel (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : ℝ :=
  let T := transitTime unitDisk2D diagVel2D ρ
  backsteppingKernel (fun s ↦ T * g (charFlow diagVel2D (T * s) ρ)) 0 p

/-- Definitional unfolding of `unitDiskCharBacksteppingKernel`. -/
theorem unitDiskCharBacksteppingKernel_def (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    unitDiskCharBacksteppingKernel g ρ p =
      let T := transitTime unitDisk2D diagVel2D ρ
      backsteppingKernel (fun s ↦ T * g (charFlow diagVel2D (T * s) ρ)) 0 p := by
  rw [unitDiskCharBacksteppingKernel]

/-- Characteristic-coordinate feedback gain $K(\sigma; \rho) = \frac{1}{T(\rho)} k(1,
\sigma / T(\rho); \rho)$ for $\lambda = 0$, $f = 0$ on `unitDisk2D` (Section 5, lines 945–946). -/
@[nolint defsWithUnderscore]
def unitDiskFeedbackK (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let T := transitTime unitDisk2D diagVel2D ρ
  T⁻¹ * unitDiskCharBacksteppingKernel g ρ (1, σ / T)

/-- Definitional unfolding of `unitDiskFeedbackK`. -/
theorem unitDiskFeedbackK_def (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    unitDiskFeedbackK g σ ρ =
      let T := transitTime unitDisk2D diagVel2D ρ
      T⁻¹ * unitDiskCharBacksteppingKernel g ρ (1, σ / T) := by
  rw [unitDiskFeedbackK]

/-- Physical-space feedback kernel $\mathcal{K}(z, y) = \frac{1}{|a(y)|} K(\sigma(y); \rho(z))$
on `unitDisk2D` (Section 4, Eq. (47), and Section 5, line 941). -/
@[nolint defsWithUnderscore]
def unitDiskFeedbackKernel (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖diagVel2D y‖)⁻¹ *
    unitDiskFeedbackK g (timeToExit unitDisk2D diagVel2D y)
      (recirculationPoint unitDisk2D diagVel2D z)

/-- Definitional unfolding of `unitDiskFeedbackKernel`. -/
theorem unitDiskFeedbackKernel_def (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z y : EuclideanSpace ℝ (Fin 2)) :
    unitDiskFeedbackKernel g z y =
      (‖diagVel2D y‖)⁻¹ *
        unitDiskFeedbackK g (timeToExit unitDisk2D diagVel2D y)
          (recirculationPoint unitDisk2D diagVel2D z) := by
  rw [unitDiskFeedbackKernel]

/-- Explicit $\frac{\sqrt{2}}{2}$ factor for the feedback kernel $\mathcal{K}(z, y)$ on
`unitDisk2D` (Section 5, line 941). -/
theorem unitDiskFeedbackKernel_eq (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z y : EuclideanSpace ℝ (Fin 2)) :
    unitDiskFeedbackKernel g z y =
      (Real.sqrt 2 / 2) *
        unitDiskFeedbackK g (timeToExit unitDisk2D diagVel2D y)
          (recirculationPoint unitDisk2D diagVel2D z) := by
  rw [unitDiskFeedbackKernel_def, inv_norm_diagVel2D]

/-- Arc-length integrand identity along $C(z)$ connecting Eq. (44) and
Eq. (46) (Section 4, lines 831–838). -/
theorem unitDiskFeedbackKernel_arcLength_eq (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ inflowBoundary unitDisk2D diagVel2D) :
    let ρ := recirculationPoint unitDisk2D diagVel2D z
    let T := transitTime unitDisk2D diagVel2D ρ
    (∫ σ in (0 : ℝ)..T, unitDiskFeedbackK g σ ρ * v (charFlow diagVel2D σ ρ)) =
      ∫ σ in (0 : ℝ)..T,
        unitDiskFeedbackKernel g z (charFlow diagVel2D σ ρ) *
          v (charFlow diagVel2D σ ρ) * ‖diagVel2D (charFlow diagVel2D σ ρ)‖ := by
  intro ρ T
  have hz' : z ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D :=
    ⟨frontier_subset_closure (mem_inflowBoundary_iff.mp hz).1,
      Set.disjoint_left.mp (inflowBoundary_disjoint_tangentialBoundary unitDisk2D diagVel2D) hz⟩
  have hρ : ρ ∈ outflowBoundary unitDisk2D diagVel2D :=
    recirculationPoint_mem_outflowBoundary unitDiskNonTrapping2D hz'
  have hρ' : ρ ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D :=
    ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
      Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary unitDisk2D diagVel2D) hρ⟩
  have hT_nn : 0 ≤ T := (transitTime_pos unitDiskNonTrapping2D hρ').le
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [uIcc_of_le hT_nn] at hσ
  have ht := timeToExit_charFlow unitDiskNonTrapping2D (by simpa using hρ) hσ
  simp only [unitDiskNonTrapping2D_omega, unitDiskNonTrapping2D_a] at ht
  rw [unitDiskFeedbackKernel_def, ht, show recirculationPoint unitDisk2D diagVel2D z = ρ from rfl]
  have hnorm_ne : ‖diagVel2D (charFlow diagVel2D σ ρ)‖ ≠ 0 := by
    rw [norm_diagVel2D]; exact Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [hnorm_ne]

/-- Exact rescaled exponential coefficient $\bar{g}(\bar{\sigma}, \rho) =
T(\rho)\, g(\phi(T(\rho)\bar{\sigma}; \rho))$ for $g(x) = \gamma e^{b(x_1 + x_2)}$
(Section 5, lines 956–957). -/
theorem unitDisk_rescaledG_exp (γ b : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) (σb : ℝ) :
    let T := transitTime unitDisk2D diagVel2D ρ
    T * (γ * Real.exp (b * (charFlow diagVel2D (T * σb) ρ 0 +
        charFlow diagVel2D (T * σb) ρ 1))) =
      (γ * T * Real.exp (b * (ρ 0 + ρ 1))) * Real.exp ((2 * b * T) * σb) := by
  intro T
  rw [unitDisk_charFlow_zero, unitDisk_charFlow_one]
  have hexp : Real.exp (b * (ρ 0 + T * σb + (ρ 1 + T * σb))) =
      Real.exp (b * (ρ 0 + ρ 1)) * Real.exp ((2 * b * T) * σb) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Exact closed-form backstepping kernel formula from Section 5 (line 985) via
`BacksteppingKernel.backsteppingKernel_exp_zero`. -/
theorem unitDisk_backsteppingKernel_exp {γ b : ℝ} (hγ : γ ≠ 0)
    {ρ : EuclideanSpace ℝ (Fin 2)} (hρ : ρ ∈ outflowBoundary unitDisk2D diagVel2D)
    {σb yb : ℝ} (hp : (σb, yb) ∈ backsteppingTriangle) :
    let T := transitTime unitDisk2D diagVel2D ρ
    backsteppingKernel
        (fun s ↦ (γ * T * Real.exp (b * (ρ 0 + ρ 1))) * Real.exp ((2 * b * T) * s)) 0 (σb, yb) =
      -(γ * T * Real.exp (b * (ρ 0 + ρ 1))) *
        Real.exp ((2 * b + γ * Real.exp (b * (ρ 0 + ρ 1))) * T * (σb - yb)) := by
  intro T
  have hρ' : ρ ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D :=
    ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
      Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary unitDisk2D diagVel2D) hρ⟩
  have hT_pos : 0 < T := transitTime_pos unitDiskNonTrapping2D hρ'
  have hcoeff_ne : γ * T * Real.exp (b * (ρ 0 + ρ 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hγ hT_pos.ne') (Real.exp_ne_zero _)
  rw [backsteppingKernel_exp_zero hcoeff_ne hp]
  congr 2
  ring

/-- Closed-form formula for `unitDiskCharBacksteppingKernel` with $g(x) = \gamma e^{b(x_1 + x_2)}$
(Section 5, line 985). -/
theorem unitDiskCharBacksteppingKernel_exp {γ b : ℝ} (hγ : γ ≠ 0)
    {ρ : EuclideanSpace ℝ (Fin 2)} (hρ : ρ ∈ outflowBoundary unitDisk2D diagVel2D)
    {σb yb : ℝ} (hp : (σb, yb) ∈ backsteppingTriangle) :
    let T := transitTime unitDisk2D diagVel2D ρ
    unitDiskCharBacksteppingKernel (fun x ↦ γ * Real.exp (b * (x 0 + x 1))) ρ (σb, yb) =
      -(γ * T * Real.exp (b * (ρ 0 + ρ 1))) *
        Real.exp ((2 * b + γ * Real.exp (b * (ρ 0 + ρ 1))) * T * (σb - yb)) := by
  intro T
  rw [unitDiskCharBacksteppingKernel_def]
  dsimp only
  have hfun :
      (fun s : ℝ ↦ T * (γ * Real.exp (b * (charFlow diagVel2D (T * s) ρ 0 +
          charFlow diagVel2D (T * s) ρ 1)))) =
        fun s : ℝ ↦ (γ * T * Real.exp (b * (ρ 0 + ρ 1))) * Real.exp ((2 * b * T) * s) :=
    funext fun s ↦ unitDisk_rescaledG_exp γ b ρ s
  rw [hfun]
  exact unitDisk_backsteppingKernel_exp hγ hρ hp

/-- Smooth $C^1$ regularity on $\mathcal{T}$ of `unitDiskCharBacksteppingKernel` for the smooth
exponential coefficient $g(x) = \gamma e^{b(x_1 + x_2)}$. -/
theorem unitDiskCharBacksteppingKernel_exp_contDiffOn (γ b : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ 1
      (unitDiskCharBacksteppingKernel (fun x ↦ γ * Real.exp (b * (x 0 + x 1))) ρ)
      backsteppingTriangle := by
  let T := transitTime unitDisk2D diagVel2D ρ
  have hfun_g :
      (fun s : ℝ ↦ T * (γ * Real.exp (b * (charFlow diagVel2D (T * s) ρ 0 +
          charFlow diagVel2D (T * s) ρ 1)))) =
        fun s : ℝ ↦ (γ * T * Real.exp (b * (ρ 0 + ρ 1))) * Real.exp ((2 * b * T) * s) :=
    funext fun s ↦ unitDisk_rescaledG_exp γ b ρ s
  have hfun :
      unitDiskCharBacksteppingKernel (fun x ↦ γ * Real.exp (b * (x 0 + x 1))) ρ =
        backsteppingKernel
          (fun s ↦ (γ * T * Real.exp (b * (ρ 0 + ρ 1))) * Real.exp ((2 * b * T) * s)) 0 := by
    ext p
    rw [unitDiskCharBacksteppingKernel_def]
    exact congrArg (fun fn ↦ backsteppingKernel fn 0 p) hfun_g
  rw [hfun]
  have hG : ContDiff ℝ 1
      (fun s : ℝ ↦ (γ * T * Real.exp (b * (ρ 0 + ρ 1))) * Real.exp ((2 * b * T) * s)) :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  exact contDiffOn_backsteppingKernel hG.contDiffOn contDiffOn_const

/-- Explicit closed-form physical feedback kernel $\mathcal{K}(z, y)$ on `unitDisk2D` for
equation Eq. (48) when $z \in \Gamma^+$ and $y \in C(z)$ (Section 5, lines 941–987). -/
theorem unitDiskFeedbackKernel_exp {γ b : ℝ} (hγ : γ ≠ 0)
    {z y : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ inflowBoundary unitDisk2D diagVel2D)
    (hy : y ∈ upstreamCurve unitDisk2D diagVel2D z) :
    let ρ := recirculationPoint unitDisk2D diagVel2D z
    let T := transitTime unitDisk2D diagVel2D ρ
    unitDiskFeedbackKernel (fun x ↦ γ * Real.exp (b * (x 0 + x 1))) z y =
      -(Real.sqrt 2 / 2) * γ * Real.exp (b * (ρ 0 + ρ 1)) *
        Real.exp ((2 * b + γ * Real.exp (b * (ρ 0 + ρ 1))) *
          (T - timeToExit unitDisk2D diagVel2D y)) := by
  intro ρ T
  have hz' : z ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D :=
    ⟨frontier_subset_closure (mem_inflowBoundary_iff.mp hz).1,
      Set.disjoint_left.mp (inflowBoundary_disjoint_tangentialBoundary unitDisk2D diagVel2D) hz⟩
  have hρ : ρ ∈ outflowBoundary unitDisk2D diagVel2D :=
    recirculationPoint_mem_outflowBoundary unitDiskNonTrapping2D hz'
  have hρ' : ρ ∈ closure unitDisk2D \ tangentialBoundary unitDisk2D diagVel2D :=
    ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
      Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary unitDisk2D diagVel2D) hρ⟩
  have hT_pos : 0 < T := transitTime_pos unitDiskNonTrapping2D hρ'
  obtain ⟨s, hs, rfl⟩ := (mem_upstreamCurve_iff.mp hy)
  have hT_z : transitTime unitDisk2D diagVel2D z = T := by
    simpa only [unitDiskNonTrapping2D_omega, unitDiskNonTrapping2D_a] using
      (transitTime_recirculationPoint unitDiskNonTrapping2D (by simpa using hz')).symm
  have hent_z := entryTime_eq_zero_of_mem_inflowBoundary unitDiskNonTrapping2D (by simpa using hz)
  simp only [unitDiskNonTrapping2D_omega, unitDiskNonTrapping2D_a] at hent_z
  have h_exit_z : exitTime unitDisk2D diagVel2D z = -T := by
    rw [← hT_z, transitTime_def, hent_z, zero_sub, neg_neg]
  have hs_flow :
      s ∈ Set.Icc (exitTime unitDisk2D diagVel2D z) (entryTime unitDisk2D diagVel2D z) := by
    rw [hent_z]; exact hs
  have hex_flow := exitTime_charFlow unitDiskNonTrapping2D (by simpa using hz') hs_flow
  simp only [unitDiskNonTrapping2D_omega, unitDiskNonTrapping2D_a] at hex_flow
  have hy_exit : timeToExit unitDisk2D diagVel2D (charFlow diagVel2D s z) = T + s := by
    rw [timeToExit_def, hex_flow, h_exit_z]; ring
  have hy_mem : timeToExit unitDisk2D diagVel2D (charFlow diagVel2D s z) ∈ Set.Icc 0 T := by
    rw [hy_exit]; rw [h_exit_z] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htri : (1, timeToExit unitDisk2D diagVel2D (charFlow diagVel2D s z) / T) ∈
      backsteppingTriangle := by
    rw [mem_backsteppingTriangle]
    exact ⟨div_nonneg hy_mem.1 hT_pos.le, div_le_one_of_le₀ hy_mem.2 hT_pos.le, le_rfl⟩
  rw [unitDiskFeedbackKernel_eq, unitDiskFeedbackK_def]
  dsimp only
  rw [unitDiskCharBacksteppingKernel_exp hγ hρ htri]
  have hmul_sub : T * (1 - timeToExit unitDisk2D diagVel2D (charFlow diagVel2D s z) / T) =
      T - timeToExit unitDisk2D diagVel2D (charFlow diagVel2D s z) := by
    field_simp [hT_pos.ne']
  rw [mul_assoc ((2 * b + γ * Real.exp (b * (ρ 0 + ρ 1)))), hmul_sub,
    show transitTime unitDisk2D diagVel2D (recirculationPoint unitDisk2D diagVel2D z) = T from rfl]
  field_simp [hT_pos.ne']

end UnitDiskBacksteppingKernel

/-! ### 3. Finite-Time Compatibility Modifier $\varepsilon(z, t)$ (Section 5, Lines 989–1006) -/

section CompatibilityModifier

/-- Closed-form finite-time compatibility modifier
$\varepsilon(t) = \mathrm{sign}(\varepsilon_0) \max(0, |\varepsilon_0|^{1 - m_2} - m_1(1 - m_2)t)
^{1 / (1 - m_2)}$ solving $\partial_t \varepsilon = -m_1 \mathrm{sign}(\varepsilon)
|\varepsilon|^{m_2}$ with $\varepsilon(0) = \varepsilon_0$ (Section 5, lines 997–1006). -/
@[nolint defsWithUnderscore]
def compatModifier (m₁ m₂ ε₀ t : ℝ) : ℝ :=
  Real.sign ε₀ * (max 0 (|ε₀| ^ (1 - m₂) - m₁ * (1 - m₂) * t)) ^ (1 / (1 - m₂))

/-- Definitional unfolding of `compatModifier`. -/
theorem compatModifier_def (m₁ m₂ ε₀ t : ℝ) :
    compatModifier m₁ m₂ ε₀ t =
      Real.sign ε₀ * (max 0 (|ε₀| ^ (1 - m₂) - m₁ * (1 - m₂) * t)) ^ (1 / (1 - m₂)) := by
  rw [compatModifier]

/-- Initial condition: `compatModifier m₁ m₂ ε₀ 0 = ε₀` for any `m₂ < 1`. -/
@[simp]
theorem compatModifier_zero {m₁ m₂ ε₀ : ℝ} (hm₂ : m₂ < 1) :
    compatModifier m₁ m₂ ε₀ 0 = ε₀ := by
  rw [compatModifier_def, mul_zero, sub_zero]
  have hpos : 0 < 1 - m₂ := sub_pos.mpr hm₂
  have hnonneg : 0 ≤ |ε₀| ^ (1 - m₂) := Real.rpow_nonneg (abs_nonneg ε₀) _
  rw [max_eq_right hnonneg, ← Real.rpow_mul (abs_nonneg ε₀), mul_one_div_cancel hpos.ne',
    Real.rpow_one]
  rcases lt_trichotomy ε₀ 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

/-- Finite-time vanishing: `compatModifier m₁ m₂ ε₀ t = 0` for all
$t \ge |\varepsilon_0|^{1 - m_2} / (m_1 (1 - m_2))$ when $m_1 > 0$ and $m_2 < 1$. -/
theorem compatModifier_eq_zero_of_le {m₁ m₂ ε₀ t : ℝ} (hm₁ : 0 < m₁) (hm₂ : m₂ < 1)
    (ht : |ε₀| ^ (1 - m₂) / (m₁ * (1 - m₂)) ≤ t) :
    compatModifier m₁ m₂ ε₀ t = 0 := by
  have hden : 0 < m₁ * (1 - m₂) := mul_pos hm₁ (sub_pos.mpr hm₂)
  have hle : |ε₀| ^ (1 - m₂) ≤ m₁ * (1 - m₂) * t := by
    rw [div_le_iff₀ hden] at ht
    linarith
  have hmax : max 0 (|ε₀| ^ (1 - m₂) - m₁ * (1 - m₂) * t) = 0 :=
    max_eq_left (sub_nonpos.mpr hle)
  have hp : 1 / (1 - m₂) ≠ 0 := div_ne_zero one_ne_zero (sub_pos.mpr hm₂).ne'
  rw [compatModifier_def, hmax, Real.zero_rpow hp, mul_zero]

private lemma hasDerivAt_max_zero_rpow {p : ℝ} (hp : 1 < p) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ p) (p * (max 0 u) ^ (p - 1)) u := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ p) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      rw [max_eq_left hx.le, Real.zero_rpow hp_pos.ne']
    rw [max_eq_left hu.le, Real.zero_rpow hp1_pos.ne', mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hp1_pos.ne', mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (p - 1)) 0 :=
      (Real.continuous_rpow_const hp1_pos.le).continuousAt
    have h0 : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow hp1_pos.ne'
    have hev : ∀ᶠ h : ℝ in 𝓝 0, |h ^ (p - 1)| ≤ c := by
      have hm : Metric.ball ((0 : ℝ) ^ (p - 1)) c ∈ 𝓝 ((0 : ℝ) ^ (p - 1)) :=
        Metric.ball_mem_nhds _ hc
      filter_upwards [hcont.eventually hm] with h hh
      rw [h0, dist_zero_right, Real.norm_eq_abs] at hh
      exact hh.le
    filter_upwards [hev] with h hh
    simp only [zero_add, max_self, Real.zero_rpow hp_pos.ne', sub_zero, smul_zero,
      Real.norm_eq_abs]
    rcases le_or_gt h 0 with hle | hpos
    · rw [max_eq_left hle, Real.zero_rpow hp_pos.ne', abs_zero]
      exact mul_nonneg hc.le (abs_nonneg h)
    · rw [max_eq_right hpos.le, abs_of_pos (Real.rpow_pos_of_pos hpos p),
        abs_of_pos hpos]
      have hsplit : h ^ p = h * h ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add hpos, Real.rpow_one]
      have hbd : h ^ (p - 1) ≤ c := (le_abs_self _).trans hh
      rw [hsplit]
      exact (mul_le_mul_of_nonneg_left hbd hpos.le).trans_eq (mul_comm h c)
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ p) =ᶠ[𝓝 u] fun x ↦ x ^ p := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      rw [max_eq_right hx.le]
    rw [max_eq_right hu.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).congr_of_eventuallyEq hev

/-- Global ODE satisfaction: for any $m_1 \in \mathbb{R}$ and $m_2 \in (0, 1)$,
`compatModifier m₁ m₂ ε₀` satisfies $\partial_t \varepsilon = -m_1 \mathrm{sign}(\varepsilon)
|\varepsilon|^{m_2}$ at **every** time $t \in \mathbb{R}$, including the finite hitting time
(Section 5, lines 997–999). -/
theorem hasDerivAt_compatModifier {m₁ m₂ : ℝ} (hm₂ : m₂ ∈ Set.Ioo 0 1)
    (ε₀ t : ℝ) :
    HasDerivAt (compatModifier m₁ m₂ ε₀)
      (-m₁ * Real.sign (compatModifier m₁ m₂ ε₀ t) *
        |compatModifier m₁ m₂ ε₀ t| ^ m₂) t := by
  have hm₂0 : 0 < m₂ := hm₂.1
  have hm₂1 : 0 < 1 - m₂ := sub_pos.mpr hm₂.2
  set p : ℝ := 1 / (1 - m₂)
  have hp : 1 < p := one_lt_one_div hm₂1 (by linarith)
  let u : ℝ → ℝ := fun s ↦ |ε₀| ^ (1 - m₂) - m₁ * (1 - m₂) * s
  have hu : HasDerivAt u (-m₁ * (1 - m₂)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ m₁ * (1 - m₂) * s) (m₁ * (1 - m₂)) t := by
      simpa using (hasDerivAt_id t).const_mul (m₁ * (1 - m₂))
    simpa [u] using (hasDerivAt_const t (|ε₀| ^ (1 - m₂))).fun_sub h1
  have hpow : HasDerivAt (fun s ↦ (max 0 (u s)) ^ p)
      ((p * (max 0 (u t)) ^ (p - 1)) * (-m₁ * (1 - m₂))) t :=
    (hasDerivAt_max_zero_rpow hp (u t)).comp t hu
  have hmod_eq : compatModifier m₁ m₂ ε₀ = fun y ↦ Real.sign ε₀ * (max 0 (u y)) ^ p := by
    ext y
    rw [compatModifier_def]
  have hmod : HasDerivAt (compatModifier m₁ m₂ ε₀)
      (Real.sign ε₀ * ((p * (max 0 (u t)) ^ (p - 1)) * (-m₁ * (1 - m₂)))) t := by
    rw [hmod_eq]
    exact hpow.const_mul (Real.sign ε₀)
  refine hmod.congr_deriv ?_
  have hp_cancel : p * (1 - m₂) = 1 := one_div_mul_cancel hm₂1.ne'
  have hderiv_simp :
      Real.sign ε₀ * ((p * (max 0 (u t)) ^ (p - 1)) * (-m₁ * (1 - m₂))) =
        -m₁ * Real.sign ε₀ * (max 0 (u t)) ^ (p - 1) := by
    calc Real.sign ε₀ * ((p * (max 0 (u t)) ^ (p - 1)) * (-m₁ * (1 - m₂)))
        = -m₁ * Real.sign ε₀ * (p * (1 - m₂)) * (max 0 (u t)) ^ (p - 1) := by ring
      _ = -m₁ * Real.sign ε₀ * (max 0 (u t)) ^ (p - 1) := by rw [hp_cancel, mul_one]
  rw [hderiv_simp]
  by_cases hε : ε₀ = 0
  · subst hε
    simp [compatModifier, Real.zero_rpow hm₂0.ne']
  · rcases le_or_gt (u t) 0 with hut | hut
    · have hmax : max 0 (u t) = 0 := max_eq_left hut
      have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
      have hval : compatModifier m₁ m₂ ε₀ t = 0 := by
        rw [compatModifier_def, show |ε₀| ^ (1 - m₂) - m₁ * (1 - m₂) * t = u t from rfl, hmax,
          Real.zero_rpow (one_div_ne_zero hm₂1.ne'), mul_zero]
      rw [hval, hmax, Real.zero_rpow hp1_pos.ne', Real.sign_zero, abs_zero,
        Real.zero_rpow hm₂0.ne', mul_zero, mul_zero]
    · have hmax : max 0 (u t) = u t := max_eq_right hut.le
      set r : ℝ := (u t) ^ p
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hut p
      have hval : compatModifier m₁ m₂ ε₀ t = Real.sign ε₀ * r := by
        rw [compatModifier_def, show |ε₀| ^ (1 - m₂) - m₁ * (1 - m₂) * t = u t from rfl, hmax]
      rw [hval, hmax]
      have hsign_eq : Real.sign (Real.sign ε₀ * r) = Real.sign ε₀ := by
        rcases lt_or_gt_of_ne hε with hlt | hgt
        · rw [Real.sign_of_neg hlt, Real.sign_of_neg (by nlinarith)]
        · rw [Real.sign_of_pos hgt, Real.sign_of_pos (by nlinarith)]
      have habs_eq : |Real.sign ε₀ * r| = r := by
        rw [abs_mul, abs_of_pos hr_pos]
        rcases lt_or_gt_of_ne hε with hlt | hgt
        · rw [Real.sign_of_neg hlt]; norm_num
        · rw [Real.sign_of_pos hgt]; norm_num
      have hexp_eq : r ^ m₂ = (u t) ^ (p - 1) := by
        dsimp [r]
        rw [← Real.rpow_mul hut.le]
        congr 1
        dsimp [p]
        field_simp [hm₂1.ne']
        ring
      rw [hsign_eq, habs_eq, hexp_eq]

/-- Uniform finite-time vanishing across any bounded initial residual family `|ε₀ z| ≤ M`
(Section 5, lines 1002–1006). -/
theorem uniform_finite_time_compat {α : Type*} {m₁ m₂ M : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : m₂ < 1) {ε₀ : α → ℝ} (hε₀ : ∀ z, |ε₀ z| ≤ M)
    {t : ℝ} (ht : M ^ (1 - m₂) / (m₁ * (1 - m₂)) ≤ t) (z : α) :
    compatModifier m₁ m₂ (ε₀ z) t = 0 := by
  have hm₂1 : 0 < 1 - m₂ := sub_pos.mpr hm₂
  have hden : 0 < m₁ * (1 - m₂) := mul_pos hm₁ hm₂1
  have hrpow : |ε₀ z| ^ (1 - m₂) ≤ M ^ (1 - m₂) :=
    Real.rpow_le_rpow (abs_nonneg _) (hε₀ z) hm₂1.le
  exact compatModifier_eq_zero_of_le hm₁ hm₂ ((div_le_div_of_nonneg_right hrpow hden.le).trans ht)

/-- Compatibility recovery at $t = 0$ and vanishing for $t \ge t_0$ under the modified feedback law
$U_{\mathrm{new}}(v, z, t) = U(v, z) + \varepsilon(z, t)$ (Section 5, lines 992–1006). -/
theorem modifiedFeedback_compatible_and_finiteTime {α : Type*} {m₁ m₂ M : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : m₂ < 1) (U₀ v₀ : α → ℝ)
    (hbd : ∀ z, |-U₀ z + v₀ z| ≤ M) :
    (∀ z, U₀ z + compatModifier m₁ m₂ (-U₀ z + v₀ z) 0 = v₀ z) ∧
      (∀ t ≥ M ^ (1 - m₂) / (m₁ * (1 - m₂)),
        ∀ z, U₀ z + compatModifier m₁ m₂ (-U₀ z + v₀ z) t = U₀ z) := by
  refine ⟨fun z ↦ ?_, fun t ht z ↦ ?_⟩
  · rw [compatModifier_zero hm₂]; ring
  · rw [uniform_finite_time_compat hm₁ hm₂ hbd ht z, add_zero]

end CompatibilityModifier

/-! ### 4. Genuine Errata Counterexamples for Theorem 2 -/

section ErrataCounterexamples

/-- The 1D unit open interval `{x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1}`. -/
@[nolint defsWithUnderscore]
def unitInterval1DOpen : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 0 < x 0 ∧ x 0 < 1}

/-- Definitional unfolding of `unitInterval1DOpen`. -/
theorem unitInterval1DOpen_def :
    unitInterval1DOpen = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} := by
  rw [unitInterval1DOpen]

/-- Membership characterization for `unitInterval1DOpen`. -/
@[simp, grind =]
theorem mem_unitInterval1DOpen_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitInterval1DOpen ↔ 0 < x 0 ∧ x 0 < 1 := by
  rw [unitInterval1DOpen_def]; rfl

/-- Constant unit velocity field $a = 1$ on $\mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
def unitVel1D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single (0 : Fin 1) 1

/-- Definitional unfolding of `unitVel1D`. -/
theorem unitVel1D_def :
    unitVel1D = fun _ ↦ EuclideanSpace.single (0 : Fin 1) 1 := by
  funext _
  rw [unitVel1D]

/-- Evaluation formula for `unitVel1D`. -/
@[simp, grind =]
theorem unitVel1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    unitVel1D x = EuclideanSpace.single (0 : Fin 1) 1 := by
  rw [unitVel1D_def]

private lemma unitInterval1DOpen_eq_ball :
    unitInterval1DOpen = Metric.ball (EuclideanSpace.single (0 : Fin 1) (1 / 2)) (1 / 2) := by
  ext x
  rw [mem_unitInterval1DOpen_iff, Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq,
    Fin.sum_univ_one]
  have hsingle : (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) 0 = 1 / 2 := by simp
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hsingle, abs_lt]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

private lemma mem_closure_unitInterval1DOpen_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ closure unitInterval1DOpen ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  rw [unitInterval1DOpen_eq_ball, closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  have hsingle : (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) 0 = 1 / 2 := by simp
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hsingle, abs_le]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

private lemma unitInterval_charFlow (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    charFlow unitVel1D s x = x + s • EuclideanSpace.single (0 : Fin 1) 1 := by
  rw [charFlow_def]
  exact ODE.odeFlow_const _ s x

private lemma unitInterval_charFlow_zero (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    charFlow unitVel1D s x 0 = x 0 + s := by
  rw [unitInterval_charFlow]
  simp

private lemma mem_inflowBoundary_unitInterval_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ inflowBoundary unitInterval1DOpen unitVel1D ↔
      x = EuclideanSpace.single (0 : Fin 1) 1 := by
  rw [mem_inflowBoundary_iff, unitInterval1DOpen_def,
    EuclideanDomain.frontier_Ioo_oneDim zero_lt_one]
  simp only [mem_insert_iff, mem_singleton_iff, unitVel1D_apply]
  constructor
  · rintro ⟨rfl | rfl, hpos⟩
    · rw [EuclideanDomain.boundaryOutwardUnitNormal_Ioo_oneDim_left zero_lt_one,
        inner_neg_left, EuclideanSpace.inner_single_left] at hpos
      simp at hpos
      norm_num at hpos
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    rw [EuclideanDomain.boundaryOutwardUnitNormal_Ioo_oneDim_right zero_lt_one,
      EuclideanSpace.inner_single_left]
    simp

private lemma mem_outflowBoundary_unitInterval_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ outflowBoundary unitInterval1DOpen unitVel1D ↔
      x = EuclideanSpace.single (0 : Fin 1) 0 := by
  rw [mem_outflowBoundary_iff, unitInterval1DOpen_def,
    EuclideanDomain.frontier_Ioo_oneDim zero_lt_one]
  simp only [mem_insert_iff, mem_singleton_iff, unitVel1D_apply]
  constructor
  · rintro ⟨rfl | rfl, hneg⟩
    · rfl
    · rw [EuclideanDomain.boundaryOutwardUnitNormal_Ioo_oneDim_right zero_lt_one,
        EuclideanSpace.inner_single_left] at hneg
      simp at hneg
      norm_num at hneg
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rw [EuclideanDomain.boundaryOutwardUnitNormal_Ioo_oneDim_left zero_lt_one,
      inner_neg_left, EuclideanSpace.inner_single_left]
    simp

private lemma unitInterval_inflow_hit_eq {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ closure unitInterval1DOpen \ tangentialBoundary unitInterval1DOpen unitVel1D) :
    {s : ℝ | 0 ≤ s ∧ charFlow unitVel1D s x ∈ inflowBoundary unitInterval1DOpen unitVel1D} =
      {1 - x 0} := by
  have hxcl := mem_closure_unitInterval1DOpen_iff.mp hx.1
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_inflowBoundary_unitInterval_iff]
  constructor
  · rintro ⟨_, hflow⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hflow
    have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    rw [unitInterval_charFlow_zero, h1] at h0; linarith
  · rintro rfl
    refine ⟨sub_nonneg.mpr hxcl.2, ?_⟩
    ext i; fin_cases i
    change charFlow unitVel1D (1 - x 0) x 0 = (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
    rw [unitInterval_charFlow_zero]; simp

private lemma unitInterval_outflow_hit_eq {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ closure unitInterval1DOpen \ tangentialBoundary unitInterval1DOpen unitVel1D) :
    {s : ℝ | s ≤ 0 ∧ charFlow unitVel1D s x ∈ outflowBoundary unitInterval1DOpen unitVel1D} =
      {-x 0} := by
  have hxcl := mem_closure_unitInterval1DOpen_iff.mp hx.1
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_outflowBoundary_unitInterval_iff]
  constructor
  · rintro ⟨_, hflow⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hflow
    have h1 : (EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) 0 = 0 := by simp
    rw [unitInterval_charFlow_zero, h1] at h0; linarith
  · rintro rfl
    refine ⟨neg_nonpos.mpr hxcl.1, ?_⟩
    ext i; fin_cases i
    change charFlow unitVel1D (-x 0) x 0 = (EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) 0
    rw [unitInterval_charFlow_zero]; simp

/-- The 1D unit interval `(0, 1)` with unit velocity `a = 1` as a `NonTrappingDomain 1`. -/
@[nolint defsWithUnderscore]
def unitInterval1D : NonTrappingDomain 1 where
  hn := zero_lt_one
  Ω := unitInterval1DOpen
  a := unitVel1D
  lipschitzConst := 0
  hΩ := EuclideanDomain.isC1ConnectedDomain_Ioo_oneDim zero_lt_one
  ha := LipschitzWith.const _
  hNonTrapping := by
    refine ⟨fun x hx ↦ ?_, ⟨1, ?_⟩⟩
    · have hin_set := unitInterval_inflow_hit_eq hx
      have hout_set := unitInterval_outflow_hit_eq hx
      have hentry : entryTime unitInterval1DOpen unitVel1D x = 1 - x 0 := by
        rw [entryTime_def, hin_set, csInf_singleton]
      have hexit : exitTime unitInterval1DOpen unitVel1D x = -x 0 := by
        rw [exitTime_def, hout_set, csSup_singleton]
      refine ⟨hin_set ▸ Set.singleton_nonempty _, hout_set ▸ Set.singleton_nonempty _, ?_, ?_, ?_⟩
      · rw [hentry]
        exact (hin_set.symm.subset (Set.mem_singleton _)).2
      · rw [hexit]
        exact (hout_set.symm.subset (Set.mem_singleton _)).2
      · intro s hs
        rw [hentry, hexit, Set.mem_Ioo] at hs
        rw [mem_unitInterval1DOpen_iff, unitInterval_charFlow_zero]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rintro T ⟨y, hy, rfl⟩
      rw [transitTime_def, entryTime_def, exitTime_def, unitInterval_inflow_hit_eq hy,
        unitInterval_outflow_hit_eq hy, csInf_singleton, csSup_singleton]
      linarith

/-- Domain projection of `unitInterval1D` equals `unitInterval1DOpen`. -/
@[simp]
theorem unitInterval1D_omega : unitInterval1D.Ω = unitInterval1DOpen := by
  rw [unitInterval1D]

/-- Velocity projection of `unitInterval1D` equals `unitVel1D`. -/
@[simp]
theorem unitInterval1D_a : unitInterval1D.a = unitVel1D := by
  rw [unitInterval1D]

private lemma unitInterval_transitTime_eq_one {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ closure unitInterval1DOpen \ tangentialBoundary unitInterval1DOpen unitVel1D) :
    transitTime unitInterval1DOpen unitVel1D x = 1 := by
  rw [transitTime_def, entryTime_def, exitTime_def, unitInterval_inflow_hit_eq hx,
    unitInterval_outflow_hit_eq hx, csInf_singleton, csSup_singleton]
  ring

/-- **Normalized 1D incompatibility witness**: with `(G, F) = (0, 0)` and zero boundary control
`bdry = 0`, the smooth initial datum `w₀(σ) = 1 - σ` satisfies zero-order compatibility
`w₀(1) = 0 = bdry(0)` yet admits **no** normalized hyperbolic solution `IsNormalizedHyperbolicSol`
because first-order compatibility `w₀'(1) = 0` fails (`-1 ≠ 0`). -/
theorem not_exists_normalizedHyperbolicSol_compat_erratum :
    ¬ ∃ v : ℝ → ℝ → ℝ,
      IsNormalizedHyperbolicSol 0 0 (fun σ ↦ 1 - σ) (fun _ ↦ 0) v := by
  rintro ⟨v, hv⟩
  have hk0 : ∀ p, backsteppingKernel (0 : ℝ → ℝ) 0 p = 0 := backsteppingKernel_zero_zero
  have hbdry : (fun _ : ℝ ↦ (0 : ℝ)) =
      backsteppingFeedbackBdry (backsteppingKernel 0 0) v := by
    ext t
    rw [backsteppingFeedbackBdry_apply]
    simp_rw [hk0]
    simp
  rw [hbdry] at hv
  have hv_init : ∀ r : ℝ, r ∈ Icc (-1 / 4 : ℝ) 0 → v (1 / 2 + r) (1 / 2) = -r := by
    intro r hr
    have hσ : (1 / 2 + r : ℝ) ∈ Icc 0 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hsum : (1 / 2 + r : ℝ) + 1 / 2 ≤ 1 := by linarith [hr.2]
    have htr := backsteppingTransform_eq_init_of_add_le_one (G := 0) (F := 0)
      continuousOn_const continuousOn_const hv hσ (by norm_num) hsum
    simp only [backsteppingTransform_apply] at htr
    simp_rw [hk0] at htr
    simp only [zero_mul, intervalIntegral.integral_zero, sub_zero] at htr
    rw [htr, hv.2.2.2.2 _ ⟨by linarith [hr.1], hsum⟩]
    ring
  have hv_zero : ∀ r : ℝ, r ∈ Icc (0 : ℝ) (1 / 4) → v (1 / 2 + r) (1 / 2) = 0 := by
    intro r hr
    have hσ : (1 / 2 + r : ℝ) ∈ Icc 0 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hsum : (1 : ℝ) ≤ (1 / 2 + r) + 1 / 2 := by linarith [hr.1]
    have htr := backsteppingTransform_eq_zero_of_one_le_add (G := 0) (F := 0)
      continuousOn_const continuousOn_const hv hσ (by norm_num) hsum
    simp only [backsteppingTransform_apply] at htr
    simp_rw [hk0] at htr
    simp only [zero_mul, intervalIntegral.integral_zero, sub_zero] at htr
    exact htr
  have hev : (fun r : ℝ ↦ v (1 / 2 + r) (1 / 2)) =ᶠ[𝓝 (0 : ℝ)]
      fun r : ℝ ↦ (|r| - r) / 2 := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
    rcases le_or_gt r 0 with hle | hgt
    · rw [hv_init r ⟨hr.1, hle⟩, abs_of_nonpos hle]; ring
    · rw [hv_zero r ⟨hgt.le, hr.2⟩, abs_of_pos hgt]; ring
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := isOpen_Ioo.prod isOpen_Ioi
  have hmem : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hdiff_v : DifferentiableAt ℝ (Function.uncurry v) ((1 / 2 : ℝ), (1 / 2 : ℝ)) :=
    (hv.2.1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt one_ne_zero
  have hdiff_v' : DifferentiableAt ℝ (Function.uncurry v)
      ((1 / 2 : ℝ) + 0, (1 / 2 : ℝ)) := by
    simpa using hdiff_v
  have hline : DifferentiableAt ℝ (fun r : ℝ ↦ ((1 / 2 : ℝ) + r, (1 / 2 : ℝ))) 0 :=
    ((differentiableAt_const _).add differentiableAt_id).prodMk (differentiableAt_const _)
  have hdiff_r : DifferentiableAt ℝ (fun r : ℝ ↦ v (1 / 2 + r) (1 / 2)) 0 := by
    simpa [Function.comp_def] using hdiff_v'.comp 0 hline
  have hdiff_kink : DifferentiableAt ℝ (fun r : ℝ ↦ (|r| - r) / 2) 0 :=
    hdiff_r.congr_of_eventuallyEq hev.symm
  have habs : DifferentiableAt ℝ abs (0 : ℝ) := by
    have heq : abs = fun r : ℝ ↦ 2 * ((|r| - r) / 2) + r := by ext r; ring
    rw [heq]
    exact (hdiff_kink.const_mul 2).add differentiableAt_id
  exact not_differentiableAt_abs_zero habs

/-- The initial datum $v_o(x) = 1 - x_1$ on `unitInterval1D` satisfies
`InitialDataRegularAlongCharacteristics`. -/
theorem compat_erratum_unitInterval_init_regular :
    InitialDataRegularAlongCharacteristics unitInterval1D (fun x ↦ 1 - x 0) := by
  rw [initialDataRegularAlongCharacteristics_def]
  intro ρ _
  have hcont : Continuous (fun σ : ℝ ↦ (1 : ℝ) - charFlow unitInterval1D.a σ ρ 0) := by
    simp only [unitInterval1D_a, unitInterval_charFlow_zero]; fun_prop
  have hcd : ContDiff ℝ 1 (fun σ : ℝ ↦ (1 : ℝ) - charFlow unitInterval1D.a σ ρ 0) := by
    simp only [unitInterval1D_a, unitInterval_charFlow_zero]
    exact contDiff_const.sub (contDiff_const.add contDiff_id)
  exact ⟨hcont.continuousOn, hcd.contDiffOn⟩

/-- The initial datum $v_o(x) = 1 - x_1$ satisfies zero-order compatibility
$v_o(z) = 0 = U(v_o, z)$ on $\Gamma^+$ of `unitInterval1D`. -/
theorem compat_erratum_unitInterval_zero_order_compat :
    ∀ z ∈ inflowBoundary unitInterval1D.Ω unitInterval1D.a, (1 : ℝ) - z 0 = 0 := by
  intro z hz
  rw [unitInterval1D_omega, unitInterval1D_a, mem_inflowBoundary_unitInterval_iff] at hz
  rw [hz]; simp

/-- **Theorem 2 Erratum 1 (characteristic solutions)**: on `unitInterval1D` with
$\lambda = g = f = 0$ and backstepping control $U = 0$ (all standing Assumptions 1–5 hold), the
smooth initial datum $v_o(x) = 1 - x_1$ satisfying zero-order compatibility on $\Gamma^+$ admits
**no** characteristic solution (`IsCharacteristicSolution`), demonstrating the missing first-order
compatibility condition at $\Gamma^+$ in Theorem 2 (line 850). -/
theorem compat_erratum_unitInterval :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ,
      IsCharacteristicSolution unitInterval1D (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (fun x ↦ 1 - x 0) v := by
  rintro ⟨v, hv⟩
  obtain ⟨u, _, hu_sys⟩ := hv.exists_charState
  let ρ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 0
  have hρ₀ : ρ₀ ∈ outflowBoundary unitInterval1D.Ω unitInterval1D.a := by
    rw [unitInterval1D_omega, unitInterval1D_a, mem_outflowBoundary_unitInterval_iff]
  have hρ₀' :
      ρ₀ ∈ closure unitInterval1DOpen \ tangentialBoundary unitInterval1DOpen unitVel1D := by
    have hρ₀_out : ρ₀ ∈ outflowBoundary unitInterval1DOpen unitVel1D := by
      simpa only [unitInterval1D_omega, unitInterval1D_a] using hρ₀
    exact ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ₀_out).1,
      Set.disjoint_left.mp
        (outflowBoundary_disjoint_tangentialBoundary unitInterval1DOpen unitVel1D) hρ₀_out⟩
  have hT : transitTime unitInterval1D.Ω unitInterval1D.a ρ₀ = 1 := by
    rw [unitInterval1D_omega, unitInterval1D_a]
    exact unitInterval_transitTime_eq_one hρ₀'
  let w : ℝ → ℝ → ℝ := fun σ t ↦ u σ ρ₀ t
  have hw : IsNormalizedHyperbolicSol 0 0 (fun σ ↦ 1 - σ) (fun _ ↦ 0) w := by
    have hcont := hu_sys.continuousOn_leaf ρ₀ hρ₀
    have hcd := hu_sys.contDiffOn_leaf ρ₀ hρ₀
    rw [hT] at hcont hcd
    refine ⟨hcont, hcd, ?_, ?_, ?_⟩
    · intro σ hσ t ht
      have hpde := hu_sys.pde ρ₀ hρ₀ σ (by rwa [hT]) t ht
      simp only [reducedPdeRhs_def, transformedLambda_def, transformedG_def, transformedF_def,
        zero_mul, add_zero, intervalIntegral.integral_zero] at hpde
      simpa [w] using hpde
    · intro t ht
      have hbc := hu_sys.bc ρ₀ hρ₀ t ht
      rwa [hT] at hbc
    · intro σ hσ
      have hic := hu_sys.ic ρ₀ hρ₀ σ (by rwa [hT])
      simpa [w, ρ₀, unitInterval1D_a, unitInterval_charFlow_zero] using hic
  exact not_exists_normalizedHyperbolicSol_compat_erratum ⟨w, hw⟩

/-- **Theorem 2 Erratum 1 (classical solutions)**: under the same hypotheses as
`compat_erratum_unitInterval`, no classical solution (`IsClassicalSolution`) exists either. -/
theorem compat_erratum_unitInterval_classical :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ,
      IsClassicalSolution unitInterval1D (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (fun x ↦ 1 - x 0) v := by
  rintro ⟨v, hv⟩
  exact compat_erratum_unitInterval ⟨v, isCharacteristicSolution_of_isClassicalSolution hv
    compat_erratum_unitInterval_init_regular (fun _ _ _ _ _ ↦ rfl)⟩

/-- **Theorem 2 Erratum 2 (missing $C^1$ coefficient regularity)**: Assumption 4 only enforces
continuity along characteristics (`ContinuousOn`), which is insufficient for $C^1(\mathcal{T})$
regularity of the backstepping kernel (claimed at lines 785–786 and used in Theorem 2):
for $G(\sigma) = |\sigma - 1/2|$ and $F = 0$, `backsteppingKernel G 0` is **not** $C^1$ on
`backsteppingTriangle`. -/
theorem coeff_c1_erratum :
    ¬ ContDiffOn ℝ 1 (backsteppingKernel (fun s : ℝ ↦ |s - 1 / 2|) 0) backsteppingTriangle := by
  intro hk_c1
  let G : ℝ → ℝ := fun s ↦ |s - 1 / 2|
  have hG : ContinuousOn G (Icc 0 1) := (continuous_id.sub continuous_const).abs.continuousOn
  let kT := backsteppingCharKernel G 0
  let φ : ℝ → ℝ := fun α ↦ kT (α, 0)
  have hφ_c1 : ContDiffOn ℝ 1 φ (Icc 0 1) := by
    have hline : ContDiff ℝ 1 (fun α : ℝ ↦ (α, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
    have hmaps : MapsTo (fun α : ℝ ↦ (α, (0 : ℝ))) (Icc 0 1) backsteppingTriangle :=
      fun α hα ↦ ⟨le_rfl, hα.1, hα.2⟩
    have hcomp := hk_c1.comp hline.contDiffOn hmaps
    refine hcomp.congr fun α _ ↦ ?_
    dsimp only [Function.comp_apply, φ, kT]
    rw [backsteppingKernel_apply, sub_zero]
  have hφ_diff_half : DifferentiableAt ℝ φ (1 / 2) :=
    (hφ_c1.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt one_ne_zero
  have hF0 : ContinuousOn (Function.uncurry (0 : ℝ → ℝ → ℝ)) backsteppingTriangle :=
    continuousOn_const
  have hk_sol := isBacksteppingCharKernelSol_backsteppingCharKernel hG hF0
  have hkT_indep : ∀ q ∈ backsteppingCharSimplex, kT q = φ q.1 := by
    intro q hq
    have hq0 : (q.1, (0 : ℝ)) ∈ backsteppingCharSimplex := by
      simp only [mem_backsteppingCharSimplex] at hq ⊢
      exact ⟨hq.1, le_rfl, by linarith [hq.2.1, hq.2.2]⟩
    have h1 := hk_sol.2 q hq
    have h2 := hk_sol.2 (q.1, 0) hq0
    change kT q = backsteppingCharOp G 0 kT q at h1
    change φ q.1 = backsteppingCharOp G 0 kT (q.1, 0) at h2
    rw [h1, h2]
    simp [backsteppingCharOp_apply]
  have hφ_cont : ContinuousOn φ (Icc 0 1) := hφ_c1.continuousOn
  let φExt : ℝ → ℝ := fun s ↦ φ (projIcc 0 1 zero_le_one s)
  have hφExt_cont : Continuous φExt :=
    hφ_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
      fun s ↦ (projIcc 0 1 zero_le_one s).2
  have hφExt_eq : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → φExt s = φ s := fun hs ↦ by
    simp [φExt, projIcc_of_mem zero_le_one hs]
  have hφ_int : ∀ α ∈ Icc (0 : ℝ) 1,
      φ α = (∫ s in (0 : ℝ)..α, φExt s * G (α - s)) - G α := by
    intro α hα
    have hbdry := backsteppingCharKernel_zero_snd hG hF0 hα
    change φ α = (∫ η in (0 : ℝ)..α, kT (α - η, η) * G η) - G α at hbdry
    have hcongr1 : (∫ η in (0 : ℝ)..α, kT (α - η, η) * G η) =
        ∫ η in (0 : ℝ)..α, φExt (α - η) * G (α - (α - η)) := by
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le hα.1] at hη
      have hmem : (α - η, η) ∈ backsteppingCharSimplex :=
        ⟨sub_nonneg.mpr hη.2, hη.1, by linarith [hα.2]⟩
      have hsub_mem : α - η ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hη.2, by linarith [hη.1, hα.2]⟩
      rw [hkT_indep (α - η, η) hmem, hφExt_eq hsub_mem]
      simp [sub_sub_cancel]
    have hswap := intervalIntegral.integral_comp_sub_left
      (fun s ↦ φExt s * G (α - s)) α (a := 0) (b := α)
    simp only [sub_self, sub_zero] at hswap
    rw [hbdry, hcongr1, hswap]
  let A : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, φExt s
  let B : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, s * φExt s
  have hA_deriv : ∀ x : ℝ, HasDerivAt A (φExt x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hφExt_cont.intervalIntegrable 0 x)
      hφExt_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hφExt_cont.continuousAt
  have hB_cont : Continuous (fun s : ℝ ↦ s * φExt s) := continuous_id.mul hφExt_cont
  have hB_deriv : ∀ x : ℝ, HasDerivAt B (x * φExt x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hB_cont.intervalIntegrable 0 x)
      hB_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hB_cont.continuousAt
  let I : ℝ → ℝ := fun α ↦ ∫ s in (0 : ℝ)..α, φExt s * G (α - s)
  let Ileft : ℝ → ℝ := fun α ↦ (1 / 2 - α) * A α + B α
  let Iright : ℝ → ℝ := fun α ↦ Ileft α + 2 * ((α - 1 / 2) * A (α - 1 / 2) - B (α - 1 / 2))
  let d : ℝ := (1 / 2) * φ (1 / 2) - A (1 / 2)
  have hIleft_d : HasDerivAt Ileft d (1 / 2) := by
    have hlin : HasDerivAt (fun α : ℝ ↦ 1 / 2 - α) (-1) (1 / 2) := by
      simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
    refine ((hlin.mul (hA_deriv (1 / 2))).add (hB_deriv (1 / 2))).congr_deriv ?_
    rw [hφExt_eq ⟨by norm_num, by norm_num⟩]
    dsimp [d]; ring
  have hshift : HasDerivAt (fun α : ℝ ↦ α - 1 / 2) 1 (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)
  have hA_shift_d : HasDerivAt (fun α : ℝ ↦ (α - 1 / 2) * A (α - 1 / 2)) 0 (1 / 2) := by
    have hA0_at : HasDerivAt A (φExt 0) ((1 / 2 : ℝ) - 1 / 2) := by simpa using hA_deriv 0
    have hA0 : HasDerivAt (fun α : ℝ ↦ A (α - 1 / 2)) (φExt 0 * 1) (1 / 2) := by
      simpa [Function.comp_def] using
        HasDerivAt.comp (h := fun α : ℝ ↦ α - 1 / 2) (h₂ := A) (1 / 2 : ℝ) hA0_at hshift
    have hA_zero : A 0 = 0 := by simp [A]
    simpa [hA_zero] using hshift.fun_mul hA0
  have hB_shift_d : HasDerivAt (fun α : ℝ ↦ B (α - 1 / 2)) 0 (1 / 2) := by
    have hB0_at : HasDerivAt B 0 ((1 / 2 : ℝ) - 1 / 2) := by simpa using hB_deriv 0
    simpa [Function.comp_def] using
      HasDerivAt.comp (h := fun α : ℝ ↦ α - 1 / 2) (h₂ := B) (1 / 2 : ℝ) hB0_at hshift
  have hIright_d : HasDerivAt Iright d (1 / 2) := by
    simpa [Iright] using hIleft_d.fun_add ((hA_shift_d.sub hB_shift_d).const_mul (2 : ℝ))
  have hI_eq_left : ∀ α ∈ Icc (1 / 4 : ℝ) (1 / 2), I α = Ileft α := by
    intro α hα
    have hcongr : I α = ∫ s in (0 : ℝ)..α, ((1 / 2 - α) * φExt s + s * φExt s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith [hα.1])] at hs
      dsimp [G]; rw [abs_of_nonpos (by linarith [hs.1, hα.2])]; ring
    have hc1 : Continuous fun s : ℝ ↦ (1 / 2 - α) * φExt s := continuous_const.mul hφExt_cont
    rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable 0 α)
      (hB_cont.intervalIntegrable 0 α), intervalIntegral.integral_const_mul]
  have hI_eq_right : ∀ α ∈ Icc (1 / 2 : ℝ) (3 / 4), I α = Iright α := by
    intro α hα
    have hc : Continuous (fun s : ℝ ↦ φExt s * G (α - s)) :=
      hφExt_cont.mul ((continuous_const.sub continuous_id).sub continuous_const).abs
    have hsplit : I α = (∫ s in (0 : ℝ)..(α - 1 / 2), φExt s * G (α - s)) +
        ∫ s in (α - 1 / 2)..α, φExt s * G (α - s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 (α - 1 / 2)) (hc.intervalIntegrable (α - 1 / 2) α)).symm
    have hpiece1 : (∫ s in (0 : ℝ)..(α - 1 / 2), φExt s * G (α - s)) =
        (α - 1 / 2) * A (α - 1 / 2) - B (α - 1 / 2) := by
      have hcongr : (∫ s in (0 : ℝ)..(α - 1 / 2), φExt s * G (α - s)) =
          ∫ s in (0 : ℝ)..(α - 1 / 2), ((α - 1 / 2) * φExt s - s * φExt s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith [hα.1])] at hs
        dsimp [G]; rw [abs_of_nonneg (by linarith [hs.2])]; ring
      have hc1 : Continuous fun s : ℝ ↦ (α - 1 / 2) * φExt s := continuous_const.mul hφExt_cont
      rw [hcongr, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 (α - 1 / 2))
        (hB_cont.intervalIntegrable 0 (α - 1 / 2)), intervalIntegral.integral_const_mul]
    have hpiece2 : (∫ s in (α - 1 / 2)..α, φExt s * G (α - s)) =
        (1 / 2 - α) * (A α - A (α - 1 / 2)) + (B α - B (α - 1 / 2)) := by
      have hcongr : (∫ s in (α - 1 / 2)..α, φExt s * G (α - s)) =
          ∫ s in (α - 1 / 2)..α, ((1 / 2 - α) * φExt s + s * φExt s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith [hα.1])] at hs
        dsimp [G]; rw [abs_of_nonpos (by linarith [hs.1])]; ring
      have hA_sub : (∫ s in (α - 1 / 2)..α, φExt s) = A α - A (α - 1 / 2) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hφExt_cont.intervalIntegrable (μ := volume) 0 (α - 1 / 2))
          (hφExt_cont.intervalIntegrable (μ := volume) (α - 1 / 2) α)
        dsimp [A]; linarith
      have hB_sub : (∫ s in (α - 1 / 2)..α, s * φExt s) = B α - B (α - 1 / 2) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hB_cont.intervalIntegrable (μ := volume) 0 (α - 1 / 2))
          (hB_cont.intervalIntegrable (μ := volume) (α - 1 / 2) α)
        dsimp [B]; linarith
      have hc1 : Continuous fun s : ℝ ↦ (1 / 2 - α) * φExt s := continuous_const.mul hφExt_cont
      rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable (α - 1 / 2) α)
        (hB_cont.intervalIntegrable (α - 1 / 2) α), intervalIntegral.integral_const_mul,
        hA_sub, hB_sub]
    rw [hsplit, hpiece1, hpiece2]
    dsimp [Iright, Ileft]; ring
  have hI_d_left : HasDerivWithinAt I d (Icc (1 / 4 : ℝ) (1 / 2)) (1 / 2) :=
    hIleft_d.hasDerivWithinAt.congr hI_eq_left (hI_eq_left (1 / 2) ⟨by norm_num, le_rfl⟩)
  have hI_d_right : HasDerivWithinAt I d (Icc (1 / 2 : ℝ) (3 / 4)) (1 / 2) :=
    hIright_d.hasDerivWithinAt.congr hI_eq_right (hI_eq_right (1 / 2) ⟨le_rfl, by norm_num⟩)
  have hI_d_union : HasDerivWithinAt I d (Icc (1 / 4 : ℝ) (3 / 4)) (1 / 2) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
    exact hI_d_left.union hI_d_right
  have hI_diff : DifferentiableAt ℝ I (1 / 2) :=
    (hI_d_union.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt
  have hG_ev : G =ᶠ[𝓝 (1 / 2 : ℝ)] fun α ↦ I α - φ α := by
    filter_upwards [Icc_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with α hα
    linarith [hφ_int α ⟨by linarith [hα.1], by linarith [hα.2]⟩]
  have hG_diff : DifferentiableAt ℝ G (1 / 2) :=
    (hI_diff.sub hφ_diff_half).congr_of_eventuallyEq hG_ev
  have habs_diff : DifferentiableAt ℝ abs (0 : ℝ) := by
    have heq : abs = fun r : ℝ ↦ G (r + 1 / 2) := by ext r; simp [G]
    rw [heq]
    have hshift0 : DifferentiableAt ℝ (fun r : ℝ ↦ r + 1 / 2) 0 :=
      differentiableAt_id.add (differentiableAt_const _)
    have hG_diff' : DifferentiableAt ℝ G (0 + 1 / 2) := by simpa using hG_diff
    exact hG_diff'.comp (0 : ℝ) hshift0
  exact not_differentiableAt_abs_zero habs_diff

/-- On `unitInterval1D`, $g(x) = |x_1 - 1/2|$ with $\lambda = f = 0$ satisfies Assumption 4
(`ContinuityAlongCharacteristics`) yet induces the non-$C^1$ backstepping kernel of
`coeff_c1_erratum`. -/
theorem coeff_c1_erratum_unitInterval_ass5 :
    ContinuityAlongCharacteristics unitInterval1D (fun _ ↦ 0) (fun x ↦ |x 0 - 1 / 2|)
      (fun _ _ ↦ 0) :=
  continuityAlongCharacteristics_of_continuousOn unitInterval1D continuousOn_const
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.sub continuous_const).abs.continuousOn
    continuousOn_const

end ErrataCounterexamples

end Papers.arxiv_2605_25217

end
