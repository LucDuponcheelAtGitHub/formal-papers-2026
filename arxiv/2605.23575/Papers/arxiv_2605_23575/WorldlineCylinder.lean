module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Alexander Shamov, Barak
   Weiss, "Non-colliding billiards in the plane", arXiv:2605.23575v2,
   https://arxiv.org/abs/2605.23575v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar Hard-Core Billiards, Marked Point Configurations, and Ergodic Open Problems

Formalization of Section 1 (planar carriers, uniform discreteness, hard-core evolution, marked
point configuration actions, open problems, and stationary zero-velocity witness) of Itai Benjamini,
Alexander Shamov, and Barak Weiss, "Non-colliding billiards in the plane" (`arXiv:2605.23575`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.23575».Plane`, `Papers.«arxiv-2605.23575».Space3`,
  `Papers.«arxiv-2605.23575».planeToComplex`: standard Euclidean plane $\mathbb{R}^2$, space
  $\mathbb{R}^3$, and the linear isometry equivalence $\mathbb{R}^2 \simeq \mathbb{C}$.
- `Papers.«arxiv-2605.23575».isUniformlyDiscreteWith_finite_inter_closedBall`,
  `Papers.«arxiv-2605.23575».isUniformlyDiscrete_iff_sInf_pos`,
  `Papers.«arxiv-2605.23575».isUniformlyDiscreteWith_one_inv_smul`: uniform discreteness
  characterization via positive pairwise distance infimum, local finiteness on closed disks, and
  scaling normalization to separation constant `1`.
- `Papers.«arxiv-2605.23575».evolvePos`, `Papers.«arxiv-2605.23575».SatisfiesHardCore`,
  `Papers.«arxiv-2605.23575».satisfiesHardCore_iff_pairwiseDisjoint_ball_half`,
  `Papers.«arxiv-2605.23575».SatisfiesHardCore.pairwiseDisjoint_ball`,
  `Papers.«arxiv-2605.23575».SatisfiesHardCore.pairwiseDisjoint_closedBall`,
  `Papers.«arxiv-2605.23575».satisfiesHardCore_add_const`: constant-velocity particle
  trajectories, the hard-core separation condition at all times, hard-disk disjointness
  equivalences, and Galilean shift invariance.
- `Papers.«arxiv-2605.23575».posSet`, `Papers.«arxiv-2605.23575».IsMarkedConfiguration`,
  `Papers.«arxiv-2605.23575».HardCoreAtAllTimes`,
  `Papers.«arxiv-2605.23575».timeEvolveConfig`, `Papers.«arxiv-2605.23575».translateConfig`,
  `Papers.«arxiv-2605.23575».rotateConfig`: marked point configurations on
  `PointConfig (Plane × Plane)` with measurable time evolution, planar translation action, and
  simultaneous rotation.
- `Papers.«arxiv-2605.23575».OpenProblemErgodic`,
  `Papers.«arxiv-2605.23575».OpenProblemIsotropic`,
  `Papers.«arxiv-2605.23575».OpenProblemErgodicWithLowerSpeedBound`,
  `Papers.«arxiv-2605.23575».OpenProblemIsotropicWithLowerSpeedBound`,
  `Papers.«arxiv-2605.23575».exists_ergodic_timeInvariant_hardCore_zeroVel`: ergodic and
  isotropic open problems on `PointConfig (Plane × Plane)`, positive lower speed bound variants,
  and a stationary zero-velocity lattice witness showing why non-degeneracy is essential.

## Source correspondence

- `rods2__1_.tex` (Section 1, lines 27–77):
  - Uniformly discrete sets, scaling normalization, and moving hard disks (lines 29–42, 66–71):
    `isUniformlyDiscreteWith_finite_inter_closedBall`, `isUniformlyDiscrete_iff_sInf_pos`,
    `isUniformlyDiscreteWith_one_inv_smul`, `evolvePos`, `SatisfiesHardCore`,
    `satisfiesHardCore_iff_sInf`, `SatisfiesHardCore.injOn_evolvePos`,
    `SatisfiesHardCore.isUniformlyDiscreteWith_evolvePos`,
    `SatisfiesHardCore.isUniformlyDiscreteWith`, `satisfiesHardCore_iff_pairwiseDisjoint_ball_half`,
    `SatisfiesHardCore.pairwiseDisjoint_ball`, `SatisfiesHardCore.pairwiseDisjoint_closedBall`,
    `isUniformlyDiscreteWith_evolvePos_of_pairwiseDisjoint_ball`, `satisfiesHardCore_add_const`,
    `injOn_add_const`.
  - Marked configurations, open problems, lower-speed variants, and stationary zero-velocity
    remark (lines 41–77): `posSet`, `IsMarkedConfiguration`, `injOn_snd_iff_distinct_velocities`,
    `HardCoreAtAllTimes`, `HardCoreAtAllTimes.isMarkedConfiguration`, `timeEvolveConfig`,
    `translateConfig`, `rotateConfig`, `OpenProblemErgodic`, `OpenProblemIsotropic`,
    `OpenProblemErgodicWithLowerSpeedBound`, `OpenProblemIsotropicWithLowerSpeedBound`,
    `openProblemIsotropic_imp_ergodic`, `openProblemErgodicWithLowerSpeedBound_imp_ergodic`,
    `openProblemIsotropicWithLowerSpeedBound_imp_isotropic`,
    `openProblemIsotropicWithLowerSpeedBound_imp_ergodic`,
    `exists_ergodic_timeInvariant_hardCore_zeroVel`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Real Topology

namespace Papers.arxiv_2605_23575

/-! ### Section 1: Planar Carriers, Uniform Discreteness, and Moving Hard-Core Configurations -/

section PlanarBasics

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Euclidean three-dimensional space $\mathbb{R}^3$. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

private lemma plane_inner_eq (x y : Plane) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma plane_norm_sq_eq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner_eq]; ring

private lemma plane_dist_sq_eq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, plane_norm_sq_eq]; simp

/-- Canonical linear isometry equivalence identifying `Plane` with `ℂ`. -/
def planeToComplex : Plane ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  norm_map' x := by
    have hsq : ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [plane_norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Defining formula for `planeToComplex`. -/
lemma planeToComplex_def (x : Plane) : planeToComplex x = ⟨x 0, x 1⟩ := rfl

lemma planeToComplex_apply (x : Plane) : planeToComplex x = ⟨x 0, x 1⟩ := rfl

lemma planeToComplex_symm_apply (z : ℂ) :
    planeToComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := rfl

@[simp, grind =]
lemma planeToComplex_apply_re (x : Plane) : (planeToComplex x).re = x 0 := rfl

@[simp, grind =]
lemma planeToComplex_apply_im (x : Plane) : (planeToComplex x).im = x 1 := rfl

@[simp, grind =]
lemma planeToComplex_symm_apply_zero (z : ℂ) : planeToComplex.symm z 0 = z.re := rfl

@[simp, grind =]
lemma planeToComplex_symm_apply_one (z : ℂ) : planeToComplex.symm z 1 = z.im := rfl

/-- Every closed disk in `Plane` meets a `δ`-uniformly discrete set in finitely many points. -/
theorem isUniformlyDiscreteWith_finite_inter_closedBall {δ : ℝ} {S : Set Plane}
    (hS : Metric.IsUniformlyDiscreteWith δ S) (z : Plane) (R : ℝ) :
    (S ∩ Metric.closedBall z R).Finite := by
  have hC : Metric.IsUniformlyDiscreteWith δ (planeToComplex '' S) := by
    refine ⟨hS.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [planeToComplex.isometry.dist_eq]
    exact hS.2 hx hy (fun h ↦ hne (congrArg planeToComplex h))
  have hfin := hC.finite_inter_closedBall (planeToComplex z) R
  have himg : planeToComplex '' (S ∩ Metric.closedBall z R) =
      (planeToComplex '' S) ∩ Metric.closedBall (planeToComplex z) R := by
    ext w; simp only [mem_image, mem_inter_iff, mem_closedBall]
    constructor
    · rintro ⟨x, ⟨hx, hxz⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rw [planeToComplex.isometry.dist_eq]; exact hxz⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxz⟩
      exact ⟨x, ⟨hx, by rw [← planeToComplex.isometry.dist_eq]; exact hxz⟩, rfl⟩
  exact (himg ▸ hfin).of_finite_image planeToComplex.injective.injOn

/-- A nontrivial subset `S ⊆ Plane` is uniformly discrete if and only if the infimum of pairwise
distances between distinct points of `S` is strictly positive. -/
theorem isUniformlyDiscrete_iff_sInf_pos {S : Set Plane} (hS : S.Nontrivial) :
    Metric.IsUniformlyDiscrete S ↔
      0 < sInf {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ r = ‖x - y‖} := by
  let D : Set ℝ := {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ r = ‖x - y‖}
  obtain ⟨x₀, hx₀, y₀, hy₀, hne₀⟩ := hS
  have hDne : D.Nonempty := ⟨‖x₀ - y₀‖, x₀, hx₀, y₀, hy₀, hne₀, rfl⟩
  have hDbdd : BddBelow D := ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _⟩
  constructor
  · rintro ⟨δ, hδ, hpair⟩
    have hδ_le : δ ≤ sInf D := le_csInf hDne fun r ⟨x, hx, y, hy, hxy, hr⟩ ↦ by
      rw [hr, ← dist_eq_norm]; exact hpair hx hy hxy
    exact hδ.trans_le hδ_le
  · intro hpos
    refine ⟨sInf D, hpos, fun x hx y hy hxy ↦ ?_⟩
    dsimp only
    rw [dist_eq_norm]
    exact csInf_le hDbdd ⟨x, hx, y, hy, hxy, rfl⟩

/-- Scaling a `δ`-uniformly discrete set by `δ⁻¹` normalizes the separation constant to `1`. -/
theorem isUniformlyDiscreteWith_one_inv_smul {δ : ℝ} {S : Set Plane}
    (hS : Metric.IsUniformlyDiscreteWith δ S) :
    Metric.IsUniformlyDiscreteWith 1 (δ⁻¹ • S) := by
  refine ⟨zero_lt_one, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have hne : x ≠ y := fun h ↦ hxy (by simp [h])
  have hpos : 0 < δ := hS.1
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    ← dist_eq_norm]
  calc
    (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ δ⁻¹ * dist x y := mul_le_mul_of_nonneg_left (hS.2 hx hy hne) (inv_pos.mpr hpos).le

/-- Position at time `t : ℝ` of a particle starting at `x : Plane` with velocity `v x`. -/
def evolvePos (v : Plane → Plane) (t : ℝ) (x : Plane) : Plane := x + t • v x

/-- Definitional unfolding of `evolvePos`. -/
lemma evolvePos_def (v : Plane → Plane) (t : ℝ) (x : Plane) :
    evolvePos v t x = x + t • v x := rfl

@[simp, grind =]
lemma evolvePos_zero (v : Plane → Plane) (x : Plane) : evolvePos v 0 x = x := by
  simp [evolvePos_def]

lemma evolvePos_add (v : Plane → Plane) (s t : ℝ) (x : Plane) :
    evolvePos v (s + t) x = evolvePos v s x + t • v x := by
  simp only [evolvePos_def, add_smul, add_assoc]

/-- The hard-core non-collision condition at all times: distinct particles in `S` remain at
Euclidean distance at least `1` for every `t : ℝ`. -/
def SatisfiesHardCore (S : Set Plane) (v : Plane → Plane) : Prop :=
  ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖evolvePos v t x - evolvePos v t y‖

/-- Definitional unfolding of `SatisfiesHardCore`. -/
lemma satisfiesHardCore_def (S : Set Plane) (v : Plane → Plane) :
    SatisfiesHardCore S v =
      (∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖evolvePos v t x - evolvePos v t y‖) := rfl

/-- Characterization of `SatisfiesHardCore`. -/
lemma satisfiesHardCore_iff {S : Set Plane} {v : Plane → Plane} :
    SatisfiesHardCore S v ↔
      ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖evolvePos v t x - evolvePos v t y‖ := Iff.rfl

/-- On a nontrivial set `S`, `SatisfiesHardCore S v` is equivalent to the infimum of pairwise
distances at each time `t` being at least `1`. -/
theorem satisfiesHardCore_iff_sInf {S : Set Plane} (hS : S.Nontrivial) {v : Plane → Plane} :
    SatisfiesHardCore S v ↔
      ∀ t : ℝ, 1 ≤ sInf {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
        r = ‖evolvePos v t x - evolvePos v t y‖} := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hne₀⟩ := hS
  refine ⟨fun h t ↦ le_csInf ⟨‖evolvePos v t x₀ - evolvePos v t y₀‖,
      x₀, hx₀, y₀, hy₀, hne₀, rfl⟩ (by rintro _ ⟨x, hx, y, hy, hxy, rfl⟩; exact h t x hx y hy hxy),
    fun h t x hx y hy hxy ↦ ?_⟩
  have hbdd : BddBelow {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      r = ‖evolvePos v t x - evolvePos v t y‖} :=
    ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _⟩
  exact (h t).trans (csInf_le hbdd ⟨x, hx, y, hy, hxy, rfl⟩)

/-- At any time `t : ℝ`, `evolvePos v t` is injective on `S` when `SatisfiesHardCore S v`. -/
lemma SatisfiesHardCore.injOn_evolvePos {S : Set Plane} {v : Plane → Plane}
    (h : SatisfiesHardCore S v) (t : ℝ) : S.InjOn (evolvePos v t) := by
  intro x hx y hy hxy
  by_contra hne
  have h1 := h t x hx y hy hne
  rw [hxy, sub_self, norm_zero] at h1
  linarith

/-- At every time `t : ℝ`, the evolved configuration `evolvePos v t '' S` is `1`-uniformly
discrete. -/
theorem SatisfiesHardCore.isUniformlyDiscreteWith_evolvePos {S : Set Plane} {v : Plane → Plane}
    (h : SatisfiesHardCore S v) (t : ℝ) :
    Metric.IsUniformlyDiscreteWith 1 (evolvePos v t '' S) := by
  refine ⟨zero_lt_one, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [dist_eq_norm]
  exact h t x hx y hy (fun heq ↦ hxy (by simp [heq]))

/-- In particular, `S` itself is `1`-uniformly discrete under `SatisfiesHardCore S v`. -/
theorem SatisfiesHardCore.isUniformlyDiscreteWith {S : Set Plane} {v : Plane → Plane}
    (h : SatisfiesHardCore S v) : Metric.IsUniformlyDiscreteWith 1 S := by
  simpa using h.isUniformlyDiscreteWith_evolvePos 0

/-- Equivalence between `SatisfiesHardCore S v` and pairwise disjointness of open disks of radius
`1 / 2` at all times. -/
theorem satisfiesHardCore_iff_pairwiseDisjoint_ball_half {S : Set Plane} {v : Plane → Plane} :
    SatisfiesHardCore S v ↔
      ∀ t : ℝ, S.PairwiseDisjoint fun x ↦ Metric.ball (evolvePos v t x) (1 / 2) := by
  constructor
  · intro h t x hx y hy hxy
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    linarith [h t x hx y hy hxy]
  · intro h t x hx y hy hxy
    by_contra! hlt
    have hdisj := h t hx hy hxy
    let m : Plane := (1 / 2 : ℝ) • (evolvePos v t x + evolvePos v t y)
    have hmx : m ∈ Metric.ball (evolvePos v t x) (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, show m - evolvePos v t x =
          (1 / 2 : ℝ) • (evolvePos v t y - evolvePos v t x) by simp [m]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_sub_rev]
      linarith
    have hmy : m ∈ Metric.ball (evolvePos v t y) (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, show m - evolvePos v t y =
          (1 / 2 : ℝ) • (evolvePos v t x - evolvePos v t y) by simp [m]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    exact Set.disjoint_left.mp hdisj hmx hmy

/-- Under `SatisfiesHardCore S v`, open disks of any radius `0 < ρ ≤ 1 / 2` move forever without
intersecting. -/
theorem SatisfiesHardCore.pairwiseDisjoint_ball {S : Set Plane} {v : Plane → Plane}
    (h : SatisfiesHardCore S v) {ρ : ℝ} (hρ : ρ ≤ 1 / 2) (t : ℝ) :
    S.PairwiseDisjoint fun x ↦ Metric.ball (evolvePos v t x) ρ := by
  intro x hx y hy hxy
  exact Metric.ball_disjoint_ball (by rw [dist_eq_norm]; linarith [h t x hx y hy hxy])

/-- Under `SatisfiesHardCore S v`, closed disks of any radius `ρ < 1 / 2` move forever without
intersecting. -/
theorem SatisfiesHardCore.pairwiseDisjoint_closedBall {S : Set Plane} {v : Plane → Plane}
    (h : SatisfiesHardCore S v) {ρ : ℝ} (hρ : ρ < 1 / 2) (t : ℝ) :
    S.PairwiseDisjoint fun x ↦ Metric.closedBall (evolvePos v t x) ρ := by
  intro x hx y hy hxy
  exact Metric.closedBall_disjoint_closedBall (by rw [dist_eq_norm]; linarith [h t x hx y hy hxy])

/-- Conversely, if open disks of radius `ρ > 0` remain pairwise disjoint at all times, then the
moving configuration is `(2 * ρ)`-uniformly discrete at every time `t`. -/
theorem isUniformlyDiscreteWith_evolvePos_of_pairwiseDisjoint_ball {S : Set Plane}
    {v : Plane → Plane} {ρ : ℝ} (hρ : 0 < ρ)
    (hdisj : ∀ t : ℝ, S.PairwiseDisjoint fun x ↦ Metric.ball (evolvePos v t x) ρ) (t : ℝ) :
    Metric.IsUniformlyDiscreteWith (2 * ρ) (evolvePos v t '' S) := by
  refine ⟨by positivity, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have hne : x ≠ y := fun h ↦ hxy (by simp [h])
  by_contra! hlt
  let m : Plane := (1 / 2 : ℝ) • (evolvePos v t x + evolvePos v t y)
  have hmx : m ∈ Metric.ball (evolvePos v t x) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, show m - evolvePos v t x =
        (1 / 2 : ℝ) • (evolvePos v t y - evolvePos v t x) by simp [m]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm, dist_comm]
    linarith
  have hmy : m ∈ Metric.ball (evolvePos v t y) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, show m - evolvePos v t y =
        (1 / 2 : ℝ) • (evolvePos v t x - evolvePos v t y) by simp [m]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm]
    linarith
  exact Set.disjoint_left.mp (hdisj t hx hy hne) hmx hmy

/-- Galilean shift invariance: adding a constant vector `a` to all velocities preserves the
hard-core condition. -/
theorem satisfiesHardCore_add_const (S : Set Plane) (v : Plane → Plane) (a : Plane) :
    SatisfiesHardCore S (fun x ↦ v x + a) ↔ SatisfiesHardCore S v := by
  refine forall₅_congr fun t x _ y _ ↦ imp_congr_right fun _ ↦ ?_
  have heq : evolvePos (fun x ↦ v x + a) t x - evolvePos (fun x ↦ v x + a) t y =
      evolvePos v t x - evolvePos v t y := by
    simp only [evolvePos_def, smul_add]
    abel
  rw [heq]

/-- Adding a constant velocity vector `a` preserves pairwise distinctness of velocities on `S`. -/
theorem injOn_add_const (S : Set Plane) (v : Plane → Plane) (a : Plane) :
    S.InjOn (fun x ↦ v x + a) ↔ S.InjOn v := by
  refine ⟨fun h x hx y hy hxy ↦ h hx hy (by simp [hxy]),
    fun h x hx y hy hxy ↦ h hx hy (add_right_cancel hxy)⟩

end PlanarBasics

/-! ### Section 2: Marked Point Configurations, Symmetries, and Open Problems -/

section PointConfigOpenProblem

/-- The spatial positions of a marked point configuration `ω : PointConfig (Plane × Plane)`. -/
def posSet (ω : PointConfig (Plane × Plane)) : Set Plane := Prod.fst '' ω.pts

/-- Definitional unfolding of `posSet`. -/
lemma posSet_def (ω : PointConfig (Plane × Plane)) : posSet ω = Prod.fst '' ω.pts := rfl

@[simp, grind =]
lemma mem_posSet_iff {ω : PointConfig (Plane × Plane)} {x : Plane} :
    x ∈ posSet ω ↔ ∃ u : Plane, (x, u) ∈ ω.pts := by
  simp [posSet_def]

/-- A marked configuration `ω : PointConfig (Plane × Plane)` is valid if it assigns a unique
velocity vector to each spatial position (`ω.pts.InjOn Prod.fst`) and its position set is
uniformly discrete. -/
def IsMarkedConfiguration (ω : PointConfig (Plane × Plane)) : Prop :=
  ω.pts.InjOn Prod.fst ∧ Metric.IsUniformlyDiscrete (posSet ω)

/-- Definitional unfolding of `IsMarkedConfiguration`. -/
lemma isMarkedConfiguration_def (ω : PointConfig (Plane × Plane)) :
    IsMarkedConfiguration ω = (ω.pts.InjOn Prod.fst ∧ Metric.IsUniformlyDiscrete (posSet ω)) := rfl

/-- Characterization of `IsMarkedConfiguration`. -/
lemma isMarkedConfiguration_iff {ω : PointConfig (Plane × Plane)} :
    IsMarkedConfiguration ω ↔
      (∀ x v₁ v₂ : Plane, (x, v₁) ∈ ω.pts → (x, v₂) ∈ ω.pts → v₁ = v₂) ∧
      Metric.IsUniformlyDiscrete (posSet ω) := by
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h x v₁ v₂ h₁ h₂
    exact congrArg Prod.snd (h h₁ h₂ rfl)
  · rintro h ⟨x₁, v₁⟩ h₁ ⟨x₂, v₂⟩ h₂ (rfl : x₁ = x₂)
    exact Prod.ext rfl (h x₁ v₁ v₂ h₁ h₂)

/-- Equivalence between `ω.pts.InjOn Prod.snd` and pairwise distinct velocities at distinct
spatial positions. -/
theorem injOn_snd_iff_distinct_velocities {ω : PointConfig (Plane × Plane)} :
    ω.pts.InjOn Prod.snd ↔
      ∀ x₁ v₁ x₂ v₂ : Plane, (x₁, v₁) ∈ ω.pts → (x₂, v₂) ∈ ω.pts → x₁ ≠ x₂ → v₁ ≠ v₂ := by
  constructor
  · intro h x₁ v₁ x₂ v₂ h₁ h₂ hx hv
    exact hx (congrArg Prod.fst (h h₁ h₂ hv))
  · rintro h ⟨x₁, v₁⟩ h₁ ⟨x₂, v₂⟩ h₂ (rfl : v₁ = v₂)
    by_cases hx : x₁ = x₂
    · exact Prod.ext hx rfl
    · exact False.elim (h x₁ v₁ x₂ v₁ h₁ h₂ hx rfl)

/-- The hard-core condition at all times for a marked configuration
`ω : PointConfig (Plane × Plane)`: for every `t : ℝ` and distinct marked points
`(x, u), (y, w) ∈ ω.pts`, `1 ≤ ‖(x + t • u) - (y + t • w)‖`. -/
def HardCoreAtAllTimes (ω : PointConfig (Plane × Plane)) : Prop :=
  ∀ t : ℝ, ∀ p ∈ ω.pts, ∀ q ∈ ω.pts, p ≠ q → 1 ≤ ‖(p.1 + t • p.2) - (q.1 + t • q.2)‖

/-- Definitional unfolding of `HardCoreAtAllTimes`. -/
lemma hardCoreAtAllTimes_def (ω : PointConfig (Plane × Plane)) :
    HardCoreAtAllTimes ω =
      (∀ t : ℝ, ∀ p ∈ ω.pts, ∀ q ∈ ω.pts, p ≠ q →
        1 ≤ ‖(p.1 + t • p.2) - (q.1 + t • q.2)‖) := rfl

/-- Characterization of `HardCoreAtAllTimes`. -/
lemma hardCoreAtAllTimes_iff {ω : PointConfig (Plane × Plane)} :
    HardCoreAtAllTimes ω ↔
      ∀ t : ℝ, ∀ p ∈ ω.pts, ∀ q ∈ ω.pts, p ≠ q →
        1 ≤ ‖(p.1 + t • p.2) - (q.1 + t • q.2)‖ := Iff.rfl

/-- Every configuration satisfying `HardCoreAtAllTimes` is automatically a valid marked
configuration (functional velocities and `1`-uniformly discrete positions). -/
theorem HardCoreAtAllTimes.isMarkedConfiguration {ω : PointConfig (Plane × Plane)}
    (h : HardCoreAtAllTimes ω) : IsMarkedConfiguration ω := by
  refine ⟨?_, ⟨1, zero_lt_one, ?_⟩⟩
  · rintro ⟨x, v₁⟩ h₁ ⟨x', v₂⟩ h₂ (rfl : x = x')
    by_contra hne
    have h1 := h 0 (x, v₁) h₁ (x, v₂) h₂ hne
    simp at h1
    linarith
  · rintro _ ⟨⟨x, u⟩, h₁, rfl⟩ _ ⟨⟨y, w⟩, h₂, rfl⟩ hxy
    dsimp only
    rw [dist_eq_norm]
    have hne : (x, u) ≠ (y, w) := fun heq ↦ hxy (congrArg Prod.fst heq)
    simpa using h 0 (x, u) h₁ (y, w) h₂ hne

private lemma isLocallyFiniteSet_image_timeEvolve (t : ℝ) {S : Set (Plane × Plane)}
    (hS : IsLocallyFiniteSet S) :
    IsLocallyFiniteSet ((fun p : Plane × Plane ↦ (p.1 + t • p.2, p.2)) '' S) := by
  rw [isLocallyFiniteSet_iff]
  intro Λ hΛb
  obtain ⟨R, hR⟩ := hΛb.subset_closedBall ((0, 0) : Plane × Plane)
  let R' : ℝ := (1 + |t|) * max R 0
  have hpre : (fun p : Plane × Plane ↦ (p.1 + t • p.2, p.2)) ⁻¹' Λ ⊆
      Metric.closedBall ((0, 0) : Plane × Plane) R' := by
    intro ⟨x, u⟩ hp
    have hball : dist (x + t • u, u) (0, 0) ≤ R := hR hp
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff] at hball
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    have hu : ‖u‖ ≤ R' := by
      calc
        ‖u‖ ≤ max R 0 := hball.2.trans (le_max_left _ _)
        _ ≤ (1 + |t|) * max R 0 := le_mul_of_one_le_left hR0 (by linarith [abs_nonneg t])
    have hx : ‖x‖ ≤ R' := by
      have h1 : ‖x‖ ≤ ‖x + t • u‖ + ‖t • u‖ := by
        simpa [sub_eq_add_neg] using norm_add_le (x + t • u) (-(t • u))
      have h2 : ‖t • u‖ = |t| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      nlinarith [hball.1, hball.2, abs_nonneg t, le_max_left R 0, le_max_right R 0]
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff]
    exact ⟨hx, hu⟩
  have hfin : (S ∩ (fun p : Plane × Plane ↦ (p.1 + t • p.2, p.2)) ⁻¹' Λ).Finite :=
    (isLocallyFiniteSet_iff.mp hS) (Metric.isBounded_closedBall.subset hpre)
  have himg : ((fun p : Plane × Plane ↦ (p.1 + t • p.2, p.2)) '' S) ∩ Λ =
      (fun p : Plane × Plane ↦ (p.1 + t • p.2, p.2)) ''
        (S ∩ (fun p : Plane × Plane ↦ (p.1 + t • p.2, p.2)) ⁻¹' Λ) := by
    ext q; simp only [mem_inter_iff, mem_image, mem_preimage]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hΛ⟩
      exact ⟨p, ⟨hp, hΛ⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hΛ⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, hΛ⟩
  rw [himg]
  exact hfin.image _

/-- Time evolution `(x, u) ↦ (x + t • u, u)` on marked point configurations
`PointConfig (Plane × Plane)`. -/
def timeEvolveConfig (t : ℝ) (ω : PointConfig (Plane × Plane)) : PointConfig (Plane × Plane) :=
  ⟨(fun p : Plane × Plane ↦ (p.1 + t • p.2, p.2)) '' ω.pts,
    by exact isLocallyFiniteSet_image_timeEvolve t ω.isLocallyFinite⟩

/-- Definitional unfolding of `timeEvolveConfig`. -/
lemma timeEvolveConfig_def (t : ℝ) (ω : PointConfig (Plane × Plane)) :
    (timeEvolveConfig t ω).pts = (fun p : Plane × Plane ↦ (p.1 + t • p.2, p.2)) '' ω.pts := rfl

@[simp, grind =]
lemma pts_timeEvolveConfig (t : ℝ) (ω : PointConfig (Plane × Plane)) :
    (timeEvolveConfig t ω).pts = (fun p : Plane × Plane ↦ (p.1 + t • p.2, p.2)) '' ω.pts := rfl

@[simp, grind =]
lemma timeEvolveConfig_zero (ω : PointConfig (Plane × Plane)) :
    timeEvolveConfig 0 ω = ω := by
  ext ⟨x, u⟩; simp

lemma timeEvolveConfig_add (s t : ℝ) (ω : PointConfig (Plane × Plane)) :
    timeEvolveConfig (s + t) ω = timeEvolveConfig s (timeEvolveConfig t ω) := by
  ext ⟨x, u⟩
  simp only [pts_timeEvolveConfig, mem_image, Prod.ext_iff]
  constructor
  · rintro ⟨⟨x₀, u₀⟩, h₀, rfl, rfl⟩
    refine ⟨(x₀ + t • u₀, u₀), ⟨(x₀, u₀), h₀, rfl, rfl⟩, ?_, rfl⟩
    rw [add_comm s t, add_smul, add_assoc]
  · rintro ⟨⟨x₁, u₁⟩, ⟨⟨x₀, u₀⟩, h₀, rfl, rfl⟩, rfl, rfl⟩
    refine ⟨(x₀, u₀), h₀, ?_, rfl⟩
    rw [add_comm s t, add_smul, add_assoc]

/-- Time evolution `timeEvolveConfig t` is measurable on `PointConfig (Plane × Plane)` for every
`t : ℝ`. -/
@[fun_prop]
theorem measurable_timeEvolveConfig (t : ℝ) : Measurable (timeEvolveConfig t) := by
  rw [measurable_pointConfig_iff]
  intro Λ hΛb hΛm
  let f : Plane × Plane → Plane × Plane := fun p ↦ (p.1 + t • p.2, p.2)
  have hf_cont : Continuous f := by fun_prop
  have hf_inj : Function.Injective f := by
    rintro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨hx, rfl⟩
    exact Prod.ext (add_right_cancel hx) rfl
  obtain ⟨R, hR⟩ := hΛb.subset_closedBall ((0, 0) : Plane × Plane)
  let R' : ℝ := (1 + |t|) * max R 0
  have hpre_bdd : IsBounded (f ⁻¹' Λ) := by
    refine (Metric.isBounded_closedBall (x := ((0, 0) : Plane × Plane)) (r := R')).subset
      fun ⟨x, u⟩ hp ↦ ?_
    have hball : dist (x + t • u, u) (0, 0) ≤ R := hR hp
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff] at hball
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    have hu : ‖u‖ ≤ R' := by
      calc
        ‖u‖ ≤ max R 0 := hball.2.trans (le_max_left _ _)
        _ ≤ (1 + |t|) * max R 0 := le_mul_of_one_le_left hR0 (by linarith [abs_nonneg t])
    have hx : ‖x‖ ≤ R' := by
      have h1 : ‖x‖ ≤ ‖x + t • u‖ + ‖t • u‖ := by
        simpa [sub_eq_add_neg] using norm_add_le (x + t • u) (-(t • u))
      have h2 : ‖t • u‖ = |t| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      nlinarith [hball.1, hball.2, abs_nonneg t, le_max_left R 0, le_max_right R 0]
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff]
    exact ⟨hx, hu⟩
  have heq : (fun ω : PointConfig (Plane × Plane) ↦ ((timeEvolveConfig t ω).pts ∩ Λ).ncard) =
      fun ω ↦ (ω.pts ∩ (f ⁻¹' Λ)).ncard := by
    ext ω
    have himg : (timeEvolveConfig t ω).pts ∩ Λ = f '' (ω.pts ∩ (f ⁻¹' Λ)) := by
      ext q; simp only [pts_timeEvolveConfig, mem_inter_iff, mem_image, mem_preimage]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hΛ⟩
        exact ⟨p, ⟨hp, hΛ⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hΛ⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, hΛ⟩
    rw [himg, hf_inj.injOn.ncard_image]
  rw [heq]
  exact measurable_ncard_inter_of_isBounded hpre_bdd (hΛm.preimage hf_cont.measurable)

private lemma isLocallyFiniteSet_image_translate (a : Plane) {S : Set (Plane × Plane)}
    (hS : IsLocallyFiniteSet S) :
    IsLocallyFiniteSet ((fun p : Plane × Plane ↦ (a + p.1, p.2)) '' S) := by
  rw [isLocallyFiniteSet_iff]
  intro Λ hΛb
  obtain ⟨R, hR⟩ := hΛb.subset_closedBall ((0, 0) : Plane × Plane)
  let R' : ℝ := ‖a‖ + max R 0
  have hpre : (fun p : Plane × Plane ↦ (a + p.1, p.2)) ⁻¹' Λ ⊆
      Metric.closedBall ((0, 0) : Plane × Plane) R' := by
    intro ⟨x, u⟩ hp
    have hball : dist (a + x, u) (0, 0) ≤ R := hR hp
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff] at hball
    have hu : ‖u‖ ≤ R' := by
      calc
        ‖u‖ ≤ max R 0 := hball.2.trans (le_max_left _ _)
        _ ≤ ‖a‖ + max R 0 := le_add_of_nonneg_left (norm_nonneg a)
    have hx : ‖x‖ ≤ R' := by
      have h1 : ‖x‖ ≤ ‖a + x‖ + ‖a‖ := by
        simpa [sub_eq_add_neg] using norm_add_le (a + x) (-a)
      linarith [hball.1, le_max_left R 0]
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff]
    exact ⟨hx, hu⟩
  have hfin : (S ∩ (fun p : Plane × Plane ↦ (a + p.1, p.2)) ⁻¹' Λ).Finite :=
    (isLocallyFiniteSet_iff.mp hS) (Metric.isBounded_closedBall.subset hpre)
  have himg : ((fun p : Plane × Plane ↦ (a + p.1, p.2)) '' S) ∩ Λ =
      (fun p : Plane × Plane ↦ (a + p.1, p.2)) ''
        (S ∩ (fun p : Plane × Plane ↦ (a + p.1, p.2)) ⁻¹' Λ) := by
    ext q; simp only [mem_inter_iff, mem_image, mem_preimage]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hΛ⟩
      exact ⟨p, ⟨hp, hΛ⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hΛ⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, hΛ⟩
  rw [himg]
  exact hfin.image _

/-- Spatial translation `(x, u) ↦ (a + x, u)` on marked point configurations
`PointConfig (Plane × Plane)`. -/
def translateConfig (a : Plane) (ω : PointConfig (Plane × Plane)) : PointConfig (Plane × Plane) :=
  ⟨(fun p : Plane × Plane ↦ (a + p.1, p.2)) '' ω.pts,
    by exact isLocallyFiniteSet_image_translate a ω.isLocallyFinite⟩

/-- Definitional unfolding of `translateConfig`. -/
lemma translateConfig_def (a : Plane) (ω : PointConfig (Plane × Plane)) :
    (translateConfig a ω).pts = (fun p : Plane × Plane ↦ (a + p.1, p.2)) '' ω.pts := rfl

@[simp, grind =]
lemma pts_translateConfig (a : Plane) (ω : PointConfig (Plane × Plane)) :
    (translateConfig a ω).pts = (fun p : Plane × Plane ↦ (a + p.1, p.2)) '' ω.pts := rfl

/-- Left additive translation action of `Plane` on `PointConfig (Plane × Plane)` translating
positions while leaving velocity vectors unchanged. -/
instance instAddActionPlanePointConfig : AddAction Plane (PointConfig (Plane × Plane)) where
  vadd := translateConfig
  zero_vadd ω := by
    change translateConfig 0 ω = ω
    ext ⟨x, u⟩
    simp
  add_vadd a b ω := by
    change translateConfig (a + b) ω = translateConfig a (translateConfig b ω)
    ext ⟨x, u⟩
    simp only [pts_translateConfig, mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨⟨x₀, u₀⟩, h₀, rfl, rfl⟩
      exact ⟨(b + x₀, u₀), ⟨(x₀, u₀), h₀, rfl, rfl⟩, (add_assoc a b x₀).symm, rfl⟩
    · rintro ⟨⟨x₁, u₁⟩, ⟨⟨x₀, u₀⟩, h₀, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨(x₀, u₀), h₀, add_assoc a b x₀, rfl⟩

@[simp, grind =]
lemma vadd_pts_pointConfig (a : Plane) (ω : PointConfig (Plane × Plane)) :
    (a +ᵥ ω).pts = (fun p : Plane × Plane ↦ (a + p.1, p.2)) '' ω.pts := rfl

/-- Planar translation `translateConfig a` is measurable on `PointConfig (Plane × Plane)` for
every `a : Plane`. -/
@[fun_prop]
theorem measurable_translateConfig (a : Plane) : Measurable (translateConfig a) := by
  rw [measurable_pointConfig_iff]
  intro Λ hΛb hΛm
  let f : Plane × Plane → Plane × Plane := fun p ↦ (a + p.1, p.2)
  have hf_cont : Continuous f := by fun_prop
  have hf_inj : Function.Injective f := by
    rintro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (add_left_cancel h.1) h.2
  obtain ⟨R, hR⟩ := hΛb.subset_closedBall ((0, 0) : Plane × Plane)
  let R' : ℝ := ‖a‖ + max R 0
  have hpre_bdd : IsBounded (f ⁻¹' Λ) := by
    refine (Metric.isBounded_closedBall (x := ((0, 0) : Plane × Plane)) (r := R')).subset
      fun ⟨x, u⟩ hp ↦ ?_
    have hball : dist (a + x, u) (0, 0) ≤ R := hR hp
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff] at hball
    have hu : ‖u‖ ≤ R' := by
      calc
        ‖u‖ ≤ max R 0 := hball.2.trans (le_max_left _ _)
        _ ≤ ‖a‖ + max R 0 := le_add_of_nonneg_left (norm_nonneg a)
    have hx : ‖x‖ ≤ R' := by
      have h1 : ‖x‖ ≤ ‖a + x‖ + ‖a‖ := by
        simpa [sub_eq_add_neg] using norm_add_le (a + x) (-a)
      linarith [hball.1, le_max_left R 0]
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff]
    exact ⟨hx, hu⟩
  have heq : (fun ω : PointConfig (Plane × Plane) ↦ ((translateConfig a ω).pts ∩ Λ).ncard) =
      fun ω ↦ (ω.pts ∩ (f ⁻¹' Λ)).ncard := by
    ext ω
    have himg : (translateConfig a ω).pts ∩ Λ = f '' (ω.pts ∩ (f ⁻¹' Λ)) := by
      ext q; simp only [pts_translateConfig, mem_inter_iff, mem_image, mem_preimage]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hΛ⟩
        exact ⟨p, ⟨hp, hΛ⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hΛ⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, hΛ⟩
    rw [himg, hf_inj.injOn.ncard_image]
  rw [heq]
  exact measurable_ncard_inter_of_isBounded hpre_bdd (hΛm.preimage hf_cont.measurable)

/-- Pointwise measurability of the translation action on `PointConfig (Plane × Plane)`. -/
instance instMeasurableConstVAddPlanePointConfig :
    MeasurableConstVAdd Plane (PointConfig (Plane × Plane)) where
  measurable_const_vadd a := measurable_translateConfig a

private lemma isLocallyFiniteSet_image_rotate (θ : ℝ) {S : Set (Plane × Plane)}
    (hS : IsLocallyFiniteSet S) :
    IsLocallyFiniteSet
      ((fun p : Plane × Plane ↦ (EuclideanGeometry.planarRot θ p.1,
        EuclideanGeometry.planarRot θ p.2)) '' S) := by
  rw [isLocallyFiniteSet_iff]
  intro Λ hΛb
  obtain ⟨R, hR⟩ := hΛb.subset_closedBall ((0, 0) : Plane × Plane)
  let R' : ℝ := max R 0
  have hpre : (fun p : Plane × Plane ↦ (EuclideanGeometry.planarRot θ p.1,
      EuclideanGeometry.planarRot θ p.2)) ⁻¹' Λ ⊆
      Metric.closedBall ((0, 0) : Plane × Plane) R' := by
    intro ⟨x, u⟩ hp
    have hball :
        dist (EuclideanGeometry.planarRot θ x, EuclideanGeometry.planarRot θ u) (0, 0) ≤ R :=
      hR hp
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, max_le_iff] at hball
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff]
    exact ⟨hball.1.trans (le_max_left _ _), hball.2.trans (le_max_left _ _)⟩
  have hfin : (S ∩ (fun p : Plane × Plane ↦ (EuclideanGeometry.planarRot θ p.1,
      EuclideanGeometry.planarRot θ p.2)) ⁻¹' Λ).Finite :=
    (isLocallyFiniteSet_iff.mp hS) (Metric.isBounded_closedBall.subset hpre)
  have himg : ((fun p : Plane × Plane ↦ (EuclideanGeometry.planarRot θ p.1,
      EuclideanGeometry.planarRot θ p.2)) '' S) ∩ Λ =
      (fun p : Plane × Plane ↦ (EuclideanGeometry.planarRot θ p.1,
        EuclideanGeometry.planarRot θ p.2)) ''
        (S ∩ (fun p : Plane × Plane ↦ (EuclideanGeometry.planarRot θ p.1,
          EuclideanGeometry.planarRot θ p.2)) ⁻¹' Λ) := by
    ext q; simp only [mem_inter_iff, mem_image, mem_preimage]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hΛ⟩
      exact ⟨p, ⟨hp, hΛ⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hΛ⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, hΛ⟩
  rw [himg]
  exact hfin.image _

/-- Planar rotation `(x, u) ↦ (R_θ x, R_θ u)` acting simultaneously on positions and velocities. -/
def rotateConfig (θ : ℝ) (ω : PointConfig (Plane × Plane)) : PointConfig (Plane × Plane) :=
  ⟨(fun p : Plane × Plane ↦
      (EuclideanGeometry.planarRot θ p.1, EuclideanGeometry.planarRot θ p.2)) '' ω.pts,
    by exact isLocallyFiniteSet_image_rotate θ ω.isLocallyFinite⟩

/-- Definitional unfolding of `rotateConfig`. -/
lemma rotateConfig_def (θ : ℝ) (ω : PointConfig (Plane × Plane)) :
    (rotateConfig θ ω).pts = (fun p : Plane × Plane ↦
      (EuclideanGeometry.planarRot θ p.1, EuclideanGeometry.planarRot θ p.2)) '' ω.pts := rfl

@[simp, grind =]
lemma pts_rotateConfig (θ : ℝ) (ω : PointConfig (Plane × Plane)) :
    (rotateConfig θ ω).pts = (fun p : Plane × Plane ↦
      (EuclideanGeometry.planarRot θ p.1, EuclideanGeometry.planarRot θ p.2)) '' ω.pts := rfl

@[simp, grind =]
lemma rotateConfig_zero (ω : PointConfig (Plane × Plane)) : rotateConfig 0 ω = ω := by
  ext ⟨x, u⟩; simp

lemma rotateConfig_add (θ₁ θ₂ : ℝ) (ω : PointConfig (Plane × Plane)) :
    rotateConfig (θ₁ + θ₂) ω = rotateConfig θ₁ (rotateConfig θ₂ ω) := by
  ext ⟨x, u⟩
  simp only [pts_rotateConfig, mem_image, Prod.ext_iff]
  constructor
  · rintro ⟨⟨x₀, u₀⟩, h₀, rfl, rfl⟩
    exact ⟨(EuclideanGeometry.planarRot θ₂ x₀, EuclideanGeometry.planarRot θ₂ u₀),
      ⟨(x₀, u₀), h₀, rfl, rfl⟩,
      (EuclideanGeometry.planarRot_add θ₁ θ₂ x₀).symm,
      (EuclideanGeometry.planarRot_add θ₁ θ₂ u₀).symm⟩
  · rintro ⟨⟨x₁, u₁⟩, ⟨⟨x₀, u₀⟩, h₀, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨(x₀, u₀), h₀,
      EuclideanGeometry.planarRot_add θ₁ θ₂ x₀,
      EuclideanGeometry.planarRot_add θ₁ θ₂ u₀⟩

/-- Planar rotation `rotateConfig θ` is measurable on `PointConfig (Plane × Plane)` for every
`θ : ℝ`. -/
@[fun_prop]
theorem measurable_rotateConfig (θ : ℝ) : Measurable (rotateConfig θ) := by
  rw [measurable_pointConfig_iff]
  intro Λ hΛb hΛm
  let R := EuclideanGeometry.planarRot θ
  let f : Plane × Plane → Plane × Plane := fun p ↦ (R p.1, R p.2)
  have hf_cont : Continuous f := by fun_prop
  have hf_inj : Function.Injective f := by
    rintro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (R.injective h.1) (R.injective h.2)
  obtain ⟨r, hr⟩ := hΛb.subset_closedBall ((0, 0) : Plane × Plane)
  have hpre_bdd : IsBounded (f ⁻¹' Λ) := by
    refine (Metric.isBounded_closedBall (x := ((0, 0) : Plane × Plane)) (r := r)).subset
      fun ⟨x, u⟩ hp ↦ ?_
    have hball : dist (R x, R u) (0, 0) ≤ r := hr hp
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, max_le_iff] at hball
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff]
    exact ⟨hball.1, hball.2⟩
  have heq : (fun ω : PointConfig (Plane × Plane) ↦ ((rotateConfig θ ω).pts ∩ Λ).ncard) =
      fun ω ↦ (ω.pts ∩ (f ⁻¹' Λ)).ncard := by
    ext ω
    have himg : (rotateConfig θ ω).pts ∩ Λ = f '' (ω.pts ∩ (f ⁻¹' Λ)) := by
      ext q; simp only [pts_rotateConfig, mem_inter_iff, mem_image, mem_preimage]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hΛ⟩
        exact ⟨p, ⟨hp, hΛ⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hΛ⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, hΛ⟩
    rw [himg, hf_inj.injOn.ncard_image]
  rw [heq]
  exact measurable_ncard_inter_of_isBounded hpre_bdd (hΛm.preimage hf_cont.measurable)

/-- **Open problem (ergodic version)**: existence of a translation-invariant, translation-ergodic,
time-invariant probability measure on marked point configurations `PointConfig (Plane × Plane)`
that is almost surely nonempty, uniformly discrete, with uniformly bounded pairwise distinct
velocities, and satisfying the hard-core condition at all times. -/
def OpenProblemErgodic : Prop :=
  ∃ μ : Measure (PointConfig (Plane × Plane)),
    IsProbabilityMeasure μ ∧
    (∃ M : ℝ, 0 < M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, ‖p.2‖ ≤ M) ∧
    (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
      HardCoreAtAllTimes ω) ∧
    (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
    ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ

/-- Definitional unfolding of `OpenProblemErgodic`. -/
lemma openProblemErgodic_def :
    OpenProblemErgodic =
      (∃ μ : Measure (PointConfig (Plane × Plane)),
        IsProbabilityMeasure μ ∧
        (∃ M : ℝ, 0 < M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, ‖p.2‖ ≤ M) ∧
        (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
          HardCoreAtAllTimes ω) ∧
        (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
        ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ) := rfl

/-- Characterization of `OpenProblemErgodic`. -/
lemma openProblemErgodic_iff :
    OpenProblemErgodic ↔
      ∃ μ : Measure (PointConfig (Plane × Plane)),
        IsProbabilityMeasure μ ∧
        (∃ M : ℝ, 0 < M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, ‖p.2‖ ≤ M) ∧
        (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
          HardCoreAtAllTimes ω) ∧
        (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
        ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ := Iff.rfl

/-- **Open problem (isotropic version)**: strengthens `OpenProblemErgodic` by additionally
requiring invariance under simultaneous planar rotations `rotateConfig θ` for all `θ : ℝ`. -/
def OpenProblemIsotropic : Prop :=
  ∃ μ : Measure (PointConfig (Plane × Plane)),
    IsProbabilityMeasure μ ∧
    (∃ M : ℝ, 0 < M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, ‖p.2‖ ≤ M) ∧
    (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
      HardCoreAtAllTimes ω) ∧
    (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
    ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ ∧
    (∀ θ : ℝ, MeasurePreserving (rotateConfig θ) μ μ)

/-- Definitional unfolding of `OpenProblemIsotropic`. -/
lemma openProblemIsotropic_def :
    OpenProblemIsotropic =
      (∃ μ : Measure (PointConfig (Plane × Plane)),
        IsProbabilityMeasure μ ∧
        (∃ M : ℝ, 0 < M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, ‖p.2‖ ≤ M) ∧
        (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
          HardCoreAtAllTimes ω) ∧
        (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
        ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ ∧
        (∀ θ : ℝ, MeasurePreserving (rotateConfig θ) μ μ)) := rfl

/-- Characterization of `OpenProblemIsotropic`. -/
lemma openProblemIsotropic_iff :
    OpenProblemIsotropic ↔
      ∃ μ : Measure (PointConfig (Plane × Plane)),
        IsProbabilityMeasure μ ∧
        (∃ M : ℝ, 0 < M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, ‖p.2‖ ≤ M) ∧
        (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
          HardCoreAtAllTimes ω) ∧
        (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
        ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ ∧
        (∀ θ : ℝ, MeasurePreserving (rotateConfig θ) μ μ) := Iff.rfl

/-- **Open problem (ergodic version with positive lower speed bound)**: variant requiring all
particle speeds to lie almost surely in a deterministic compact interval `[m, M] ⊂ (0, ∞)`. -/
def OpenProblemErgodicWithLowerSpeedBound : Prop :=
  ∃ μ : Measure (PointConfig (Plane × Plane)),
    IsProbabilityMeasure μ ∧
    (∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, m ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ M) ∧
    (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
      HardCoreAtAllTimes ω) ∧
    (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
    ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ

/-- Definitional unfolding of `OpenProblemErgodicWithLowerSpeedBound`. -/
lemma openProblemErgodicWithLowerSpeedBound_def :
    OpenProblemErgodicWithLowerSpeedBound =
      (∃ μ : Measure (PointConfig (Plane × Plane)),
        IsProbabilityMeasure μ ∧
        (∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, m ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ M) ∧
        (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
          HardCoreAtAllTimes ω) ∧
        (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
        ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ) := rfl

/-- Characterization of `OpenProblemErgodicWithLowerSpeedBound`. -/
lemma openProblemErgodicWithLowerSpeedBound_iff :
    OpenProblemErgodicWithLowerSpeedBound ↔
      ∃ μ : Measure (PointConfig (Plane × Plane)),
        IsProbabilityMeasure μ ∧
        (∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, m ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ M) ∧
        (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
          HardCoreAtAllTimes ω) ∧
        (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
        ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ := Iff.rfl

/-- **Open problem (isotropic version with positive lower speed bound)**: isotropic counterpart of
`OpenProblemErgodicWithLowerSpeedBound`. -/
def OpenProblemIsotropicWithLowerSpeedBound : Prop :=
  ∃ μ : Measure (PointConfig (Plane × Plane)),
    IsProbabilityMeasure μ ∧
    (∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, m ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ M) ∧
    (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
      HardCoreAtAllTimes ω) ∧
    (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
    ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ ∧
    (∀ θ : ℝ, MeasurePreserving (rotateConfig θ) μ μ)

/-- Definitional unfolding of `OpenProblemIsotropicWithLowerSpeedBound`. -/
lemma openProblemIsotropicWithLowerSpeedBound_def :
    OpenProblemIsotropicWithLowerSpeedBound =
      (∃ μ : Measure (PointConfig (Plane × Plane)),
        IsProbabilityMeasure μ ∧
        (∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, m ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ M) ∧
        (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
          HardCoreAtAllTimes ω) ∧
        (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
        ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ ∧
        (∀ θ : ℝ, MeasurePreserving (rotateConfig θ) μ μ)) := rfl

/-- Characterization of `OpenProblemIsotropicWithLowerSpeedBound`. -/
lemma openProblemIsotropicWithLowerSpeedBound_iff :
    OpenProblemIsotropicWithLowerSpeedBound ↔
      ∃ μ : Measure (PointConfig (Plane × Plane)),
        IsProbabilityMeasure μ ∧
        (∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, m ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ M) ∧
        (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.InjOn Prod.snd ∧ ω.pts.Nonempty ∧
          HardCoreAtAllTimes ω) ∧
        (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
        ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ ∧
        (∀ θ : ℝ, MeasurePreserving (rotateConfig θ) μ μ) := Iff.rfl

/-- Any solution to the isotropic open problem gives a solution to the ergodic open problem. -/
theorem openProblemIsotropic_imp_ergodic : OpenProblemIsotropic → OpenProblemErgodic := by
  rintro ⟨μ, hprob, hbd, hgood, htime, herg, -⟩
  exact ⟨μ, hprob, hbd, hgood, htime, herg⟩

/-- Any solution to the lower-speed-bounded ergodic open problem gives a solution to
`OpenProblemErgodic`. -/
theorem openProblemErgodicWithLowerSpeedBound_imp_ergodic :
    OpenProblemErgodicWithLowerSpeedBound → OpenProblemErgodic := by
  rintro ⟨μ, hprob, ⟨m, M, hm, hmM, hbd⟩, hgood, htime, herg⟩
  refine ⟨μ, hprob, ⟨M, hm.trans_le hmM, ?_⟩, hgood, htime, herg⟩
  exact hbd.mono fun ω h p hp ↦ (h p hp).2

/-- Any solution to the lower-speed-bounded isotropic open problem gives a solution to
`OpenProblemIsotropic`. -/
theorem openProblemIsotropicWithLowerSpeedBound_imp_isotropic :
    OpenProblemIsotropicWithLowerSpeedBound → OpenProblemIsotropic := by
  rintro ⟨μ, hprob, ⟨m, M, hm, hmM, hbd⟩, hgood, htime, herg, hrot⟩
  refine ⟨μ, hprob, ⟨M, hm.trans_le hmM, ?_⟩, hgood, htime, herg, hrot⟩
  exact hbd.mono fun ω h p hp ↦ (h p hp).2

/-- Any solution to the lower-speed-bounded isotropic open problem gives a solution to
`OpenProblemErgodicWithLowerSpeedBound`. -/
theorem openProblemIsotropicWithLowerSpeedBound_imp_ergodic :
    OpenProblemIsotropicWithLowerSpeedBound → OpenProblemErgodicWithLowerSpeedBound := by
  rintro ⟨μ, hprob, hbd, hgood, htime, herg, -⟩
  exact ⟨μ, hprob, hbd, hgood, htime, herg⟩

private noncomputable def torusQuotMap : Plane →+ UnitAddCircle × UnitAddCircle where
  toFun x := (((x 0 / 2 : ℝ) : UnitAddCircle), ((x 1 / 2 : ℝ) : UnitAddCircle))
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp only [PiLp.add_apply, add_div, AddCircle.coe_add, Prod.fst_add, Prod.snd_add]

private lemma torusQuotMap_surjective : Function.Surjective torusQuotMap := by
  rintro ⟨α, β⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep α
  obtain ⟨b, rfl⟩ := Quotient.exists_rep β
  refine ⟨WithLp.toLp 2 ![2 * a, 2 * b], ?_⟩
  ext <;> simp [torusQuotMap]

private def torusLatticeFiber (p : UnitAddCircle × UnitAddCircle) : Set Plane :=
  {x : Plane | torusQuotMap x = p}

private lemma torusLatticeFiber_isUniformlyDiscreteWith_two (p : UnitAddCircle × UnitAddCircle) :
    Metric.IsUniformlyDiscreteWith 2 (torusLatticeFiber p) := by
  refine ⟨zero_lt_two, fun x hx y hy hxy ↦ ?_⟩
  dsimp only
  have hsub : torusQuotMap (x - y) = 0 := by rw [map_sub, hx, hy, sub_self]
  have h0 : ∃ k₀ : ℤ, k₀ • (1 : ℝ) = (x 0 - y 0) / 2 := by
    rw [← AddCircle.coe_eq_zero_iff (1 : ℝ)]
    simpa [torusQuotMap, sub_div] using congrArg Prod.fst hsub
  have h1 : ∃ k₁ : ℤ, k₁ • (1 : ℝ) = (x 1 - y 1) / 2 := by
    rw [← AddCircle.coe_eq_zero_iff (1 : ℝ)]
    simpa [torusQuotMap, sub_div] using congrArg Prod.snd hsub
  obtain ⟨k₀, hk₀⟩ := h0
  obtain ⟨k₁, hk₁⟩ := h1
  rw [zsmul_eq_mul, mul_one] at hk₀ hk₁
  have hk₀' : x 0 - y 0 = 2 * (k₀ : ℝ) := by linarith
  have hk₁' : x 1 - y 1 = 2 * (k₁ : ℝ) := by linarith
  have hk_ne : k₀ ≠ 0 ∨ k₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hxy
    ext i; fin_cases i
    · have : x 0 - y 0 = 0 := by simp [hk₀', hcon.1]
      exact sub_eq_zero.mp this
    · have : x 1 - y 1 = 0 := by simp [hk₁', hcon.2]
      exact sub_eq_zero.mp this
  have hsq : (2 : ℝ) ^ 2 ≤ dist x y ^ 2 := by
    rw [plane_dist_sq_eq, hk₀', hk₁']
    have hsum : (1 : ℝ) ≤ (k₀ : ℝ) ^ 2 + (k₁ : ℝ) ^ 2 := by
      rcases hk_ne with hk0 | hk1
      · have hk0' : k₀ ≤ -1 ∨ 1 ≤ k₀ := by omega
        have : (1 : ℝ) ≤ (k₀ : ℝ) ^ 2 := by
          rcases hk0' with h | h
          · have h' : (k₀ : ℝ) ≤ -1 := by exact_mod_cast h
            nlinarith
          · have h' : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast h
            nlinarith
        linarith [sq_nonneg (k₁ : ℝ)]
      · have hk1' : k₁ ≤ -1 ∨ 1 ≤ k₁ := by omega
        have : (1 : ℝ) ≤ (k₁ : ℝ) ^ 2 := by
          rcases hk1' with h | h
          · have h' : (k₁ : ℝ) ≤ -1 := by exact_mod_cast h
            nlinarith
          · have h' : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast h
            nlinarith
        linarith [sq_nonneg (k₀ : ℝ)]
    nlinarith
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma isLocallyFiniteSet_zeroVelFiber (p : UnitAddCircle × UnitAddCircle) :
    IsLocallyFiniteSet {q : Plane × Plane | q.1 ∈ torusLatticeFiber p ∧ q.2 = 0} := by
  rw [isLocallyFiniteSet_iff]
  intro Λ hΛb
  obtain ⟨R, hR⟩ := hΛb.subset_closedBall ((0, 0) : Plane × Plane)
  let S₀ : Set Plane := torusLatticeFiber p ∩ Metric.closedBall 0 R
  have hS₀ : S₀.Finite :=
    isUniformlyDiscreteWith_finite_inter_closedBall
      (torusLatticeFiber_isUniformlyDiscreteWith_two p) 0 R
  refine (hS₀.image fun x : Plane ↦ (x, (0 : Plane))).subset ?_
  rintro ⟨x, u⟩ ⟨⟨hx, rfl⟩, hΛ⟩
  have hball : dist (x, (0 : Plane)) (0, 0) ≤ R := hR hΛ
  rw [Prod.dist_eq, max_le_iff] at hball
  exact ⟨x, ⟨hx, hball.1⟩, rfl⟩

private noncomputable def zeroVelConfig (p : UnitAddCircle × UnitAddCircle) :
    PointConfig (Plane × Plane) :=
  ⟨{q : Plane × Plane | q.1 ∈ torusLatticeFiber p ∧ q.2 = 0}, isLocallyFiniteSet_zeroVelFiber p⟩

private lemma measurable_zeroVelConfig : Measurable zeroVelConfig := by
  classical
  rw [measurable_pointConfig_iff]
  intro Λ hΛb hΛm
  let A : Set Plane := {x : Plane | (x, (0 : Plane)) ∈ Λ}
  have hAm : MeasurableSet A :=
    hΛm.preimage (measurable_id.prodMk measurable_const)
  obtain ⟨R, hR⟩ := hΛb.subset_closedBall ((0, 0) : Plane × Plane)
  let e : UnitAddCircle ≃ᵐ Ico (0 : ℝ) (0 + 1) := AddCircle.measurableEquivIco 1 0
  let lift : UnitAddCircle → ℝ := fun α ↦ (e α : ℝ)
  have hlift_meas : Measurable lift := measurable_subtype_coe.comp e.measurable
  have hlift_coe (α : UnitAddCircle) : ((lift α : ℝ) : UnitAddCircle) = α := by
    change ((AddCircle.equivIco (1 : ℝ) 0 α : ℝ) : UnitAddCircle) = α
    exact AddCircle.coe_equivIco
  have hlift_bounds (α : UnitAddCircle) : 0 ≤ lift α ∧ lift α < 1 := by
    simpa [lift, zero_add] using (e α).2
  let N : ℤ := ⌈max R 0 / 2⌉ + 2
  let F : Finset (ℤ × ℤ) := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  let pt (p : UnitAddCircle × UnitAddCircle) (k : ℤ × ℤ) : Plane :=
    WithLp.toLp 2 ![2 * (lift p.1 + k.1), 2 * (lift p.2 + k.2)]
  have hpt_fiber (p : UnitAddCircle × UnitAddCircle) (k : ℤ × ℤ) :
      pt p k ∈ torusLatticeFiber p := by
    change torusQuotMap (pt p k) = p
    ext
    · simp [torusQuotMap, pt, hlift_coe]
    · simp [torusQuotMap, pt, hlift_coe]
  have hpt_inj (p : UnitAddCircle × UnitAddCircle) : Function.Injective (pt p) := by
    intro k₁ k₂ hk
    have h0 := congrArg (fun x : Plane ↦ x 0) hk
    have h1 := congrArg (fun x : Plane ↦ x 1) hk
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hk0 : k₁.1 = k₂.1 := by exact_mod_cast (by linarith : (k₁.1 : ℝ) = k₂.1)
    have hk1 : k₁.2 = k₂.2 := by exact_mod_cast (by linarith : (k₁.2 : ℝ) = k₂.2)
    exact Prod.ext hk0 hk1
  have heq : (fun p : UnitAddCircle × UnitAddCircle ↦ ((zeroVelConfig p).pts ∩ Λ).ncard) =
      fun p ↦ ∑ k ∈ F, if pt p k ∈ A then 1 else 0 := by
    ext p
    have himg : (zeroVelConfig p).pts ∩ Λ =
        (fun x : Plane ↦ (x, (0 : Plane))) ''
          (pt p '' {k : ℤ × ℤ | k ∈ F ∧ pt p k ∈ A}) := by
      ext ⟨x, u⟩
      simp only [zeroVelConfig, PointConfig.pts_mk, mem_inter_iff, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨⟨hx, hu⟩, hΛ⟩
        subst hu
        have hball : dist (x, (0 : Plane)) (0, 0) ≤ R := hR hΛ
        rw [Prod.dist_eq, dist_zero_right, dist_zero_right, norm_zero, max_le_iff] at hball
        have hx_norm : ‖x‖ ≤ max R 0 := hball.1.trans (le_max_left _ _)
        have hx0_abs : |x 0| ≤ max R 0 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hx_norm
        have hx1_abs : |x 1| ≤ max R 0 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 1).trans hx_norm
        have hsub : torusQuotMap (x - pt p (0, 0)) = 0 := by
          rw [map_sub, hx, hpt_fiber p (0, 0), sub_self]
        have h0 : ∃ k₀ : ℤ, k₀ • (1 : ℝ) = x 0 / 2 - lift p.1 := by
          rw [← AddCircle.coe_eq_zero_iff (1 : ℝ)]
          have hf := congrArg Prod.fst hsub
          simpa [torusQuotMap, pt, sub_div, mul_div_cancel_left₀ _ two_ne_zero] using hf
        have h1 : ∃ k₁ : ℤ, k₁ • (1 : ℝ) = x 1 / 2 - lift p.2 := by
          rw [← AddCircle.coe_eq_zero_iff (1 : ℝ)]
          have hs := congrArg Prod.snd hsub
          simpa [torusQuotMap, pt, sub_div, mul_div_cancel_left₀ _ two_ne_zero] using hs
        obtain ⟨k₀, hk₀⟩ := h0
        obtain ⟨k₁, hk₁⟩ := h1
        rw [zsmul_eq_mul, mul_one] at hk₀ hk₁
        have hceil : max R 0 / 2 ≤ (⌈max R 0 / 2⌉ : ℝ) := Int.le_ceil _
        have hlb0 : -max R 0 ≤ x 0 := (abs_le.mp hx0_abs).1
        have hub0 : x 0 ≤ max R 0 := (abs_le.mp hx0_abs).2
        have hlb1 : -max R 0 ≤ x 1 := (abs_le.mp hx1_abs).1
        have hub1 : x 1 ≤ max R 0 := (abs_le.mp hx1_abs).2
        have hk₀_le : k₀ ≤ N := by
          have : (k₀ : ℝ) ≤ (N : ℝ) := by
            dsimp [N]; push_cast; linarith [(hlift_bounds p.1).1]
          exact_mod_cast this
        have hN_le_k₀ : -N ≤ k₀ := by
          have : (-N : ℝ) ≤ (k₀ : ℝ) := by
            dsimp [N]; push_cast; linarith [(hlift_bounds p.1).2]
          exact_mod_cast this
        have hk₁_le : k₁ ≤ N := by
          have : (k₁ : ℝ) ≤ (N : ℝ) := by
            dsimp [N]; push_cast; linarith [(hlift_bounds p.2).1]
          exact_mod_cast this
        have hN_le_k₁ : -N ≤ k₁ := by
          have : (-N : ℝ) ≤ (k₁ : ℝ) := by
            dsimp [N]; push_cast; linarith [(hlift_bounds p.2).2]
          exact_mod_cast this
        have hx_eq : pt p (k₀, k₁) = x := by
          ext i; fin_cases i
          · simp [pt]; linarith
          · simp [pt]; linarith
        refine ⟨x, ⟨(k₀, k₁), ⟨?_, ?_⟩, hx_eq⟩, rfl⟩
        · exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hN_le_k₀, hk₀_le⟩, Finset.mem_Icc.mpr ⟨hN_le_k₁, hk₁_le⟩⟩)
        · exact hx_eq.symm ▸ hΛ
      · rintro ⟨y, ⟨k, ⟨_, hkA⟩, rfl⟩, hy⟩
        cases hy
        exact ⟨⟨hpt_fiber p k, rfl⟩, hkA⟩
    have hinj0 : Function.Injective (fun x : Plane ↦ (x, (0 : Plane))) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).1
    rw [himg, hinj0.injOn.ncard_image, (hpt_inj p).injOn.ncard_image]
    have hfilt : {k : ℤ × ℤ | k ∈ F ∧ pt p k ∈ A} = ↑(F.filter fun k ↦ pt p k ∈ A) := by
      ext k; simp
    rw [hfilt, Set.ncard_coe_finset, Finset.card_filter]
  rw [heq]
  have hpt_meas (k : ℤ × ℤ) : Measurable (fun p ↦ pt p k) := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact measurable_const.mul ((hlift_meas.comp measurable_fst).add measurable_const)
    · exact measurable_const.mul ((hlift_meas.comp measurable_snd).add measurable_const)
  exact Finset.measurable_sum F fun k _ ↦
    Measurable.ite (hAm.preimage (hpt_meas k)) measurable_const measurable_const

/-- **Stationary zero-velocity remark witness**: if pairwise distinctness of velocities is dropped,
pushing forward Haar probability measure on the torus `ℝ² / 2ℤ²` to stationary marked
configurations `{((x, 0)) : x ∈ c + 2ℤ²}` yields a translation-invariant, translation-ergodic,
time-invariant probability measure supported on nonempty uniformly discrete hard-core configurations
with bounded (zero) velocities. -/
theorem exists_ergodic_timeInvariant_hardCore_zeroVel :
    ∃ μ : Measure (PointConfig (Plane × Plane)),
      IsProbabilityMeasure μ ∧
      (∃ M : ℝ, 0 < M ∧ ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, ‖p.2‖ ≤ M) ∧
      (∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.Nonempty ∧ HardCoreAtAllTimes ω ∧
        ∀ p ∈ ω.pts, p.2 = 0) ∧
      (∀ t : ℝ, MeasurePreserving (timeEvolveConfig t) μ μ) ∧
      ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ := by
  let ν : Measure (UnitAddCircle × UnitAddCircle) := volume
  have hprob_circle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hprob_ν : IsProbabilityMeasure ν :=
    ⟨by
      change (volume : Measure (UnitAddCircle × UnitAddCircle)) univ = 1
      rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod, UnitAddCircle.measure_univ,
        one_mul]⟩
  let μ : Measure (PointConfig (Plane × Plane)) := Measure.map zeroVelConfig ν
  have hprob_μ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_zeroVelConfig.aemeasurable).mpr hprob_ν
  have hmp_zero : MeasurePreserving zeroVelConfig ν μ := ⟨measurable_zeroVelConfig, rfl⟩
  let E₁ : Set (PointConfig (Plane × Plane)) :=
    {ω | ω.pts ∩ {p : Plane × Plane | p.2 ≠ 0} = ∅}
  let E₂ : Set (PointConfig (Plane × Plane)) := {ω | ω.pts ∩ univ = ∅}ᶜ
  let ballPt (q : ℚ × ℚ) : Set (Plane × Plane) :=
    Metric.ball (WithLp.toLp 2 ![(q.1 : ℝ), (q.2 : ℝ)]) (1 / 2) ×ˢ univ
  let E₃ : Set (PointConfig (Plane × Plane)) :=
    ⋂ q : ℚ × ℚ, {ω | (ω.pts ∩ ballPt q).encard ≤ 1}
  let E : Set (PointConfig (Plane × Plane)) := E₁ ∩ E₂ ∩ E₃
  have hE₁ : MeasurableSet E₁ :=
    measurableSet_pts_inter_eq_empty
      ((measurableSet_singleton (0 : Plane)).compl.preimage measurable_snd)
  have hE₂ : MeasurableSet E₂ := (measurableSet_pts_inter_eq_empty MeasurableSet.univ).compl
  have hE₃ : MeasurableSet E₃ := by
    refine MeasurableSet.iInter fun q ↦ ?_
    exact (measurable_encard_inter_pointConfig (A := ballPt q)
      (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ))
      (MeasurableSet.of_discrete (s := {n : ℕ∞ | n ≤ 1}))
  have hE_meas : MeasurableSet E := (hE₁.inter hE₂).inter hE₃
  have hzero_mem (p : UnitAddCircle × UnitAddCircle) : zeroVelConfig p ∈ E := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext ⟨x, u⟩
      simp only [zeroVelConfig, PointConfig.pts_mk, mem_inter_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_and]
      intro hxu
      exact fun hu ↦ hu hxu.2
    · obtain ⟨x, hx⟩ := torusQuotMap_surjective p
      simp only [E₂, mem_compl_iff, mem_ofPred_eq, inter_univ]
      intro hemp
      have hmem : (x, (0 : Plane)) ∈ (zeroVelConfig p).pts := ⟨hx, rfl⟩
      rw [hemp] at hmem
      exact hmem
    · rw [mem_iInter]
      intro q
      rw [mem_ofPred_eq, Set.encard_le_one_iff_subsingleton]
      rintro ⟨x₁, u₁⟩ ⟨⟨hx₁, rfl⟩, hball₁⟩ ⟨x₂, u₂⟩ ⟨⟨hx₂, rfl⟩, hball₂⟩
      by_contra hne
      have hxne : x₁ ≠ x₂ := fun h ↦ hne (Prod.ext h rfl)
      have hdist2 : 2 ≤ dist x₁ x₂ :=
        (torusLatticeFiber_isUniformlyDiscreteWith_two p).2 hx₁ hx₂ hxne
      have hdist1 : dist x₁ x₂ < 1 := by
        let c : Plane := WithLp.toLp 2 ![(q.1 : ℝ), (q.2 : ℝ)]
        have h1 : dist x₁ c < 1 / 2 := (mem_prod.mp hball₁).1
        have h2 : dist x₂ c < 1 / 2 := (mem_prod.mp hball₂).1
        calc
          dist x₁ x₂ ≤ dist x₁ c + dist c x₂ := dist_triangle x₁ c x₂
          _ = dist x₁ c + dist x₂ c := by rw [dist_comm c x₂]
          _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
          _ = 1 := by norm_num
      linarith
  have hE_ae : ∀ᵐ ω ∂μ, ω ∈ E := by
    rw [ae_iff]
    change μ Eᶜ = 0
    rw [Measure.map_apply measurable_zeroVelConfig hE_meas.compl]
    have hpre : zeroVelConfig ⁻¹' Eᶜ = ∅ := by
      ext p
      simp [hzero_mem p]
    rw [hpre, measure_empty]
  have hgood_of_mem {ω : PointConfig (Plane × Plane)} (hω : ω ∈ E) :
      IsMarkedConfiguration ω ∧ ω.pts.Nonempty ∧ HardCoreAtAllTimes ω ∧
        ∀ p ∈ ω.pts, p.2 = 0 := by
    rcases hω with ⟨⟨hω₁, hω₂⟩, hω₃⟩
    have hvel : ∀ p ∈ ω.pts, p.2 = 0 := by
      intro p hp
      by_contra hne
      have hmem : p ∈ ω.pts ∩ {q : Plane × Plane | q.2 ≠ 0} := ⟨hp, hne⟩
      rw [show ω.pts ∩ {q : Plane × Plane | q.2 ≠ 0} = ∅ from hω₁] at hmem
      exact hmem
    have hne : ω.pts.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      apply hω₂
      simp [hemp]
    have hhard : HardCoreAtAllTimes ω := by
      intro t p hp q hq hpq
      have hp2 : p.2 = 0 := hvel p hp
      have hq2 : q.2 = 0 := hvel q hq
      rw [hp2, hq2, smul_zero, add_zero, add_zero]
      by_contra! hlt
      let m : Plane := (1 / 2 : ℝ) • (p.1 + q.1)
      let ε : ℝ := (1 - ‖p.1 - q.1‖) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := by positivity
      obtain ⟨r₀, hr₀_lo, hr₀_hi⟩ := exists_rat_btwn (show m 0 - δ < m 0 by linarith)
      have hr0 : |(r₀ : ℝ) - m 0| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      obtain ⟨r₁, hr₁_lo, hr₁_hi⟩ := exists_rat_btwn (show m 1 - δ < m 1 by linarith)
      have hr1 : |(r₁ : ℝ) - m 1| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      let c : Plane := WithLp.toLp 2 ![(r₀ : ℝ), (r₁ : ℝ)]
      have hcm : dist c m < ε := by
        have hsq : dist c m ^ 2 < ε ^ 2 := by
          rw [plane_dist_sq_eq]
          have h0sq : (c 0 - m 0) ^ 2 < δ ^ 2 := by
            rw [← sq_abs (c 0 - m 0)]
            exact sq_lt_sq' (by linarith [abs_nonneg (c 0 - m 0)]) (by simpa [c] using hr0)
          have h1sq : (c 1 - m 1) ^ 2 < δ ^ 2 := by
            rw [← sq_abs (c 1 - m 1)]
            exact sq_lt_sq' (by linarith [abs_nonneg (c 1 - m 1)]) (by simpa [c] using hr1)
          have hδsq : 2 * δ ^ 2 < ε ^ 2 := by dsimp [δ]; nlinarith
          linarith
        nlinarith [dist_nonneg (x := c) (y := m)]
      have hpm : dist p.1 m = ‖p.1 - q.1‖ / 2 := by
        rw [dist_eq_norm, show p.1 - m = (1 / 2 : ℝ) • (p.1 - q.1) by simp [m]; module,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      have hqm : dist q.1 m = ‖p.1 - q.1‖ / 2 := by
        rw [dist_eq_norm, show q.1 - m = (1 / 2 : ℝ) • (q.1 - p.1) by simp [m]; module,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_sub_rev]
        ring
      have hpc : dist p.1 c < 1 / 2 := by
        calc
          dist p.1 c ≤ dist p.1 m + dist m c := dist_triangle p.1 m c
          _ = dist p.1 m + dist c m := by rw [dist_comm m c]
          _ < ‖p.1 - q.1‖ / 2 + ε := add_lt_add_of_le_of_lt hpm.le hcm
          _ = 1 / 2 := by dsimp [ε]; ring
      have hqc : dist q.1 c < 1 / 2 := by
        calc
          dist q.1 c ≤ dist q.1 m + dist m c := dist_triangle q.1 m c
          _ = dist q.1 m + dist c m := by rw [dist_comm m c]
          _ < ‖p.1 - q.1‖ / 2 + ε := add_lt_add_of_le_of_lt hqm.le hcm
          _ = 1 / 2 := by dsimp [ε]; ring
      have hsub := Set.encard_le_one_iff_subsingleton.mp ((mem_iInter.mp hω₃) (r₀, r₁))
      have hp_mem : p ∈ ω.pts ∩ ballPt (r₀, r₁) := ⟨hp, mem_prod.mpr ⟨hpc, mem_univ _⟩⟩
      have hq_mem : q ∈ ω.pts ∩ ballPt (r₀, r₁) := ⟨hq, mem_prod.mpr ⟨hqc, mem_univ _⟩⟩
      exact hpq (hsub hp_mem hq_mem)
    exact ⟨hhard.isMarkedConfiguration, hne, hhard, hvel⟩
  have hgood_ae : ∀ᵐ ω ∂μ, IsMarkedConfiguration ω ∧ ω.pts.Nonempty ∧
      HardCoreAtAllTimes ω ∧ ∀ p ∈ ω.pts, p.2 = 0 :=
    hE_ae.mono fun _ hω ↦ hgood_of_mem hω
  have hbd_ae : ∀ᵐ ω ∂μ, ∀ p ∈ ω.pts, ‖p.2‖ ≤ 1 := by
    refine hgood_ae.mono fun ω hω p hp ↦ ?_
    rw [hω.2.2.2 p hp, norm_zero]
    exact zero_le_one
  have htime_fix (t : ℝ) (p : UnitAddCircle × UnitAddCircle) :
      timeEvolveConfig t (zeroVelConfig p) = zeroVelConfig p := by
    ext ⟨x, u⟩
    simp only [pts_timeEvolveConfig, mem_image, zeroVelConfig, PointConfig.pts_mk, mem_ofPred_eq,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨x₀, u₀⟩, ⟨hx₀, rfl⟩, rfl, rfl⟩
      simpa using hx₀
    · rintro ⟨hx, rfl⟩
      exact ⟨(x, 0), ⟨hx, rfl⟩, by simp, rfl⟩
  have htime (t : ℝ) : MeasurePreserving (timeEvolveConfig t) μ μ := by
    refine ⟨measurable_timeEvolveConfig t, ?_⟩
    change Measure.map (timeEvolveConfig t) (Measure.map zeroVelConfig ν) =
      Measure.map zeroVelConfig ν
    rw [Measure.map_map (measurable_timeEvolveConfig t) measurable_zeroVelConfig]
    have hcomp : timeEvolveConfig t ∘ zeroVelConfig = zeroVelConfig :=
      funext (htime_fix t)
    rw [hcomp]
  have htrans (a : Plane) (p : UnitAddCircle × UnitAddCircle) :
      a +ᵥ zeroVelConfig p = zeroVelConfig (torusQuotMap a + p) := by
    ext ⟨x, u⟩
    simp only [vadd_pts_pointConfig, mem_image, zeroVelConfig, PointConfig.pts_mk, mem_ofPred_eq,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨x₀, u₀⟩, ⟨hx₀, rfl⟩, rfl, rfl⟩
      refine ⟨?_, rfl⟩
      change torusQuotMap (a + x₀) = torusQuotMap a + p
      rw [map_add, show torusQuotMap x₀ = p from hx₀]
    · rintro ⟨hx, rfl⟩
      refine ⟨(x - a, 0), ⟨?_, rfl⟩, by simp, rfl⟩
      change torusQuotMap (x - a) = p
      rw [map_sub, show torusQuotMap x = torusQuotMap a + p from hx, add_sub_cancel_left]
  have hmeasNeg_circle : MeasurableNeg UnitAddCircle :=
    ⟨QuotientAddGroup.measurable_from_quotient.mpr (AddCircle.measurable_mk'.comp measurable_neg)⟩
  have hmeasAdd₂_circle : MeasurableAdd₂ UnitAddCircle := by
    let e := AddCircle.measurableEquivIco (1 : ℝ) 0
    refine ⟨?_⟩
    have heq : (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 + p.2) =
        fun p ↦ (((e p.1 : ℝ) + (e p.2 : ℝ) : ℝ) : UnitAddCircle) := by
      ext p
      rw [AddCircle.coe_add]
      have h1 : ((e p.1 : ℝ) : UnitAddCircle) = p.1 := by
        change ((AddCircle.equivIco (1 : ℝ) 0 p.1 : ℝ) : UnitAddCircle) = p.1
        exact AddCircle.coe_equivIco
      have h2 : ((e p.2 : ℝ) : UnitAddCircle) = p.2 := by
        change ((AddCircle.equivIco (1 : ℝ) 0 p.2 : ℝ) : UnitAddCircle) = p.2
        exact AddCircle.coe_equivIco
      rw [h1, h2]
    rw [heq]
    exact AddCircle.measurable_mk'.comp
      ((measurable_subtype_coe.comp (e.measurable.comp measurable_fst)).add
        (measurable_subtype_coe.comp (e.measurable.comp measurable_snd)))
  have hmeasNeg : MeasurableNeg (UnitAddCircle × UnitAddCircle) :=
    ⟨(measurable_neg.comp measurable_fst).prodMk (measurable_neg.comp measurable_snd)⟩
  have hmeasAdd₂ : MeasurableAdd₂ (UnitAddCircle × UnitAddCircle) :=
    ⟨((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd))⟩
  have hν_inv : Measure.IsAddLeftInvariant ν := by
    change Measure.IsAddLeftInvariant (volume : Measure (UnitAddCircle × UnitAddCircle))
    rw [Measure.volume_eq_prod]
    infer_instance
  have hvadd_inv : VAddInvariantMeasure Plane (PointConfig (Plane × Plane)) μ := by
    refine ⟨fun a s hs ↦ ?_⟩
    change μ ((a +ᵥ ·) ⁻¹' s) = μ s
    dsimp only [μ]
    rw [Measure.map_apply measurable_zeroVelConfig (hs.preimage (measurable_const_vadd a)),
      Measure.map_apply measurable_zeroVelConfig hs]
    have hpre : zeroVelConfig ⁻¹' ((a +ᵥ ·) ⁻¹' s) =
        (torusQuotMap a + ·) ⁻¹' (zeroVelConfig ⁻¹' s) := by
      ext p
      simp [htrans a p]
    rw [hpre]
    have hinv_map := hν_inv.map_add_left_eq_self (torusQuotMap a)
    calc
      ν ((torusQuotMap a + ·) ⁻¹' (zeroVelConfig ⁻¹' s))
          = (Measure.map (torusQuotMap a + ·) ν) (zeroVelConfig ⁻¹' s) := by
            rw [Measure.map_apply (measurable_const_add _) (hs.preimage measurable_zeroVelConfig)]
      _ = ν (zeroVelConfig ⁻¹' s) := by rw [hinv_map]
  have herg_ν : ErgodicVAdd (UnitAddCircle × UnitAddCircle) (UnitAddCircle × UnitAddCircle) ν :=
    inferInstance
  have herg : ErgodicVAdd Plane (PointConfig (Plane × Plane)) μ := by
    refine ⟨fun {s} hs hinv ↦ ?_⟩
    have ht_meas : MeasurableSet (zeroVelConfig ⁻¹' s) := hs.preimage measurable_zeroVelConfig
    have ht_inv : ∀ g : UnitAddCircle × UnitAddCircle,
        (g +ᵥ ·) ⁻¹' (zeroVelConfig ⁻¹' s) =ᵐ[ν] (zeroVelConfig ⁻¹' s) := by
      intro g
      obtain ⟨a, ha⟩ := torusQuotMap_surjective g
      have hpre_eq : (g +ᵥ ·) ⁻¹' (zeroVelConfig ⁻¹' s) =
          zeroVelConfig ⁻¹' ((a +ᵥ ·) ⁻¹' s) := by
        ext p
        simp [htrans a p, ha, vadd_eq_add]
      rw [hpre_eq]
      exact Filter.Tendsto.eventually hmp_zero.quasiMeasurePreserving.tendsto_ae (hinv a)
    exact (hmp_zero.aeconst_preimage hs.nullMeasurableSet).mp
      (herg_ν.aeconst_of_forall_preimage_vadd_ae_eq ht_meas ht_inv)
  exact ⟨μ, hprob_μ, ⟨1, zero_lt_one, hbd_ae⟩, hgood_ae, htime, herg⟩

end PointConfigOpenProblem

end Papers.arxiv_2605_23575
