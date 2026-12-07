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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Integer-Lattice Non-Colliding Billiards

Formalization of the integer-lattice construction for non-colliding planar billiards in
`EuclideanSpace ℝ (Fin 2)` from Section 2 of *Non-colliding billiards in the plane*
(`arXiv:2605.23575`), under standard Lean axioms.

## Main declarations

* Quarter-turn rotation and exact two-particle closest-approach distance:
  `rot90Matrix`, `rot90LI_eq_mulVec`, `closestApproachDist`, `closestApproachDist_eq_infDist_span`,
  `isLeast_closestApproachDist`, `closestApproachDist_eq_abs_inner_rot90_div`, and the
  equivalences relating velocity assignments `v` and rotated maps `w = rot90LI ∘ v`.
* The discrete separation question:
  `QuestionDiscreteFor`, `QuestionDiscrete`, and `questionDiscreteFor_iff_exists_velocity`.
* The integer-lattice separation theorem:
  `intLatticePt`, `intLatticeSet`, `isUniformlyDiscreteWith_one_intLatticeSet`, `latticeSepMap`,
  `latticeSepMap_theorem`, and `questionDiscreteFor_intLatticeSet`.
* Non-colliding velocities and Galilean shift on the integer lattice:
  `arctanLatticeSep`, `arctanLatticeVel`, `arctanLatticeVelPlane`,
  `one_le_closestApproachDist_arctanLatticeVel`, `arctanLatticeVelPlane_disjoint_closedBall`,
  `galilean_shift_sSup_bounds`, `explicitShiftedVel`, `corollary_lattice_billiards_shifted`, and
  `corollary_lattice_billiards`.

## Source correspondence

From `rods2__1_.tex` (Section 2, `arXiv:2605.23575`):

* Rotation `I` and closest-approach formula (`\eqref{eq:separation-condition}`):
  `rot90Matrix`, `rot90LI_eq_mulVec`, `closestApproachDist`, `closestApproachDist_eq_infDist_span`,
  `isLeast_closestApproachDist`, `closestApproachDist_eq_abs_inner_rot90_div`,
  `injOn_and_le_closestApproachDist_iff`, `injOn_and_lt_closestApproachDist_of_strictSep`.
* Question 2.1 (`\label{q:discrete}`): `QuestionDiscreteFor`, `QuestionDiscrete`,
  `questionDiscreteFor_intLatticeSet`.
* Theorem 2.2 (`\label{thm:lattice}`): `intLatticePt`, `intLatticeSet`,
  `isUniformlyDiscreteWith_one_intLatticeSet`, `latticeSepMap`, `latticeSepMap_theorem`.
* Corollary 2.4 (`\label{cor:lattice-billiards}`): `arctanLatticeSep`, `arctanLatticeVel`,
  `arctanLatticeVelPlane`, `arctanLatticeVelPlane_disjoint_closedBall`,
  `galilean_shift_sSup_bounds`, `explicitShiftedVel`, `corollary_lattice_billiards_shifted`,
  `corollary_lattice_billiards`.
-/

@[expose] public section

namespace Papers.arxiv_2605_23575

open scoped Real InnerProductSpace

/-! ### Quarter-Turn Rotation and Two-Particle Closest-Approach Distance -/

section ClosestApproach

private lemma rot90LI_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.rot90LI v 0 = -v 1 := by
  simp

private lemma rot90LI_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.rot90LI v 1 = v 0 := by
  simp

private lemma rot90LI_rot90LI (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.rot90LI (EuclideanGeometry.rot90LI v) = -v := by
  simp

/-- `EuclideanGeometry.rot90LI` agrees with counterclockwise rotation by `π / 2`. -/
private lemma rot90LI_eq_planarRot :
    EuclideanGeometry.rot90LI = EuclideanGeometry.planarRot (Real.pi / 2) :=
  EuclideanGeometry.planarRot_pi_div_two.symm

/-- The `2 × 2` quarter-turn rotation matrix `[[0, -1], [1, 0]]`. -/
def rot90Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), -1], ![1, 0]]

/-- Definitional unfolding of `rot90Matrix`. -/
theorem rot90Matrix_def :
    rot90Matrix = Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := rfl

/-- Coordinatewise agreement between `EuclideanGeometry.rot90LI` and `rot90Matrix.mulVec`. -/
theorem rot90LI_eq_mulVec (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    EuclideanGeometry.rot90LI v i = rot90Matrix.mulVec v i := by
  fin_cases i <;>
    simp [rot90Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Vector agreement between `EuclideanGeometry.rot90LI` and `rot90Matrix.mulVec`. -/
theorem rot90LI_eq_toLp_mulVec (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.rot90LI v = WithLp.toLp 2 (rot90Matrix.mulVec v) := by
  ext i
  exact rot90LI_eq_mulVec v i

/-- The square of `rot90Matrix` is `-1`. -/
theorem rot90Matrix_sq : rot90Matrix * rot90Matrix = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot90Matrix_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- A vector `w` is the quarter-turn image `rot90LI v` iff `v = -rot90LI w`. -/
theorem rot90LI_eq_iff (v w : EuclideanSpace ℝ (Fin 2)) :
    w = EuclideanGeometry.rot90LI v ↔ v = -EuclideanGeometry.rot90LI w := by
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

/-- The infimal Euclidean distance over all times `t : ℝ` between two particles starting at
`x, y : ℝ²` with constant velocities `vx, vy : ℝ²`. -/
noncomputable def closestApproachDist (x y vx vy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (Set.range fun t : ℝ ↦ ‖(x + t • vx) - (y + t • vy)‖)

/-- Definitional unfolding of `closestApproachDist`. -/
theorem closestApproachDist_def (x y vx vy : EuclideanSpace ℝ (Fin 2)) :
    closestApproachDist x y vx vy =
      sInf (Set.range fun t : ℝ ↦ ‖(x + t • vx) - (y + t • vy)‖) := rfl

/-- Characterization of `closestApproachDist` as an `iInf` over `t : ℝ`. -/
theorem closestApproachDist_eq_iInf (x y vx vy : EuclideanSpace ℝ (Fin 2)) :
    closestApproachDist x y vx vy = ⨅ t : ℝ, ‖(x + t • vx) - (y + t • vy)‖ := rfl

/-- Rewriting the moving separation as `(x - y) + t • (vx - vy)`. -/
theorem closestApproachDist_eq_sub (x y vx vy : EuclideanSpace ℝ (Fin 2)) :
    closestApproachDist x y vx vy =
      sInf (Set.range fun t : ℝ ↦ ‖(x - y) + t • (vx - vy)‖) := by
  simp only [closestApproachDist_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  refine exists_congr fun t ↦ ?_
  have hvec : (x + t • vx) - (y + t • vy) = (x - y) + t • (vx - vy) := by
    rw [smul_sub]
    abel
  rw [hvec]

/-- `closestApproachDist` is always nonnegative. -/
theorem closestApproachDist_nonneg (x y vx vy : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ closestApproachDist x y vx vy := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨t, rfl⟩
  exact norm_nonneg _

private lemma closestApproachDist_bddBelow (x y vx vy : EuclideanSpace ℝ (Fin 2)) :
    BddBelow (Set.range fun t : ℝ ↦ ‖(x + t • vx) - (y + t • vy)‖) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩

/-- `closestApproachDist` bounds the particle separation from below at every time `t : ℝ`. -/
theorem closestApproachDist_le (x y vx vy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    closestApproachDist x y vx vy ≤ ‖(x + t • vx) - (y + t • vy)‖ :=
  csInf_le (closestApproachDist_bddBelow x y vx vy) ⟨t, rfl⟩

/-- Characterization of lower bounds on `closestApproachDist` across all times `t : ℝ`. -/
theorem le_closestApproachDist_iff (x y vx vy : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    r ≤ closestApproachDist x y vx vy ↔ ∀ t : ℝ, r ≤ ‖(x + t • vx) - (y + t • vy)‖ := by
  rw [closestApproachDist_def,
    le_csInf_iff (closestApproachDist_bddBelow x y vx vy) (Set.range_nonempty _)]
  exact ⟨fun h t ↦ h _ ⟨t, rfl⟩, by rintro h _ ⟨t, rfl⟩; exact h t⟩

/-- `closestApproachDist` equals the distance from `x - y` to the linear span of `vx - vy`. -/
theorem closestApproachDist_eq_infDist_span (x y vx vy : EuclideanSpace ℝ (Fin 2)) :
    closestApproachDist x y vx vy =
      Metric.infDist (x - y) ((ℝ ∙ (vx - vy) : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  have hne : ((ℝ ∙ (vx - vy) : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, Submodule.zero_mem _⟩
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hnorm : ‖(x + (-a) • vx) - (y + (-a) • vy)‖ = dist (x - y) (a • (vx - vy)) := by
      rw [dist_eq_norm]
      congr 1
      module
    exact hnorm ▸ closestApproachDist_le x y vx vy (-a)
  · refine (le_closestApproachDist_iff x y vx vy _).mpr fun t ↦ ?_
    have hmem : (-t) • (vx - vy) ∈
        ((ℝ ∙ (vx - vy) : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) :=
      Submodule.mem_span_singleton.mpr ⟨-t, rfl⟩
    have hnorm : dist (x - y) ((-t) • (vx - vy)) = ‖(x + t • vx) - (y + t • vy)‖ := by
      rw [dist_eq_norm]
      congr 1
      module
    exact hnorm ▸ Metric.infDist_le_dist_of_mem hmem

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]
  ring

private lemma lagrange_rot90 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (EuclideanGeometry.rot90LI v) ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [fin2_inner_eq, fin2_inner_eq, fin2_norm_sq_eq, fin2_norm_sq_eq,
    rot90LI_apply_zero, rot90LI_apply_one]
  ring

private lemma closestApproach_norm_sq_formula (Δ d : EuclideanSpace ℝ (Fin 2))
    (hd : d ≠ 0) (t : ℝ) :
    ‖Δ + t • d‖ ^ 2 =
      ‖d‖ ^ 2 * (t + inner ℝ Δ d / ‖d‖ ^ 2) ^ 2 +
        (inner ℝ Δ (EuclideanGeometry.rot90LI d)) ^ 2 / ‖d‖ ^ 2 := by
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]
  have hlag := lagrange_rot90 Δ d
  field_simp [hd_pos.ne']
  linear_combination -hlag

/-- For distinct velocities `vx ≠ vy`, the two-particle distance attains its minimum
`|⟨x - y, rot90LI (vx - vy)⟩| / ‖vx - vy‖` at `t = -⟨x - y, vx - vy⟩ / ‖vx - vy‖ ^ 2`. -/
theorem isLeast_closestApproachDist (x y vx vy : EuclideanSpace ℝ (Fin 2)) (hne : vx ≠ vy) :
    IsLeast (Set.range fun t : ℝ ↦ ‖(x + t • vx) - (y + t • vy)‖)
      (|inner ℝ (x - y) (EuclideanGeometry.rot90LI (vx - vy))| / ‖vx - vy‖) := by
  set d := vx - vy
  set Δ := x - y
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  set q := |inner ℝ Δ (EuclideanGeometry.rot90LI d)| / ‖d‖
  have hq_nonneg : 0 ≤ q := div_nonneg (abs_nonneg _) hd_pos.le
  refine ⟨⟨-inner ℝ Δ d / ‖d‖ ^ 2, ?_⟩, ?_⟩
  · dsimp only
    set t₀ := -inner ℝ Δ d / ‖d‖ ^ 2
    have hvec : (x + t₀ • vx) - (y + t₀ • vy) = Δ + t₀ • d := by
      simp only [Δ, d]
      module
    rw [hvec]
    have hsq := closestApproach_norm_sq_formula Δ d hd t₀
    have ht₀ : t₀ + inner ℝ Δ d / ‖d‖ ^ 2 = 0 := by
      dsimp [t₀]
      ring
    rw [ht₀, zero_pow two_ne_zero, mul_zero, zero_add] at hsq
    have hq_sq : q ^ 2 = ‖Δ + t₀ • d‖ ^ 2 := by
      rw [hsq]
      dsimp [q]
      rw [div_pow, sq_abs]
    nlinarith [norm_nonneg (Δ + t₀ • d)]
  · rintro _ ⟨t, rfl⟩
    dsimp only
    have hvec : (x + t • vx) - (y + t • vy) = Δ + t • d := by
      simp only [Δ, d]
      module
    rw [hvec]
    have hsq := closestApproach_norm_sq_formula Δ d hd t
    have hq_sq : q ^ 2 ≤ ‖Δ + t • d‖ ^ 2 := by
      rw [hsq]
      have hterm : 0 ≤ ‖d‖ ^ 2 * (t + inner ℝ Δ d / ‖d‖ ^ 2) ^ 2 := by positivity
      have hdiv : q ^ 2 = (inner ℝ Δ (EuclideanGeometry.rot90LI d)) ^ 2 / ‖d‖ ^ 2 := by
        dsimp [q]
        rw [div_pow, sq_abs]
      linarith
    nlinarith [norm_nonneg (Δ + t • d)]

/-- Exact closest-approach formula when `vx ≠ vy`. -/
theorem closestApproachDist_eq_abs_inner_rot90_div (x y vx vy : EuclideanSpace ℝ (Fin 2))
    (hne : vx ≠ vy) :
    closestApproachDist x y vx vy =
      |inner ℝ (x - y) (EuclideanGeometry.rot90LI (vx - vy))| / ‖vx - vy‖ :=
  (isLeast_closestApproachDist x y vx vy hne).csInf_eq

/-- Explicit attainment of `closestApproachDist` at `t = -⟨x - y, vx - vy⟩ / ‖vx - vy‖ ^ 2`. -/
theorem closestApproachDist_attained_at (x y vx vy : EuclideanSpace ℝ (Fin 2)) (hne : vx ≠ vy) :
    let t₀ : ℝ := -inner ℝ (x - y) (vx - vy) / ‖vx - vy‖ ^ 2
    ‖(x + t₀ • vx) - (y + t₀ • vy)‖ = closestApproachDist x y vx vy := by
  intro t₀
  have hd : vx - vy ≠ 0 := sub_ne_zero.mpr hne
  have hd_pos : 0 < ‖vx - vy‖ := norm_pos_iff.mpr hd
  have hvec : (x + t₀ • vx) - (y + t₀ • vy) = (x - y) + t₀ • (vx - vy) := by module
  have hsq := closestApproach_norm_sq_formula (x - y) (vx - vy) hd t₀
  have ht₀ : t₀ + inner ℝ (x - y) (vx - vy) / ‖vx - vy‖ ^ 2 = 0 := by
    dsimp [t₀]
    ring
  rw [ht₀, zero_pow two_ne_zero, mul_zero, zero_add] at hsq
  rw [closestApproachDist_eq_abs_inner_rot90_div x y vx vy hne, hvec]
  have hq : (|inner ℝ (x - y) (EuclideanGeometry.rot90LI (vx - vy))| / ‖vx - vy‖) ^ 2 =
      ‖(x - y) + t₀ • (vx - vy)‖ ^ 2 := by
    rw [hsq, div_pow, sq_abs]
  have hq_nonneg : 0 ≤ |inner ℝ (x - y) (EuclideanGeometry.rot90LI (vx - vy))| / ‖vx - vy‖ :=
    div_nonneg (abs_nonneg _) hd_pos.le
  nlinarith [norm_nonneg ((x - y) + t₀ • (vx - vy))]

/-- Exact closest-approach formula in terms of rotated vectors `wx = rot90LI vx`,
`wy = rot90LI vy` when `wx ≠ wy`. -/
theorem closestApproachDist_eq_abs_inner_div
    {x y vx vy wx wy : EuclideanSpace ℝ (Fin 2)}
    (hx : wx = EuclideanGeometry.rot90LI vx)
    (hy : wy = EuclideanGeometry.rot90LI vy) (hwne : wx ≠ wy) :
    closestApproachDist x y vx vy = |inner ℝ (x - y) (wx - wy)| / ‖wx - wy‖ := by
  have hvne : vx ≠ vy := fun h ↦ hwne (by rw [hx, hy, h])
  rw [closestApproachDist_eq_abs_inner_rot90_div x y vx vy hvne]
  have hrot : EuclideanGeometry.rot90LI (vx - vy) = wx - wy := by
    rw [map_sub, ← hx, ← hy]
  have hnorm : ‖vx - vy‖ = ‖wx - wy‖ := by
    rw [← hrot, LinearIsometryEquiv.norm_map]
  rw [hrot, hnorm]

/-- Quarter-turn rotation preserves injectivity on any subset `S ⊆ ℝ²`. -/
theorem injOn_rot90_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ x ∈ S, w x = EuclideanGeometry.rot90LI (v x)) :
    S.InjOn w ↔ S.InjOn v := by
  constructor
  · intro h x hx y hy hxy
    exact h hx hy (by rw [hw x hx, hw y hy, hxy])
  · intro h x hx y hy hxy
    apply h hx hy
    rw [hw x hx, hw y hy] at hxy
    exact EuclideanGeometry.rot90LI.injective hxy

/-- Quarter-turn rotation preserves injectivity on a subtype `S → ℝ²`. -/
theorem injective_rot90_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v w : S → EuclideanSpace ℝ (Fin 2)} (hw : ∀ x : S, w x = EuclideanGeometry.rot90LI (v x)) :
    Function.Injective w ↔ Function.Injective v := by
  constructor
  · intro h x y hxy
    exact h (by rw [hw x, hw y, hxy])
  · intro h x y hxy
    apply h
    rw [hw x, hw y] at hxy
    exact EuclideanGeometry.rot90LI.injective hxy

/-- Quarter-turn rotation preserves image boundedness on `S ⊆ ℝ²`. -/
theorem isBounded_image_rot90_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ x ∈ S, w x = EuclideanGeometry.rot90LI (v x)) :
    Bornology.IsBounded (w '' S) ↔ Bornology.IsBounded (v '' S) := by
  simp only [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)),
    Set.subset_def, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  refine exists_congr fun C ↦ ⟨fun h y ⟨x, hx, hy⟩ ↦ ?_, fun h y ⟨x, hx, hy⟩ ↦ ?_⟩
  · subst hy
    simpa [hw x hx] using h (w x) ⟨x, hx, rfl⟩
  · subst hy
    simpa [hw x hx] using h (v x) ⟨x, hx, rfl⟩

/-- Quarter-turn rotation preserves `BddAbove` of norms on `S ⊆ ℝ²`. -/
theorem bddAbove_norm_image_rot90_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ x ∈ S, w x = EuclideanGeometry.rot90LI (v x)) :
    BddAbove ((fun x ↦ ‖w x‖) '' S) ↔ BddAbove ((fun x ↦ ‖v x‖) '' S) := by
  refine exists_congr fun C ↦ ⟨?_, ?_⟩
  · rintro h _ ⟨x, hx, rfl⟩
    simpa [hw x hx] using h ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    simpa [hw x hx] using h ⟨x, hx, rfl⟩

/-- Quarter-turn rotation preserves uniform norm upper bounds on `S ⊆ ℝ²`. -/
theorem exists_norm_le_rot90_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ x ∈ S, w x = EuclideanGeometry.rot90LI (v x)) :
    (∃ M : ℝ, ∀ x ∈ S, ‖w x‖ ≤ M) ↔ (∃ M : ℝ, ∀ x ∈ S, ‖v x‖ ≤ M) := by
  refine exists_congr fun M ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [hw x hx] using h x hx
  · simpa [hw x hx] using h x hx

/-- Quarter-turn rotation preserves range boundedness on a subtype `S → ℝ²`. -/
theorem isBounded_range_rot90_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v w : S → EuclideanSpace ℝ (Fin 2)} (hw : ∀ x : S, w x = EuclideanGeometry.rot90LI (v x)) :
    Bornology.IsBounded (Set.range w) ↔ Bornology.IsBounded (Set.range v) := by
  simp only [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)),
    Set.range_subset_iff, Metric.mem_closedBall, dist_zero_right]
  refine exists_congr fun C ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simpa [hw x] using h x
  · simpa [hw x] using h x

/-- Pointwise equivalence between `r ≤ closestApproachDist x y vx vy` and
`r * ‖wx - wy‖ ≤ |⟨x - y, wx - wy⟩|` when `wx ≠ wy`, `wx = rot90LI vx`, and `wy = rot90LI vy`. -/
theorem le_closestApproachDist_iff_mul_le_abs_inner
    {x y vx vy wx wy : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hx : wx = EuclideanGeometry.rot90LI vx)
    (hy : wy = EuclideanGeometry.rot90LI vy) (hwne : wx ≠ wy) :
    r ≤ closestApproachDist x y vx vy ↔
      r * ‖wx - wy‖ ≤ |inner ℝ (x - y) (wx - wy)| := by
  rw [closestApproachDist_eq_abs_inner_div hx hy hwne]
  exact le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hwne))

/-- Equivalence on `S` between pairwise-distinct velocities with closest-approach lower bound `r`
and pairwise-distinct `w = rot90LI ∘ v` satisfying `r * ‖w x - w y‖ ≤ |⟨x - y, w x - w y⟩|`. -/
theorem injOn_and_le_closestApproachDist_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hw : ∀ x ∈ S, w x = EuclideanGeometry.rot90LI (v x)) :
    (S.InjOn v ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ closestApproachDist x y (v x) (v y)) ↔
      (S.InjOn w ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        r * ‖w x - w y‖ ≤ |inner ℝ (x - y) (w x - w y)|) := by
  have hinj := (injOn_rot90_iff hw).symm
  constructor
  · rintro ⟨hv, hsep⟩
    have hw_inj : S.InjOn w := hinj.mp hv
    refine ⟨hw_inj, fun x hx y hy hxy ↦ ?_⟩
    exact (le_closestApproachDist_iff_mul_le_abs_inner (hw x hx) (hw y hy)
      (hw_inj.ne hx hy hxy)).mp (hsep x hx y hy hxy)
  · rintro ⟨hw_inj, hsep⟩
    refine ⟨hinj.mpr hw_inj, fun x hx y hy hxy ↦ ?_⟩
    exact (le_closestApproachDist_iff_mul_le_abs_inner (hw x hx) (hw y hy)
      (hw_inj.ne hx hy hxy)).mpr (hsep x hx y hy hxy)

/-- The strict separation inequality `c * ‖wx - wy‖ < |⟨x - y, wx - wy⟩|` automatically
forces `wx ≠ wy`. -/
theorem ne_of_mul_lt_abs_inner {x y wx wy : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hsep : c * ‖wx - wy‖ < |inner ℝ (x - y) (wx - wy)|) : wx ≠ wy := by
  intro heq
  rw [heq, sub_self, norm_zero, mul_zero, inner_zero_right, abs_zero] at hsep
  exact lt_irrefl 0 hsep

/-- Under `wx = rot90LI vx`, `wy = rot90LI vy`, the strict separation inequality automatically
implies `vx ≠ vy` and strict lower bound `c < closestApproachDist x y vx vy`. -/
theorem lt_closestApproachDist_of_mul_lt_abs_inner
    {x y vx vy wx wy : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hx : wx = EuclideanGeometry.rot90LI vx)
    (hy : wy = EuclideanGeometry.rot90LI vy)
    (hsep : c * ‖wx - wy‖ < |inner ℝ (x - y) (wx - wy)|) :
    vx ≠ vy ∧ c < closestApproachDist x y vx vy := by
  have hwne : wx ≠ wy := ne_of_mul_lt_abs_inner hsep
  refine ⟨fun h ↦ hwne (by rw [hx, hy, h]), ?_⟩
  rw [closestApproachDist_eq_abs_inner_div hx hy hwne]
  exact (lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hwne))).mpr hsep

/-- Global strict separation on `S` automatically implies `S.InjOn w`, `S.InjOn v`, and strict
closest-approach separation `c < closestApproachDist x y (v x) (v y)` for all distinct
`x, y ∈ S`. -/
theorem injOn_and_lt_closestApproachDist_of_strictSep {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hw : ∀ x ∈ S, w x = EuclideanGeometry.rot90LI (v x))
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c * ‖w x - w y‖ < |inner ℝ (x - y) (w x - w y)|) :
    S.InjOn w ∧ S.InjOn v ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c < closestApproachDist x y (v x) (v y) := by
  have hw_inj : S.InjOn w := fun x hx y hy heq ↦ by
    by_contra hxy
    exact ne_of_mul_lt_abs_inner (hsep x hx y hy hxy) heq
  refine ⟨hw_inj, (injOn_rot90_iff hw).mp hw_inj, fun x hx y hy hxy ↦ ?_⟩
  exact (lt_closestApproachDist_of_mul_lt_abs_inner (hw x hx) (hw y hy) (hsep x hx y hy hxy)).2

end ClosestApproach

/-! ### The Discrete Separation Question -/

section DiscreteQuestion

/-- Positive instance of the discrete separation problem for a subset `S ⊆ ℝ²`: existence of a
bounded injective map `w : S → ℝ²` and `c > 0` satisfying `c * ‖w x - w y‖ < |⟨x - y, w x - w y⟩|`
for all distinct `x, y ∈ S`. -/
def QuestionDiscreteFor (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (w : S → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    0 < c ∧ Bornology.IsBounded (Set.range w) ∧ Function.Injective w ∧
      ∀ x y : S, x ≠ y →
        c * ‖w x - w y‖ < |inner ℝ ((x : EuclideanSpace ℝ (Fin 2)) - y) (w x - w y)|

/-- Definitional unfolding of `QuestionDiscreteFor`. -/
theorem questionDiscreteFor_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    QuestionDiscreteFor S =
      (∃ (w : S → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
        0 < c ∧ Bornology.IsBounded (Set.range w) ∧ Function.Injective w ∧
          ∀ x y : S, x ≠ y →
            c * ‖w x - w y‖ < |inner ℝ ((x : EuclideanSpace ℝ (Fin 2)) - y) (w x - w y)|) :=
  rfl

/-- Characterization of `QuestionDiscreteFor`. -/
@[simp, grind =]
theorem questionDiscreteFor_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    QuestionDiscreteFor S ↔
      ∃ (w : S → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
        0 < c ∧ Bornology.IsBounded (Set.range w) ∧ Function.Injective w ∧
          ∀ x y : S, x ≠ y →
            c * ‖w x - w y‖ < |inner ℝ ((x : EuclideanSpace ℝ (Fin 2)) - y) (w x - w y)| :=
  Iff.rfl

/-- Open question asking whether every uniformly discrete subset `S ⊆ ℝ²` satisfies
`QuestionDiscreteFor S`. -/
def QuestionDiscrete : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), Metric.IsUniformlyDiscrete S → QuestionDiscreteFor S

/-- Definitional unfolding of `QuestionDiscrete`. -/
theorem questionDiscrete_def :
    QuestionDiscrete =
      (∀ S : Set (EuclideanSpace ℝ (Fin 2)),
        Metric.IsUniformlyDiscrete S → QuestionDiscreteFor S) :=
  rfl

/-- Characterization of `QuestionDiscrete`. -/
@[simp, grind =]
theorem questionDiscrete_iff :
    QuestionDiscrete ↔
      ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
        Metric.IsUniformlyDiscrete S → QuestionDiscreteFor S :=
  Iff.rfl

/-- Convenience constructor for `QuestionDiscreteFor S` from an explicit norm bound `B` and the
strict separation inequality (injectivity is deduced automatically). -/
theorem questionDiscreteFor_of_norm_le_of_strictSep {S : Set (EuclideanSpace ℝ (Fin 2))}
    (w : S → EuclideanSpace ℝ (Fin 2)) {c B : ℝ} (hc : 0 < c) (hbd : ∀ x : S, ‖w x‖ ≤ B)
    (hsep : ∀ x y : S, x ≠ y →
      c * ‖w x - w y‖ < |inner ℝ ((x : EuclideanSpace ℝ (Fin 2)) - y) (w x - w y)|) :
    QuestionDiscreteFor S := by
  refine ⟨w, c, hc, ?_, fun x y heq ↦ by_contra fun hxy ↦
      ne_of_mul_lt_abs_inner (hsep x y hxy) heq, hsep⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨B, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hbd x

/-- `QuestionDiscreteFor S` is equivalent to the existence of bounded, pairwise distinct
velocities `v : S → ℝ²` with a positive uniform closest-approach lower bound `r > 0`. -/
theorem questionDiscreteFor_iff_exists_velocity {S : Set (EuclideanSpace ℝ (Fin 2))} :
    QuestionDiscreteFor S ↔
      ∃ (v : S → EuclideanSpace ℝ (Fin 2)) (r : ℝ),
        0 < r ∧ Bornology.IsBounded (Set.range v) ∧ Function.Injective v ∧
          ∀ x y : S, x ≠ y →
            r ≤ closestApproachDist (x : EuclideanSpace ℝ (Fin 2)) y (v x) (v y) := by
  constructor
  · rintro ⟨w, c, hc, hbd, hinj, hsep⟩
    let v : S → EuclideanSpace ℝ (Fin 2) := fun x ↦ -EuclideanGeometry.rot90LI (w x)
    have hw : ∀ x : S, w x = EuclideanGeometry.rot90LI (v x) := fun x ↦ by
      simp only [v, map_neg, rot90LI_rot90LI, neg_neg]
    refine ⟨v, c, hc, (isBounded_range_rot90_iff hw).mp hbd,
      (injective_rot90_iff hw).mp hinj, fun x y hxy ↦ ?_⟩
    exact (lt_closestApproachDist_of_mul_lt_abs_inner (hw x) (hw y) (hsep x y hxy)).2.le
  · rintro ⟨v, r, hr, hbd, hinj, hca⟩
    let w : S → EuclideanSpace ℝ (Fin 2) := fun x ↦ EuclideanGeometry.rot90LI (v x)
    have hw : ∀ x : S, w x = EuclideanGeometry.rot90LI (v x) := fun _ ↦ rfl
    have hwinj : Function.Injective w := (injective_rot90_iff hw).mpr hinj
    refine ⟨w, r / 2, half_pos hr, (isBounded_range_rot90_iff hw).mpr hbd, hwinj,
      fun x y hxy ↦ ?_⟩
    have hwne : w x ≠ w y := hwinj.ne hxy
    have hmul_le : r * ‖w x - w y‖ ≤ |inner ℝ ((x : EuclideanSpace ℝ (Fin 2)) - y) (w x - w y)| :=
      (le_closestApproachDist_iff_mul_le_abs_inner (hw x) (hw y) hwne).mp (hca x y hxy)
    have hnorm_pos : 0 < ‖w x - w y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
    have hhalf_lt : (r / 2) * ‖w x - w y‖ < r * ‖w x - w y‖ :=
      mul_lt_mul_of_pos_right (half_lt_self hr) hnorm_pos
    exact hhalf_lt.trans_le hmul_le

end DiscreteQuestion

/-! ### Integer Lattice and Monotone-Coordinate Separation Construction -/

section IntegerLattice

/-- Canonical embedding of `ℤ × ℤ` as the integer lattice `ℤ²` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def intLatticePt (z : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)]

/-- Definitional unfolding of `intLatticePt`. -/
theorem intLatticePt_def (z : ℤ × ℤ) :
    intLatticePt z = WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)] := rfl

/-- Zero-th coordinate of `intLatticePt z`. -/
@[simp, grind =]
theorem intLatticePt_apply_zero (z : ℤ × ℤ) : intLatticePt z 0 = (z.1 : ℝ) := by
  simp [intLatticePt_def]

/-- First coordinate of `intLatticePt z`. -/
@[simp, grind =]
theorem intLatticePt_apply_one (z : ℤ × ℤ) : intLatticePt z 1 = (z.2 : ℝ) := by
  simp [intLatticePt_def]

/-- `intLatticePt` is injective. -/
theorem intLatticePt_injective : Function.Injective intLatticePt := by
  intro a b hab
  have h0 : (a.1 : ℝ) = b.1 := by
    simpa using congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) hab) 0
  have h1 : (a.2 : ℝ) = b.2 := by
    simpa using congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) hab) 1
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

/-- The integer lattice subset `ℤ² ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def intLatticeSet : Set (EuclideanSpace ℝ (Fin 2)) := Set.range intLatticePt

/-- Definitional unfolding of `intLatticeSet`. -/
theorem intLatticeSet_def : intLatticeSet = Set.range intLatticePt := rfl

/-- Membership characterization for `intLatticeSet`. -/
@[simp, grind =]
theorem mem_intLatticeSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ intLatticeSet ↔ ∃ z : ℤ × ℤ, intLatticePt z = x := Iff.rfl

/-- `intLatticeSet` is `1`-uniformly discrete in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isUniformlyDiscreteWith_one_intLatticeSet :
    Metric.IsUniformlyDiscreteWith 1 intLatticeSet := by
  refine ⟨zero_lt_one, ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
  have hab : a ≠ b := fun h ↦ hne (congrArg intLatticePt h)
  have hsq_coord : ∀ m n : ℤ, m ≠ n → (1 : ℝ) ≤ ((m : ℝ) - n) ^ 2 := fun m n hmn ↦ by
    have h1 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    have habs : (1 : ℝ) ≤ |((m : ℝ) - n)| := by simpa [Int.cast_sub] using h1
    nlinarith [sq_abs ((m : ℝ) - n)]
  have hdist_sq : dist (intLatticePt a) (intLatticePt b) ^ 2 =
      ((a.1 : ℝ) - b.1) ^ 2 + ((a.2 : ℝ) - b.2) ^ 2 := by
    rw [dist_eq_norm, fin2_norm_sq_eq]
    simp
  have h1 : (1 : ℝ) ≤ dist (intLatticePt a) (intLatticePt b) ^ 2 := by
    rw [hdist_sq]
    rcases ne_or_eq a.1 b.1 with h0 | h0
    · linarith [hsq_coord a.1 b.1 h0, sq_nonneg ((a.2 : ℝ) - b.2)]
    · have h1 : a.2 ≠ b.2 := fun h ↦ hab (Prod.ext h0 h)
      linarith [hsq_coord a.2 b.2 h1, sq_nonneg ((a.1 : ℝ) - b.1)]
  nlinarith [dist_nonneg (x := intLatticePt a) (y := intLatticePt b)]

/-- `intLatticeSet` is uniformly discrete in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isUniformlyDiscrete_intLatticeSet : Metric.IsUniformlyDiscrete intLatticeSet :=
  isUniformlyDiscreteWith_one_intLatticeSet.isUniformlyDiscrete

/-- The coordinatewise separation map `w(x₁, x₂) = (φ(x₁), φ(x₂))` on `ℤ × ℤ`. -/
noncomputable def latticeSepMap (φ : ℤ → ℝ) (z : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![φ z.1, φ z.2]

/-- Definitional unfolding of `latticeSepMap`. -/
theorem latticeSepMap_def (φ : ℤ → ℝ) (z : ℤ × ℤ) :
    latticeSepMap φ z = WithLp.toLp 2 ![φ z.1, φ z.2] := rfl

/-- Zero-th coordinate of `latticeSepMap φ z`. -/
@[simp, grind =]
theorem latticeSepMap_apply_zero (φ : ℤ → ℝ) (z : ℤ × ℤ) :
    latticeSepMap φ z 0 = φ z.1 := by
  simp [latticeSepMap_def]

/-- First coordinate of `latticeSepMap φ z`. -/
@[simp, grind =]
theorem latticeSepMap_apply_one (φ : ℤ → ℝ) (z : ℤ × ℤ) :
    latticeSepMap φ z 1 = φ z.2 := by
  simp [latticeSepMap_def]

/-- Restriction/transport of a `ℤ × ℤ`-indexed vector map to `EuclideanSpace ℝ (Fin 2)` using
coordinatewise floor, which agrees with the given map on `intLatticePt z`. -/
noncomputable def intLatticeVelOf (f : ℤ × ℤ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  f (Int.floor (x 0), Int.floor (x 1))

/-- Definitional unfolding of `intLatticeVelOf`. -/
theorem intLatticeVelOf_def (f : ℤ × ℤ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    intLatticeVelOf f x = f (Int.floor (x 0), Int.floor (x 1)) := rfl

/-- Evaluation of `intLatticeVelOf f` at `intLatticePt z` recovers `f z`. -/
@[simp, grind =]
theorem intLatticeVelOf_intLatticePt (f : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)) (z : ℤ × ℤ) :
    intLatticeVelOf f (intLatticePt z) = f z := by
  simp [intLatticeVelOf_def, Int.floor_intCast]

/-- Equivalence between `Bornology.IsBounded (Set.range φ)` and a uniform bound `∀ n, |φ n| ≤ B`. -/
theorem isBounded_range_real_iff_exists_abs_le (φ : ℤ → ℝ) :
    Bornology.IsBounded (Set.range φ) ↔ ∃ B : ℝ, ∀ n : ℤ, |φ n| ≤ B := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  simp [Set.range_subset_iff, Metric.mem_closedBall, dist_zero_right]

/-- Explicit norm bound on `latticeSepMap φ z` when `|φ n| ≤ B` for all `n : ℤ`. -/
theorem latticeSepMap_norm_le_of_abs_le {φ : ℤ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ n : ℤ, |φ n| ≤ B) (z : ℤ × ℤ) :
    ‖latticeSepMap φ z‖ ≤ Real.sqrt 2 * B := by
  have hsq : ‖latticeSepMap φ z‖ ^ 2 ≤ (Real.sqrt 2 * B) ^ 2 := by
    rw [fin2_norm_sq_eq, latticeSepMap_apply_zero, latticeSepMap_apply_one,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h0 : φ z.1 ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (φ z.1)]
      exact sq_le_sq' (by linarith [abs_nonneg (φ z.1), hφ z.1]) (hφ z.1)
    have h1 : φ z.2 ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (φ z.2)]
      exact sq_le_sq' (by linarith [abs_nonneg (φ z.2), hφ z.2]) (hφ z.2)
    linarith
  nlinarith [norm_nonneg (latticeSepMap φ z), mul_nonneg (Real.sqrt_nonneg 2) hB]

/-- `latticeSepMap φ` has bounded range whenever `φ` has bounded range. -/
theorem latticeSepMap_isBounded {φ : ℤ → ℝ} (hbd : Bornology.IsBounded (Set.range φ)) :
    Bornology.IsBounded (Set.range (latticeSepMap φ)) := by
  obtain ⟨B, hB⟩ := (isBounded_range_real_iff_exists_abs_le φ).mp hbd
  have hB0 : 0 ≤ B := (abs_nonneg (φ 0)).trans (hB 0)
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨Real.sqrt 2 * B, ?_⟩
  rintro _ ⟨z, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using latticeSepMap_norm_le_of_abs_le hB0 hB z

/-- `latticeSepMap φ` is injective whenever `φ` is strictly increasing. -/
theorem latticeSepMap_injective {φ : ℤ → ℝ} (hmono : StrictMono φ) :
    Function.Injective (latticeSepMap φ) := by
  intro a b hab
  have h0 : φ a.1 = φ b.1 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) hab) 0
    simpa [latticeSepMap_def] using this
  have h1 : φ a.2 = φ b.2 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) hab) 1
    simpa [latticeSepMap_def] using this
  exact Prod.ext (hmono.injective h0) (hmono.injective h1)

private lemma int_mul_monotone_ge_abs {φ : ℤ → ℝ} (hmono : Monotone φ) (a b : ℤ) :
    |φ a - φ b| ≤ ((a : ℝ) - b) * (φ a - φ b) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 : a + 1 ≤ b := Int.add_one_le_iff.mpr hlt
    have h2 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h1
    have hdiff : (1 : ℝ) ≤ (b : ℝ) - a := by linarith
    have hφ : 0 ≤ φ b - φ a := sub_nonneg.mpr (hmono hlt.le)
    rw [abs_sub_comm, abs_of_nonneg hφ]
    have hmul : 1 * (φ b - φ a) ≤ ((b : ℝ) - a) * (φ b - φ a) :=
      mul_le_mul_of_nonneg_right hdiff hφ
    linarith
  · simp
  · have h1 : b + 1 ≤ a := Int.add_one_le_iff.mpr hgt
    have h2 : (b : ℝ) + 1 ≤ a := by exact_mod_cast h1
    have hdiff : (1 : ℝ) ≤ (a : ℝ) - b := by linarith
    have hφ : 0 ≤ φ a - φ b := sub_nonneg.mpr (hmono hgt.le)
    rw [abs_of_nonneg hφ]
    have hmul : 1 * (φ a - φ b) ≤ ((a : ℝ) - b) * (φ a - φ b) :=
      mul_le_mul_of_nonneg_right hdiff hφ
    linarith

/-- For any monotone `φ : ℤ → ℝ`, `‖latticeSepMap φ x - latticeSepMap φ y‖ ≤ ⟨x - y, w x - w y⟩`. -/
theorem latticeSepMap_norm_le_inner {φ : ℤ → ℝ} (hmono : Monotone φ) (x y : ℤ × ℤ) :
    ‖latticeSepMap φ x - latticeSepMap φ y‖ ≤
      inner ℝ (intLatticePt x - intLatticePt y) (latticeSepMap φ x - latticeSepMap φ y) := by
  have hnorm : ‖latticeSepMap φ x - latticeSepMap φ y‖ ≤
      |φ x.1 - φ y.1| + |φ x.2 - φ y.2| := by
    rw [← Real.sqrt_sq (norm_nonneg _), fin2_norm_sq_eq]
    simp only [PiLp.sub_apply, latticeSepMap_apply_zero, latticeSepMap_apply_one]
    rw [← sq_abs (φ x.1 - φ y.1), ← sq_abs (φ x.2 - φ y.2)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (φ x.1 - φ y.1), abs_nonneg (φ x.2 - φ y.2)]
  have hinner : inner ℝ (intLatticePt x - intLatticePt y) (latticeSepMap φ x - latticeSepMap φ y) =
      ((x.1 : ℝ) - y.1) * (φ x.1 - φ y.1) + ((x.2 : ℝ) - y.2) * (φ x.2 - φ y.2) := by
    rw [fin2_inner_eq]
    simp
  rw [hinner]
  exact hnorm.trans (add_le_add (int_mul_monotone_ge_abs hmono x.1 y.1)
    (int_mul_monotone_ge_abs hmono x.2 y.2))

/-- For strictly increasing `φ : ℤ → ℝ` and every `c ∈ (0, 1)`, `latticeSepMap φ` satisfies the
strict separation inequality on all distinct `x, y : ℤ × ℤ`. -/
theorem latticeSepMap_strict_sep {φ : ℤ → ℝ} (hmono : StrictMono φ) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) {x y : ℤ × ℤ} (hxy : x ≠ y) :
    c * ‖latticeSepMap φ x - latticeSepMap φ y‖ <
      |inner ℝ (intLatticePt x - intLatticePt y) (latticeSepMap φ x - latticeSepMap φ y)| := by
  have hne : latticeSepMap φ x ≠ latticeSepMap φ y := (latticeSepMap_injective hmono).ne hxy
  have hpos : 0 < ‖latticeSepMap φ x - latticeSepMap φ y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hle := latticeSepMap_norm_le_inner hmono.monotone x y
  have hinner_nonneg : 0 ≤
      inner ℝ (intLatticePt x - intLatticePt y) (latticeSepMap φ x - latticeSepMap φ y) :=
    (norm_nonneg _).trans hle
  rw [abs_of_nonneg hinner_nonneg]
  have hmul : c * ‖latticeSepMap φ x - latticeSepMap φ y‖ <
      ‖latticeSepMap φ x - latticeSepMap φ y‖ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hc.2 hpos
  exact hmul.trans_le hle

/-- Integer-lattice separation theorem: if `φ : ℤ → ℝ` is bounded and strictly increasing, then
`latticeSepMap φ` is bounded, injective, satisfies `‖w x - w y‖ ≤ ⟨x - y, w x - w y⟩`, and
satisfies the strict separation inequality for every `c ∈ (0, 1)`. -/
theorem latticeSepMap_theorem {φ : ℤ → ℝ} (hbd : Bornology.IsBounded (Set.range φ))
    (hmono : StrictMono φ) :
    Bornology.IsBounded (Set.range (latticeSepMap φ)) ∧
      Function.Injective (latticeSepMap φ) ∧
      (∀ x y : ℤ × ℤ, ‖latticeSepMap φ x - latticeSepMap φ y‖ ≤
        inner ℝ (intLatticePt x - intLatticePt y) (latticeSepMap φ x - latticeSepMap φ y)) ∧
      (∀ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : ℤ × ℤ, x ≠ y →
        c * ‖latticeSepMap φ x - latticeSepMap φ y‖ <
          |inner ℝ (intLatticePt x - intLatticePt y) (latticeSepMap φ x - latticeSepMap φ y)|) :=
  ⟨latticeSepMap_isBounded hbd, latticeSepMap_injective hmono,
    latticeSepMap_norm_le_inner hmono.monotone, fun _ hc _ _ hxy ↦
      latticeSepMap_strict_sep hmono hc hxy⟩

/-- Any bounded strictly increasing `φ : ℤ → ℝ` yields a positive answer to the discrete
separation question for `S = intLatticeSet`. -/
theorem questionDiscreteFor_intLatticeSet_of_bounded_strictMono {φ : ℤ → ℝ}
    (hbd : Bornology.IsBounded (Set.range φ)) (hmono : StrictMono φ) :
    QuestionDiscreteFor intLatticeSet := by
  let w : intLatticeSet → EuclideanSpace ℝ (Fin 2) := fun x ↦
    intLatticeVelOf (latticeSepMap φ) (x : EuclideanSpace ℝ (Fin 2))
  refine ⟨w, 1 / 2, by norm_num, ?_, ?_, ?_⟩
  · refine (latticeSepMap_isBounded hbd).subset ?_
    rintro _ ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩
    exact ⟨z, by simp [w]⟩
  · rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩ hab
    simp only [w, intLatticeVelOf_intLatticePt] at hab
    exact Subtype.ext (congrArg intLatticePt (latticeSepMap_injective hmono hab))
  · rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩ hne
    have hab : a ≠ b := fun h ↦ hne (Subtype.ext (congrArg intLatticePt h))
    simpa [w] using latticeSepMap_strict_sep hmono ⟨by norm_num, by norm_num⟩ hab

private lemma strictMono_arctan_int : StrictMono (fun n : ℤ ↦ Real.arctan (n : ℝ)) :=
  Real.arctan_strictMono.comp Int.cast_strictMono

private lemma abs_arctan_int_lt_pi_div_two (n : ℤ) : |Real.arctan (n : ℝ)| < Real.pi / 2 :=
  abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- Positive answer to the discrete separation question for `intLatticeSet` via `arctan`. -/
theorem questionDiscreteFor_intLatticeSet : QuestionDiscreteFor intLatticeSet :=
  questionDiscreteFor_intLatticeSet_of_bounded_strictMono
    ((isBounded_range_real_iff_exists_abs_le _).mpr
      ⟨Real.pi / 2, fun n ↦ (abs_arctan_int_lt_pi_div_two n).le⟩)
    strictMono_arctan_int

end IntegerLattice

/-! ### Non-Colliding Billiards on the Integer Lattice and Galilean Shift -/

section LatticeBilliards

/-- The concrete `arctan` separation map on `ℤ × ℤ`. -/
noncomputable def arctanLatticeSep (z : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  latticeSepMap (fun n : ℤ ↦ Real.arctan (n : ℝ)) z

/-- Definitional unfolding of `arctanLatticeSep`. -/
theorem arctanLatticeSep_def (z : ℤ × ℤ) :
    arctanLatticeSep z = latticeSepMap (fun n : ℤ ↦ Real.arctan (n : ℝ)) z := rfl

/-- The concrete non-colliding velocity map `v = -I w` on `ℤ × ℤ` induced by `arctan`. -/
noncomputable def arctanLatticeVel (z : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  -EuclideanGeometry.rot90LI (arctanLatticeSep z)

/-- Definitional unfolding of `arctanLatticeVel`. -/
theorem arctanLatticeVel_def (z : ℤ × ℤ) :
    arctanLatticeVel z = -EuclideanGeometry.rot90LI (arctanLatticeSep z) := rfl

/-- Extension of `arctanLatticeVel` to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def arctanLatticeVelPlane (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  intLatticeVelOf arctanLatticeVel x

/-- Definitional unfolding of `arctanLatticeVelPlane`. -/
theorem arctanLatticeVelPlane_def (x : EuclideanSpace ℝ (Fin 2)) :
    arctanLatticeVelPlane x = intLatticeVelOf arctanLatticeVel x := rfl

/-- Value of `arctanLatticeVelPlane` at `intLatticePt z`. -/
@[simp, grind =]
theorem arctanLatticeVelPlane_intLatticePt (z : ℤ × ℤ) :
    arctanLatticeVelPlane (intLatticePt z) = arctanLatticeVel z :=
  intLatticeVelOf_intLatticePt arctanLatticeVel z

/-- Quarter-turn identity `rot90LI (arctanLatticeVel z) = arctanLatticeSep z`. -/
theorem rot90LI_arctanLatticeVel (z : ℤ × ℤ) :
    EuclideanGeometry.rot90LI (arctanLatticeVel z) = arctanLatticeSep z := by
  simp [arctanLatticeVel_def]

/-- Quarter-turn identity `rot90 (arctanLatticeVel z) = arctanLatticeSep z` in `simp` normal
form. -/
@[simp]
theorem rot90_arctanLatticeVel (z : ℤ × ℤ) :
    EuclideanGeometry.rot90 (arctanLatticeVel z) = arctanLatticeSep z := by
  simpa only [EuclideanGeometry.rot90LI_apply] using rot90LI_arctanLatticeVel z

/-- Strict speed bound `‖arctanLatticeSep z‖ < π / √2` for all `z : ℤ × ℤ`. -/
theorem norm_arctanLatticeSep_lt (z : ℤ × ℤ) :
    ‖arctanLatticeSep z‖ < Real.pi / Real.sqrt 2 := by
  have h0 : Real.arctan (z.1 : ℝ) ^ 2 < (Real.pi / 2) ^ 2 := by
    rw [← sq_abs (Real.arctan (z.1 : ℝ))]
    exact sq_lt_sq' (by linarith [abs_nonneg (Real.arctan (z.1 : ℝ)),
      abs_arctan_int_lt_pi_div_two z.1]) (abs_arctan_int_lt_pi_div_two z.1)
  have h1 : Real.arctan (z.2 : ℝ) ^ 2 < (Real.pi / 2) ^ 2 := by
    rw [← sq_abs (Real.arctan (z.2 : ℝ))]
    exact sq_lt_sq' (by linarith [abs_nonneg (Real.arctan (z.2 : ℝ)),
      abs_arctan_int_lt_pi_div_two z.2]) (abs_arctan_int_lt_pi_div_two z.2)
  have hsq : ‖arctanLatticeSep z‖ ^ 2 < (Real.pi / Real.sqrt 2) ^ 2 := by
    rw [fin2_norm_sq_eq, arctanLatticeSep_def, latticeSepMap_apply_zero, latticeSepMap_apply_one,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hpos : 0 < Real.pi / Real.sqrt 2 :=
    div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  nlinarith [norm_nonneg (arctanLatticeSep z)]

/-- Strict speed bound `‖arctanLatticeVel z‖ < π / √2` for all `z : ℤ × ℤ`. -/
theorem norm_arctanLatticeVel_lt (z : ℤ × ℤ) :
    ‖arctanLatticeVel z‖ < Real.pi / Real.sqrt 2 := by
  simpa [arctanLatticeVel_def] using norm_arctanLatticeSep_lt z

/-- Strict speed bound `‖arctanLatticeVel z‖ < π` for all `z : ℤ × ℤ`. -/
theorem norm_arctanLatticeVel_lt_pi (z : ℤ × ℤ) :
    ‖arctanLatticeVel z‖ < Real.pi := by
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hdiv : Real.pi / Real.sqrt 2 < Real.pi := by
    simpa using div_lt_div_of_pos_left Real.pi_pos zero_lt_one hsqrt
  exact (norm_arctanLatticeVel_lt z).trans hdiv

/-- `arctanLatticeVel` is injective on `ℤ × ℤ`. -/
theorem arctanLatticeVel_injective : Function.Injective arctanLatticeVel := by
  intro a b hab
  have hsep : arctanLatticeSep a = arctanLatticeSep b := by
    have h := congrArg EuclideanGeometry.rot90LI hab
    simpa only [rot90LI_arctanLatticeVel] using h
  exact latticeSepMap_injective strictMono_arctan_int hsep

/-- `arctanLatticeVelPlane` is injective on `intLatticeSet`. -/
theorem arctanLatticeVelPlane_injOn : intLatticeSet.InjOn arctanLatticeVelPlane := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  simp only [arctanLatticeVelPlane_intLatticePt] at hab
  exact congrArg intLatticePt (arctanLatticeVel_injective hab)

/-- Every distinct pair of lattice points with velocities `arctanLatticeVel` has closest-approach
distance at least `1`. -/
theorem one_le_closestApproachDist_arctanLatticeVel {x y : ℤ × ℤ} (hxy : x ≠ y) :
    1 ≤ closestApproachDist (intLatticePt x) (intLatticePt y)
      (arctanLatticeVel x) (arctanLatticeVel y) := by
  have hwne : arctanLatticeSep x ≠ arctanLatticeSep y :=
    (latticeSepMap_injective strictMono_arctan_int).ne hxy
  have hpos : 0 < ‖arctanLatticeSep x - arctanLatticeSep y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
  have hle := latticeSepMap_norm_le_inner strictMono_arctan_int.monotone x y
  have hinner_nonneg : 0 ≤ inner ℝ (intLatticePt x - intLatticePt y)
      (arctanLatticeSep x - arctanLatticeSep y) := (norm_nonneg _).trans hle
  rw [closestApproachDist_eq_abs_inner_div (rot90LI_arctanLatticeVel x).symm
    (rot90LI_arctanLatticeVel y).symm hwne, one_le_div hpos]
  rwa [abs_of_nonneg hinner_nonneg]

/-- Hard-core lower bound `1` at all times `t : ℝ` for `arctanLatticeVel` on `ℤ × ℤ`. -/
theorem one_le_norm_sub_arctanLatticeVel (t : ℝ) {x y : ℤ × ℤ} (hxy : x ≠ y) :
    1 ≤ ‖(intLatticePt x + t • arctanLatticeVel x) -
      (intLatticePt y + t • arctanLatticeVel y)‖ :=
  (one_le_closestApproachDist_arctanLatticeVel hxy).trans
    (closestApproachDist_le (intLatticePt x) (intLatticePt y)
      (arctanLatticeVel x) (arctanLatticeVel y) t)

/-- Hard-core lower bound `1` at all times `t : ℝ` for `arctanLatticeVelPlane` on
`intLatticeSet`. -/
theorem one_le_norm_sub_arctanLatticeVelPlane (t : ℝ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ intLatticeSet) (hy : y ∈ intLatticeSet) (hxy : x ≠ y) :
    1 ≤ ‖(x + t • arctanLatticeVelPlane x) - (y + t • arctanLatticeVelPlane y)‖ := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hab : a ≠ b := fun h ↦ hxy (congrArg intLatticePt h)
  simpa using one_le_norm_sub_arctanLatticeVel t hab

/-- Pairwise disjointness of moving closed disks of radius `0 < ρ < r / 2` under a uniform
closest-approach lower bound `r`. -/
theorem pairwise_disjoint_closedBall_of_hardCore {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {r ρ : ℝ}
    (hhard : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ ‖(x + t • v x) - (y + t • v y)‖)
    (hρ : ρ < r / 2) (t : ℝ) :
    S.Pairwise fun x y ↦
      Disjoint (Metric.closedBall (x + t • v x) ρ) (Metric.closedBall (y + t • v y) ρ) := by
  intro x hx y hy hxy
  refine Metric.closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm]
  linarith [hhard t x hx y hy hxy]

/-- Pairwise disjointness of moving open disks of radius `0 < ρ ≤ r / 2` under a uniform
closest-approach lower bound `r`. -/
theorem pairwise_disjoint_ball_of_hardCore {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {r ρ : ℝ}
    (hhard : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ ‖(x + t • v x) - (y + t • v y)‖)
    (hρ : ρ ≤ r / 2) (t : ℝ) :
    S.Pairwise fun x y ↦
      Disjoint (Metric.ball (x + t • v x) ρ) (Metric.ball (y + t • v y) ρ) := by
  intro x hx y hy hxy
  refine Metric.ball_disjoint_ball ?_
  rw [dist_eq_norm]
  linarith [hhard t x hx y hy hxy]

/-- Moving closed disks of radius `ρ < 1 / 2` centered at `ℤ²` with velocities
`arctanLatticeVelPlane` are pairwise disjoint for all `t : ℝ`. -/
theorem arctanLatticeVelPlane_disjoint_closedBall {ρ : ℝ} (hρ : ρ < 1 / 2) (t : ℝ) :
    intLatticeSet.Pairwise fun x y ↦
      Disjoint (Metric.closedBall (x + t • arctanLatticeVelPlane x) ρ)
        (Metric.closedBall (y + t • arctanLatticeVelPlane y) ρ) :=
  pairwise_disjoint_closedBall_of_hardCore (fun t _ hx _ hy hxy ↦
    one_le_norm_sub_arctanLatticeVelPlane t hx hy hxy) hρ t

/-- Moving open disks of radius `ρ ≤ 1 / 2` centered at `ℤ²` with velocities
`arctanLatticeVelPlane` are pairwise disjoint for all `t : ℝ`. -/
theorem arctanLatticeVelPlane_disjoint_ball {ρ : ℝ} (hρ : ρ ≤ 1 / 2) (t : ℝ) :
    intLatticeSet.Pairwise fun x y ↦
      Disjoint (Metric.ball (x + t • arctanLatticeVelPlane x) ρ)
        (Metric.ball (y + t • arctanLatticeVelPlane y) ρ) :=
  pairwise_disjoint_ball_of_hardCore (fun t _ hx _ hy hxy ↦
    one_le_norm_sub_arctanLatticeVelPlane t hx hy hxy) hρ t

/-- Adding a constant vector `a` to both velocities preserves relative velocities at all times. -/
theorem norm_sub_add_const_vel (x y vx vy a : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖(x + t • (vx + a)) - (y + t • (vy + a))‖ = ‖(x + t • vx) - (y + t • vy)‖ := by
  congr 1
  rw [smul_add, smul_add]
  abel

/-- Adding a constant velocity vector `a` preserves `closestApproachDist`. -/
theorem closestApproachDist_add_const (x y vx vy a : EuclideanSpace ℝ (Fin 2)) :
    closestApproachDist x y (vx + a) (vy + a) = closestApproachDist x y vx vy := by
  simp only [closestApproachDist_def, norm_sub_add_const_vel]

/-- Adding a constant velocity vector `a` preserves `InjOn` on any set `S`. -/
theorem injOn_add_const_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 2)) :
    S.InjOn (fun x ↦ v x + a) ↔ S.InjOn v :=
  ⟨fun h x hx y hy hxy ↦ h hx hy (by simp [hxy]),
    fun h x hx y hy hxy ↦ h hx hy (add_right_cancel hxy)⟩

/-- General Galilean shift lemma with an explicit speed bound `B < ‖a‖`: shifting `v` by `a`
places all speeds in `[‖a‖ - B, ‖a‖ + B]` with `0 < ‖a‖ - B` while preserving injectivity and all
closest-approach distances. -/
theorem galilean_shift_bounds {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {a : EuclideanSpace ℝ (Fin 2)} {B : ℝ}
    (hv : ∀ x ∈ S, ‖v x‖ ≤ B) (ha : B < ‖a‖) :
    0 < ‖a‖ - B ∧
      (S.InjOn (fun x ↦ v x + a) ↔ S.InjOn v) ∧
      (∀ x ∈ S, ‖a‖ - B ≤ ‖v x + a‖ ∧ ‖v x + a‖ ≤ ‖a‖ + B) ∧
      (∀ x y, closestApproachDist x y (v x + a) (v y + a) =
        closestApproachDist x y (v x) (v y)) := by
  refine ⟨sub_pos.mpr ha, injOn_add_const_iff v a, fun x hx ↦ ⟨?_, ?_⟩,
    fun x y ↦ closestApproachDist_add_const x y (v x) (v y) a⟩
  · have hrev : ‖a‖ - ‖v x‖ ≤ ‖v x + a‖ := by
      have h := norm_sub_norm_le a (-v x)
      simpa [sub_neg_eq_add, add_comm] using h
    linarith [hv x hx]
  · exact (norm_add_le (v x) a).trans (by linarith [hv x hx])

/-- Supremum-form Galilean shift lemma: if `S` is nonempty, `v` is bounded on `S`, and
`‖a‖ > sup_{x ∈ S} ‖v x‖`, then the shifted velocities have speeds in
`[‖a‖ - sup, ‖a‖ + sup] ⊂ (0, ∞)` and preserve injectivity and closest-approach distances. -/
theorem galilean_shift_sSup_bounds {S : Set (EuclideanSpace ℝ (Fin 2))} (hne : S.Nonempty)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hbd : BddAbove ((fun x ↦ ‖v x‖) '' S)) {a : EuclideanSpace ℝ (Fin 2)}
    (ha : sSup ((fun x ↦ ‖v x‖) '' S) < ‖a‖) :
    let supV := sSup ((fun x ↦ ‖v x‖) '' S)
    0 ≤ supV ∧ 0 < ‖a‖ - supV ∧
      (S.InjOn (fun x ↦ v x + a) ↔ S.InjOn v) ∧
      (∀ x ∈ S, ‖a‖ - supV ≤ ‖v x + a‖ ∧ ‖v x + a‖ ≤ ‖a‖ + supV) ∧
      (∀ x y, closestApproachDist x y (v x + a) (v y + a) =
        closestApproachDist x y (v x) (v y)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hsup0 : 0 ≤ sSup ((fun x ↦ ‖v x‖) '' S) :=
    (norm_nonneg (v x₀)).trans (le_csSup hbd ⟨x₀, hx₀, rfl⟩)
  have hv : ∀ x ∈ S, ‖v x‖ ≤ sSup ((fun x ↦ ‖v x‖) '' S) :=
    fun x hx ↦ le_csSup hbd ⟨x, hx, rfl⟩
  exact ⟨hsup0, galilean_shift_bounds hv ha⟩

/-- Explicit shift vector `(4, 0)` satisfying `‖(4, 0)‖ = 4 > π / √2`. -/
noncomputable def explicitShiftVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(4 : ℝ), 0]

/-- Definitional unfolding of `explicitShiftVec`. -/
theorem explicitShiftVec_def : explicitShiftVec = WithLp.toLp 2 ![(4 : ℝ), 0] := rfl

/-- The norm of `explicitShiftVec` is `4`. -/
@[simp]
theorem norm_explicitShiftVec : ‖explicitShiftVec‖ = 4 := by
  have hsq : ‖explicitShiftVec‖ ^ 2 = 4 ^ 2 := by
    rw [fin2_norm_sq_eq, explicitShiftVec_def]
    simp
  nlinarith [norm_nonneg explicitShiftVec]

/-- Shifted non-colliding velocity assignment on `ℤ × ℤ` adding `a` to `arctanLatticeVel`. -/
noncomputable def shiftedArctanLatticeVel (a : EuclideanSpace ℝ (Fin 2)) (z : ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  arctanLatticeVel z + a

/-- Definitional unfolding of `shiftedArctanLatticeVel`. -/
theorem shiftedArctanLatticeVel_def (a : EuclideanSpace ℝ (Fin 2)) (z : ℤ × ℤ) :
    shiftedArctanLatticeVel a z = arctanLatticeVel z + a := rfl

/-- Explicit shifted velocity assignment on `EuclideanSpace ℝ (Fin 2)` using `explicitShiftVec`. -/
noncomputable def explicitShiftedVel (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  arctanLatticeVelPlane x + explicitShiftVec

/-- Definitional unfolding of `explicitShiftedVel`. -/
theorem explicitShiftedVel_def (x : EuclideanSpace ℝ (Fin 2)) :
    explicitShiftedVel x = arctanLatticeVelPlane x + explicitShiftVec := rfl

/-- Explicit witness on `intLatticeSet` with `0 < m ≤ M`, pairwise distinct velocities, uniform
speed bounds `[m, M]`, hard-core separation `≥ 1` at all times, and disjoint moving closed disks
of radius `< 1 / 2`. -/
theorem corollary_lattice_billiards_shifted :
    let m : ℝ := 4 - Real.pi / Real.sqrt 2
    let M : ℝ := 4 + Real.pi / Real.sqrt 2
    0 < m ∧ m ≤ M ∧
      intLatticeSet.InjOn explicitShiftedVel ∧
      (∀ x ∈ intLatticeSet, m ≤ ‖explicitShiftedVel x‖ ∧ ‖explicitShiftedVel x‖ ≤ M) ∧
      (∀ t : ℝ, ∀ x ∈ intLatticeSet, ∀ y ∈ intLatticeSet, x ≠ y →
        1 ≤ ‖(x + t • explicitShiftedVel x) - (y + t • explicitShiftedVel y)‖) ∧
      (∀ ρ : ℝ, ρ < 1 / 2 → ∀ t : ℝ, intLatticeSet.Pairwise fun x y ↦
        Disjoint (Metric.closedBall (x + t • explicitShiftedVel x) ρ)
          (Metric.closedBall (y + t • explicitShiftedVel y) ρ)) := by
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hpi_div_lt : Real.pi / Real.sqrt 2 < 4 := by
    have h1 : Real.pi / Real.sqrt 2 < Real.pi := by
      simpa using div_lt_div_of_pos_left Real.pi_pos zero_lt_one hsqrt
    exact h1.trans Real.pi_lt_four
  have hpi_div_pos : 0 < Real.pi / Real.sqrt 2 :=
    div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  have hv_le : ∀ x ∈ intLatticeSet, ‖arctanLatticeVelPlane x‖ ≤ Real.pi / Real.sqrt 2 := by
    rintro _ ⟨z, rfl⟩
    rw [arctanLatticeVelPlane_intLatticePt]
    exact (norm_arctanLatticeVel_lt z).le
  have ha : Real.pi / Real.sqrt 2 < ‖explicitShiftVec‖ := by
    simpa [norm_explicitShiftVec] using hpi_div_lt
  obtain ⟨hm_pos, hinj_iff, hbounds, _⟩ := galilean_shift_bounds hv_le ha
  rw [norm_explicitShiftVec] at hm_pos hbounds
  have hhard : ∀ t : ℝ, ∀ x ∈ intLatticeSet, ∀ y ∈ intLatticeSet, x ≠ y →
      1 ≤ ‖(x + t • explicitShiftedVel x) - (y + t • explicitShiftedVel y)‖ := by
    intro t x hx y hy hxy
    simp only [explicitShiftedVel_def, norm_sub_add_const_vel]
    exact one_le_norm_sub_arctanLatticeVelPlane t hx hy hxy
  refine ⟨hm_pos, by linarith [hpi_div_pos], hinj_iff.mpr arctanLatticeVelPlane_injOn,
    hbounds, hhard, ?_⟩
  intro ρ hρ t
  exact pairwise_disjoint_closedBall_of_hardCore hhard hρ t

/-- Existence of bounded, pairwise distinct velocities on `intLatticeSet` with closest-approach
distances bounded below by `r > 0`, pairwise disjoint moving closed disks of small positive radius,
and a shifted choice with speeds in a compact interval `[m, M] ⊂ (0, ∞)`. -/
theorem corollary_lattice_billiards :
    (∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (r M : ℝ),
      0 < r ∧ intLatticeSet.InjOn v ∧
      (∀ x ∈ intLatticeSet, ‖v x‖ ≤ M) ∧
      (∀ x ∈ intLatticeSet, ∀ y ∈ intLatticeSet, x ≠ y →
        r ≤ closestApproachDist x y (v x) (v y)) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, intLatticeSet.Pairwise fun x y ↦
        Disjoint (Metric.closedBall (x + t • v x) ρ) (Metric.closedBall (y + t • v y) ρ))) ∧
    (∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (m M : ℝ),
      0 < m ∧ m ≤ M ∧ intLatticeSet.InjOn v ∧
      (∀ x ∈ intLatticeSet, m ≤ ‖v x‖ ∧ ‖v x‖ ≤ M) ∧
      (∀ t : ℝ, ∀ x ∈ intLatticeSet, ∀ y ∈ intLatticeSet, x ≠ y →
        1 ≤ ‖(x + t • v x) - (y + t • v y)‖)) := by
  refine ⟨⟨arctanLatticeVelPlane, 1, Real.pi, zero_lt_one, arctanLatticeVelPlane_injOn,
    ?_, ?_, ⟨1 / 4, by norm_num, arctanLatticeVelPlane_disjoint_closedBall (by norm_num)⟩⟩,
    ⟨explicitShiftedVel, 4 - Real.pi / Real.sqrt 2, 4 + Real.pi / Real.sqrt 2, ?_⟩⟩
  · rintro _ ⟨z, rfl⟩
    rw [arctanLatticeVelPlane_intLatticePt]
    exact (norm_arctanLatticeVel_lt_pi z).le
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    have hab : a ≠ b := fun h ↦ hne (congrArg intLatticePt h)
    simpa only [arctanLatticeVelPlane_intLatticePt] using
      one_le_closestApproachDist_arctanLatticeVel hab
  · obtain ⟨hm_pos, hm_le_M, hinj, hbounds, hhard, _⟩ := corollary_lattice_billiards_shifted
    exact ⟨hm_pos, hm_le_M, hinj, hbounds, hhard⟩

end LatticeBilliards

end Papers.arxiv_2605_23575
