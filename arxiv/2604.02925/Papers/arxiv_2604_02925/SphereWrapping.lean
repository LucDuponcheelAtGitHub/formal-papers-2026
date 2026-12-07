module

public import Papers.arxiv_2604_02925.Defs
import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spherical Exponential Wrapping, Scaling, and Multi-Layer Witnesses

Formalization of the spherical exponential wrapping construction, scaled non-degenerate ball
wrapping, and $2$-layered wrapping witnesses for `wrapping.tex`:

1. General $1$-Lipschitz criterion `Papers.arxiv_2604_02925.lipschitzOnWith_radialRevMap` (and its
   global variant `Papers.arxiv_2604_02925.lipschitzWith_radialRevMap`) for radially symmetric
   surfaces of revolution `Papers.arxiv_2604_02925.radialRevMap`.
2. Section 4 unit sphere $S^2 = \partial B^3$ wrapped non-neatly by the closed disk of radius $\pi$
   (`Papers.arxiv_2604_02925.diskPi`) via `Papers.arxiv_2604_02925.sphereExpMap`, with explicit
   volume, surface area, and area-ratio bounds.
3. Scaled spherical exponential wraps `Papers.arxiv_2604_02925.scaledSphereExpMap` showing that
   every planar sheet `Papers.arxiv_2604_02925.IsSheet` wraps a positive-radius Euclidean ball, so
   `Papers.arxiv_2604_02925.maxWrappableVolume` and
   `Papers.arxiv_2604_02925.maxWrappableConvexVolume` are strictly positive.
4. Section 5, item 2: a $2$-layered wrapping witness `Papers.arxiv_2604_02925.doubleSphereExpMap` of
   the half-radius ball by `Papers.arxiv_2604_02925.diskPi`, contrasted with the failure of
   `Papers.arxiv_2604_02925.sphereExpMap` to admit two disjoint layers.

## Main declarations

- `Papers.arxiv_2604_02925.radialRevMap`, `Papers.arxiv_2604_02925.lipschitzOnWith_radialRevMap`,
  `Papers.arxiv_2604_02925.lipschitzWith_radialRevMap`,
  `Papers.arxiv_2604_02925.radialRevMap_frontier_closedBall`.
- `Papers.arxiv_2604_02925.diskPi`, `Papers.arxiv_2604_02925.unitBall3`,
  `Papers.arxiv_2604_02925.sphereExpMap`, `Papers.arxiv_2604_02925.isSheet_diskPi`,
  `Papers.arxiv_2604_02925.convex_diskPi`, `Papers.arxiv_2604_02925.volume_real_diskPi`,
  `Papers.arxiv_2604_02925.volume_real_diskPi_bounds`,
  `Papers.arxiv_2604_02925.isSolid_unitBall3`, `Papers.arxiv_2604_02925.convex_unitBall3`,
  `Papers.arxiv_2604_02925.frontier_unitBall3`, `Papers.arxiv_2604_02925.volume_real_unitBall3`,
  `Papers.arxiv_2604_02925.hausdorffMeasure_frontier_unitBall3`,
  `Papers.arxiv_2604_02925.diskPi_area_ratio_bounds`,
  `Papers.arxiv_2604_02925.lipschitzOnWith_sphereExpMap`,
  `Papers.arxiv_2604_02925.image_sphereExpMap_diskPi`,
  `Papers.arxiv_2604_02925.sphereExpMap_frontier_diskPi`,
  `Papers.arxiv_2604_02925.isPointwiseBoundaryGlued_sphereExpMap`,
  `Papers.arxiv_2604_02925.wrapsWith_diskPi_unitBall3`,
  `Papers.arxiv_2604_02925.boundaryGluedWrapsWith_diskPi_unitBall3`,
  `Papers.arxiv_2604_02925.boundaryGluedWraps_diskPi_unitBall3`,
  `Papers.arxiv_2604_02925.not_isNeatWrap_sphereExpMap`.
- `Papers.arxiv_2604_02925.scaledSphereExpMap`,
  `Papers.arxiv_2604_02925.wraps_closedBall_of_pi_mul_le`,
  `Papers.arxiv_2604_02925.IsSheet.exists_closedBall_wrapped`,
  `Papers.arxiv_2604_02925.IsSheet.exists_closedBall_boundaryGluedWrapped`,
  `Papers.arxiv_2604_02925.maxWrappableVolume_pos`,
  `Papers.arxiv_2604_02925.maxWrappableConvexVolume_pos`,
  `Papers.arxiv_2604_02925.maxBoundaryGluedWrappableVolume_pos`,
  `Papers.arxiv_2604_02925.maxBoundaryGluedWrappableConvexVolume_pos`.
- `Papers.arxiv_2604_02925.doubleSphereExpMap`,
  `Papers.arxiv_2604_02925.isLayeredWrap_two_diskPi_halfBall`,
  `Papers.arxiv_2604_02925.isPointwiseBoundaryGlued_doubleSphereExpMap`,
  `Papers.arxiv_2604_02925.not_isLayeredWrap_two_sphereExpMap`.

## Source correspondence

- `wrapping.tex`:
  - Section 4 (`lines 90–113`): exponential map from a disk of radius $\pi$ onto $S^2$, area
    ratio $\pi^3 / (4\pi) \approx 2.47$, and non-neatness.
  - Section 5, item 2 (`lines 124–128`): $k$-layered wrapping witnesses and obstructions.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2604_02925

/-! ### 1. General Radial Surface-of-Revolution Infrastructure -/

/-- Radially symmetric surface-of-revolution map $\mathbb{R}^2 \to \mathbb{R}^3$ sending $p$ with
$r = \|p\|$ to $((\rho(r)/r) p_0, (\rho(r)/r) p_1, z(r))$ (with value $(0, 0, z(0))$ at $p = 0$). -/
noncomputable def radialRevMap (ρ z : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  let r := ‖p‖
  let c := if r = 0 then 0 else ρ r / r
  WithLp.toLp 2 ![c * p 0, c * p 1, z r]

/-- Definitional unfolding of `Papers.arxiv_2604_02925.radialRevMap`. -/
theorem radialRevMap_def (ρ z : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    radialRevMap ρ z p =
      let r := ‖p‖
      let c := if r = 0 then 0 else ρ r / r
      WithLp.toLp 2 ![c * p 0, c * p 1, z r] := by
  unfold radialRevMap; rfl

@[simp, grind =]
theorem radialRevMap_apply_zero (ρ z : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    radialRevMap ρ z p 0 = (if ‖p‖ = 0 then 0 else ρ ‖p‖ / ‖p‖) * p 0 := by
  simp [radialRevMap_def]

@[simp, grind =]
theorem radialRevMap_apply_one (ρ z : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    radialRevMap ρ z p 1 = (if ‖p‖ = 0 then 0 else ρ ‖p‖ / ‖p‖) * p 1 := by
  simp [radialRevMap_def]

@[simp, grind =]
theorem radialRevMap_apply_two (ρ z : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    radialRevMap ρ z p 2 = z ‖p‖ := by
  simp [radialRevMap_def]

@[simp, grind =]
theorem radialRevMap_zero (ρ z : ℝ → ℝ) :
    radialRevMap ρ z 0 = WithLp.toLp 2 ![0, 0, z 0] := by
  ext i
  fin_cases i <;> simp

/-- If $0 < R$ and $\rho(R) = 0$, then `radialRevMap ρ z` collapses the boundary circle
$\partial \overline{B}(0, R)$ to the single point $(0, 0, z(R))$. -/
theorem radialRevMap_frontier_closedBall (ρ z : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hρ : ρ R = 0) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) :
    radialRevMap ρ z p = WithLp.toLp 2 ![0, 0, z R] := by
  rw [frontier_closedBall 0 hR.ne', mem_sphere_zero_iff_norm] at hp
  ext i
  fin_cases i <;> simp [hp, hR.ne', hρ]

private lemma radialRevMap_dist_le_of_abs_le {ρ z : ℝ → ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hρ0 : ρ 0 = 0)
    (hc₁ : |if ‖p‖ = 0 then 0 else ρ ‖p‖ / ‖p‖| ≤ 1)
    (hc₂ : |if ‖q‖ = 0 then 0 else ρ ‖q‖ / ‖q‖| ≤ 1)
    (hstep : (ρ ‖p‖ - ρ ‖q‖) ^ 2 + (z ‖p‖ - z ‖q‖) ^ 2 ≤ (‖p‖ - ‖q‖) ^ 2) :
    dist (radialRevMap ρ z p) (radialRevMap ρ z q) ≤ dist p q := by
  let r₁ : ℝ := ‖p‖
  let r₂ : ℝ := ‖q‖
  let c₁ : ℝ := if r₁ = 0 then 0 else ρ r₁ / r₁
  let c₂ : ℝ := if r₂ = 0 then 0 else ρ r₂ / r₂
  have hcr₁ : c₁ * r₁ = ρ r₁ := by
    by_cases h : r₁ = 0
    · simp [c₁, h, hρ0]
    · simp [c₁, h]
  have hcr₂ : c₂ * r₂ = ρ r₂ := by
    by_cases h : r₂ = 0
    · simp [c₂, h, hρ0]
    · simp [c₂, h]
  have hc₁_mul_c₂ : c₁ * c₂ ≤ 1 := by
    have hmul : |c₁ * c₂| ≤ 1 := by
      simpa only [abs_mul, mul_one] using mul_le_mul hc₁ hc₂ (abs_nonneg _) zero_le_one
    exact (abs_le.mp hmul).2
  have hinner : ⟪p, q⟫ ≤ r₁ * r₂ := real_inner_le_norm p q
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 = r₁ ^ 2 := by
    simpa [r₁, Fin.sum_univ_two] using (EuclideanSpace.real_norm_sq_eq p).symm
  have hq_sq : q 0 ^ 2 + q 1 ^ 2 = r₂ ^ 2 := by
    simpa [r₂, Fin.sum_univ_two] using (EuclideanSpace.real_norm_sq_eq q).symm
  have hpq_inner : p 0 * q 0 + p 1 * q 1 = ⟪p, q⟫ := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hdiff :
      dist p q ^ 2 - dist (radialRevMap ρ z p) (radialRevMap ρ z q) ^ 2 =
        ((r₁ - r₂) ^ 2 - ((ρ r₁ - ρ r₂) ^ 2 + (z r₁ - z r₂) ^ 2)) +
          2 * (1 - c₁ * c₂) * (r₁ * r₂ - ⟪p, q⟫) := by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, radialRevMap_apply_zero, radialRevMap_apply_one,
      radialRevMap_apply_two]
    change (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 -
        ((c₁ * p 0 - c₂ * q 0) ^ 2 + (c₁ * p 1 - c₂ * q 1) ^ 2 + (z r₁ - z r₂) ^ 2) =
      ((r₁ - r₂) ^ 2 - ((ρ r₁ - ρ r₂) ^ 2 + (z r₁ - z r₂) ^ 2)) +
        2 * (1 - c₁ * c₂) * (r₁ * r₂ - ⟪p, q⟫)
    rw [← hcr₁, ← hcr₂, ← hpq_inner]
    linear_combination (1 - c₁ ^ 2) * hp_sq + (1 - c₂ ^ 2) * hq_sq
  have hnonneg :
      0 ≤ dist p q ^ 2 - dist (radialRevMap ρ z p) (radialRevMap ρ z q) ^ 2 := by
    rw [hdiff]
    have h1 : 0 ≤ (r₁ - r₂) ^ 2 - ((ρ r₁ - ρ r₂) ^ 2 + (z r₁ - z r₂) ^ 2) :=
      sub_nonneg.mpr hstep
    have h2 : 0 ≤ 2 * (1 - c₁ * c₂) * (r₁ * r₂ - ⟪p, q⟫) :=
      mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hc₁_mul_c₂))
        (sub_nonneg.mpr hinner)
    exact add_nonneg h1 h2
  have hsq : dist (radialRevMap ρ z p) (radialRevMap ρ z q) ^ 2 ≤ dist p q ^ 2 :=
    sub_nonneg.mp hnonneg
  nlinarith [dist_nonneg (x := radialRevMap ρ z p) (y := radialRevMap ρ z q),
    dist_nonneg (x := p) (y := q)]

/-- A radial surface-of-revolution map `radialRevMap ρ z` is $1$-Lipschitz on $\overline{B}(0, R)$
provided $\rho(0) = 0$, $\rho \ge 0$ on $[0, R]$, and the profile curve $r \mapsto (\rho(r), z(r))$
is $1$-Lipschitz on $[0, R]$. -/
theorem lipschitzOnWith_radialRevMap {R : ℝ} (hR : 0 ≤ R) (ρ z : ℝ → ℝ)
    (hρ0 : ρ 0 = 0) (hρ_nonneg : ∀ r ∈ Set.Icc 0 R, 0 ≤ ρ r)
    (hstep : ∀ r₁ ∈ Set.Icc 0 R, ∀ r₂ ∈ Set.Icc 0 R,
      (ρ r₁ - ρ r₂) ^ 2 + (z r₁ - z r₂) ^ 2 ≤ (r₁ - r₂) ^ 2) :
    LipschitzOnWith 1 (radialRevMap ρ z) (Metric.closedBall 0 R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp q hq
  rw [NNReal.coe_one, one_mul]
  have hrp : ‖p‖ ∈ Set.Icc 0 R := ⟨norm_nonneg p, mem_closedBall_zero_iff.mp hp⟩
  have hrq : ‖q‖ ∈ Set.Icc 0 R := ⟨norm_nonneg q, mem_closedBall_zero_iff.mp hq⟩
  have h0R : (0 : ℝ) ∈ Set.Icc 0 R := ⟨le_rfl, hR⟩
  have h_abs_c : ∀ {t : ℝ}, t ∈ Set.Icc 0 R →
      |if t = 0 then 0 else ρ t / t| ≤ 1 := by
    intro t ht
    by_cases ht0 : t = 0
    · simp [ht0]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hρt_nonneg : 0 ≤ ρ t := hρ_nonneg t ht
      have hsq : ρ t ^ 2 ≤ t ^ 2 := by
        have h := hstep t ht 0 h0R
        rw [hρ0, sub_zero, sub_zero] at h
        nlinarith [sq_nonneg (z t - z 0)]
      have hρt_le : ρ t ≤ t := by nlinarith
      have hdiv_nonneg : 0 ≤ ρ t / t := div_nonneg hρt_nonneg htpos.le
      have hdiv_le : ρ t / t ≤ 1 := (div_le_one htpos).mpr hρt_le
      simpa only [ht0, ↓reduceIte, abs_of_nonneg hdiv_nonneg] using hdiv_le
  exact radialRevMap_dist_le_of_abs_le hρ0 (h_abs_c hrp) (h_abs_c hrq) (hstep ‖p‖ hrp ‖q‖ hrq)

/-- Global $1$-Lipschitz criterion for `radialRevMap ρ z` when the profile curve $r \mapsto
(\rho(r), z(r))$ is $1$-Lipschitz on $[0, \infty)$ with $\rho(0) = 0$. -/
theorem lipschitzWith_radialRevMap (ρ z : ℝ → ℝ) (hρ0 : ρ 0 = 0)
    (hstep : ∀ r₁ : ℝ, 0 ≤ r₁ → ∀ r₂ : ℝ, 0 ≤ r₂ →
      (ρ r₁ - ρ r₂) ^ 2 + (z r₁ - z r₂) ^ 2 ≤ (r₁ - r₂) ^ 2) :
    LipschitzWith 1 (radialRevMap ρ z) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [NNReal.coe_one, one_mul]
  have h_abs_c : ∀ {t : ℝ}, 0 ≤ t → |if t = 0 then 0 else ρ t / t| ≤ 1 := by
    intro t ht
    by_cases ht0 : t = 0
    · simp [ht0]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hsq : (ρ t) ^ 2 ≤ t ^ 2 := by
        have h := hstep t ht 0 le_rfl
        rw [hρ0, sub_zero, sub_zero] at h
        nlinarith [sq_nonneg (z t - z 0)]
      have habs : |ρ t| ≤ t := (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg ht)
      have hdiv : |ρ t / t| ≤ 1 := by
        rw [abs_div, abs_of_pos htpos, div_le_one htpos]
        exact habs
      simpa only [ht0, ↓reduceIte] using hdiv
  exact radialRevMap_dist_le_of_abs_le hρ0
    (h_abs_c (norm_nonneg p)) (h_abs_c (norm_nonneg q))
    (hstep ‖p‖ (norm_nonneg p) ‖q‖ (norm_nonneg q))

private lemma sin_sub_sq_add_cos_sub_sq_le (a b : ℝ) :
    (Real.sin a - Real.sin b) ^ 2 + (Real.cos a - Real.cos b) ^ 2 ≤ (a - b) ^ 2 := by
  have h1 : (Real.sin a - Real.sin b) ^ 2 + (Real.cos a - Real.cos b) ^ 2 =
      2 - 2 * Real.cos (a - b) := by
    have hcos : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b :=
      Real.cos_sub a b
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
  have h2 : 2 - 2 * Real.cos (a - b) = 4 * Real.sin ((a - b) / 2) ^ 2 := by
    have hsq := Real.sin_sq_eq_half_sub ((a - b) / 2)
    rw [show 2 * ((a - b) / 2) = a - b by ring] at hsq
    linarith
  have h3 : Real.sin ((a - b) / 2) ^ 2 ≤ ((a - b) / 2) ^ 2 := Real.sin_sq_le_sq
  rw [h1, h2]
  linarith

/-! ### 2. Section 4 Unit Sphere and Disk of Radius $\pi$ -/

/-- The closed planar disk of radius $\pi$ centered at the origin in $\mathbb{R}^2$. -/
noncomputable def diskPi : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 Real.pi

/-- Definitional unfolding of `Papers.arxiv_2604_02925.diskPi`. -/
theorem diskPi_def : diskPi = Metric.closedBall 0 Real.pi := by
  unfold diskPi; rfl

/-- The closed unit ball in $\mathbb{R}^3$. -/
noncomputable def unitBall3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall 0 1

/-- Definitional unfolding of `Papers.arxiv_2604_02925.unitBall3`. -/
theorem unitBall3_def : unitBall3 = Metric.closedBall 0 1 := by
  unfold unitBall3; rfl

/-- `diskPi` is a valid planar sheet (`Papers.arxiv_2604_02925.IsSheet`). -/
theorem isSheet_diskPi : IsSheet diskPi := by
  rw [diskPi_def]
  exact isSheet_closedBall 0 Real.pi_pos

/-- `diskPi` is convex. -/
theorem convex_diskPi : Convex ℝ diskPi := by
  rw [diskPi_def]
  exact convex_closedBall 0 Real.pi

/-- The planar area of `diskPi` is $\pi^3$. -/
theorem volume_real_diskPi : volume.real diskPi = Real.pi ^ 3 := by
  rw [diskPi_def, Measure.real_def, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- Numerical bounds $31 < \mathrm{Area}(\text{diskPi}) < 31.1$. -/
theorem volume_real_diskPi_bounds : 31 < volume.real diskPi ∧ volume.real diskPi < 31.1 := by
  rw [volume_real_diskPi]
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpow_lo : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by decide)
  have hpow_hi : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hhi Real.pi_pos.le (by decide)
  constructor <;> linarith [show (31 : ℝ) < (3.1415 : ℝ) ^ 3 by norm_num,
    show (3.1416 : ℝ) ^ 3 < 31.1 by norm_num]

/-- `unitBall3` is a compact connected solid (`Papers.arxiv_2604_02925.IsSolid`). -/
theorem isSolid_unitBall3 : IsSolid unitBall3 := by
  rw [unitBall3_def]
  exact isSolid_closedBall 0 zero_le_one

/-- `unitBall3` is convex. -/
theorem convex_unitBall3 : Convex ℝ unitBall3 := by
  rw [unitBall3_def]
  exact convex_closedBall 0 1

/-- The boundary of `unitBall3` is the unit sphere $S^2$. -/
theorem frontier_unitBall3 : frontier unitBall3 = Metric.sphere 0 1 := by
  rw [unitBall3_def, frontier_closedBall 0 one_ne_zero]

/-- The volume of `unitBall3` is $\frac{4}{3}\pi$. -/
theorem volume_real_unitBall3 : volume.real unitBall3 = 4 * Real.pi / 3 := by
  rw [unitBall3_def, Measure.real_def, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The $2$-dimensional Euclidean Hausdorff surface area of $\partial B^3$ is $4\pi$. -/
theorem hausdorffMeasure_frontier_unitBall3 :
    μHE[2] (frontier unitBall3) = ENNReal.ofReal (4 * Real.pi) := by
  rw [frontier_unitBall3]
  have h := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin 3)) one_pos
  rw [finrank_euclideanSpace_fin] at h
  simp only [Nat.reduceSub, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul, mul_one] at h
  rw [h, show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The area ratio $\mathrm{Area}(\text{diskPi}) / (4\pi) = \pi^2 / 4$ lies in $(2.46, 2.47)$. -/
theorem diskPi_area_ratio_bounds :
    2.46 < volume.real diskPi / (4 * Real.pi) ∧ volume.real diskPi / (4 * Real.pi) < 2.47 := by
  rw [volume_real_diskPi, show Real.pi ^ 3 / (4 * Real.pi) = Real.pi ^ 2 / 4 by
    field_simp [Real.pi_pos.ne']]
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsq_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hsq_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
  constructor <;> linarith [show (2.46 : ℝ) < (3.1415 : ℝ) ^ 2 / 4 by norm_num,
    show (3.1416 : ℝ) ^ 2 / 4 < 2.47 by norm_num]

/-- The spherical exponential map from $\mathbb{R}^2$ to $S^2 \subset \mathbb{R}^3$, sending $p$ at
radius $r = \|p\|$ to $((\sin r / r) p_0, (\sin r / r) p_1, \cos r)$. -/
noncomputable def sphereExpMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  radialRevMap Real.sin Real.cos p

/-- Definitional unfolding of `Papers.arxiv_2604_02925.sphereExpMap`. -/
theorem sphereExpMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    sphereExpMap p = radialRevMap Real.sin Real.cos p := by
  unfold sphereExpMap; rfl

private lemma radialRevMap_sin_cos_norm (p : EuclideanSpace ℝ (Fin 2)) :
    ‖radialRevMap Real.sin Real.cos p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [radialRevMap_apply_zero, radialRevMap_apply_one, radialRevMap_apply_two]
  by_cases hp : ‖p‖ = 0
  · simp [hp]
  · have hpsq : p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := by
      simpa [Fin.sum_univ_two] using (EuclideanSpace.real_norm_sq_eq p).symm
    have hcalc : (Real.sin ‖p‖ / ‖p‖ * p 0) ^ 2 + (Real.sin ‖p‖ / ‖p‖ * p 1) ^ 2 +
        Real.cos ‖p‖ ^ 2 =
        (Real.sin ‖p‖ / ‖p‖) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) + Real.cos ‖p‖ ^ 2 := by ring
    simp only [hp, ↓reduceIte]
    rw [hcalc, hpsq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hp), Real.sin_sq_add_cos_sq]

private lemma sphereExpMap_surj_sphere {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ p ∈ diskPi, sphereExpMap p = y ∧ ‖p‖ = Real.arccos (y 2) := by
  rw [mem_sphere_zero_iff_norm] at hy
  have hysq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq y
    rw [hy, one_pow, Fin.sum_univ_three] at h
    exact h.symm
  have hy2_sq : y 2 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hy2_bounds : -1 ≤ y 2 ∧ y 2 ≤ 1 := abs_le_of_sq_le_sq' hy2_sq zero_le_one
  let r : ℝ := Real.arccos (y 2)
  have hr_nonneg : 0 ≤ r := Real.arccos_nonneg (y 2)
  have hr_le_pi : r ≤ Real.pi := Real.arccos_le_pi (y 2)
  have hcos_r : Real.cos r = y 2 := Real.cos_arccos hy2_bounds.1 hy2_bounds.2
  have hsin_r : Real.sin r = √(1 - y 2 ^ 2) := Real.sin_arccos (y 2)
  have hs_sq : 1 - y 2 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by linarith
  by_cases hxy0 : y 0 ^ 2 + y 1 ^ 2 = 0
  · have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 1)]
    have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0)]
    have hy2_cases : y 2 = 1 ∨ y 2 = -1 := by
      have h : y 2 ^ 2 = 1 := by linarith
      exact sq_eq_one_iff.mp h
    rcases hy2_cases with hy2_eq | hy2_eq
    · refine ⟨0, ?_, ?_, ?_⟩
      · rw [diskPi_def, mem_closedBall_zero_iff, norm_zero]
        exact Real.pi_pos.le
      · rw [sphereExpMap_def, radialRevMap_zero]
        ext i
        fin_cases i <;> simp [hy0, hy1, hy2_eq]
      · simp [hy2_eq]
    · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
      have hp_norm : ‖p‖ = Real.pi := by
        rw [← sq_eq_sq₀ (norm_nonneg p) Real.pi_pos.le, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two]
        simp [p]
      refine ⟨p, ?_, ?_, ?_⟩
      · rw [diskPi_def, mem_closedBall_zero_iff, hp_norm]
      · rw [sphereExpMap_def]
        ext i
        fin_cases i <;> simp [p, hp_norm, Real.pi_pos.ne', hy0, hy1, hy2_eq]
      · simp [hp_norm, hy2_eq]
  · have hs_pos : 0 < y 0 ^ 2 + y 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hxy0)
    let s : ℝ := √(y 0 ^ 2 + y 1 ^ 2)
    have hs_pos' : 0 < s := Real.sqrt_pos.mpr hs_pos
    have hsin_eq : Real.sin r = s := by rw [hsin_r, hs_sq]
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      rw [hr0, Real.sin_zero] at hsin_eq
      exact hs_pos'.ne' hsin_eq.symm
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r / s * y 0, r / s * y 1]
    have hp_norm : ‖p‖ = r := by
      rw [← sq_eq_sq₀ (norm_nonneg p) hr_nonneg, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      have hs_sq' : s ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt hs_pos.le
      calc (p 0) ^ 2 + (p 1) ^ 2
          = (r / s) ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by simp [p]; ring
        _ = (r ^ 2 / s ^ 2) * s ^ 2 := by rw [div_pow, hs_sq']
        _ = r ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hs_pos'.ne')
    refine ⟨p, ?_, ?_, hp_norm⟩
    · rw [diskPi_def, mem_closedBall_zero_iff, hp_norm]
      exact hr_le_pi
    · rw [sphereExpMap_def]
      ext i
      fin_cases i
      · simp [p, hp_norm, hr_ne0, hsin_eq]
        field_simp [hr_ne0, hs_pos'.ne']
      · simp [p, hp_norm, hr_ne0, hsin_eq]
        field_simp [hr_ne0, hs_pos'.ne']
      · simp [hp_norm, hcos_r]

/-- `sphereExpMap` is $1$-Lipschitz on `diskPi`. -/
theorem lipschitzOnWith_sphereExpMap : LipschitzOnWith 1 sphereExpMap diskPi := by
  rw [diskPi_def]
  change LipschitzOnWith 1 (radialRevMap Real.sin Real.cos) (Metric.closedBall 0 Real.pi)
  refine lipschitzOnWith_radialRevMap Real.pi_pos.le Real.sin Real.cos Real.sin_zero ?_ ?_
  · intro r hr
    exact Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2
  · intro r₁ _ r₂ _
    exact sin_sub_sq_add_cos_sub_sq_le r₁ r₂

/-- The image of `diskPi` under `sphereExpMap` is the entire unit sphere $S^2$. -/
theorem image_sphereExpMap_diskPi : sphereExpMap '' diskPi = Metric.sphere 0 1 := by
  ext y
  constructor
  · rintro ⟨p, _, rfl⟩
    rw [mem_sphere_zero_iff_norm, sphereExpMap_def]
    exact radialRevMap_sin_cos_norm p
  · intro hy
    obtain ⟨p, hp, hpy, _⟩ := sphereExpMap_surj_sphere hy
    exact ⟨p, hp, hpy⟩

/-- Every boundary point of `diskPi` is mapped to the south pole $(0, 0, -1)$ by `sphereExpMap`. -/
theorem sphereExpMap_frontier_diskPi :
    ∀ p ∈ frontier diskPi, sphereExpMap p = WithLp.toLp 2 ![0, 0, -1] := by
  intro p hp
  rw [diskPi_def] at hp
  rw [sphereExpMap_def]
  simpa only [Real.cos_pi] using
    radialRevMap_frontier_closedBall Real.sin Real.cos Real.pi_pos Real.sin_pi hp

/-- `sphereExpMap` identifies every boundary point of `diskPi` with its antipode on the boundary,
so it is pointwise boundary glued. -/
theorem isPointwiseBoundaryGlued_sphereExpMap : IsPointwiseBoundaryGlued diskPi sphereExpMap := by
  rw [isPointwiseBoundaryGlued_def]
  intro x hx
  have hx_norm : ‖x‖ = Real.pi := by
    rw [diskPi_def, frontier_closedBall 0 Real.pi_pos.ne', mem_sphere_zero_iff_norm] at hx
    exact hx
  have hneg_mem : -x ∈ frontier diskPi := by
    rw [diskPi_def, frontier_closedBall 0 Real.pi_pos.ne', mem_sphere_zero_iff_norm, norm_neg]
    exact hx_norm
  have hne : -x ≠ x := by
    intro h
    have hx0 : x = 0 := by
      have h2 : (2 : ℝ) • x = 0 := by
        calc (2 : ℝ) • x = x + x := two_smul ℝ x
          _ = -x + x := by nth_rw 1 [← h]
          _ = 0 := neg_add_cancel x
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hx0, norm_zero] at hx_norm
    exact Real.pi_pos.ne' hx_norm.symm
  refine ⟨-x, hneg_mem, hne, ?_⟩
  rw [sphereExpMap_frontier_diskPi (-x) hneg_mem, sphereExpMap_frontier_diskPi x hx]

/-- `sphereExpMap` realizes a $1$-Lipschitz wrapping of `unitBall3` by `diskPi`. -/
theorem wrapsWith_diskPi_unitBall3 : WrapsWith diskPi unitBall3 sphereExpMap := by
  refine WrapsWith.of_frontier_subset lipschitzOnWith_sphereExpMap ?_
  rw [frontier_unitBall3, image_sphereExpMap_diskPi]

/-- `sphereExpMap` realizes a boundary-glued $1$-Lipschitz wrapping of `unitBall3` by `diskPi`. -/
theorem boundaryGluedWrapsWith_diskPi_unitBall3 :
    BoundaryGluedWrapsWith diskPi unitBall3 sphereExpMap :=
  BoundaryGluedWrapsWith.of_pointwise wrapsWith_diskPi_unitBall3
    isPointwiseBoundaryGlued_sphereExpMap

/-- `diskPi` boundary-glued wraps `unitBall3`. -/
theorem boundaryGluedWraps_diskPi_unitBall3 : BoundaryGluedWraps diskPi unitBall3 :=
  (boundaryGluedWraps_def diskPi unitBall3).mpr
    ⟨sphereExpMap, boundaryGluedWrapsWith_diskPi_unitBall3⟩

/-- `sphereExpMap` is not a neat wrap of `unitBall3` by `diskPi` (the planar area $\pi^3$ strictly
exceeds the surface area $4\pi$). -/
theorem not_isNeatWrap_sphereExpMap : ¬ IsNeatWrap diskPi unitBall3 sphereExpMap := by
  intro h
  have harea := congrArg ENNReal.toReal h.areaEq
  rw [hausdorffMeasure_frontier_unitBall3, ENNReal.toReal_ofReal (by positivity),
    ← Measure.real_def, volume_real_diskPi] at harea
  have hsq : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [Real.pi_pos, hsq]

/-! ### 3. Scaled Spherical Exponential Wrap and Non-Degenerate Sheet Positivity -/

/-- Scaled spherical exponential map sending $\overline{B}(0, R\pi) \subset \mathbb{R}^2$
surjectively onto $\partial \overline{B}(0, R) \subset \mathbb{R}^3$. -/
noncomputable def scaledSphereExpMap (R : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  radialRevMap (fun t ↦ R * Real.sin (t / R)) (fun t ↦ R * Real.cos (t / R)) p

/-- Definitional unfolding of `Papers.arxiv_2604_02925.scaledSphereExpMap`. -/
theorem scaledSphereExpMap_def (R : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    scaledSphereExpMap R p =
      radialRevMap (fun t ↦ R * Real.sin (t / R)) (fun t ↦ R * Real.cos (t / R)) p := by
  unfold scaledSphereExpMap; rfl

private lemma lipschitzWith_scaledSphereExpMap {R : ℝ} (hR : 0 < R) :
    LipschitzWith 1 (scaledSphereExpMap R) := by
  rw [show scaledSphereExpMap R =
    radialRevMap (fun t ↦ R * Real.sin (t / R)) (fun t ↦ R * Real.cos (t / R)) from
      funext (scaledSphereExpMap_def R)]
  refine lipschitzWith_radialRevMap _ _ (by simp) ?_
  intro r₁ _ r₂ _
  have hmul :
      (R * Real.sin (r₁ / R) - R * Real.sin (r₂ / R)) ^ 2 +
        (R * Real.cos (r₁ / R) - R * Real.cos (r₂ / R)) ^ 2 =
        R ^ 2 * ((Real.sin (r₁ / R) - Real.sin (r₂ / R)) ^ 2 +
          (Real.cos (r₁ / R) - Real.cos (r₂ / R)) ^ 2) := by ring
  rw [hmul]
  have htrig := mul_le_mul_of_nonneg_left
    (sin_sub_sq_add_cos_sub_sq_le (r₁ / R) (r₂ / R)) (sq_nonneg R)
  have hring : R ^ 2 * (r₁ / R - r₂ / R) ^ 2 = (r₁ - r₂) ^ 2 := by
    field_simp [hR.ne']
  linarith

private lemma scaledSphereExpMap_smul {R : ℝ} (hR : 0 < R) (q : EuclideanSpace ℝ (Fin 2)) :
    scaledSphereExpMap R (R • q) = R • sphereExpMap q := by
  rw [scaledSphereExpMap_def, sphereExpMap_def]
  have hnorm : ‖R • q‖ = R * ‖q‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
  ext i
  fin_cases i
  · by_cases hq : ‖q‖ = 0
    · have hq0 : q = 0 := norm_eq_zero.mp hq
      simp [hq0]
    · have hRq : R * ‖q‖ ≠ 0 := mul_ne_zero hR.ne' hq
      simp [hnorm, hq, hRq]
      field_simp [hR.ne', hq]
  · by_cases hq : ‖q‖ = 0
    · have hq0 : q = 0 := norm_eq_zero.mp hq
      simp [hq0]
    · have hRq : R * ‖q‖ ≠ 0 := mul_ne_zero hR.ne' hq
      simp [hnorm, hq, hRq]
      field_simp [hR.ne', hq]
  · simp [hnorm, mul_div_cancel_left₀ _ hR.ne']

private lemma wrapsWith_scaledSphereExpMap {R : ℝ} (hR : 0 < R) :
    WrapsWith (Metric.closedBall 0 (R * Real.pi)) (Metric.closedBall 0 R)
      (scaledSphereExpMap R) := by
  refine WrapsWith.of_frontier_subset (lipschitzWith_scaledSphereExpMap hR).lipschitzOnWith ?_
  rw [frontier_closedBall 0 hR.ne']
  intro y hy
  have hy' : R⁻¹ • y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      mem_sphere_zero_iff_norm.mp hy, inv_mul_cancel₀ hR.ne']
  rw [← image_sphereExpMap_diskPi] at hy'
  obtain ⟨q, hq, hq_eq⟩ := hy'
  refine ⟨R • q, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hq) hR.le
  · rw [scaledSphereExpMap_smul hR, hq_eq, smul_inv_smul₀ hR.ne']

private lemma isometryEquiv_vaddConst_symm_image_closedBall {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (IsometryEquiv.vaddConst c).symm '' Metric.closedBall c r = Metric.closedBall 0 r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, IsometryEquiv.vaddConst_symm_apply, vsub_eq_sub, ← dist_eq_norm]
    exact mem_closedBall.mp hy
  · intro hx
    refine ⟨x + c, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact mem_closedBall_zero_iff.mp hx
    · rw [IsometryEquiv.vaddConst_symm_apply, vsub_eq_sub, add_sub_cancel_right]

/-- For every $R > 0$, a planar closed disk of radius $R\pi$ centered at $c$ wraps any
$3$-dimensional closed ball of radius $R$ centered at $y$. -/
theorem wraps_closedBall_of_pi_mul_le {R : ℝ} (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 3)) :
    Wraps (Metric.closedBall c (R * Real.pi)) (Metric.closedBall y R) := by
  rw [wraps_def]
  exact ⟨_, WrapsWith.isometry_comp
    (IsometryEquiv.vaddConst c).symm (IsometryEquiv.vaddConst y).symm
    (isometryEquiv_vaddConst_symm_image_closedBall c (R * Real.pi))
    (isometryEquiv_vaddConst_symm_image_closedBall y R)
    (wrapsWith_scaledSphereExpMap hR)⟩

/-- Every valid planar sheet `Papers.arxiv_2604_02925.IsSheet` wraps a closed Euclidean ball of some
strictly positive radius centered at the origin. -/
theorem IsSheet.exists_closedBall_wrapped {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    ∃ r : ℝ, 0 < r ∧ Wraps D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r) := by
  obtain ⟨c, hc⟩ := hD.interior_nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let r : ℝ := ε / (2 * Real.pi)
  have hr : 0 < r := div_pos hε (mul_pos zero_lt_two Real.pi_pos)
  have hrpi : r * Real.pi = ε / 2 := by
    dsimp only [r]
    field_simp [Real.pi_pos.ne']
  have hsub : Metric.closedBall c (r * Real.pi) ⊆ D := by
    rw [hrpi]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  let e2 := (IsometryEquiv.vaddConst c).symm
  let e3 := (IsometryEquiv.vaddConst (0 : EuclideanSpace ℝ (Fin 3))).symm
  have hw0 : WrapsWith (Metric.closedBall c (r * Real.pi)) (Metric.closedBall 0 r)
      (e3.symm ∘ scaledSphereExpMap r ∘ e2) :=
    WrapsWith.isometry_comp e2 e3
      (isometryEquiv_vaddConst_symm_image_closedBall c (r * Real.pi))
      (isometryEquiv_vaddConst_symm_image_closedBall 0 r)
      (wrapsWith_scaledSphereExpMap hr)
  have hlip : LipschitzOnWith 1 (e3.symm ∘ scaledSphereExpMap r ∘ e2) D := by
    have he2 : LipschitzWith 1 e2 := e2.isometry.lipschitzWith
    have he3 : LipschitzWith 1 e3.symm := e3.symm.isometry.lipschitzWith
    have hcomp := he3.comp ((lipschitzWith_scaledSphereExpMap hr).comp he2)
    simpa [one_mul, Function.comp_assoc] using hcomp.lipschitzOnWith (s := D)
  refine ⟨r, hr, ?_⟩
  rw [wraps_def]
  exact ⟨_, hw0.mono_sheet hsub hlip⟩

/-- Every valid planar sheet `D` has strictly positive `maxWrappableConvexVolume D`. -/
theorem maxWrappableConvexVolume_pos {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    0 < maxWrappableConvexVolume D := by
  obtain ⟨r, hr, hw⟩ := hD.exists_closedBall_wrapped
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 r
  have hB : IsSolid B := isSolid_closedBall 0 hr.le
  have hconv : Convex ℝ B := convex_closedBall 0 r
  have hvol_eq : volume.real B = (4 * Real.pi / 3) * r ^ 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_closedBall_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hvol_pos : 0 < volume.real B := by
    rw [hvol_eq]
    positivity
  have hbdd : BddAbove {v : ℝ | ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B' ∧ Convex ℝ B' ∧ Wraps D B' ∧ volume.real B' = v} := by
    refine (Wraps.bddAbove_volume hD).mono ?_
    rintro v ⟨B', hB', _, hw', rfl⟩
    exact ⟨B', hB', hw', rfl⟩
  have hle : volume.real B ≤ maxWrappableConvexVolume D := by
    rw [maxWrappableConvexVolume_def]
    exact le_csSup hbdd ⟨B, hB, hconv, hw, rfl⟩
  exact lt_of_lt_of_le hvol_pos hle

/-- Every valid planar sheet `D` has strictly positive `maxWrappableVolume D`. -/
theorem maxWrappableVolume_pos {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    0 < maxWrappableVolume D :=
  lt_of_lt_of_le (maxWrappableConvexVolume_pos hD)
    (maxWrappableConvexVolume_le_maxWrappableVolume hD)

private noncomputable def clampedScaledSphereExpMap (R : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  radialRevMap
    (fun t ↦ if t ≤ R * Real.pi then R * Real.sin (t / R) else 0)
    (fun t ↦ if t ≤ R * Real.pi then R * Real.cos (t / R) else -R) p

private lemma lipschitzWith_clampedScaledSphereExpMap {R : ℝ} (hR : 0 < R) :
    LipschitzWith 1 (clampedScaledSphereExpMap R) := by
  rw [show clampedScaledSphereExpMap R =
    radialRevMap
      (fun t ↦ if t ≤ R * Real.pi then R * Real.sin (t / R) else 0)
      (fun t ↦ if t ≤ R * Real.pi then R * Real.cos (t / R) else -R) from rfl]
  refine lipschitzWith_radialRevMap _ _ (by simp [mul_nonneg hR.le Real.pi_pos.le]) ?_
  have htrig_le : ∀ a b : ℝ,
      (R * Real.sin (a / R) - R * Real.sin (b / R)) ^ 2 +
        (R * Real.cos (a / R) - R * Real.cos (b / R)) ^ 2 ≤ (a - b) ^ 2 := by
    intro a b
    have hmul :
        (R * Real.sin (a / R) - R * Real.sin (b / R)) ^ 2 +
          (R * Real.cos (a / R) - R * Real.cos (b / R)) ^ 2 =
          R ^ 2 * ((Real.sin (a / R) - Real.sin (b / R)) ^ 2 +
            (Real.cos (a / R) - Real.cos (b / R)) ^ 2) := by ring
    rw [hmul]
    have h1 := mul_le_mul_of_nonneg_left
      (sin_sub_sq_add_cos_sub_sq_le (a / R) (b / R)) (sq_nonneg R)
    have hring : R ^ 2 * (a / R - b / R) ^ 2 = (a - b) ^ 2 := by field_simp [hR.ne']
    linarith
  have hpi_sin : R * Real.sin ((R * Real.pi) / R) = 0 := by
    rw [mul_div_cancel_left₀ _ hR.ne', Real.sin_pi, mul_zero]
  have hpi_cos : R * Real.cos ((R * Real.pi) / R) = -R := by
    rw [mul_div_cancel_left₀ _ hR.ne', Real.cos_pi, mul_neg, mul_one]
  intro r₁ _ r₂ _
  by_cases h1 : r₁ ≤ R * Real.pi <;> by_cases h2 : r₂ ≤ R * Real.pi
  · simp only [h1, h2, ↓reduceIte]
    exact htrig_le r₁ r₂
  · simp only [h1, h2, ↓reduceIte]
    have hlt : R * Real.pi < r₂ := lt_of_not_ge h2
    have hstep := htrig_le r₁ (R * Real.pi)
    rw [hpi_sin, hpi_cos] at hstep
    have hsq : (r₁ - R * Real.pi) ^ 2 ≤ (r₁ - r₂) ^ 2 := by nlinarith
    linarith
  · simp only [h1, h2, ↓reduceIte]
    have hlt : R * Real.pi < r₁ := lt_of_not_ge h1
    have hstep := htrig_le (R * Real.pi) r₂
    rw [hpi_sin, hpi_cos] at hstep
    have hsq : (R * Real.pi - r₂) ^ 2 ≤ (r₁ - r₂) ^ 2 := by nlinarith
    linarith
  · simp only [h1, h2, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    exact sq_nonneg _

private lemma clampedScaledSphereExpMap_eq_of_mem {R : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R * Real.pi)) :
    clampedScaledSphereExpMap R p = scaledSphereExpMap R p := by
  have hp' : ‖p‖ ≤ R * Real.pi := mem_closedBall_zero_iff.mp hp
  ext i
  fin_cases i <;>
    simp [clampedScaledSphereExpMap, scaledSphereExpMap, radialRevMap, hp']

private lemma clampedScaledSphereExpMap_eq_south_of_gt {R : ℝ} (hR : 0 ≤ R)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : R * Real.pi < ‖p‖) :
    clampedScaledSphereExpMap R p = WithLp.toLp 2 ![0, 0, -R] := by
  have hnot : ¬ ‖p‖ ≤ R * Real.pi := not_le.mpr hp
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hp
    exact absurd hp (not_lt.mpr (mul_nonneg hR Real.pi_pos.le))
  ext i
  fin_cases i <;>
    simp [clampedScaledSphereExpMap, radialRevMap, hnot, hp0]

/-- Every valid planar sheet `Papers.arxiv_2604_02925.IsSheet` boundary-glued wraps a closed
Euclidean ball of some strictly positive radius centered at the origin. -/
theorem IsSheet.exists_closedBall_boundaryGluedWrapped
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    ∃ r : ℝ, 0 < r ∧ BoundaryGluedWraps D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r) := by
  obtain ⟨c, hc⟩ := hD.interior_nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
  let r : ℝ := ε / (2 * Real.pi)
  have hr : 0 < r := div_pos hε (mul_pos zero_lt_two Real.pi_pos)
  have hrpi : r * Real.pi = ε / 2 := by
    dsimp only [r]
    field_simp [Real.pi_pos.ne']
  have hsub_int : Metric.closedBall c (r * Real.pi) ⊆ interior D := by
    rw [hrpi]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hsub : Metric.closedBall c (r * Real.pi) ⊆ D := hsub_int.trans interior_subset
  let e2 := (IsometryEquiv.vaddConst c).symm
  let e3 := (IsometryEquiv.vaddConst (0 : EuclideanSpace ℝ (Fin 3))).symm
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    e3.symm ∘ clampedScaledSphereExpMap r ∘ e2
  have hw_inner : WrapsWith (Metric.closedBall 0 (r * Real.pi)) (Metric.closedBall 0 r)
      (clampedScaledSphereExpMap r) := by
    have hw_s := wrapsWith_scaledSphereExpMap hr
    refine ⟨(lipschitzWith_clampedScaledSphereExpMap hr).lipschitzOnWith, ?_⟩
    intro x hx γ hcont h0 hlim
    obtain ⟨t, ht, q, hq, hq_eq⟩ := hw_s.crosses x hx γ hcont h0 hlim
    exact ⟨t, ht, q, hq, by rw [clampedScaledSphereExpMap_eq_of_mem hq, hq_eq]⟩
  have hw0 : WrapsWith (Metric.closedBall c (r * Real.pi)) (Metric.closedBall 0 r) f :=
    WrapsWith.isometry_comp e2 e3
      (isometryEquiv_vaddConst_symm_image_closedBall c (r * Real.pi))
      (isometryEquiv_vaddConst_symm_image_closedBall 0 r)
      hw_inner
  have hlip : LipschitzOnWith 1 f D := by
    have he2 : LipschitzWith 1 e2 := e2.isometry.lipschitzWith
    have he3 : LipschitzWith 1 e3.symm := e3.symm.isometry.lipschitzWith
    have hcomp := he3.comp ((lipschitzWith_clampedScaledSphereExpMap hr).comp he2)
    simpa [one_mul, f, Function.comp_assoc] using hcomp.lipschitzOnWith (s := D)
  have hwD : WrapsWith D (Metric.closedBall 0 r) f := hw0.mono_sheet hsub hlip
  have hconst_front : ∀ x ∈ frontier D, f x = WithLp.toLp 2 ![0, 0, -r] := by
    intro x hx
    have hx_not_int : x ∉ interior D := hx.2
    have hx_not_ball : x ∉ Metric.closedBall c (r * Real.pi) :=
      fun hmem ↦ hx_not_int (hsub_int hmem)
    have hx_gt : r * Real.pi < ‖e2 x‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_not_ball
      simpa [e2, IsometryEquiv.vaddConst_symm_apply, vsub_eq_sub] using hx_not_ball
    change e3.symm (clampedScaledSphereExpMap r (e2 x)) = WithLp.toLp 2 ![0, 0, -r]
    rw [clampedScaledSphereExpMap_eq_south_of_gt hr.le hx_gt]
    simp [e3]
  have hglue : IsPointwiseBoundaryGlued D f := by
    rw [isPointwiseBoundaryGlued_def]
    obtain ⟨a, ha, b, hb, hab⟩ := hD.frontier_nontrivial
    intro x hx
    by_cases hxa : x = a
    · exact ⟨b, hb, by rw [hxa]; exact hab.symm, by rw [hconst_front b hb, hconst_front x hx]⟩
    · exact ⟨a, ha, Ne.symm hxa, by rw [hconst_front a ha, hconst_front x hx]⟩
  exact ⟨r, hr, (boundaryGluedWraps_def _ _).mpr ⟨f, BoundaryGluedWrapsWith.of_pointwise hwD hglue⟩⟩

/-- Every valid planar sheet `D` has strictly positive `maxBoundaryGluedWrappableConvexVolume D`. -/
theorem maxBoundaryGluedWrappableConvexVolume_pos
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    0 < maxBoundaryGluedWrappableConvexVolume D := by
  obtain ⟨r, hr, hw⟩ := hD.exists_closedBall_boundaryGluedWrapped
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 r
  have hB : IsSolid B := isSolid_closedBall 0 hr.le
  have hconv : Convex ℝ B := convex_closedBall 0 r
  have hvol_eq : volume.real B = (4 * Real.pi / 3) * r ^ 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_closedBall_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hvol_pos : 0 < volume.real B := by
    rw [hvol_eq]
    positivity
  have hbdd : BddAbove {v : ℝ | ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B' ∧ Convex ℝ B' ∧ BoundaryGluedWraps D B' ∧ volume.real B' = v} := by
    refine (BoundaryGluedWraps.bddAbove_volume hD).mono ?_
    rintro v ⟨B', hB', _, hw', rfl⟩
    exact ⟨B', hB', hw', rfl⟩
  have hle : volume.real B ≤ maxBoundaryGluedWrappableConvexVolume D := by
    rw [maxBoundaryGluedWrappableConvexVolume_def]
    exact le_csSup hbdd ⟨B, hB, hconv, hw, rfl⟩
  exact lt_of_lt_of_le hvol_pos hle

/-- Every valid planar sheet `D` has strictly positive `maxBoundaryGluedWrappableVolume D`. -/
theorem maxBoundaryGluedWrappableVolume_pos
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    0 < maxBoundaryGluedWrappableVolume D :=
  lt_of_lt_of_le (maxBoundaryGluedWrappableConvexVolume_pos hD)
    (maxBoundaryGluedWrappableConvexVolume_le_maxBoundaryGluedWrappableVolume hD)

/-! ### 4. Section 5 Item 2: $2$-Layered Wrapping Witness and Strict Separation -/

/-- Double-frequency radial exponential map wrapping `diskPi` twice around the ball of radius
$1/2$ centered at the origin. -/
noncomputable def doubleSphereExpMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  radialRevMap (fun r ↦ (1 / 2) * |Real.sin (2 * r)|) (fun r ↦ (1 / 2) * Real.cos (2 * r)) p

/-- Definitional unfolding of `Papers.arxiv_2604_02925.doubleSphereExpMap`. -/
theorem doubleSphereExpMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    doubleSphereExpMap p =
      radialRevMap (fun r ↦ (1 / 2) * |Real.sin (2 * r)|)
        (fun r ↦ (1 / 2) * Real.cos (2 * r)) p := by
  unfold doubleSphereExpMap; rfl

private lemma lipschitzOnWith_doubleSphereExpMap :
    LipschitzOnWith 1 doubleSphereExpMap diskPi := by
  rw [diskPi_def, show doubleSphereExpMap =
    radialRevMap (fun r ↦ (1 / 2) * |Real.sin (2 * r)|) (fun r ↦ (1 / 2) * Real.cos (2 * r)) from
      funext doubleSphereExpMap_def]
  refine lipschitzOnWith_radialRevMap Real.pi_pos.le _ _ (by simp)
    (fun r _ ↦ by positivity) ?_
  intro r₁ _ r₂ _
  have habs_sq : (|Real.sin (2 * r₁)| - |Real.sin (2 * r₂)|) ^ 2 ≤
      (Real.sin (2 * r₁) - Real.sin (2 * r₂)) ^ 2 := by
    have h := abs_abs_sub_abs_le_abs_sub (Real.sin (2 * r₁)) (Real.sin (2 * r₂))
    exact sq_le_sq.mpr h
  have htrig := sin_sub_sq_add_cos_sub_sq_le (2 * r₁) (2 * r₂)
  have h1 : ((1 / 2 : ℝ) * |Real.sin (2 * r₁)| - (1 / 2) * |Real.sin (2 * r₂)|) ^ 2 +
      ((1 / 2) * Real.cos (2 * r₁) - (1 / 2) * Real.cos (2 * r₂)) ^ 2 ≤
      (1 / 4 : ℝ) * ((Real.sin (2 * r₁) - Real.sin (2 * r₂)) ^ 2 +
        (Real.cos (2 * r₁) - Real.cos (2 * r₂)) ^ 2) := by
    nlinarith
  nlinarith

private lemma doubleSphereExpMap_eq_half_of_le_pi_div_two {q : EuclideanSpace ℝ (Fin 2)}
    (hq : ‖q‖ ≤ Real.pi) :
    doubleSphereExpMap ((1 / 2 : ℝ) • q) = (1 / 2 : ℝ) • sphereExpMap q := by
  rw [doubleSphereExpMap_def, sphereExpMap_def]
  have hnorm : ‖(1 / 2 : ℝ) • q‖ = (1 / 2) * ‖q‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hsin_nonneg : 0 ≤ Real.sin ‖q‖ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (norm_nonneg q) hq
  refine PiLp.ext fun i ↦ ?_
  match i with
  | 0 =>
    by_cases hq0 : ‖q‖ = 0
    · simp [norm_eq_zero.mp hq0]
    · have hhalf : (1 / 2 : ℝ) * ‖q‖ ≠ 0 := by positivity
      rw [radialRevMap_apply_zero, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        radialRevMap_apply_zero, hnorm,
        show 2 * ((1 / 2 : ℝ) * ‖q‖) = ‖q‖ by ring, abs_of_nonneg hsin_nonneg]
      simp only [hhalf, hq0, ↓reduceIte]
      field_simp [hq0]
  | 1 =>
    by_cases hq0 : ‖q‖ = 0
    · simp [norm_eq_zero.mp hq0]
    · have hhalf : (1 / 2 : ℝ) * ‖q‖ ≠ 0 := by positivity
      rw [radialRevMap_apply_one, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        radialRevMap_apply_one, hnorm,
        show 2 * ((1 / 2 : ℝ) * ‖q‖) = ‖q‖ by ring, abs_of_nonneg hsin_nonneg]
      simp only [hhalf, hq0, ↓reduceIte]
      field_simp [hq0]
  | 2 =>
    rw [radialRevMap_apply_two, PiLp.smul_apply, smul_eq_mul, radialRevMap_apply_two, hnorm,
      show 2 * ((1 / 2 : ℝ) * ‖q‖) = ‖q‖ by ring]

private noncomputable def diskPiLayer0 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 (Real.pi / 2) ∪ {WithLp.toLp 2 ![Real.pi / 2, 0]}

private noncomputable def diskPiLayer1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  diskPi \ diskPiLayer0

private lemma norm_toLp_two_zero (a : ℝ) :
    ‖(WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg a), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp [sq_abs]

private lemma diskPiLayer0_subset : diskPiLayer0 ⊆ diskPi := by
  refine union_subset ?_ (singleton_subset_iff.mpr ?_)
  · rw [diskPi_def]
    exact (Metric.ball_subset_closedBall).trans
      (Metric.closedBall_subset_closedBall (by linarith [Real.pi_pos]))
  · rw [diskPi_def, mem_closedBall_zero_iff, norm_toLp_two_zero,
      abs_of_nonneg (half_pos Real.pi_pos).le]
    linarith [Real.pi_pos]

private lemma doubleSphereExpMap_south_at_pi_div_two (s : ℝ) (hs : |s| = Real.pi / 2) :
    doubleSphereExpMap (WithLp.toLp 2 ![s, 0]) = WithLp.toLp 2 ![0, 0, -(1 / 2)] := by
  have hp_norm : ‖(WithLp.toLp 2 ![s, 0] : EuclideanSpace ℝ (Fin 2))‖ = Real.pi / 2 := by
    rw [norm_toLp_two_zero, hs]
  rw [doubleSphereExpMap_def]
  ext k
  fin_cases k <;> simp [hp_norm, (by positivity : Real.pi / 2 ≠ 0),
    show 2 * (Real.pi / 2) = Real.pi by ring]

private lemma sphere_half_exists_preimage_lt_pi {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))
    (hxs : x ≠ WithLp.toLp 2 ![0, 0, -(1 / 2)]) :
    ∃ q ∈ diskPi, sphereExpMap q = (2 : ℝ) • x ∧ ‖q‖ < Real.pi := by
  have hx_norm : ‖x‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp hx
  let y2 : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • x
  have hy2_mem : y2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp only [y2, norm_smul, Real.norm_of_nonneg zero_le_two, hx_norm]
    norm_num
  obtain ⟨q, hq, hq_eq, hq_arccos⟩ := sphereExpMap_surj_sphere hy2_mem
  have hy2_sq_sum : y2 0 ^ 2 + y2 1 ^ 2 + y2 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq y2
    rw [mem_sphere_zero_iff_norm.mp hy2_mem, one_pow, Fin.sum_univ_three] at h
    exact h.symm
  have hy2_2_ne : y2 2 ≠ -1 := by
    intro hneg1
    have hsq : y2 0 ^ 2 + y2 1 ^ 2 + y2 2 ^ 2 = 1 := hy2_sq_sum
    rw [hneg1] at hsq
    have hx0' : y2 0 = 0 := by nlinarith [sq_nonneg (y2 1)]
    have hx1' : y2 1 = 0 := by nlinarith [sq_nonneg (y2 0)]
    apply hxs
    refine PiLp.ext fun k ↦ ?_
    match k with
    | 0 =>
      have hx0'' : (2 : ℝ) * x 0 = 0 := by simpa [y2] using hx0'
      have hs0 : (WithLp.toLp 2 ![0, 0, -(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by simp
      rw [hs0]
      linarith
    | 1 =>
      have hx1'' : (2 : ℝ) * x 1 = 0 := by simpa [y2] using hx1'
      have hs1 : (WithLp.toLp 2 ![0, 0, -(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by simp
      rw [hs1]
      linarith
    | 2 =>
      have hx2'' : (2 : ℝ) * x 2 = -1 := by simpa [y2] using hneg1
      have hs2 : (WithLp.toLp 2 ![0, 0, -(1 / 2 : ℝ)] :
          EuclideanSpace ℝ (Fin 3)) 2 = -(1 / 2) := by simp
      rw [hs2]
      linarith
  have hy2_2_gt : -1 < y2 2 := by
    have hsq : y2 2 ^ 2 ≤ 1 ^ 2 := by
      nlinarith [hy2_sq_sum, sq_nonneg (y2 0), sq_nonneg (y2 1)]
    have hge : -1 ≤ y2 2 := (abs_le_of_sq_le_sq' hsq zero_le_one).1
    exact lt_of_le_of_ne hge (Ne.symm hy2_2_ne)
  exact ⟨q, hq, hq_eq, by rw [hq_arccos]; exact Real.arccos_lt_pi.mpr hy2_2_gt⟩

private lemma sphere_half_subset_doubleSphereExpMap_layer0 :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆ doubleSphereExpMap '' diskPiLayer0 := by
  intro x hx
  by_cases hxs : x = WithLp.toLp 2 ![0, 0, -(1 / 2)]
  · refine ⟨WithLp.toLp 2 ![Real.pi / 2, 0], Or.inr rfl, ?_⟩
    rw [hxs, doubleSphereExpMap_south_at_pi_div_two _ (abs_of_nonneg (half_pos Real.pi_pos).le)]
  · obtain ⟨q, hq, hq_eq, hq_lt⟩ := sphere_half_exists_preimage_lt_pi hx hxs
    have hq_le : ‖q‖ ≤ Real.pi := by
      rw [diskPi_def, mem_closedBall_zero_iff] at hq
      exact hq
    refine ⟨(1 / 2 : ℝ) • q, Or.inl ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · rw [doubleSphereExpMap_eq_half_of_le_pi_div_two hq_le, hq_eq, smul_smul]
      norm_num

private lemma sphere_half_subset_doubleSphereExpMap_layer1 :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆ doubleSphereExpMap '' diskPiLayer1 := by
  intro x hx
  let n₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
  have hn₀_norm : ‖n₀‖ = Real.pi / 2 := by
    rw [norm_toLp_two_zero, abs_of_nonneg (half_pos Real.pi_pos).le]
  by_cases hxs : x = WithLp.toLp 2 ![0, 0, -(1 / 2)]
  · let n₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(Real.pi / 2), 0]
    have hn₁_norm : ‖n₁‖ = Real.pi / 2 := by
      rw [norm_toLp_two_zero, abs_neg, abs_of_nonneg (half_pos Real.pi_pos).le]
    have hn₁_mem : n₁ ∈ diskPi := by
      rw [diskPi_def, mem_closedBall_zero_iff, hn₁_norm]
      linarith [Real.pi_pos]
    have hn₁_ne_n₀ : n₁ ≠ n₀ := by
      intro h
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      simp only [n₁, n₀, Matrix.cons_val_zero] at h0
      linarith [Real.pi_pos]
    refine ⟨n₁, ⟨hn₁_mem, ?_⟩, ?_⟩
    · rintro (hball | hpt)
      · rw [mem_ball_zero_iff, hn₁_norm] at hball
        exact lt_irrefl _ hball
      · exact hn₁_ne_n₀ (mem_singleton_iff.mp hpt)
    · rw [hxs, doubleSphereExpMap_south_at_pi_div_two _
        (by rw [abs_neg, abs_of_nonneg (half_pos Real.pi_pos).le])]
  · obtain ⟨q, hq, hq_eq, _⟩ := sphere_half_exists_preimage_lt_pi hx hxs
    have hq_le : ‖q‖ ≤ Real.pi := by
      rw [diskPi_def, mem_closedBall_zero_iff] at hq
      exact hq
    by_cases hq0 : ‖q‖ = 0
    · have hx_north : x = WithLp.toLp 2 ![0, 0, 1 / 2] := by
        have h0' : (2 : ℝ) • x = sphereExpMap 0 := by rw [← norm_eq_zero.mp hq0, hq_eq]
        rw [sphereExpMap_def, radialRevMap_zero] at h0'
        refine PiLp.ext fun k ↦ ?_
        match k with
        | 0 =>
          have h0k : (2 : ℝ) * x 0 = 0 := by
            simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0'
          have hn0 : (WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
            simp
          rw [hn0]; linarith
        | 1 =>
          have h1k : (2 : ℝ) * x 1 = 0 := by
            simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0'
          have hn1 : (WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
            simp
          rw [hn1]; linarith
        | 2 =>
          have h2k : (2 : ℝ) * x 2 = 1 := by
            simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0'
          have hn2 : (WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] :
              EuclideanSpace ℝ (Fin 3)) 2 = 1 / 2 := by simp
          rw [hn2]; linarith
      let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
      have hp_norm : ‖p‖ = Real.pi := by
        rw [norm_toLp_two_zero, abs_of_nonneg Real.pi_pos.le]
      refine ⟨p, ⟨by rw [diskPi_def, mem_closedBall_zero_iff, hp_norm], ?_⟩, ?_⟩
      · rintro (hball | hpt)
        · rw [mem_ball_zero_iff, hp_norm] at hball
          linarith [Real.pi_pos]
        · have hnorm_eq := congrArg norm (mem_singleton_iff.mp hpt)
          rw [hp_norm, hn₀_norm] at hnorm_eq
          linarith [Real.pi_pos]
      · rw [hx_north, doubleSphereExpMap_def]
        ext k
        fin_cases k <;> simp [p, hp_norm, Real.pi_pos.ne']
    · have hq_pos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
      let r' : ℝ := Real.pi - ‖q‖ / 2
      have hr'_gt : Real.pi / 2 < r' := by dsimp only [r']; linarith
      have hr'_le : r' ≤ Real.pi := by dsimp only [r']; linarith
      have hr'_pos : 0 < r' := lt_trans (half_pos Real.pi_pos) hr'_gt
      let p : EuclideanSpace ℝ (Fin 2) := (r' / ‖q‖) • q
      have hp_norm : ‖p‖ = r' := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr'_pos.le hq_pos.le), div_mul_cancel₀ _ hq0]
      have h2r' : 2 * r' = 2 * Real.pi - ‖q‖ := by dsimp only [r']; ring
      have hsin_abs : |Real.sin (2 * r')| = Real.sin ‖q‖ := by
        rw [h2r', Real.sin_two_pi_sub, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hq_pos.le hq_le)]
      have hcos_eq : Real.cos (2 * r') = Real.cos ‖q‖ := by
        rw [h2r', Real.cos_two_pi_sub]
      refine ⟨p, ⟨by rw [diskPi_def, mem_closedBall_zero_iff, hp_norm]; exact hr'_le, ?_⟩, ?_⟩
      · rintro (hball | hpt)
        · rw [mem_ball_zero_iff, hp_norm] at hball
          linarith
        · have hnorm_eq := congrArg norm (mem_singleton_iff.mp hpt)
          rw [hp_norm, hn₀_norm] at hnorm_eq
          linarith
      · have hhalf_eq : (1 / 2 : ℝ) • sphereExpMap q = x := by
          rw [hq_eq, smul_smul]
          norm_num
        rw [← hhalf_eq, doubleSphereExpMap_def, sphereExpMap_def]
        refine PiLp.ext fun k ↦ ?_
        match k with
        | 0 =>
          rw [radialRevMap_apply_zero, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            radialRevMap_apply_zero, hp_norm, hsin_abs]
          simp only [hr'_pos.ne', hq0, ↓reduceIte]
          field_simp [hr'_pos.ne', hq0]
        | 1 =>
          rw [radialRevMap_apply_one, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            radialRevMap_apply_one, hp_norm, hsin_abs]
          simp only [hr'_pos.ne', hq0, ↓reduceIte]
          field_simp [hr'_pos.ne', hq0]
        | 2 =>
          rw [radialRevMap_apply_two, PiLp.smul_apply, smul_eq_mul, radialRevMap_apply_two,
            hp_norm, hcos_eq]

/-- `doubleSphereExpMap` realizes a $2$-layered wrap of the closed ball $\overline{B}(0, 1/2)$ by
`diskPi`. -/
theorem isLayeredWrap_two_diskPi_halfBall :
    IsLayeredWrap 2 diskPi (Metric.closedBall 0 (1 / 2)) doubleSphereExpMap := by
  refine ⟨lipschitzOnWith_doubleSphereExpMap, ![diskPiLayer0, diskPiLayer1], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact Set.disjoint_sdiff_right
    · exact Set.disjoint_sdiff_left
    · exact False.elim (hij rfl)
  · intro i
    fin_cases i
    · exact diskPiLayer0_subset
    · exact Set.sdiff_subset
  · intro i x hx γ _ h0 _
    rw [frontier_closedBall 0 (by norm_num)] at hx
    refine ⟨0, le_rfl, ?_⟩
    rw [h0]
    fin_cases i
    · exact sphere_half_subset_doubleSphereExpMap_layer0 hx
    · exact sphere_half_subset_doubleSphereExpMap_layer1 hx

/-- `doubleSphereExpMap` collapses `frontier diskPi` to `(0, 0, 1/2)`, hence is pointwise boundary
glued. -/
theorem isPointwiseBoundaryGlued_doubleSphereExpMap :
    IsPointwiseBoundaryGlued diskPi doubleSphereExpMap := by
  have hfront : ∀ p ∈ frontier diskPi,
      doubleSphereExpMap p = WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] := by
    intro p hp
    rw [diskPi_def, frontier_closedBall 0 Real.pi_pos.ne', mem_sphere_zero_iff_norm] at hp
    ext i
    fin_cases i <;> simp [doubleSphereExpMap, radialRevMap, hp, Real.pi_pos.ne']
  rw [isPointwiseBoundaryGlued_def]
  intro x hx
  have hneg_mem : -x ∈ frontier diskPi := by
    rw [diskPi_def, frontier_closedBall 0 Real.pi_pos.ne', mem_sphere_zero_iff_norm, norm_neg]
    rw [diskPi_def, frontier_closedBall 0 Real.pi_pos.ne', mem_sphere_zero_iff_norm] at hx
    exact hx
  have hne : -x ≠ x := by
    intro h
    have hx_norm : ‖x‖ = Real.pi := by
      rw [diskPi_def, frontier_closedBall 0 Real.pi_pos.ne', mem_sphere_zero_iff_norm] at hx
      exact hx
    have hx0 : x = 0 := by
      have h2 : (2 : ℝ) • x = 0 := by
        calc
          (2 : ℝ) • x = x + x := two_smul ℝ x
          _ = -x + x := by nth_rw 1 [← h]
          _ = 0 := neg_add_cancel x
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hx0, norm_zero] at hx_norm
    exact Real.pi_pos.ne' hx_norm.symm
  refine ⟨-x, hneg_mem, hne, ?_⟩
  rw [hfront (-x) hneg_mem, hfront x hx]

/-- `sphereExpMap` is not a $2$-layered wrap of `unitBall3` by `diskPi`: the north pole
$(0, 0, 1) \in \partial B^3$ has $0$ as its unique preimage in `diskPi`, so two disjoint layers
cannot both meet the outward radial escape ray from $(0, 0, 1)$. -/
theorem not_isLayeredWrap_two_sphereExpMap :
    ¬ IsLayeredWrap 2 diskPi unitBall3 sphereExpMap := by
  intro h
  obtain ⟨layers, hdisj, hsub, hcross⟩ := h.exists_layers
  let north : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hnorth_norm : ‖north‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg north) zero_le_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    simp [north]
  have hnorth_front : north ∈ frontier unitBall3 := by
    rw [frontier_unitBall3, mem_sphere_zero_iff_norm]
    exact hnorth_norm
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 + t) • north
  have hcont : ContinuousOn γ (Set.Ici 0) :=
    ((continuous_const.add continuous_id).smul continuous_const).continuousOn
  have h0 : γ 0 = north := by simp [γ]
  have hlim : Tendsto (fun t ↦ ‖γ t‖) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ |1 + t|) atTop atTop :=
      tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    refine h1.congr fun t ↦ ?_
    simp [γ, norm_smul, hnorth_norm]
  have hzero : ∀ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) ∈ layers i := by
    intro i
    obtain ⟨t, ht, p, hp, hpeq⟩ := hcross i north hnorth_front γ hcont h0 hlim
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hnorm_p : ‖sphereExpMap p‖ = 1 := by
      rw [sphereExpMap_def]
      exact radialRevMap_sin_cos_norm p
    have hnorm_γ : ‖γ t‖ = 1 + t := by
      simp [γ, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t), hnorth_norm]
    have hteq0 : t = 0 := by
      have hnorm_eq := congrArg norm hpeq
      rw [hnorm_p, hnorm_γ] at hnorm_eq
      linarith
    have hpnorth : sphereExpMap p = north := by rw [hpeq, hteq0, h0]
    have hp_disk : p ∈ diskPi := hsub i hp
    rw [diskPi_def, mem_closedBall_zero_iff] at hp_disk
    have hcos : Real.cos ‖p‖ = 1 := by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hpnorth
      simpa [sphereExpMap_def, north] using h2
    have hp_norm_eq0 : ‖p‖ = 0 := by
      have harc := Real.arccos_cos (norm_nonneg p) hp_disk
      rw [hcos, Real.arccos_one] at harc
      exact harc.symm
    have hp0 : p = 0 := norm_eq_zero.mp hp_norm_eq0
    rwa [← hp0]
  exact Set.disjoint_iff.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) ⟨hzero 0, hzero 1⟩

end Papers.arxiv_2604_02925
