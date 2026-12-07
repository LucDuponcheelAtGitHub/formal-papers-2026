module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Surface Measure and Radial-Extension Regularity on Unit Spheres

This module develops the spherical surface measure and Rademacher differentiability infrastructure
on the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` underlying the near-field
negative-refraction analysis of Jiang and Sui (`arXiv:2603.10483v1`).

Given a radial profile `ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ`, we define its
canonical `0`-homogeneous extension `sphereRadialExt ρ` on `EuclideanSpace ℝ (Fin n)` by radial
normalization away from the origin (and `0` at `0`). Using Rademacher's theorem in ambient
Euclidean space together with polar disintegration of Lebesgue measure onto
`(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere`, we prove:

1. If `ρ` is Lipschitz on `closure Ω`, then `sphereRadialExt ρ` is Fréchet differentiable at
   `(x : EuclideanSpace ℝ (Fin n))` for `volume.toSphere`-almost every `x ∈ interior Ω`.
2. At any interior differentiability point `x₀ ∈ interior Ω` where a differentiable ambient
   function `H` touches `ρ` from below or from above on `closure Ω`, `fderiv ℝ H x₀` agrees with
   `fderiv ℝ (sphereRadialExt ρ) x₀` on the tangent hyperplane `(ℝ ∙ (x₀ : ℝⁿ))ᗮ`.
3. Any two unit vectors in the closed half-space `0 ≤ ⟪x₀, w⟫_ℝ` orthogonal to all tangent vectors
   `(L v) • x₀ + r₀ • v` (`⟪x₀, v⟫_ℝ = 0`, `0 < r₀`) coincide, yielding uniqueness of the unit
   normal to a refractor at every regular point.
4. For `2 ≤ n` and `P ≠ 0`, every hyperplane slice `{x ∈ S^{n-1} | ⟪x, P⟫_ℝ = c}` (and every finite
   union of such slices) has `volume.toSphere` measure zero, while for `1 ≤ n` every nonempty open
   subset of `S^{n-1}` has strictly positive `volume.toSphere` measure.

## Main declarations

- `Papers.«arxiv-2603.10483».sphereRadialExt`: canonical `0`-homogeneous radial extension of a
  function on `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` to `EuclideanSpace ℝ (Fin n)`, with
  API lemmas `sphereRadialExt_def`, `sphereRadialExt_zero`, `sphereRadialExt_of_ne_zero`,
  `sphereRadialExt_coe`, `sphereRadialExt_smul_pos`, `sphereRadialExt_smul_coe`,
  `sphereRadialExt_neg`, and `fderiv_sphereRadialExt_self`.
- `Papers.«arxiv-2603.10483».ae_differentiableAt_sphereRadialExt`: `volume.toSphere`-almost
  everywhere Fréchet differentiability of `sphereRadialExt ρ` on `interior Ω` when `ρ` is
  Lipschitz on `closure Ω`.
- `Papers.«arxiv-2603.10483».fderiv_eq_on_orthocomplement_of_le_on_closure`,
  `Papers.«arxiv-2603.10483».fderiv_eq_on_orthocomplement_of_ge_on_closure`: agreement of ambient
  Fréchet derivatives along spherical tangent directions at lower or upper supporting points.
- `Papers.«arxiv-2603.10483».unit_normal_unique_of_tangent_orthogonality`: uniqueness of unit
  normals with nonnegative radial inner product orthogonal to a radial-graph tangent space.
- `Papers.«arxiv-2603.10483».toSphere_hyperplane_eq_zero`,
  `Papers.«arxiv-2603.10483».toSphere_mem_finite_inner_eq_zero`,
  `Papers.«arxiv-2603.10483».toSphere_pos_of_isOpen_nonempty`: nullity of hyperplane slices
  (`2 ≤ n`) and positivity on nonempty open subsets (`1 ≤ n`) for `volume.toSphere`.

## Source correspondence

- `manuscript.tex` (`arXiv:2603.10483v1`):
  - Section 3.1–3.3 and Section 4.2 (`Remark 4.3`, `Proposition 4.2`, `Lemma 4.1`): almost
    everywhere differentiability of Lipschitz refractor profiles on `S^{n-1}` and uniqueness of
    the refractor normal outside the singular null set via supporting ovals
    (`ae_differentiableAt_sphereRadialExt`, `fderiv_eq_on_orthocomplement_of_le_on_closure`,
    `fderiv_eq_on_orthocomplement_of_ge_on_closure`,
    `unit_normal_unique_of_tangent_orthogonality`).
  - Section 5 (`Definition 5.1`) and Section 6.1 (`Theorem 6.1`): spherical surface measure
    `volume.toSphere`, positivity on nonempty open subsets, and nullity of hyperplane level sets
    `{x ∈ S^{n-1} | x · (P₁ / |P₁|) = cⱼ}` for `n ≥ 2` (`toSphere_hyperplane_eq_zero`,
    `toSphere_mem_finite_inner_eq_zero`, `toSphere_pos_of_isOpen_nonempty`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Canonical `0`-homogeneous radial extension -/

/-- Canonical `0`-homogeneous extension of a function `ρ` on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` to `EuclideanSpace ℝ (Fin n)`, sending `0` to `0`
and every nonzero vector `z` to `ρ (‖z‖⁻¹ • z)`. -/
def sphereRadialExt {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if hz : z = 0 then 0 else
    ρ ⟨‖z‖⁻¹ • z, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

/-- Definitional unfolding of `sphereRadialExt`. -/
theorem sphereRadialExt_def {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    sphereRadialExt ρ z =
      by
        classical
        exact if hz : z = 0 then 0 else
          ρ ⟨‖z‖⁻¹ • z, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩ := by
  rw [sphereRadialExt]

/-- At the origin, `sphereRadialExt ρ` evaluates to `0`. -/
@[simp, grind =]
theorem sphereRadialExt_zero {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    sphereRadialExt ρ 0 = 0 := by
  rw [sphereRadialExt_def]
  simp

/-- Away from the origin, `sphereRadialExt ρ z` evaluates `ρ` at the radial normalization
`‖z‖⁻¹ • z` on the unit sphere. -/
theorem sphereRadialExt_of_ne_zero {n : ℕ}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    sphereRadialExt ρ z =
      ρ ⟨‖z‖⁻¹ • z, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩ := by
  rw [sphereRadialExt_def]
  simp [hz]

/-- On the unit sphere itself, `sphereRadialExt ρ` agrees pointwise with `ρ`. -/
@[simp, grind =]
theorem sphereRadialExt_coe {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereRadialExt ρ (x : EuclideanSpace ℝ (Fin n)) = ρ x := by
  have hx0 : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    ne_zero_of_mem_sphere one_ne_zero x
  rw [sphereRadialExt_of_ne_zero hx0]
  congr 1
  ext1
  simp [norm_eq_of_mem_sphere x]

/-- Positive radial scaling invariance (`0`-homogeneity) of `sphereRadialExt ρ` on nonzero
vectors. -/
theorem sphereRadialExt_smul_pos {n : ℕ}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {r : ℝ} {z : EuclideanSpace ℝ (Fin n)} (hr : 0 < r) (hz : z ≠ 0) :
    sphereRadialExt ρ (r • z) = sphereRadialExt ρ z := by
  rw [sphereRadialExt_of_ne_zero (smul_ne_zero hr.ne' hz), sphereRadialExt_of_ne_zero hz]
  congr 1
  ext1
  change ‖r • z‖⁻¹ • (r • z) = ‖z‖⁻¹ • z
  rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm r ‖z‖, mul_inv, mul_smul,
    inv_smul_smul₀ hr.ne']

/-- Along any open positive ray `r • x` through `x ∈ S^{n-1}`, `sphereRadialExt ρ` equals `ρ x`. -/
theorem sphereRadialExt_smul_coe {n : ℕ}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {r : ℝ} (hr : 0 < r) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereRadialExt ρ (r • (x : EuclideanSpace ℝ (Fin n))) = ρ x := by
  rw [sphereRadialExt_smul_pos hr (ne_zero_of_mem_sphere one_ne_zero x), sphereRadialExt_coe]

/-- Compatibility of `sphereRadialExt` with pointwise negation. -/
@[simp, grind =]
theorem sphereRadialExt_neg {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    sphereRadialExt (-ρ) z = -sphereRadialExt ρ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [sphereRadialExt_of_ne_zero hz, sphereRadialExt_of_ne_zero hz]
    rfl

/-- Because `sphereRadialExt ρ` is constant along positive rays, its Fréchet derivative at any
differentiability point `x₀ ∈ S^{n-1}` vanishes in the radial direction `x₀`. -/
theorem fderiv_sphereRadialExt_self {n : ℕ}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hρ : DifferentiableAt ℝ (sphereRadialExt ρ) (x₀ : EuclideanSpace ℝ (Fin n))) :
    fderiv ℝ (sphereRadialExt ρ) (x₀ : EuclideanSpace ℝ (Fin n))
      (x₀ : EuclideanSpace ℝ (Fin n)) = 0 := by
  let u₀ : EuclideanSpace ℝ (Fin n) := x₀
  have hγ : HasDerivAt (fun t : ℝ ↦ (1 + t) • u₀) u₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const u₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ sphereRadialExt ρ ((1 + t) • u₀))
      (fderiv ℝ (sphereRadialExt ρ) u₀ u₀) 0 := by
    have hf : HasFDerivAt (sphereRadialExt ρ) (fderiv ℝ (sphereRadialExt ρ) u₀)
        ((1 + (0 : ℝ)) • u₀) := by
      simpa using hρ.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hγ
  have heq : (fun t : ℝ ↦ sphereRadialExt ρ ((1 + t) • u₀)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ ρ x₀ := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    exact sphereRadialExt_smul_coe (by linarith [mem_Ioi.mp ht]) x₀
  exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (ρ x₀)).congr_of_eventuallyEq heq)

/-! ### Section 2: Rademacher differentiability on the unit sphere -/

private lemma norm_inv_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z₁ z₂ : E} (hz₁ : 1 ≤ ‖z₁‖) (hz₂ : z₂ ≠ 0) :
    ‖‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂‖ ≤ 2 * ‖z₁ - z₂‖ := by
  have hr₁_pos : 0 < ‖z₁‖ := lt_of_lt_of_le zero_lt_one hz₁
  have hr₂_pos : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  have hr₁_inv : ‖z₁‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz₁
  have hdecomp : ‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂ =
      ‖z₁‖⁻¹ • (z₁ - z₂) + (‖z₁‖⁻¹ - ‖z₂‖⁻¹) • z₂ := by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
  have hrad : |(‖z₁‖⁻¹ - ‖z₂‖⁻¹)| * ‖z₂‖ ≤ ‖z₁‖⁻¹ * ‖z₁ - z₂‖ := by
    have hmul : (‖z₁‖⁻¹ - ‖z₂‖⁻¹) * ‖z₂‖ = ‖z₁‖⁻¹ * (‖z₂‖ - ‖z₁‖) := by
      rw [sub_mul, mul_sub, inv_mul_cancel₀ hr₂_pos.ne', inv_mul_cancel₀ hr₁_pos.ne']
    calc
      |‖z₁‖⁻¹ - ‖z₂‖⁻¹| * ‖z₂‖ = |(‖z₁‖⁻¹ - ‖z₂‖⁻¹) * ‖z₂‖| := by
        rw [abs_mul, abs_of_pos hr₂_pos]
      _ = ‖z₁‖⁻¹ * |‖z₂‖ - ‖z₁‖| := by
        rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hr₁_pos)]
      _ ≤ ‖z₁‖⁻¹ * ‖z₁ - z₂‖ := by
        gcongr
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le z₁ z₂
  calc
    ‖‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂‖
      ≤ ‖‖z₁‖⁻¹ • (z₁ - z₂)‖ + ‖(‖z₁‖⁻¹ - ‖z₂‖⁻¹) • z₂‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
    _ = ‖z₁‖⁻¹ * ‖z₁ - z₂‖ + |‖z₁‖⁻¹ - ‖z₂‖⁻¹| * ‖z₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr₁_pos)]
    _ ≤ ‖z₁‖⁻¹ * ‖z₁ - z₂‖ + ‖z₁‖⁻¹ * ‖z₁ - z₂‖ := by gcongr
    _ ≤ 1 * ‖z₁ - z₂‖ + 1 * ‖z₁ - z₂‖ := by gcongr
    _ = 2 * ‖z₁ - z₂‖ := by ring

private lemma lipschitzOnWith_sphereRadialExt_sector {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {K : ℝ≥0}
    (hlip : LipschitzOnWith K ρ (closure Ω)) :
    LipschitzOnWith (2 * K) (sphereRadialExt ρ)
      {z : EuclideanSpace ℝ (Fin n) |
        1 ≤ ‖z‖ ∧ ∃ x ∈ closure Ω, ‖z‖⁻¹ • z = (x : EuclideanSpace ℝ (Fin n))} := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rcases hz₁ with ⟨hn₁, x₁, hx₁, heq₁⟩
  rcases hz₂ with ⟨hn₂, x₂, hx₂, heq₂⟩
  have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hn₁).ne'
  have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hn₂).ne'
  have hval₁ : sphereRadialExt ρ z₁ = ρ x₁ := by
    rw [sphereRadialExt_of_ne_zero hz₁_ne]
    exact congrArg ρ (Subtype.ext heq₁)
  have hval₂ : sphereRadialExt ρ z₂ = ρ x₂ := by
    rw [sphereRadialExt_of_ne_zero hz₂_ne]
    exact congrArg ρ (Subtype.ext heq₂)
  rw [hval₁, hval₂]
  calc
    dist (ρ x₁) (ρ x₂) ≤ (K : ℝ) * dist x₁ x₂ := hlip.dist_le_mul x₁ hx₁ x₂ hx₂
    _ = (K : ℝ) * ‖‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂‖ := by
      rw [Subtype.dist_eq, dist_eq_norm, ← heq₁, ← heq₂]
    _ ≤ (K : ℝ) * (2 * ‖z₁ - z₂‖) := by
      gcongr
      exact norm_inv_norm_smul_sub_le hn₁ hz₂_ne
    _ = ↑(2 * K) * dist z₁ z₂ := by
      rw [NNReal.coe_mul, NNReal.coe_two, dist_eq_norm]
      ring

private lemma sector_mem_nhds_smul {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hx : x ∈ interior Ω)
    {r : ℝ} (hr : 1 < r) :
    {z : EuclideanSpace ℝ (Fin n) |
      1 ≤ ‖z‖ ∧ ∃ y ∈ closure Ω, ‖z‖⁻¹ • z = (y : EuclideanSpace ℝ (Fin n))} ∈
      𝓝 (r • (x : EuclideanSpace ℝ (Fin n))) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hx_ne : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero x
  have hrx_ne : r • (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := smul_ne_zero hr_pos.ne' hx_ne
  have hnorm_rx : ‖r • (x : EuclideanSpace ℝ (Fin n))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg hr_pos.le]
  have hnorm_ev : ∀ᶠ z : EuclideanSpace ℝ (Fin n) in 𝓝 (r • (x : EuclideanSpace ℝ (Fin n))),
      1 < ‖z‖ := by
    refine continuous_norm.continuousAt.eventually ?_
    dsimp only
    rw [hnorm_rx]
    exact Ioi_mem_nhds hr
  have hdir_ev : ∀ᶠ z : EuclideanSpace ℝ (Fin n) in 𝓝 (r • (x : EuclideanSpace ℝ (Fin n))),
      TauCeti.sphereDirection x z ∈ interior Ω := by
    refine (TauCeti.continuousAt_sphereDirection x hrx_ne).eventually ?_
    rw [TauCeti.sphereDirection_smul_of_pos x hr_pos x]
    exact isOpen_interior.mem_nhds hx
  filter_upwards [hnorm_ev, hdir_ev] with z hz_norm hz_dir
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hz_norm).ne'
  refine ⟨hz_norm.le, TauCeti.sphereDirection x z,
    subset_closure (interior_subset hz_dir), ?_⟩
  exact (TauCeti.coe_sphereDirection_of_ne_zero x hz_ne).symm

/-- If `ρ : S^{n-1} → ℝ` is Lipschitz on `closure Ω`, then its `0`-homogeneous radial extension
`sphereRadialExt ρ` is Fréchet differentiable at `(x : EuclideanSpace ℝ (Fin n))` for
`volume.toSphere`-almost every `x ∈ interior Ω`. -/
theorem ae_differentiableAt_sphereRadialExt {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {K : ℝ≥0}
    (hlip : LipschitzOnWith K ρ (closure Ω)) :
    ∀ᵐ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      x ∈ interior Ω →
        DifferentiableAt ℝ (sphereRadialExt ρ) (x : EuclideanSpace ℝ (Fin n)) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | 1 ≤ ‖z‖ ∧ ∃ x ∈ closure Ω, ‖z‖⁻¹ • z = (x : EuclideanSpace ℝ (Fin n))}
  have hlipS : LipschitzOnWith (2 * K) (sphereRadialExt ρ) S :=
    lipschitzOnWith_sphereRadialExt_sector hlip
  have hae_vol : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume,
      z ∈ S → DifferentiableWithinAt ℝ (sphereRadialExt ρ) S z :=
    hlipS.ae_differentiableWithinAt_of_mem
  filter_upwards [Measure.ae_toSphere_ae_Ioi_of_ae volume hae_vol] with x hx_ray hx_int
  have hIoo_ne : volume (Ioo (1 : ℝ) 2) ≠ 0 := by simp [Real.volume_Ioo]
  obtain ⟨r, hr_mem, hr_diff⟩ : ∃ r ∈ Ioo (1 : ℝ) 2,
      0 < r → r • (x : EuclideanSpace ℝ (Fin n)) ∈ S →
        DifferentiableWithinAt ℝ (sphereRadialExt ρ) S
          (r • (x : EuclideanSpace ℝ (Fin n))) := by
    by_contra! hnone
    have hsub : Ioo (1 : ℝ) 2 ⊆
        {r : ℝ | ¬(0 < r → r • (x : EuclideanSpace ℝ (Fin n)) ∈ S →
          DifferentiableWithinAt ℝ (sphereRadialExt ρ) S
            (r • (x : EuclideanSpace ℝ (Fin n))))} := by
      intro r hr
      simpa using hnone r hr
    exact hIoo_ne (measure_mono_null hsub (ae_iff.mp hx_ray))
  have hr_pos : 0 < r := zero_lt_one.trans hr_mem.1
  have hS_nhds : S ∈ 𝓝 (r • (x : EuclideanSpace ℝ (Fin n))) :=
    sector_mem_nhds_smul hx_int hr_mem.1
  have hd_rx : DifferentiableAt ℝ (sphereRadialExt ρ) (r • (x : EuclideanSpace ℝ (Fin n))) :=
    (hr_diff hr_pos (mem_of_mem_nhds hS_nhds)).differentiableAt hS_nhds
  have hd_comp : DifferentiableAt ℝ (fun z ↦ sphereRadialExt ρ (r • z))
      (x : EuclideanSpace ℝ (Fin n)) :=
    hd_rx.comp (x : EuclideanSpace ℝ (Fin n)) (differentiableAt_id.const_smul r)
  have heq : sphereRadialExt ρ =ᶠ[𝓝 (x : EuclideanSpace ℝ (Fin n))]
      fun z ↦ sphereRadialExt ρ (r • z) := by
    have hx_ne : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero x
    filter_upwards [isOpen_ne.mem_nhds hx_ne] with z hz
    exact (sphereRadialExt_smul_pos hr_pos hz).symm
  exact hd_comp.congr_of_eventuallyEq heq

/-! ### Section 3: Tangent-hyperplane derivative comparison and unit-normal uniqueness -/

private lemma hasDerivAt_unitTangentCurve {n : ℕ}
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : ⟪(x₀ : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = 0) :
    HasDerivAt
      (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ •
        ((x₀ : EuclideanSpace ℝ (Fin n)) + t • v))
      v 0 ∧
    ∀ t : ℝ, (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ •
      ((x₀ : EuclideanSpace ℝ (Fin n)) + t • v) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  let u₀ : EuclideanSpace ℝ (Fin n) := x₀
  have hu₀ : ‖u₀‖ = 1 := norm_eq_of_mem_sphere x₀
  have hq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖v‖ ^ 2) 0 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa using (hp.mul_const (‖v‖ ^ 2)).const_add 1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2)) 0 0 := by
    simpa using hq.sqrt (by norm_num : 1 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2 ≠ 0)
  have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹) 0 0 := by
    convert hsqrt.inv (by norm_num : Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2) ≠ 0) using 1
    norm_num
  have hlin : HasDerivAt (fun t : ℝ ↦ u₀ + t • v) v 0 := by
    have htv : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      convert (hasDerivAt_id (0 : ℝ)).smul_const v using 1
      · rfl
      · exact (one_smul ℝ v).symm
    exact htv.const_add u₀
  refine ⟨?_, fun t ↦ ?_⟩
  · convert hinv.smul hlin using 1
    simp
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, inv_pos.mpr
      (Real.sqrt_pos.mpr (by positivity)) |>.le |> abs_of_nonneg]
    have hnorm_sq : ‖u₀ + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, hu₀, real_inner_smul_right, hv, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have hnorm : ‖u₀ + t • v‖ = Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2) := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- If `x₀ ∈ interior Ω` is a differentiability point of both `sphereRadialExt ρ` and an ambient
function `H` that touches `ρ` from below on `closure Ω` (`H x₀ = ρ x₀` and `H x ≤ ρ x` on
`closure Ω`), then `fderiv ℝ H x₀` and `fderiv ℝ (sphereRadialExt ρ) x₀` agree on every vector
`v` orthogonal to `x₀`. -/
theorem fderiv_eq_on_orthocomplement_of_le_on_closure {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx₀ : x₀ ∈ interior Ω)
    (hρ : DifferentiableAt ℝ (sphereRadialExt ρ) (x₀ : EuclideanSpace ℝ (Fin n)))
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : DifferentiableAt ℝ H (x₀ : EuclideanSpace ℝ (Fin n)))
    (hHx₀ : H (x₀ : EuclideanSpace ℝ (Fin n)) = ρ x₀)
    (hle : ∀ x ∈ closure Ω, H (x : EuclideanSpace ℝ (Fin n)) ≤ ρ x)
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : ⟪(x₀ : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = 0) :
    fderiv ℝ H (x₀ : EuclideanSpace ℝ (Fin n)) v =
      fderiv ℝ (sphereRadialExt ρ) (x₀ : EuclideanSpace ℝ (Fin n)) v := by
  obtain ⟨hσ_deriv, hσ_mem⟩ := hasDerivAt_unitTangentCurve x₀ hv
  let σ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ • ((x₀ : EuclideanSpace ℝ (Fin n)) + t • v)
  let σs : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun t ↦ ⟨σ t, hσ_mem t⟩
  have hσ0 : σ 0 = (x₀ : EuclideanSpace ℝ (Fin n)) := by simp [σ]
  have hσs0 : σs 0 = x₀ := Subtype.ext hσ0
  have hσs_cont : Continuous σs := by
    refine Continuous.subtype_mk ?_ _
    refine (Continuous.inv₀ ?_ fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne').smul ?_
    · fun_prop
    · fun_prop
  have hmin : IsLocalMin (fun t : ℝ ↦ sphereRadialExt ρ (σ t) - H (σ t)) 0 := by
    have hnhds : ∀ᶠ t : ℝ in 𝓝 0, σs t ∈ interior Ω := by
      refine hσs_cont.continuousAt.eventually ?_
      rw [hσs0]
      exact isOpen_interior.mem_nhds hx₀
    filter_upwards [hnhds] with t ht
    have hcl : σs t ∈ closure Ω := subset_closure (interior_subset ht)
    have h0_val : sphereRadialExt ρ (σ 0) - H (σ 0) = 0 := by
      rw [hσ0, sphereRadialExt_coe, hHx₀, sub_self]
    rw [h0_val]
    have h_val : sphereRadialExt ρ (σ t) = ρ (σs t) := sphereRadialExt_coe ρ (σs t)
    linarith [hle (σs t) hcl]
  have hd_ρ : HasDerivAt (fun t : ℝ ↦ sphereRadialExt ρ (σ t))
      (fderiv ℝ (sphereRadialExt ρ) (x₀ : EuclideanSpace ℝ (Fin n)) v) 0 := by
    have hf : HasFDerivAt (sphereRadialExt ρ)
        (fderiv ℝ (sphereRadialExt ρ) (x₀ : EuclideanSpace ℝ (Fin n))) (σ 0) := by
      rw [hσ0]
      exact hρ.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hσ_deriv
  have hd_H : HasDerivAt (fun t : ℝ ↦ H (σ t))
      (fderiv ℝ H (x₀ : EuclideanSpace ℝ (Fin n)) v) 0 := by
    have hf : HasFDerivAt H (fderiv ℝ H (x₀ : EuclideanSpace ℝ (Fin n))) (σ 0) := by
      rw [hσ0]
      exact hH.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hσ_deriv
  have hzero : fderiv ℝ (sphereRadialExt ρ) (x₀ : EuclideanSpace ℝ (Fin n)) v -
      fderiv ℝ H (x₀ : EuclideanSpace ℝ (Fin n)) v = 0 :=
    hmin.hasDerivAt_eq_zero (hd_ρ.sub hd_H)
  linarith

/-- If `x₀ ∈ interior Ω` is a differentiability point of both `sphereRadialExt ρ` and an ambient
function `H` that touches `ρ` from above on `closure Ω` (`H x₀ = ρ x₀` and `ρ x ≤ H x` on
`closure Ω`), then `fderiv ℝ H x₀` and `fderiv ℝ (sphereRadialExt ρ) x₀` agree on every vector
`v` orthogonal to `x₀`. -/
theorem fderiv_eq_on_orthocomplement_of_ge_on_closure {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx₀ : x₀ ∈ interior Ω)
    (hρ : DifferentiableAt ℝ (sphereRadialExt ρ) (x₀ : EuclideanSpace ℝ (Fin n)))
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : DifferentiableAt ℝ H (x₀ : EuclideanSpace ℝ (Fin n)))
    (hHx₀ : H (x₀ : EuclideanSpace ℝ (Fin n)) = ρ x₀)
    (hge : ∀ x ∈ closure Ω, ρ x ≤ H (x : EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : ⟪(x₀ : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = 0) :
    fderiv ℝ H (x₀ : EuclideanSpace ℝ (Fin n)) v =
      fderiv ℝ (sphereRadialExt ρ) (x₀ : EuclideanSpace ℝ (Fin n)) v := by
  have hρ_neg : DifferentiableAt ℝ (sphereRadialExt (-ρ)) (x₀ : EuclideanSpace ℝ (Fin n)) := by
    have heq : sphereRadialExt (-ρ) = -sphereRadialExt ρ := funext (sphereRadialExt_neg ρ)
    rw [heq]
    exact hρ.neg
  have hneg := fderiv_eq_on_orthocomplement_of_le_on_closure hx₀ hρ_neg hH.neg
    (neg_inj.mpr hHx₀) (fun x hx ↦ neg_le_neg (hge x hx)) hv
  have heq : sphereRadialExt (-ρ) = -sphereRadialExt ρ := funext (sphereRadialExt_neg ρ)
  rw [heq, hH.hasFDerivAt.neg.fderiv, hρ.hasFDerivAt.neg.fderiv,
    neg_apply, neg_apply, neg_inj] at hneg
  exact hneg

private lemma unit_normal_decomp_aux {n : ℕ}
    {x₀ w : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hw_nonneg : 0 ≤ ⟪x₀, w⟫_ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (horth : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪x₀, v⟫_ℝ = 0 → ⟪w, (L v) • x₀ + r₀ • v⟫_ℝ = 0) :
    ⟪x₀, w - ⟪x₀, w⟫_ℝ • x₀⟫_ℝ = 0 ∧
    (∀ v : EuclideanSpace ℝ (Fin n), ⟪x₀, v⟫_ℝ = 0 →
      r₀ * ⟪w - ⟪x₀, w⟫_ℝ • x₀, v⟫_ℝ = -⟪x₀, w⟫_ℝ * L v) ∧
    ⟪x₀, w⟫_ℝ ^ 2 + ‖w - ⟪x₀, w⟫_ℝ • x₀‖ ^ 2 = 1 ∧
    0 < ⟪x₀, w⟫_ℝ := by
  have hx₀_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hx₀_self : ⟪x₀, x₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx₀_norm, one_pow]
  let c : ℝ := ⟪x₀, w⟫_ℝ
  let u : EuclideanSpace ℝ (Fin n) := w - c • x₀
  have hu_orth : ⟪x₀, u⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hx₀_self, mul_one, sub_self]
  have hu_rel : ∀ v : EuclideanSpace ℝ (Fin n), ⟪x₀, v⟫_ℝ = 0 →
      r₀ * ⟪u, v⟫_ℝ = -c * L v := by
    intro v hv
    have h1 := horth v hv
    have hw_decomp : w = c • x₀ + u := by simp [u]
    rw [hw_decomp, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hx₀_self, hv,
      real_inner_comm x₀ u, hu_orth] at h1
    linarith
  have hu_norm_sq : c ^ 2 + ‖u‖ ^ 2 = 1 := by
    have hw_decomp : w = c • x₀ + u := by simp [u]
    have hsq : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
    rw [hw_decomp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hx₀_norm, mul_one,
      sq_abs, real_inner_smul_left, hu_orth] at hsq
    linarith
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne hw_nonneg fun hc0 ↦ ?_
    have h0 := hu_rel u hu_orth
    rw [← hc0, neg_zero, zero_mul] at h0
    have hu_zero : ⟪u, u⟫_ℝ = 0 := (mul_eq_zero.mp h0).resolve_left hr₀.ne'
    rw [real_inner_self_eq_norm_sq] at hu_zero
    nlinarith
  exact ⟨hu_orth, hu_rel, hu_norm_sq, hc_pos⟩

/-- Uniqueness of the unit normal to a radial graph: if two unit vectors `w₁, w₂ ∈ S^{n-1}` satisfy
`0 ≤ ⟪x₀, wᵢ⟫_ℝ` (`x₀ ∈ S^{n-1}`) and are orthogonal to `(L v) • x₀ + r₀ • v` (`0 < r₀`) for every
`v` orthogonal to `x₀`, then `w₁ = w₂`. -/
theorem unit_normal_unique_of_tangent_orthogonality {n : ℕ}
    {x₀ w₁ w₂ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hw₁ : w₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hw₂ : w₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hw₁_nonneg : 0 ≤ ⟪x₀, w₁⟫_ℝ) (hw₂_nonneg : 0 ≤ ⟪x₀, w₂⟫_ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (horth₁ : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪x₀, v⟫_ℝ = 0 → ⟪w₁, (L v) • x₀ + r₀ • v⟫_ℝ = 0)
    (horth₂ : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪x₀, v⟫_ℝ = 0 → ⟪w₂, (L v) • x₀ + r₀ • v⟫_ℝ = 0) :
    w₁ = w₂ := by
  obtain ⟨hu₁_orth, hu₁_rel, hu₁_norm_sq, hc₁_pos⟩ :=
    unit_normal_decomp_aux hx₀ hw₁ hw₁_nonneg hr₀ horth₁
  obtain ⟨hu₂_orth, hu₂_rel, hu₂_norm_sq, hc₂_pos⟩ :=
    unit_normal_decomp_aux hx₀ hw₂ hw₂_nonneg hr₀ horth₂
  let c₁ : ℝ := ⟪x₀, w₁⟫_ℝ
  let c₂ : ℝ := ⟪x₀, w₂⟫_ℝ
  let u₁ : EuclideanSpace ℝ (Fin n) := w₁ - c₁ • x₀
  let u₂ : EuclideanSpace ℝ (Fin n) := w₂ - c₂ • x₀
  let z : EuclideanSpace ℝ (Fin n) := c₂ • u₁ - c₁ • u₂
  have hz_orth : ⟪x₀, z⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hu₁_orth, hu₂_orth, mul_zero, mul_zero, sub_self]
  have hz_inner : r₀ * ⟪z, z⟫_ℝ = 0 := by
    calc
      r₀ * ⟪z, z⟫_ℝ = c₂ * (r₀ * ⟪u₁, z⟫_ℝ) - c₁ * (r₀ * ⟪u₂, z⟫_ℝ) := by
        rw [show ⟪z, z⟫_ℝ = ⟪c₂ • u₁ - c₁ • u₂, z⟫_ℝ from rfl,
          inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        ring
      _ = c₂ * (-c₁ * L z) - c₁ * (-c₂ * L z) := by
        rw [hu₁_rel z hz_orth, hu₂_rel z hz_orth]
      _ = 0 := by ring
  have hz_eq_zero : z = 0 :=
    inner_self_eq_zero.mp ((mul_eq_zero.mp hz_inner).resolve_left hr₀.ne')
  have hcu_eq : c₂ • u₁ = c₁ • u₂ := sub_eq_zero.mp hz_eq_zero
  have hnorm_cu : c₂ ^ 2 * ‖u₁‖ ^ 2 = c₁ ^ 2 * ‖u₂‖ ^ 2 := by
    have h := congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) hcu_eq
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
  have hc_eq : c₁ = c₂ := by nlinarith
  have hu_eq : u₁ = u₂ := by
    rw [← hc_eq] at hcu_eq
    exact smul_right_injective _ hc₁_pos.ne' hcu_eq
  calc
    w₁ = c₁ • x₀ + u₁ := by simp [u₁]
    _ = c₂ • x₀ + u₂ := by rw [hc_eq, hu_eq]
    _ = w₂ := by simp [u₂]

/-! ### Section 4: Spherical surface measure on hyperplanes and open sets -/

/-- In dimension `n ≥ 2`, every affine hyperplane slice `{x ∈ S^{n-1} | ⟪x, P⟫_ℝ = c}` (`P ≠ 0`)
has `volume.toSphere` measure zero. -/
theorem toSphere_hyperplane_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) (c : ℝ) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ = c} = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (Metric.sphere (0 : E) 1) := {x | ⟪(x : E), P⟫_ℝ = c}
  have hd : 2 ≤ Module.finrank ℝ E := by simpa [E] using hn
  have hS_pre : S = (fun u : Metric.sphere (0 : E) 1 ↦ ⟪P, (u : E)⟫_ℝ) ⁻¹' {c} := by
    ext u
    simp [S, real_inner_comm]
  have hf_meas : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ ⟪P, (u : E)⟫_ℝ) := by fun_prop
  have hunif : TauCeti.Probability.uniformSphereMeasure E S = 0 := by
    rw [hS_pre, ← Measure.map_apply hf_meas (measurableSet_singleton c),
      TauCeti.Probability.map_inner_uniformSphereMeasure hd P,
      Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
    let g : ℝ → ℝ := fun x ↦ ‖P‖ * (-1 + 2 * x)
    have hg_sub : (g ⁻¹' {c}).Subsingleton := by
      intro x₁ hx₁ x₂ hx₂
      have h12 : ‖P‖ * (-1 + 2 * x₁) = ‖P‖ * (-1 + 2 * x₂) := hx₁.trans hx₂.symm
      have hlin : -1 + 2 * x₁ = -1 + 2 * x₂ :=
        mul_left_cancel₀ (norm_ne_zero_iff.mpr hP) h12
      linarith
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous volume _ (hg_sub.countable.measure_zero volume)
  rw [TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul] at hunif
  exact (mul_eq_zero.mp hunif).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

/-- For `n ≥ 2` and `P ≠ 0`, the preimage in `S^{n-1}` of any finite set `F ⊆ ℝ` under
`x ↦ ⟪x, P⟫_ℝ` has `volume.toSphere` measure zero. -/
theorem toSphere_mem_finite_inner_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {F : Set ℝ} (hF : F.Finite) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∈ F} = 0 := by
  have heq : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∈ F} =
      ⋃ c ∈ F, {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ = c} := by
    ext x
    simp
  rw [heq]
  exact measure_biUnion_null_iff hF.countable |>.mpr fun c _ ↦
    toSphere_hyperplane_eq_zero hn hP c

/-- In positive dimension `n ≥ 1`, every nonempty open subset `U` of the unit sphere `S^{n-1}` has
strictly positive `volume.toSphere` measure. -/
theorem toSphere_pos_of_isOpen_nonempty {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere U := by
  rw [Measure.toSphere_apply' volume hU.measurableSet]
  refine ENNReal.mul_pos ?_ ?_
  · rw [finrank_euclideanSpace_fin]
    exact Nat.cast_ne_zero.mpr (by omega)
  · refine (isOpen_Ioo.smul_sphere one_ne_zero (by simp) hU).measure_ne_zero volume ?_
    exact (nonempty_Ioo.mpr zero_lt_one).smul (hne.image Subtype.val)

end

end Papers.arxiv_2603_10483
