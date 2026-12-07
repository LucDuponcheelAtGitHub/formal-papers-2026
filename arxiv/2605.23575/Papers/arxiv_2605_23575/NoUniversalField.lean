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

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Regular

/-!
# Impossibility of a Universal Bounded Continuous Vector Field

This module formalizes Section 3 ("No universal continuous vector field") of Benjamini, Shamov,
and Weiss, *Non-colliding billiards in the plane* (`arXiv:2605.23575`), in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2605.23575».farPairDomain`,
  `Papers.«arxiv-2605.23575».isPathConnected_norm_gt`,
  `Papers.«arxiv-2605.23575».isPathConnected_norm_ge`,
  `Papers.«arxiv-2605.23575».farPairHomeomorph`,
  `Papers.«arxiv-2605.23575».isConnected_farPairDomain`,
  `Papers.«arxiv-2605.23575».exists_pos_inner_of_continuous_separation`:
  path-connectedness and connectedness of exterior planar domains and the far-pair domain `D`,
  yielding constant sign of `⟨x - y, w x - w y⟩` on `D`.
* `Papers.«arxiv-2605.23575».dirCone`,
  `Papers.«arxiv-2605.23575».isClosed_dirCone`,
  `Papers.«arxiv-2605.23575».convex_dirCone`,
  `Papers.«arxiv-2605.23575».mem_dirCone_iff_angle_le`,
  `Papers.«arxiv-2605.23575».mem_dirCone_sub_of_one_lt_norm_le_two`,
  `Papers.«arxiv-2605.23575».mem_dirCone_sub_of_one_lt_norm`:
  closed convex direction cones `C_u`, their angular characterization, and propagation from
  distances in `(1, 2]` to all pairs at distance `> 1` via polygonal subdivision.
* `Papers.«arxiv-2605.23575».clusterSetAtInfty`,
  `Papers.«arxiv-2605.23575».mem_clusterSetAtInfty_iff_exists_tendsto`,
  `Papers.«arxiv-2605.23575».isCompact_clusterSetAtInfty`,
  `Papers.«arxiv-2605.23575».isConnected_clusterSetAtInfty`,
  `Papers.«arxiv-2605.23575».not_isSingleton_clusterSetAtInfty`,
  `Papers.«arxiv-2605.23575».infinite_clusterSetAtInfty`:
  the cluster set at infinity `V_∞`, its sequential characterization, compactness,
  connectedness, non-singleton property, and infinitude.
* `Papers.«arxiv-2605.23575».planarArg`,
  `Papers.«arxiv-2605.23575».dist_planarArg_eq_angle`,
  `Papers.«arxiv-2605.23575».dist_planarArg_le_of_mem_dirCone`,
  `Papers.«arxiv-2605.23575».angular_separation_of_cone`,
  `Papers.«arxiv-2605.23575».circle_packing_bound`,
  `Papers.«arxiv-2605.23575».not_exists_bounded_continuous_universal_separation`,
  `Papers.«arxiv-2605.23575».not_exists_boundedContinuousFunction_universal_separation`,
  `Papers.«arxiv-2605.23575».not_exists_bounded_continuous_velocity_field_separation`,
  `Papers.«arxiv-2605.23575».not_exists_bounded_continuous_velocity_field_closest_approach`:
  circular direction on `Real.Angle`, angular separation at infinity, circle packing bound, the
  main impossibility theorem in both explicit and `BoundedContinuousFunction` forms, velocity-field
  corollaries via `EuclideanGeometry.rot90LI`, and sharpness witnesses.

## Source correspondence

* `rods2__1_.tex`, Section 3 (`thm:no-universal`, lines 243–421):
  - Domain `D`, connectedness, and constant-sign normalization (`eq:universal-positive`):
    `farPairDomain`, `isConnected_farPairDomain`, `exists_pos_inner_of_continuous_separation`.
  - Cones `C_u` and chaining (`eq:cone-near`, `eq:cone-all`):
    `dirCone`, `mem_dirCone_sub_of_one_lt_norm_le_two`, `mem_dirCone_sub_of_one_lt_norm`.
  - Cluster set at infinity `V_∞`:
    `clusterSetAtInfty`, `mem_clusterSetAtInfty_iff_exists_tendsto`,
    `isCompact_clusterSetAtInfty`, `isConnected_clusterSetAtInfty`, `infinite_clusterSetAtInfty`.
  - Circular direction `arg`, angular separation (`eq:angular-separation`), packing bound, and
    main theorem (`thm:no-universal`):
    `planarArg`, `angular_separation_of_cone`, `circle_packing_bound`,
    `not_exists_bounded_continuous_universal_separation`.
-/

@[expose] public section

open Filter Set Topology
open scoped Real InnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2605_23575

/-! ### Private complex-plane bridge and trigonometric helpers -/

private noncomputable def toComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private lemma toComplex_apply (z : EuclideanSpace ℝ (Fin 2)) :
    toComplex z = (z 0 : ℂ) + (z 1 : ℂ) * Complex.I :=
  rfl

private lemma toComplex_eq_zero_iff (z : EuclideanSpace ℝ (Fin 2)) :
    toComplex z = 0 ↔ z = 0 :=
  toComplex.map_eq_zero_iff

private noncomputable def polarVec (ρ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ρ • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma norm_unitCircleVec (θ : ℝ) :
    ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq :
      ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))]

private lemma continuous_polarVec :
    Continuous (fun p : ℝ × ℝ ↦ polarVec p.1 p.2) := by
  unfold polarVec
  refine continuous_fst.smul ?_
  refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)) ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact Real.continuous_cos.comp continuous_snd
  · exact Real.continuous_sin.comp continuous_snd

private lemma polarVec_norm_arg (z : EuclideanSpace ℝ (Fin 2)) :
    polarVec ‖z‖ (Complex.arg (toComplex z)) = z := by
  apply toComplex.injective
  have hnorm : ‖toComplex z‖ = ‖z‖ := toComplex.norm_map z
  have htc : toComplex (polarVec ‖z‖ (Complex.arg (toComplex z))) =
      (‖z‖ : ℂ) *
        (Real.cos (Complex.arg (toComplex z)) +
          Real.sin (Complex.arg (toComplex z)) * Complex.I) := by
    simp only [polarVec, map_smul, toComplex_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.real_smul]
  rw [htc, ← hnorm]
  exact_mod_cast Complex.norm_mul_cos_add_sin_mul_I (toComplex z)

/-! ### 1. Exterior domain, connectedness, and sign constancy -/

/-- The open far-pair domain `D = {(x, y) ∈ ℝ² × ℝ² | 1 < ‖x - y‖}`. -/
def farPairDomain : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  {p | 1 < ‖p.1 - p.2‖}

/-- Definitional unfolding of `farPairDomain`. -/
theorem farPairDomain_def :
    farPairDomain = {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | 1 < ‖p.1 - p.2‖} :=
  rfl

/-- Membership characterization for `farPairDomain`. -/
@[simp]
theorem mem_farPairDomain_iff (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    p ∈ farPairDomain ↔ 1 < ‖p.1 - p.2‖ :=
  Iff.rfl

/-- Any open exterior planar domain `{z : EuclideanSpace ℝ (Fin 2) | r < ‖z‖}` is
path-connected. -/
theorem isPathConnected_norm_gt (r : ℝ) :
    IsPathConnected {z : EuclideanSpace ℝ (Fin 2) | r < ‖z‖} := by
  rcases lt_or_ge r 0 with hr | hr
  · have huniv : {z : EuclideanSpace ℝ (Fin 2) | r < ‖z‖} = Set.univ := by
      ext z
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact hr.trans_le (norm_nonneg z)
    rw [huniv]
    exact convex_univ.isPathConnected ⟨0, mem_univ _⟩
  · have himg :
        (fun p : ℝ × ℝ ↦ polarVec p.1 p.2) '' (Set.Ioi r ×ˢ Set.univ) =
          {z : EuclideanSpace ℝ (Fin 2) | r < ‖z‖} := by
      ext z
      simp only [mem_image, mem_prod, mem_Ioi, mem_univ, and_true, Prod.exists, mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨ρ, θ, hρ, rfl⟩
        have hpos : 0 < ρ := hr.trans_lt hρ
        simpa [polarVec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_unitCircleVec] using hρ
      · intro hz
        exact ⟨‖z‖, Complex.arg (toComplex z), hz, polarVec_norm_arg z⟩
    rw [← himg]
    have hprod : IsPathConnected (Set.Ioi r ×ˢ (Set.univ : Set ℝ)) :=
      ((convex_Ioi r).isPathConnected nonempty_Ioi).prod
        (convex_univ.isPathConnected ⟨0, mem_univ _⟩)
    exact hprod.image continuous_polarVec

/-- Any open exterior planar domain `{z : EuclideanSpace ℝ (Fin 2) | r < ‖z‖}` is connected. -/
theorem isConnected_norm_gt (r : ℝ) :
    IsConnected {z : EuclideanSpace ℝ (Fin 2) | r < ‖z‖} :=
  (isPathConnected_norm_gt r).isConnected

/-- Any closed exterior planar domain `{x : EuclideanSpace ℝ (Fin 2) | R ≤ ‖x‖}` is
path-connected. -/
theorem isPathConnected_norm_ge (R : ℝ) :
    IsPathConnected {x : EuclideanSpace ℝ (Fin 2) | R ≤ ‖x‖} := by
  rcases le_or_gt R 0 with hR | hR
  · have huniv : {x : EuclideanSpace ℝ (Fin 2) | R ≤ ‖x‖} = Set.univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact hR.trans (norm_nonneg x)
    rw [huniv]
    exact convex_univ.isPathConnected ⟨0, mem_univ _⟩
  · have himg :
        (fun p : ℝ × ℝ ↦ polarVec p.1 p.2) '' (Set.Ici R ×ˢ Set.univ) =
          {x : EuclideanSpace ℝ (Fin 2) | R ≤ ‖x‖} := by
      ext x
      simp only [mem_image, mem_prod, mem_Ici, mem_univ, and_true, Prod.exists, mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨ρ, θ, hρ, rfl⟩
        have hpos : 0 < ρ := hR.trans_le hρ
        simpa [polarVec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_unitCircleVec] using hρ
      · intro hx
        exact ⟨‖x‖, Complex.arg (toComplex x), hx, polarVec_norm_arg x⟩
    rw [← himg]
    have hprod : IsPathConnected (Set.Ici R ×ˢ (Set.univ : Set ℝ)) :=
      ((convex_Ici R).isPathConnected nonempty_Ici).prod
        (convex_univ.isPathConnected ⟨0, mem_univ _⟩)
    exact hprod.image continuous_polarVec

/-- Any closed exterior planar domain `{x : EuclideanSpace ℝ (Fin 2) | R ≤ ‖x‖}` is connected. -/
theorem isConnected_norm_ge (R : ℝ) :
    IsConnected {x : EuclideanSpace ℝ (Fin 2) | R ≤ ‖x‖} :=
  (isPathConnected_norm_ge R).isConnected

/-- The midpoint-difference homeomorphism `(x, y) ↦ ((1 / 2) • (x + y), x - y)` on `ℝ² × ℝ²`. -/
noncomputable def farPairHomeomorph :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₜ
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) where
  toFun p := ((1 / 2 : ℝ) • (p.1 + p.2), p.1 - p.2)
  invFun q := (q.1 + (1 / 2 : ℝ) • q.2, q.1 - (1 / 2 : ℝ) • q.2)
  left_inv p := by
    refine Prod.ext ?_ ?_ <;> dsimp only <;> module
  right_inv q := by
    refine Prod.ext ?_ ?_ <;> dsimp only <;> module
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Preimage description of `farPairDomain` under `farPairHomeomorph`. -/
theorem farPairDomain_eq_preimage :
    farPairDomain =
      farPairHomeomorph ⁻¹' (Set.univ ×ˢ {z : EuclideanSpace ℝ (Fin 2) | 1 < ‖z‖}) := by
  ext p
  simp [farPairHomeomorph]

/-- The far-pair domain `farPairDomain` is path-connected. -/
theorem isPathConnected_farPairDomain : IsPathConnected farPairDomain := by
  rw [farPairDomain_eq_preimage, farPairHomeomorph.isPathConnected_preimage]
  exact (convex_univ.isPathConnected ⟨0, mem_univ _⟩).prod (isPathConnected_norm_gt 1)

/-- The far-pair domain `farPairDomain` is connected. -/
theorem isConnected_farPairDomain : IsConnected farPairDomain :=
  isPathConnected_farPairDomain.isConnected

/-- If `w : ℝ² → ℝ²` is continuous and `c * ‖w x - w y‖ < |⟨x - y, w x - w y⟩|` for all
`(x, y) ∈ farPairDomain` with `0 < c`, then the inner product has constant sign on `farPairDomain`,
so either `w` or `-w` satisfies the positive separation inequality
`c * ‖w x - w y‖ < ⟨x - y, w x - w y⟩`. -/
theorem exists_pos_inner_of_continuous_separation
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hw : Continuous w) (hc : 0 < c)
    (hsep : ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
      c * ‖w x - w y‖ < |inner ℝ (x - y) (w x - w y)|) :
    (∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
      c * ‖w x - w y‖ < inner ℝ (x - y) (w x - w y)) ∨
    (∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
      c * ‖(-w) x - (-w) y‖ < inner ℝ (x - y) ((-w) x - (-w) y)) := by
  let φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ inner ℝ (p.1 - p.2) (w p.1 - w p.2)
  have hφ_cont : Continuous φ :=
    (continuous_fst.sub continuous_snd).inner
      ((hw.comp continuous_fst).sub (hw.comp continuous_snd))
  have hconn : IsPreconnected (φ '' farPairDomain) :=
    (isConnected_farPairDomain.image φ hφ_cont.continuousOn).isPreconnected
  have hsub : φ '' farPairDomain ⊆ Set.Iio 0 ∪ Set.Ioi 0 := by
    rintro _ ⟨p, hp, rfl⟩
    have hlt : c * ‖w p.1 - w p.2‖ < |φ p| := hsep p.1 p.2 hp
    have hnn : 0 ≤ c * ‖w p.1 - w p.2‖ := mul_nonneg hc.le (norm_nonneg _)
    have hne : φ p ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hlt
      linarith
    exact ne_iff_lt_or_gt.mp hne
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_iff.mpr fun r ⟨hr1, hr2⟩ ↦ lt_asymm hr1 hr2
  rcases hconn.subset_or_subset isOpen_Iio isOpen_Ioi hdisj hsub with hneg | hpos
  · right
    intro x y hxy
    have hxymem : (x, y) ∈ farPairDomain := hxy
    have hφneg : φ (x, y) < 0 := hneg ⟨(x, y), hxymem, rfl⟩
    have hlt := hsep x y hxy
    rw [abs_of_neg hφneg] at hlt
    have hsub : (-w) x - (-w) y = -(w x - w y) := by
      simp only [Pi.neg_apply]
      abel
    rw [hsub, norm_neg, inner_neg_right]
    exact hlt
  · left
    intro x y hxy
    have hxymem : (x, y) ∈ farPairDomain := hxy
    have hφpos : 0 < φ (x, y) := hpos ⟨(x, y), hxymem, rfl⟩
    have hlt := hsep x y hxy
    rwa [abs_of_pos hφpos] at hlt

/-! ### 2. Closed convex direction cones and polygonal chaining -/

/-- The closed convex cone `C_u = {z ∈ ℝ² | a * ‖u‖ * ‖z‖ ≤ ⟨u, z⟩}`. -/
def dirCone (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | a * ‖u‖ * ‖z‖ ≤ inner ℝ u z}

/-- Definitional unfolding of `dirCone`. -/
theorem dirCone_def (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    dirCone a u = {z : EuclideanSpace ℝ (Fin 2) | a * ‖u‖ * ‖z‖ ≤ inner ℝ u z} :=
  rfl

/-- Membership characterization for `dirCone`. -/
@[simp]
theorem mem_dirCone_iff (a : ℝ) (u z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ dirCone a u ↔ a * ‖u‖ * ‖z‖ ≤ inner ℝ u z :=
  Iff.rfl

/-- Every direction cone `dirCone a u` is closed in `ℝ²`. -/
theorem isClosed_dirCone (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (dirCone a u) :=
  isClosed_le (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id)

/-- The origin always belongs to `dirCone a u`. -/
theorem zero_mem_dirCone (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ dirCone a u := by
  simp

/-- Direction cones are closed under nonnegative scalar multiplication. -/
theorem smul_mem_dirCone {a : ℝ} {u z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ dirCone a u) {r : ℝ} (hr : 0 ≤ r) :
    r • z ∈ dirCone a u := by
  rw [mem_dirCone_iff] at hz ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, inner_smul_right]
  calc
    a * ‖u‖ * (r * ‖z‖) = r * (a * ‖u‖ * ‖z‖) := by ring
    _ ≤ r * inner ℝ u z := mul_le_mul_of_nonneg_left hz hr

/-- For `0 ≤ a`, `dirCone a u` is closed under addition. -/
theorem add_mem_dirCone {a : ℝ} (ha : 0 ≤ a) {u z₁ z₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : z₁ ∈ dirCone a u) (h₂ : z₂ ∈ dirCone a u) :
    z₁ + z₂ ∈ dirCone a u := by
  rw [mem_dirCone_iff] at h₁ h₂ ⊢
  have htri : ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le z₁ z₂
  have hau : 0 ≤ a * ‖u‖ := mul_nonneg ha (norm_nonneg u)
  rw [inner_add_right]
  calc
    a * ‖u‖ * ‖z₁ + z₂‖ ≤ a * ‖u‖ * (‖z₁‖ + ‖z₂‖) := mul_le_mul_of_nonneg_left htri hau
    _ = a * ‖u‖ * ‖z₁‖ + a * ‖u‖ * ‖z₂‖ := by ring
    _ ≤ inner ℝ u z₁ + inner ℝ u z₂ := add_le_add h₁ h₂

/-- For `0 ≤ a`, `dirCone a u` is convex. -/
theorem convex_dirCone {a : ℝ} (ha : 0 ≤ a) (u : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (dirCone a u) := by
  intro x hx y hy s t hs ht _
  exact add_mem_dirCone ha (smul_mem_dirCone hx hs) (smul_mem_dirCone hy ht)

/-- Finite sums of elements of `dirCone a u` remain in `dirCone a u` when `0 ≤ a`. -/
theorem sum_mem_dirCone {a : ℝ} (ha : 0 ≤ a) (u : EuclideanSpace ℝ (Fin 2))
    {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2))
    (hf : ∀ i ∈ s, f i ∈ dirCone a u) :
    (∑ i ∈ s, f i) ∈ dirCone a u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine add_mem_dirCone ha (hf i (Finset.mem_insert_self i s)) ?_
    exact ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)

/-- Positive scalar invariance `dirCone a (r • u) = dirCone a u` for `0 < r`. -/
theorem dirCone_smul_of_pos (a : ℝ) {r : ℝ} (hr : 0 < r) (u : EuclideanSpace ℝ (Fin 2)) :
    dirCone a (r • u) = dirCone a u := by
  ext z
  simp only [mem_dirCone_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr, real_inner_smul_left]
  constructor <;> intro h
  · have hmul : r * (a * ‖u‖ * ‖z‖) ≤ r * inner ℝ u z := by linarith
    exact le_of_mul_le_mul_left hmul hr
  · calc
      a * (r * ‖u‖) * ‖z‖ = r * (a * ‖u‖ * ‖z‖) := by ring
      _ ≤ r * inner ℝ u z := mul_le_mul_of_nonneg_left h hr.le

/-- Angular characterization of `dirCone a u` for nonzero vectors `u, z` and `a ∈ [-1, 1]`:
`z ∈ dirCone a u` if and only if `angle u z ≤ arccos a`. -/
theorem mem_dirCone_iff_angle_le {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    {u z : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hz : z ≠ 0) :
    z ∈ dirCone a u ↔ InnerProductGeometry.angle u z ≤ Real.arccos a := by
  have hnorm : 0 < ‖u‖ * ‖z‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hz)
  have hcos_arccos : Real.cos (Real.arccos a) = a := Real.cos_arccos ha.1 ha.2
  have hcos_angle : Real.cos (InnerProductGeometry.angle u z) =
      inner ℝ u z / (‖u‖ * ‖z‖) :=
    InnerProductGeometry.cos_angle u z
  have hanti := Real.strictAntiOn_cos.le_iff_ge
    ⟨Real.arccos_nonneg a, Real.arccos_le_pi a⟩
    ⟨InnerProductGeometry.angle_nonneg u z, InnerProductGeometry.angle_le_pi u z⟩
  rw [mem_dirCone_iff, mul_assoc, ← le_div_iff₀ hnorm, ← hcos_angle]
  nth_rw 1 [← hcos_arccos]
  exact hanti

/-- Opposite direction cones with `0 < a` and `u ≠ 0` intersect only at `0`. -/
theorem dirCone_inter_neg_eq_singleton_zero {a : ℝ} (ha : 0 < a)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    dirCone a u ∩ dirCone a (-u) = {0} := by
  ext z
  simp only [mem_inter_iff, mem_dirCone_iff, norm_neg, inner_neg_left, mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · have hle : 2 * a * ‖u‖ * ‖z‖ ≤ 0 := by linarith
    have hau : 0 < 2 * a * ‖u‖ := mul_pos (mul_pos two_pos ha) (norm_pos_iff.mpr hu)
    have hz_nonpos : ‖z‖ ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (le_antisymm hz_nonpos (norm_nonneg z))
  · rintro rfl
    simp

/-- Near cone inclusion: if `0 ≤ c` and `w` satisfies `c * ‖w x - w y‖ < ⟨x - y, w x - w y⟩`
for `1 < ‖x - y‖`, then for `1 < ‖x - y‖ ≤ 2` we have `w x - w y ∈ dirCone a (x - y)` with
`a = min (c / 2) (1 / 2)`. -/
theorem mem_dirCone_sub_of_one_lt_norm_le_two
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 ≤ c)
    (hpos : ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
      c * ‖w x - w y‖ < inner ℝ (x - y) (w x - w y))
    {x y : EuclideanSpace ℝ (Fin 2)} (hlo : 1 < ‖x - y‖) (hhi : ‖x - y‖ ≤ 2) :
    w x - w y ∈ dirCone (min (c / 2) (1 / 2)) (x - y) := by
  rw [mem_dirCone_iff]
  have ha_le : min (c / 2) (1 / 2) ≤ c / 2 := min_le_left _ _
  have h1 : min (c / 2) (1 / 2) * ‖x - y‖ ≤ c := by
    calc
      min (c / 2) (1 / 2) * ‖x - y‖ ≤ (c / 2) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)
      _ ≤ (c / 2) * 2 := mul_le_mul_of_nonneg_left hhi (div_nonneg hc zero_le_two)
      _ = c := by ring
  calc
    min (c / 2) (1 / 2) * ‖x - y‖ * ‖w x - w y‖ ≤ c * ‖w x - w y‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ inner ℝ (x - y) (w x - w y) := (hpos x y hlo).le

/-- Global cone inclusion via polygonal subdivision: if `0 < c` and
`c * ‖w x - w y‖ < ⟨x - y, w x - w y⟩` for all `1 < ‖x - y‖`, then for every pair `(x, y)` with
`1 < ‖x - y‖`, `w x - w y ∈ dirCone (min (c / 2) (1 / 2)) (x - y)`. -/
theorem mem_dirCone_sub_of_one_lt_norm
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
      c * ‖w x - w y‖ < inner ℝ (x - y) (w x - w y))
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : 1 < ‖x - y‖) :
    w x - w y ∈ dirCone (min (c / 2) (1 / 2)) (x - y) := by
  set a : ℝ := min (c / 2) (1 / 2)
  have ha0 : 0 ≤ a := le_min (div_nonneg hc.le zero_le_two) (by norm_num)
  set L : ℝ := ‖x - y‖
  set n : ℕ := Nat.ceil (L / 2)
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (by linarith)
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_lt_L : (n : ℝ) < L := by
    rcases le_or_gt L 2 with hL2 | hL2
    · have hle1 : n ≤ 1 := Nat.ceil_le.mpr (by linarith)
      have heq1 : n = 1 := le_antisymm hle1 hn_pos
      simpa [heq1] using hxy
    · have hceil : (n : ℝ) < L / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
  have hL_le_2n : L ≤ 2 * (n : ℝ) := by
    have hle : L / 2 ≤ n := Nat.le_ceil (L / 2)
    linarith
  let z : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ x + ((i : ℝ) / (n : ℝ)) • (y - x)
  have hz0 : z 0 = x := by simp [z]
  have hzn : z n = y := by
    simp [z, div_self hn_real_pos.ne']
  have hdiff : ∀ i : ℕ, z i - z (i + 1) = (1 / (n : ℝ)) • (x - y) := by
    intro i
    simp only [z, Nat.cast_add, Nat.cast_one]
    have h1 : (i : ℝ) / (n : ℝ) - ((i : ℝ) + 1) / (n : ℝ) = -(1 / (n : ℝ)) := by ring
    calc
      (x + ((i : ℝ) / (n : ℝ)) • (y - x)) - (x + (((i : ℝ) + 1) / (n : ℝ)) • (y - x))
        = ((i : ℝ) / (n : ℝ) - ((i : ℝ) + 1) / (n : ℝ)) • (y - x) := by
          rw [add_sub_add_left_eq_sub, ← sub_smul]
      _ = (-(1 / (n : ℝ))) • (y - x) := by rw [h1]
      _ = (1 / (n : ℝ)) • (x - y) := by rw [neg_smul, ← smul_neg, neg_sub]
  have hinv_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_real_pos
  have hseg_lo : 1 < ‖(1 / (n : ℝ)) • (x - y)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos, one_div, inv_mul_eq_div]
    exact (one_lt_div hn_real_pos).mpr hn_lt_L
  have hseg_hi : ‖(1 / (n : ℝ)) • (x - y)‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos, one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hn_real_pos).mpr hL_le_2n
  have htele :
      w x - w y = ∑ i ∈ Finset.range n, (w (z i) - w (z (i + 1))) := by
    rw [← hz0, ← hzn]
    exact (Finset.sum_range_sub' (fun i ↦ w (z i)) n).symm
  rw [htele]
  refine sum_mem_dirCone ha0 (x - y) (Finset.range n) _ fun i _ ↦ ?_
  have hnear : w (z i) - w (z (i + 1)) ∈ dirCone a (z i - z (i + 1)) := by
    refine mem_dirCone_sub_of_one_lt_norm_le_two hc.le hpos ?_ ?_
    · rwa [hdiff i]
    · rwa [hdiff i]
  rwa [hdiff i, dirCone_smul_of_pos a hinv_pos] at hnear

/-! ### 3. Cluster set at infinity -/

/-- The cluster set of `w : ℝ² → ℝ²` at infinity,
`V_∞ = ⋂_{R > 0} closure (w '' {x | R ≤ ‖x‖})`. -/
def clusterSetAtInfty
    (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ R > (0 : ℝ), closure (w '' {x | R ≤ ‖x‖})

/-- Definitional unfolding of `clusterSetAtInfty`. -/
theorem clusterSetAtInfty_def
    (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    clusterSetAtInfty w = ⋂ R > (0 : ℝ), closure (w '' {x | R ≤ ‖x‖}) :=
  rfl

/-- Membership characterization for `clusterSetAtInfty`. -/
@[simp]
theorem mem_clusterSetAtInfty_iff
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ clusterSetAtInfty w ↔ ∀ R > (0 : ℝ), ξ ∈ closure (w '' {x | R ≤ ‖x‖}) := by
  simp [clusterSetAtInfty_def]

/-- Characterization of `clusterSetAtInfty w` as a countable decreasing intersection over
`n : ℕ` with radius `n + 1`. -/
theorem clusterSetAtInfty_eq_iInter_nat
    (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    clusterSetAtInfty w = ⋂ n : ℕ, closure (w '' {x | (n + 1 : ℝ) ≤ ‖x‖}) := by
  ext ξ
  simp only [mem_clusterSetAtInfty_iff, mem_iInter]
  refine ⟨fun h n ↦ h (n + 1 : ℝ) (by positivity), fun h R _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | (n + 1 : ℝ) ≤ ‖x‖} ⊆ {x | R ≤ ‖x‖} := by
    intro x hx
    change R ≤ ‖x‖
    change (n + 1 : ℝ) ≤ ‖x‖ at hx
    linarith
  exact closure_mono (image_mono hsub) (h n)

/-- Sequential characterization of `clusterSetAtInfty`: `ξ ∈ V_∞` if and only if there is a
sequence `x n` with `‖x n‖ → ∞` and `w (x n) → ξ`. -/
theorem mem_clusterSetAtInfty_iff_exists_tendsto
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ clusterSetAtInfty w ↔
      ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
        Tendsto (fun n ↦ ‖x n‖) atTop atTop ∧ Tendsto (fun n ↦ w (x n)) atTop (𝓝 ξ) := by
  constructor
  · intro hξ
    rw [mem_clusterSetAtInfty_iff] at hξ
    have hex : ∀ n : ℕ, ∃ x : EuclideanSpace ℝ (Fin 2),
        (n + 1 : ℝ) ≤ ‖x‖ ∧ dist (w x) ξ < 1 / (n + 1 : ℝ) := by
      intro n
      have hmem := hξ (n + 1 : ℝ) (by positivity)
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨y, ⟨x, hx, rfl⟩, hdist⟩ := hmem (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨x, hx, by simpa [dist_comm] using hdist⟩
    choose x hx_norm hx_dist using hex
    refine ⟨x, ?_, ?_⟩
    · exact tendsto_atTop_mono hx_norm (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hx_dist n).le) ?_
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  · rintro ⟨x, hx_norm, hx_w⟩
    rw [mem_clusterSetAtInfty_iff]
    intro R _
    have hev : ∀ᶠ n in atTop, R ≤ ‖x n‖ := hx_norm.eventually_ge_atTop R
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine mem_closure_of_tendsto (hx_w.comp (tendsto_add_atTop_nat N)) ?_
    exact Eventually.of_forall fun n ↦ ⟨x (n + N), hN (n + N) (Nat.le_add_left N n), rfl⟩

/-- `clusterSetAtInfty w` is always closed. -/
theorem isClosed_clusterSetAtInfty
    (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsClosed (clusterSetAtInfty w) := by
  rw [clusterSetAtInfty_eq_iInter_nat]
  exact isClosed_iInter fun _ ↦ isClosed_closure

/-- `clusterSetAtInfty w` is compact whenever `Set.range w` is bounded. -/
theorem isCompact_clusterSetAtInfty
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hbdd : Bornology.IsBounded (Set.range w)) :
    IsCompact (clusterSetAtInfty w) := by
  have hsub : clusterSetAtInfty w ⊆ closure (Set.range w) := by
    intro ξ hξ
    rw [mem_clusterSetAtInfty_iff] at hξ
    exact closure_mono (image_subset_range _ _) (hξ 1 one_pos)
  exact hbdd.isCompact_closure.of_isClosed_subset (isClosed_clusterSetAtInfty w) hsub

/-- `clusterSetAtInfty w` is nonempty whenever `Set.range w` is bounded. -/
theorem nonempty_clusterSetAtInfty
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hbdd : Bornology.IsBounded (Set.range w)) :
    (clusterSetAtInfty w).Nonempty := by
  rw [clusterSetAtInfty_eq_iInter_nat]
  let K : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ closure (w '' {x | (n + 1 : ℝ) ≤ ‖x‖})
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K ?_ ?_ ?_ ?_
  · intro n
    refine closure_mono (image_mono fun x hx ↦ ?_)
    change (n + 1 : ℝ) ≤ ‖x‖
    change ((n + 1 : ℕ) + 1 : ℝ) ≤ ‖x‖ at hx
    push_cast at hx
    linarith
  · intro n
    have hne : {x : EuclideanSpace ℝ (Fin 2) | (n + 1 : ℝ) ≤ ‖x‖}.Nonempty :=
      (isConnected_norm_ge (n + 1 : ℝ)).nonempty
    exact (hne.image w).closure
  · exact hbdd.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono (image_subset_range _ _))
  · intro _
    exact isClosed_closure

private theorem isPreconnected_iInter_of_antitone_isCompact_isClosed_isPreconnected
    {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (K : ℕ → Set X) (hanti : ∀ n, K (n + 1) ⊆ K n)
    (hc0 : IsCompact (K 0)) (hcl : ∀ n, IsClosed (K n))
    (hpre : ∀ n, IsPreconnected (K n)) :
    IsPreconnected (⋂ n, K n) := by
  have hVcl : IsClosed (⋂ n, K n) := isClosed_iInter hcl
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hVcl]
  intro a b ha hb hVab hab
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := normal_separation ha hb hab
  have hempty : ⋂ n, (K n ∩ (u ∪ v)ᶜ) = ∅ := by
    rw [← iInter_inter, eq_empty_iff_forall_notMem]
    rintro x ⟨hxV, hxuv⟩
    exact hxuv (union_subset_union hau hbv (hVab hxV))
  have hnot_all : ¬ ∀ n, (K n ∩ (u ∪ v)ᶜ).Nonempty := by
    intro hne
    have hne_iInter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ K n ∩ (u ∪ v)ᶜ)
      (fun n ↦ inter_subset_inter_left _ (hanti n))
      hne
      (hc0.of_isClosed_subset ((hcl 0).inter (hu.union hv).isClosed_compl) inter_subset_left)
      (fun n ↦ (hcl n).inter (hu.union hv).isClosed_compl)
    rw [hempty] at hne_iInter
    exact not_nonempty_empty hne_iInter
  push Not at hnot_all
  obtain ⟨N, hN⟩ := hnot_all
  have hKN : K N ⊆ u ∪ v := by
    intro x hx
    by_contra hnx
    have hx_mem : x ∈ K N ∩ (u ∪ v)ᶜ := ⟨hx, hnx⟩
    rw [hN] at hx_mem
    exact hx_mem
  rcases (hpre N).subset_or_subset hu hv huv hKN with hKu | hKv
  · left
    intro x hxV
    have hxu : x ∈ u := hKu (mem_iInter.mp hxV N)
    rcases hVab hxV with hxa | hxb
    · exact hxa
    · exact False.elim (huv.notMem_of_mem_left hxu (hbv hxb))
  · right
    intro x hxV
    have hxv : x ∈ v := hKv (mem_iInter.mp hxV N)
    rcases hVab hxV with hxa | hxb
    · exact False.elim (huv.notMem_of_mem_right hxv (hau hxa))
    · exact hxb

/-- `clusterSetAtInfty w` is connected whenever `w` is continuous and `Set.range w` is
bounded. -/
theorem isConnected_clusterSetAtInfty
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hw : Continuous w) (hbdd : Bornology.IsBounded (Set.range w)) :
    IsConnected (clusterSetAtInfty w) := by
  refine ⟨nonempty_clusterSetAtInfty hbdd, ?_⟩
  rw [clusterSetAtInfty_eq_iInter_nat]
  let K : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ closure (w '' {x | (n + 1 : ℝ) ≤ ‖x‖})
  refine isPreconnected_iInter_of_antitone_isCompact_isClosed_isPreconnected K ?_ ?_ ?_ ?_
  · intro n
    refine closure_mono (image_mono fun x hx ↦ ?_)
    change (n + 1 : ℝ) ≤ ‖x‖
    change ((n + 1 : ℕ) + 1 : ℝ) ≤ ‖x‖ at hx
    push_cast at hx
    linarith
  · exact hbdd.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono (image_subset_range _ _))
  · intro _
    exact isClosed_closure
  · intro n
    exact ((isConnected_norm_ge (n + 1 : ℝ)).image w hw.continuousOn).closure.isPreconnected

/-- Under the positive cone separation condition, `clusterSetAtInfty w` is not a singleton. -/
theorem not_isSingleton_clusterSetAtInfty
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hbdd : Bornology.IsBounded (Set.range w)) (hc : 0 < c)
    (hpos : ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
      c * ‖w x - w y‖ < inner ℝ (x - y) (w x - w y))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    clusterSetAtInfty w ≠ {ξ} := by
  intro hsing
  set a : ℝ := min (c / 2) (1 / 2)
  have ha_pos : 0 < a := lt_min (by positivity) (by norm_num)
  have hray : ∀ (y u : EuclideanSpace ℝ (Fin 2)), ‖u‖ = 1 → ξ - w y ∈ dirCone a u := by
    intro y u hu
    let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (n + 1 : ℝ) • u
    have hmem : ∀ n, w (seq n) ∈ Set.range w := fun n ↦ ⟨seq n, rfl⟩
    obtain ⟨ζ, _, φ, hφ_mono, hφ_lim⟩ := tendsto_subseq_of_bounded hbdd hmem
    have hnorm_seq : Tendsto (fun n ↦ ‖seq (φ n)‖) atTop atTop := by
      have hnorm_eq : (fun n ↦ ‖seq (φ n)‖) = fun n ↦ ((φ n : ℝ) + 1) := by
        ext n
        simp [seq, norm_smul, Real.norm_eq_abs, hu, abs_of_pos (by positivity : 0 < (φ n : ℝ) + 1)]
      rw [hnorm_eq]
      exact (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hζ_mem : ζ ∈ clusterSetAtInfty w :=
      mem_clusterSetAtInfty_iff_exists_tendsto.mpr ⟨fun n ↦ seq (φ n), hnorm_seq, hφ_lim⟩
    rw [hsing, mem_singleton_iff] at hζ_mem
    subst hζ_mem
    have hcone_ev : ∀ᶠ n in atTop,
        a * ‖u - (1 / ((φ n : ℝ) + 1)) • y‖ * ‖w (seq (φ n)) - w y‖ ≤
          inner ℝ (u - (1 / ((φ n : ℝ) + 1)) • y) (w (seq (φ n)) - w y) := by
      have hev_norm : ∀ᶠ n in atTop, 1 + ‖y‖ < ‖seq (φ n)‖ :=
        hnorm_seq.eventually_gt_atTop (1 + ‖y‖)
      filter_upwards [hev_norm] with n hn
      have hdist : 1 < ‖seq (φ n) - y‖ := by
        have htri : ‖seq (φ n)‖ - ‖y‖ ≤ ‖seq (φ n) - y‖ := norm_sub_norm_le _ _
        linarith
      have hcone := mem_dirCone_sub_of_one_lt_norm hc hpos hdist
      have hr_pos : 0 < ((φ n : ℝ) + 1) := by positivity
      have hinv_pos : 0 < 1 / ((φ n : ℝ) + 1) := one_div_pos.mpr hr_pos
      have hdir : (1 / ((φ n : ℝ) + 1)) • (seq (φ n) - y) =
          u - (1 / ((φ n : ℝ) + 1)) • y := by
        simp only [seq, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hr_pos.ne', one_smul]
      rw [← dirCone_smul_of_pos a hinv_pos, hdir, mem_dirCone_iff] at hcone
      exact hcone
    have hinv_lim : Tendsto (fun n ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hu_lim : Tendsto (fun n ↦ u - (1 / ((φ n : ℝ) + 1)) • y) atTop (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).sub (hinv_lim.smul (tendsto_const_nhds (x := y)))
    have hw_lim : Tendsto (fun n ↦ w (seq (φ n)) - w y) atTop (𝓝 (ζ - w y)) :=
      hφ_lim.sub tendsto_const_nhds
    have hlhs :
        Tendsto (fun n ↦ a * ‖u - (1 / ((φ n : ℝ) + 1)) • y‖ * ‖w (seq (φ n)) - w y‖)
          atTop (𝓝 (a * ‖u‖ * ‖ζ - w y‖)) :=
      (tendsto_const_nhds.mul hu_lim.norm).mul hw_lim.norm
    have hrhs :
        Tendsto (fun n ↦ inner ℝ (u - (1 / ((φ n : ℝ) + 1)) • y) (w (seq (φ n)) - w y))
          atTop (𝓝 (inner ℝ u (ζ - w y))) :=
      hu_lim.inner hw_lim
    rw [mem_dirCone_iff]
    exact le_of_tendsto_of_tendsto hlhs hrhs hcone_ev
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    simpa [e₀] using norm_unitCircleVec 0
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  have hneg_e₀_norm : ‖-e₀‖ = 1 := by simpa using he₀_norm
  have hw_const : ∀ y : EuclideanSpace ℝ (Fin 2), w y = ξ := by
    intro y
    have hmem : ξ - w y ∈ dirCone a e₀ ∩ dirCone a (-e₀) :=
      ⟨hray y e₀ he₀_norm, hray y (-e₀) hneg_e₀_norm⟩
    rw [dirCone_inter_neg_eq_singleton_zero ha_pos he₀_ne, mem_singleton_iff] at hmem
    exact (sub_eq_zero.mp hmem).symm
  have hsep0 := hpos ((2 : ℝ) • e₀) 0 (by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, he₀_norm, mul_one]
    norm_num)
  rw [hw_const ((2 : ℝ) • e₀), hw_const 0, sub_self, norm_zero, mul_zero, inner_zero_right] at hsep0
  exact lt_irrefl 0 hsep0

/-- Under continuity, boundedness, and the positive cone separation condition, `clusterSetAtInfty w`
is infinite. -/
theorem infinite_clusterSetAtInfty
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hw : Continuous w) (hbdd : Bornology.IsBounded (Set.range w)) (hc : 0 < c)
    (hpos : ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
      c * ‖w x - w y‖ < inner ℝ (x - y) (w x - w y)) :
    (clusterSetAtInfty w).Infinite := by
  have hconn := isConnected_clusterSetAtInfty hw hbdd
  obtain ⟨ξ, hξ⟩ := hconn.nonempty
  have hne : clusterSetAtInfty w ≠ {ξ} := not_isSingleton_clusterSetAtInfty hbdd hc hpos ξ
  have hnontriv : (clusterSetAtInfty w).Nontrivial := by
    by_contra hnt
    rw [Set.not_nontrivial_iff] at hnt
    exact hne (hnt.eq_singleton_of_mem hξ)
  exact hconn.isPreconnected.infinite_of_nontrivial hnontriv

/-! ### 4. Circular direction, angular separation, circle packing, and Theorem 3.1 -/

/-- Circular direction `arg z ∈ ℝ / 2πℤ` (`Real.Angle`) of a planar vector `z ∈ ℝ²`. -/
noncomputable def planarArg (z : EuclideanSpace ℝ (Fin 2)) : Real.Angle :=
  ((Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) : ℝ) : Real.Angle)

/-- Definitional unfolding of `planarArg`. -/
theorem planarArg_def (z : EuclideanSpace ℝ (Fin 2)) :
    planarArg z = ((Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) : ℝ) : Real.Angle) :=
  rfl

/-- `planarArg` is continuous away from `0`. -/
theorem continuousAt_planarArg {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    ContinuousAt planarArg z := by
  have htc : toComplex z ≠ 0 := (toComplex_eq_zero_iff z).not.mpr hz
  exact (Complex.continuousAt_arg_coe_angle htc).comp toComplex.continuous.continuousAt

/-- Positive scaling preserves `planarArg`. -/
theorem planarArg_smul_of_pos {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin 2)) :
    planarArg (r • z) = planarArg z := by
  change ((Complex.arg (toComplex (r • z)) : ℝ) : Real.Angle) =
    ((Complex.arg (toComplex z) : ℝ) : Real.Angle)
  rw [map_smul, Complex.real_smul, Complex.arg_real_mul _ hr]

/-- Negating a nonzero vector shifts `planarArg` by `π` in `Real.Angle`. -/
theorem planarArg_neg {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    planarArg (-z) = planarArg z + Real.pi := by
  have htc : toComplex z ≠ 0 := (toComplex_eq_zero_iff z).not.mpr hz
  change ((Complex.arg (toComplex (-z)) : ℝ) : Real.Angle) =
    ((Complex.arg (toComplex z) : ℝ) : Real.Angle) + Real.pi
  rw [map_neg]
  exact Complex.arg_neg_coe_angle htc

private lemma norm_angle_coe_eq_abs {x : ℝ} (hx : |x| ≤ Real.pi) :
    ‖(x : Real.Angle)‖ = |x| := by
  have h : ‖((x : ℝ) : AddCircle (2 * Real.pi))‖ = |x| :=
    (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne').mpr (by
      rw [abs_of_pos Real.two_pi_pos]
      linarith)
  exact h

/-- Antipodal directions lie at circular distance `π` on `Real.Angle`. -/
theorem dist_planarArg_neg {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    dist (planarArg z) (planarArg (-z)) = Real.pi := by
  rw [planarArg_neg hz, dist_eq_norm, sub_add_cancel_left, norm_neg]
  exact (norm_angle_coe_eq_abs (abs_of_pos Real.pi_pos).le).trans (abs_of_pos Real.pi_pos)

/-- Circular distance between `planarArg u` and `planarArg v` equals
`InnerProductGeometry.angle u v` for all nonzero planar vectors `u, v`. -/
theorem dist_planarArg_eq_angle {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0) :
    dist (planarArg u) (planarArg v) = InnerProductGeometry.angle u v := by
  have htu : toComplex u ≠ 0 := (toComplex_eq_zero_iff u).not.mpr hu
  have htv : toComplex v ≠ 0 := (toComplex_eq_zero_iff v).not.mpr hv
  have hnorm_coe :
      ‖((Complex.arg (toComplex u / toComplex v) : ℝ) : Real.Angle)‖ =
        |Complex.arg (toComplex u / toComplex v)| :=
    norm_angle_coe_eq_abs (Complex.abs_arg_le_pi (toComplex u / toComplex v))
  calc
    dist (planarArg u) (planarArg v)
      = ‖((Complex.arg (toComplex u) : ℝ) : Real.Angle) -
          ((Complex.arg (toComplex v) : ℝ) : Real.Angle)‖ := by
        rw [dist_eq_norm, planarArg_def, planarArg_def, ← toComplex_apply, ← toComplex_apply]
    _ = ‖((Complex.arg (toComplex u / toComplex v) : ℝ) : Real.Angle)‖ := by
      rw [← Complex.arg_div_coe_angle htu htv]
    _ = |Complex.arg (toComplex u / toComplex v)| := hnorm_coe
    _ = InnerProductGeometry.angle (toComplex u) (toComplex v) :=
      (Complex.angle_eq_abs_arg htu htv).symm
    _ = InnerProductGeometry.angle u v := toComplex.toLinearIsometry.angle_map u v

/-- Cone membership `z ∈ dirCone a u` for `a ∈ (0, 1)` bounds the circular distance between
`planarArg u` and `planarArg z` by `π / 2 - arcsin a`. -/
theorem dist_planarArg_le_of_mem_dirCone {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {u z : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hz : z ≠ 0) (hmem : z ∈ dirCone a u) :
    dist (planarArg u) (planarArg z) ≤ Real.pi / 2 - Real.arcsin a := by
  rw [dist_planarArg_eq_angle hu hz, ← Real.arccos_eq_pi_div_two_sub_arcsin]
  exact (mem_dirCone_iff_angle_le ⟨by linarith [ha.1], ha.2.le⟩ hu hz).mp hmem

private noncomputable def unitVecOfAngle (θ : Real.Angle) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.Angle.cos θ, Real.Angle.sin θ]

private lemma continuous_unitVecOfAngle : Continuous unitVecOfAngle := by
  unfold unitVecOfAngle
  refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)) ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact Real.Angle.continuous_cos
  · exact Real.Angle.continuous_sin

private lemma norm_unitVecOfAngle (θ : Real.Angle) : ‖unitVecOfAngle θ‖ = 1 := by
  induction θ using Real.Angle.induction_on with | _ t =>
  simpa [unitVecOfAngle, Real.Angle.cos_coe, Real.Angle.sin_coe] using norm_unitCircleVec t

private lemma unitVecOfAngle_ne_zero (θ : Real.Angle) : unitVecOfAngle θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_unitVecOfAngle]; exact one_ne_zero)

private lemma planarArg_unitVecOfAngle (θ : Real.Angle) : planarArg (unitVecOfAngle θ) = θ := by
  change ((Complex.arg (toComplex (unitVecOfAngle θ)) : ℝ) : Real.Angle) = θ
  have htc : toComplex (unitVecOfAngle θ) =
      (Real.Angle.cos θ : ℂ) + (Real.Angle.sin θ : ℂ) * Complex.I := by
    simp [unitVecOfAngle, toComplex_apply]
  rw [htc]
  exact Complex.arg_cos_add_sin_mul_I_coe_angle θ

private lemma inv_norm_smul_eq_unitVecOfAngle {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    (‖z‖⁻¹) • z = unitVecOfAngle (planarArg z) := by
  apply toComplex.injective
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have htc_unit : toComplex (unitVecOfAngle (planarArg z)) =
      (Real.cos (Complex.arg (toComplex z)) : ℂ) +
        (Real.sin (Complex.arg (toComplex z)) : ℂ) * Complex.I := by
    simp [unitVecOfAngle, toComplex_apply, planarArg_def, Real.Angle.cos_coe, Real.Angle.sin_coe,
      toComplex_apply]
  have hnorm_c : ‖toComplex z‖ = ‖z‖ := toComplex.norm_map z
  have hmul : (‖z‖ : ℂ) * ((Real.cos (Complex.arg (toComplex z)) : ℂ) +
      (Real.sin (Complex.arg (toComplex z)) : ℂ) * Complex.I) = toComplex z := by
    rw [← hnorm_c]
    exact_mod_cast Complex.norm_mul_cos_add_sin_mul_I (toComplex z)
  calc
    toComplex ((‖z‖⁻¹) • z) = ((‖z‖⁻¹ : ℝ) : ℂ) * toComplex z := by
      rw [map_smul, Complex.real_smul]
    _ = ((‖z‖⁻¹ : ℝ) : ℂ) *
          ((‖z‖ : ℂ) * ((Real.cos (Complex.arg (toComplex z)) : ℂ) +
            (Real.sin (Complex.arg (toComplex z)) : ℂ) * Complex.I)) := by
      nth_rw 1 [← hmul]
    _ = (Real.cos (Complex.arg (toComplex z)) : ℂ) +
          (Real.sin (Complex.arg (toComplex z)) : ℂ) * Complex.I := by
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hnorm_pos.ne',
        Complex.ofReal_one, one_mul]
    _ = toComplex (unitVecOfAngle (planarArg z)) := htc_unit.symm

private lemma tendsto_planarArg_sub_of_ratio
    {x y : ℕ → EuclideanSpace ℝ (Fin 2)} {β : Real.Angle}
    (hβ : Tendsto (fun n ↦ planarArg (y n)) atTop (𝓝 β))
    (hratio : Tendsto (fun n ↦ ‖x n‖ / ‖y n‖) atTop (𝓝 0))
    (hy_pos : ∀ᶠ n in atTop, 0 < ‖y n‖) :
    Tendsto (fun n ↦ planarArg (y n - x n)) atTop (𝓝 β) := by
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (‖y n‖⁻¹) • (y n - x n)
  have hu_lim : Tendsto u atTop (𝓝 (unitVecOfAngle β)) := by
    have hv_lim : Tendsto (fun n ↦ unitVecOfAngle (planarArg (y n))) atTop
        (𝓝 (unitVecOfAngle β)) :=
      (continuous_unitVecOfAngle.tendsto β).comp hβ
    have hdiff_lim : Tendsto (fun n ↦ (‖y n‖⁻¹) • x n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ n, ‖(‖y n‖⁻¹) • x n‖ = ‖x n‖ / ‖y n‖ := by
        intro n
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_eq_div]
      simpa [hnorm] using hratio
    have hsub_lim :
        Tendsto (fun n ↦ unitVecOfAngle (planarArg (y n)) - (‖y n‖⁻¹) • x n) atTop
          (𝓝 (unitVecOfAngle β - 0)) := hv_lim.sub hdiff_lim
    rw [sub_zero] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [hy_pos] with n hn
    have hne : y n ≠ 0 := norm_pos_iff.mp hn
    rw [← inv_norm_smul_eq_unitVecOfAngle hne, ← smul_sub]
  have harg_u : Tendsto (fun n ↦ planarArg (u n)) atTop (𝓝 β) := by
    have hcont := (continuousAt_planarArg (unitVecOfAngle_ne_zero β)).tendsto.comp hu_lim
    rwa [planarArg_unitVecOfAngle] at hcont
  refine harg_u.congr' ?_
  filter_upwards [hy_pos] with n hn
  exact planarArg_smul_of_pos (inv_pos.mpr hn) (y n - x n)

/-- Angular separation at infinity: under the cone inclusion `w x - w y ∈ dirCone a (x - y)` for
`1 < ‖x - y‖` with `a ∈ (0, 1)`, any two sequences escaping to infinity whose `w`-images converge to
distinct points `ξ ≠ η` and whose circular directions converge to `α, β ∈ Real.Angle` satisfy
`2 * arcsin a ≤ dist α β`. -/
theorem angular_separation_of_cone
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hcone : ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ → w x - w y ∈ dirCone a (x - y))
    {ξ η : EuclideanSpace ℝ (Fin 2)} (hξη : ξ ≠ η)
    {x y : ℕ → EuclideanSpace ℝ (Fin 2)} {α β : Real.Angle}
    (hx_norm : Tendsto (fun n ↦ ‖x n‖) atTop atTop)
    (hy_norm : Tendsto (fun n ↦ ‖y n‖) atTop atTop)
    (hx_w : Tendsto (fun n ↦ w (x n)) atTop (𝓝 ξ))
    (hy_w : Tendsto (fun n ↦ w (y n)) atTop (𝓝 η))
    (hx_arg : Tendsto (fun n ↦ planarArg (x n)) atTop (𝓝 α))
    (hy_arg : Tendsto (fun n ↦ planarArg (y n)) atTop (𝓝 β)) :
    2 * Real.arcsin a ≤ dist α β := by
  have hmin : Tendsto (fun k ↦ min ‖x k‖ ‖y k‖) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hx_norm.eventually_ge_atTop b, hy_norm.eventually_ge_atTop b] with
      k hkx hky
    exact le_min hkx hky
  have hchoose : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧
      ((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1) ≤ min ‖x k‖ ‖y k‖ := by
    intro n
    have hev := (tendsto_atTop.mp hmin (((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1)))
    rw [eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    exact ⟨max n K, le_max_left n K, hK _ (le_max_right n K)⟩
  choose N hN_ge hN_bound using hchoose
  have hN_top : Tendsto N atTop atTop := tendsto_atTop_mono hN_ge tendsto_id
  have hxN_pos : ∀ n : ℕ, 0 < ‖x (N n)‖ := fun n ↦ by
    have hM : 1 ≤ max ‖x n‖ ‖y n‖ + 1 := by linarith [le_max_left ‖x n‖ ‖y n‖, norm_nonneg (x n)]
    have h2 : (2 : ℝ) ≤ min ‖x (N n)‖ ‖y (N n)‖ := by
      have : (2 : ℝ) ≤ ((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1) := by nlinarith
      exact this.trans (hN_bound n)
    linarith [min_le_left ‖x (N n)‖ ‖y (N n)‖]
  have hyN_pos : ∀ n : ℕ, 0 < ‖y (N n)‖ := fun n ↦ by
    have hM : 1 ≤ max ‖x n‖ ‖y n‖ + 1 := by linarith [le_max_left ‖x n‖ ‖y n‖, norm_nonneg (x n)]
    have h2 : (2 : ℝ) ≤ min ‖x (N n)‖ ‖y (N n)‖ := by
      have : (2 : ℝ) ≤ ((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1) := by nlinarith
      exact this.trans (hN_bound n)
    linarith [min_le_right ‖x (N n)‖ ‖y (N n)‖]
  have hratio_x_yN : Tendsto (fun n ↦ ‖x n‖ / ‖y (N n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    have hM_pos : 0 < max ‖x n‖ ‖y n‖ + 1 := by
      linarith [le_max_left ‖x n‖ ‖y n‖, norm_nonneg (x n)]
    have hbd : ((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1) ≤ ‖y (N n)‖ :=
      (hN_bound n).trans (min_le_right _ _)
    have h1 : ‖x n‖ ≤ max ‖x n‖ ‖y n‖ + 1 := by linarith [le_max_left ‖x n‖ ‖y n‖]
    have h2 : ‖x n‖ / ‖y (N n)‖ ≤
        (max ‖x n‖ ‖y n‖ + 1) / (((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1)) :=
      div_le_div₀ hM_pos.le h1 (by positivity) hbd
    have h3 : (max ‖x n‖ ‖y n‖ + 1) / (((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1)) =
        1 / ((↑(n + 1) : ℝ) + 1) := by
      push_cast
      field_simp [hM_pos.ne']
      ring
    exact h2.trans_eq h3
  have hratio_y_xN : Tendsto (fun n ↦ ‖y n‖ / ‖x (N n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    have hM_pos : 0 < max ‖x n‖ ‖y n‖ + 1 := by
      linarith [le_max_left ‖x n‖ ‖y n‖, norm_nonneg (x n)]
    have hbd : ((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1) ≤ ‖x (N n)‖ :=
      (hN_bound n).trans (min_le_left _ _)
    have h1 : ‖y n‖ ≤ max ‖x n‖ ‖y n‖ + 1 := by linarith [le_max_right ‖x n‖ ‖y n‖]
    have h2 : ‖y n‖ / ‖x (N n)‖ ≤
        (max ‖x n‖ ‖y n‖ + 1) / (((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1)) :=
      div_le_div₀ hM_pos.le h1 (by positivity) hbd
    have h3 : (max ‖x n‖ ‖y n‖ + 1) / (((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1)) =
        1 / ((↑(n + 1) : ℝ) + 1) := by
      push_cast
      field_simp [hM_pos.ne']
      ring
    exact h2.trans_eq h3
  have harg_yN_x : Tendsto (fun n ↦ planarArg (y (N n) - x n)) atTop (𝓝 β) :=
    tendsto_planarArg_sub_of_ratio (hy_arg.comp hN_top) hratio_x_yN (Eventually.of_forall hyN_pos)
  have harg_xN_y : Tendsto (fun n ↦ planarArg (x (N n) - y n)) atTop (𝓝 α) :=
    tendsto_planarArg_sub_of_ratio (hx_arg.comp hN_top) hratio_y_xN (Eventually.of_forall hxN_pos)
  let q : EuclideanSpace ℝ (Fin 2) := η - ξ
  have hq : q ≠ 0 := sub_ne_zero.mpr hξη.symm
  have hw_yN_x : Tendsto (fun n ↦ w (y (N n)) - w (x n)) atTop (𝓝 q) :=
    (hy_w.comp hN_top).sub hx_w
  have hw_xN_y : Tendsto (fun n ↦ w (x (N n)) - w (y n)) atTop (𝓝 (-q)) := by
    have hlim := (hx_w.comp hN_top).sub hy_w
    simpa [q, neg_sub] using hlim
  have harg_w1 : Tendsto (fun n ↦ planarArg (w (y (N n)) - w (x n))) atTop (𝓝 (planarArg q)) :=
    (continuousAt_planarArg hq).tendsto.comp hw_yN_x
  have harg_w2 : Tendsto (fun n ↦ planarArg (w (x (N n)) - w (y n))) atTop
      (𝓝 (planarArg (-q))) :=
    (continuousAt_planarArg (neg_ne_zero.mpr hq)).tendsto.comp hw_xN_y
  have hyN_x_gt_one : ∀ n : ℕ, 1 < ‖y (N n) - x n‖ := by
    intro n
    have hM : 1 ≤ max ‖x n‖ ‖y n‖ + 1 := by linarith [le_max_left ‖x n‖ ‖y n‖, norm_nonneg (x n)]
    have hbd : ((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1) ≤ ‖y (N n)‖ :=
      (hN_bound n).trans (min_le_right _ _)
    have hx_le : ‖x n‖ ≤ max ‖x n‖ ‖y n‖ := le_max_left _ _
    have htri : ‖y (N n)‖ - ‖x n‖ ≤ ‖y (N n) - x n‖ := norm_sub_norm_le _ _
    nlinarith [norm_nonneg (x n)]
  have hxN_y_gt_one : ∀ n : ℕ, 1 < ‖x (N n) - y n‖ := by
    intro n
    have hM : 1 ≤ max ‖x n‖ ‖y n‖ + 1 := by linarith [le_max_left ‖x n‖ ‖y n‖, norm_nonneg (x n)]
    have hbd : ((n : ℝ) + 2) * (max ‖x n‖ ‖y n‖ + 1) ≤ ‖x (N n)‖ :=
      (hN_bound n).trans (min_le_left _ _)
    have hy_le : ‖y n‖ ≤ max ‖x n‖ ‖y n‖ := le_max_right _ _
    have htri : ‖x (N n)‖ - ‖y n‖ ≤ ‖x (N n) - y n‖ := norm_sub_norm_le _ _
    nlinarith [norm_nonneg (y n)]
  have hev1 : ∀ᶠ n in atTop,
      dist (planarArg (y (N n) - x n)) (planarArg (w (y (N n)) - w (x n))) ≤
        Real.pi / 2 - Real.arcsin a := by
    have hne : ∀ᶠ n in atTop, w (y (N n)) - w (x n) ≠ 0 := hw_yN_x.eventually_ne hq
    filter_upwards [hne] with n hwn
    have hu : y (N n) - x n ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hyN_x_gt_one n))
    exact dist_planarArg_le_of_mem_dirCone ha hu hwn (hcone _ _ (hyN_x_gt_one n))
  have hev2 : ∀ᶠ n in atTop,
      dist (planarArg (x (N n) - y n)) (planarArg (w (x (N n)) - w (y n))) ≤
        Real.pi / 2 - Real.arcsin a := by
    have hne : ∀ᶠ n in atTop, w (x (N n)) - w (y n) ≠ 0 :=
      hw_xN_y.eventually_ne (neg_ne_zero.mpr hq)
    filter_upwards [hne] with n hwn
    have hu : x (N n) - y n ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hxN_y_gt_one n))
    exact dist_planarArg_le_of_mem_dirCone ha hu hwn (hcone _ _ (hxN_y_gt_one n))
  have hdist1 : dist β (planarArg q) ≤ Real.pi / 2 - Real.arcsin a :=
    le_of_tendsto (harg_yN_x.dist harg_w1) hev1
  have hdist2 : dist α (planarArg (-q)) ≤ Real.pi / 2 - Real.arcsin a :=
    le_of_tendsto (harg_xN_y.dist harg_w2) hev2
  have hpi : dist (planarArg q) (planarArg (-q)) = Real.pi := dist_planarArg_neg hq
  have htri1 : dist (planarArg q) (planarArg (-q)) ≤
      dist (planarArg q) β + dist β (planarArg (-q)) := dist_triangle _ _ _
  have htri2 : dist β (planarArg (-q)) ≤ dist β α + dist α (planarArg (-q)) :=
    dist_triangle _ _ _
  rw [dist_comm (planarArg q) β] at htri1
  rw [dist_comm β α] at htri2
  linarith

private lemma norm_angle_coe_le_of_mem_Ico {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u < 2 * Real.pi) :
    ‖(u : Real.Angle)‖ ≤ u ∧ ‖(u : Real.Angle)‖ ≤ 2 * Real.pi - u := by
  rcases le_or_gt u Real.pi with huπ | huπ
  · have hnorm : ‖(u : Real.Angle)‖ = u := by
      refine (norm_angle_coe_eq_abs ?_).trans (abs_of_nonneg hu0)
      rwa [abs_of_nonneg hu0]
    rw [hnorm]
    exact ⟨le_rfl, by linarith⟩
  · have heq : (u : Real.Angle) = ((u - 2 * Real.pi : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
    have habs : |u - 2 * Real.pi| = 2 * Real.pi - u :=
      (abs_of_neg (sub_neg.mpr hu2)).trans (neg_sub _ _)
    have hnorm : ‖(u : Real.Angle)‖ = 2 * Real.pi - u := by
      rw [heq]
      refine (norm_angle_coe_eq_abs ?_).trans habs
      rw [habs]
      linarith
    rw [hnorm]
    exact ⟨by linarith, le_rfl⟩

/-- Circle packing bound on `Real.Angle`: if `α : Fin k → Real.Angle` has pairwise circular
distances at least `2 * δ` for `0 < δ ≤ π`, then `k * δ ≤ π`. -/
theorem circle_packing_bound {k : ℕ} {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (α : Fin k → Real.Angle)
    (hsep : ∀ i j : Fin k, i ≠ j → 2 * δ ≤ dist (α i) (α j)) :
    (k : ℝ) * δ ≤ Real.pi := by
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have hk : k = 0 := Nat.lt_one_iff.mp hk0
    subst hk
    simpa using Real.pi_pos.le
  · subst hk1
    simpa using hδπ
  · let t : Fin k → ℝ := fun i ↦
      if 0 ≤ (α i).toReal then (α i).toReal else (α i).toReal + 2 * Real.pi
    have ht_coe : ∀ i, (t i : Real.Angle) = α i := by
      intro i
      dsimp only [t]
      split_ifs
      · exact Real.Angle.coe_toReal (α i)
      · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, Real.Angle.coe_toReal]
    have ht_mem : ∀ i, t i ∈ Set.Ico 0 (2 * Real.pi) := by
      intro i
      dsimp only [t]
      have hmem := Real.Angle.toReal_mem_Ioc (α i)
      split_ifs with h0
      · exact ⟨h0, by linarith [hmem.2, Real.pi_pos]⟩
      · exact ⟨by linarith [hmem.1], by linarith [not_le.mp h0]⟩
    have ht_inj : Function.Injective t := by
      intro i j hij
      by_contra hne
      have hdist := hsep i j hne
      have hα : α i = α j := by rw [← ht_coe i, ← ht_coe j, hij]
      rw [hα, dist_self] at hdist
      linarith
    let S : Finset ℝ := Finset.univ.image t
    have hcard : S.card = k := by
      rw [Finset.card_image_of_injective Finset.univ ht_inj, Finset.card_fin]
    let f : Fin k ↪o ℝ := S.orderEmbOfFin hcard
    have hf_mem : ∀ i : Fin k, f i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hcard i
    have hf_range : ∀ i : Fin k, f i ∈ Set.Ico 0 (2 * Real.pi) := by
      intro i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hf_mem i)
      rw [← hj]
      exact ht_mem j
    have hf_sep : ∀ i j : Fin k, i ≠ j →
        2 * δ ≤ dist ((f i : ℝ) : Real.Angle) ((f j : ℝ) : Real.Angle) := by
      intro i j hij
      obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp (hf_mem i)
      obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp (hf_mem j)
      have hij' : i' ≠ j' := by
        intro heq
        apply hij
        apply f.injective
        rw [← hi', ← hj', heq]
      rw [← hi', ← hj', ht_coe i', ht_coe j']
      exact hsep i' j' hij'
    have hstep : ∀ m : ℕ, (hm : m < k) →
        2 * δ * (m : ℝ) + f ⟨0, Nat.zero_lt_of_lt hk2⟩ ≤ f ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have hm_lt : m < k := Nat.lt_of_succ_lt hm
        have hlt_idx : (⟨m, hm_lt⟩ : Fin k) < ⟨m + 1, hm⟩ := Nat.lt_succ_self m
        have hne_idx : (⟨m, hm_lt⟩ : Fin k) ≠ ⟨m + 1, hm⟩ := Fin.ne_of_lt hlt_idx
        have hlt_val : f ⟨m, hm_lt⟩ < f ⟨m + 1, hm⟩ := f.strictMono hlt_idx
        have hu0 : 0 ≤ f ⟨m + 1, hm⟩ - f ⟨m, hm_lt⟩ := by linarith
        have hu2 : f ⟨m + 1, hm⟩ - f ⟨m, hm_lt⟩ < 2 * Real.pi := by
          linarith [(hf_range ⟨m, hm_lt⟩).1, (hf_range ⟨m + 1, hm⟩).2]
        have hdist : dist ((f ⟨m, hm_lt⟩ : ℝ) : Real.Angle) ((f ⟨m + 1, hm⟩ : ℝ) : Real.Angle) ≤
            f ⟨m + 1, hm⟩ - f ⟨m, hm_lt⟩ := by
          rw [dist_comm, dist_eq_norm, ← Real.Angle.coe_sub]
          exact (norm_angle_coe_le_of_mem_Ico hu0 hu2).1
        have h2δ : 2 * δ ≤ f ⟨m + 1, hm⟩ - f ⟨m, hm_lt⟩ :=
          (hf_sep _ _ hne_idx).trans hdist
        push_cast
        linarith [ih hm_lt]
    have hk_pred_pos : 0 < k - 1 := Nat.sub_pos_of_lt hk2
    have hk_pred_lt : k - 1 < k := Nat.sub_lt (Nat.zero_lt_of_lt hk2) zero_lt_one
    have hchain := hstep (k - 1) hk_pred_lt
    have h0_lt_last : (⟨0, Nat.zero_lt_of_lt hk2⟩ : Fin k) < ⟨k - 1, hk_pred_lt⟩ := by
      exact hk_pred_pos
    have h0_ne_last : (⟨0, Nat.zero_lt_of_lt hk2⟩ : Fin k) ≠ ⟨k - 1, hk_pred_lt⟩ :=
      Fin.ne_of_lt h0_lt_last
    have hf0_lt_last : f ⟨0, Nat.zero_lt_of_lt hk2⟩ < f ⟨k - 1, hk_pred_lt⟩ :=
      f.strictMono h0_lt_last
    have hwrap0 : 0 ≤ f ⟨k - 1, hk_pred_lt⟩ - f ⟨0, Nat.zero_lt_of_lt hk2⟩ := by linarith
    have hwrap2 : f ⟨k - 1, hk_pred_lt⟩ - f ⟨0, Nat.zero_lt_of_lt hk2⟩ < 2 * Real.pi := by
      linarith [(hf_range ⟨0, Nat.zero_lt_of_lt hk2⟩).1, (hf_range ⟨k - 1, hk_pred_lt⟩).2]
    have hwrap_dist :
        dist ((f ⟨0, Nat.zero_lt_of_lt hk2⟩ : ℝ) : Real.Angle)
            ((f ⟨k - 1, hk_pred_lt⟩ : ℝ) : Real.Angle) ≤
          2 * Real.pi - (f ⟨k - 1, hk_pred_lt⟩ - f ⟨0, Nat.zero_lt_of_lt hk2⟩) := by
      rw [dist_comm, dist_eq_norm, ← Real.Angle.coe_sub]
      exact (norm_angle_coe_le_of_mem_Ico hwrap0 hwrap2).2
    have hwrap : 2 * δ ≤ 2 * Real.pi - (f ⟨k - 1, hk_pred_lt⟩ - f ⟨0, Nat.zero_lt_of_lt hk2⟩) :=
      (hf_sep _ _ h0_ne_last).trans hwrap_dist
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      norm_cast
      exact Nat.sub_add_cancel (Nat.le_of_lt hk2)
    have hsum : 2 * δ * (k : ℝ) ≤ 2 * Real.pi := by
      calc
        2 * δ * (k : ℝ) = 2 * δ * (((k - 1 : ℕ) : ℝ) + 1) := by rw [hcast]
        _ = 2 * δ * ((k - 1 : ℕ) : ℝ) + 2 * δ := by ring
        _ ≤ (f ⟨k - 1, hk_pred_lt⟩ - f ⟨0, Nat.zero_lt_of_lt hk2⟩) +
              (2 * Real.pi - (f ⟨k - 1, hk_pred_lt⟩ - f ⟨0, Nat.zero_lt_of_lt hk2⟩)) := by linarith
        _ = 2 * Real.pi := by ring
    linarith

private lemma isCompact_univ_angle : IsCompact (Set.univ : Set Real.Angle) := by
  have himg : ((↑) : ℝ → Real.Angle) '' Set.Icc (-Real.pi) Real.pi = Set.univ := by
    ext θ
    simp only [mem_image, mem_Icc, mem_univ, iff_true]
    exact ⟨θ.toReal, ⟨(Real.Angle.neg_pi_lt_toReal θ).le, Real.Angle.toReal_le_pi θ⟩,
      Real.Angle.coe_toReal θ⟩
  rw [← himg]
  exact isCompact_Icc.image Real.Angle.continuous_coe

/-- No bounded continuous vector field `w : ℝ² → ℝ²` admits a constant `c > 0` satisfying
`c * ‖w x - w y‖ < |⟨x - y, w x - w y⟩|` for all `x, y ∈ ℝ²` with `1 < ‖x - y‖`. -/
theorem not_exists_bounded_continuous_universal_separation :
    ¬ ∃ (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      Continuous w ∧ Bornology.IsBounded (Set.range w) ∧ 0 < c ∧
      ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
        c * ‖w x - w y‖ < |inner ℝ (x - y) (w x - w y)| := by
  rintro ⟨w₀, c, hw₀_cont, hw₀_bdd, hc, hsep₀⟩
  have hw_ex : ∃ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Continuous w ∧ Bornology.IsBounded (Set.range w) ∧
      ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
        c * ‖w x - w y‖ < inner ℝ (x - y) (w x - w y) := by
    rcases exists_pos_inner_of_continuous_separation hw₀_cont hc hsep₀ with hpos | hneg
    · exact ⟨w₀, hw₀_cont, hw₀_bdd, hpos⟩
    · refine ⟨-w₀, hw₀_cont.neg, ?_, hneg⟩
      have hrange : Set.range (-w₀) = Neg.neg '' Set.range w₀ := by
        ext z
        simp [neg_eq_iff_eq_neg]
      rw [hrange]
      exact (LinearIsometryEquiv.neg ℝ).isometry.lipschitzWith.isBounded_image hw₀_bdd
  obtain ⟨w, hw_cont, hw_bdd, hpos⟩ := hw_ex
  set a : ℝ := min (c / 2) (1 / 2)
  have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  set δ : ℝ := Real.arcsin a
  have hδ_pos : 0 < δ := Real.arcsin_pos.mpr ha_mem.1
  have hδ_lt : δ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr ha_mem.2
  have hδ_le_pi : δ ≤ Real.pi := by linarith [Real.pi_pos]
  have hcone : ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
      w x - w y ∈ dirCone a (x - y) :=
    fun x y hxy ↦ mem_dirCone_sub_of_one_lt_norm hc hpos hxy
  have hinf := infinite_clusterSetAtInfty hw_cont hw_bdd hc hpos
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi / δ)
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq k
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS_card)).symm
  let ξ : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ (e i).1
  have hξ_mem : ∀ i, ξ i ∈ clusterSetAtInfty w := fun i ↦ hS_sub (e i).2
  have hξ_inj : Function.Injective ξ := Subtype.val_injective.comp e.injective
  have hchoose_seq : ∀ i : Fin k, ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (α : Real.Angle),
      Tendsto (fun n ↦ ‖x n‖) atTop atTop ∧
      Tendsto (fun n ↦ w (x n)) atTop (𝓝 (ξ i)) ∧
      Tendsto (fun n ↦ planarArg (x n)) atTop (𝓝 α) := by
    intro i
    obtain ⟨x₀, hx₀_norm, hx₀_w⟩ := mem_clusterSetAtInfty_iff_exists_tendsto.mp (hξ_mem i)
    obtain ⟨α, _, φ, hφ_mono, hφ_arg⟩ :=
      isCompact_univ_angle.tendsto_subseq (fun n ↦ mem_univ (planarArg (x₀ n)))
    exact ⟨fun n ↦ x₀ (φ n), α, hx₀_norm.comp hφ_mono.tendsto_atTop,
      hx₀_w.comp hφ_mono.tendsto_atTop, hφ_arg⟩
  choose x α hx_norm hx_w hx_arg using hchoose_seq
  have hα_sep : ∀ i j : Fin k, i ≠ j → 2 * δ ≤ dist (α i) (α j) := by
    intro i j hij
    exact angular_separation_of_cone ha_mem hcone (hξ_inj.ne hij)
      (hx_norm i) (hx_norm j) (hx_w i) (hx_w j) (hx_arg i) (hx_arg j)
  have hk_bound : (k : ℝ) * δ ≤ Real.pi := circle_packing_bound hδ_pos hδ_le_pi α hα_sep
  have hk_gt : Real.pi < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
  linarith

/-- Formulation of the impossibility theorem for `BoundedContinuousFunction` (`→ᵇ`). -/
theorem not_exists_boundedContinuousFunction_universal_separation :
    ¬ ∃ (w : EuclideanSpace ℝ (Fin 2) →ᵇ EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      0 < c ∧
      ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
        c * ‖w x - w y‖ < |inner ℝ (x - y) (w x - w y)| := by
  rintro ⟨w, c, hc, hsep⟩
  exact not_exists_bounded_continuous_universal_separation
    ⟨w, c, w.continuous, w.isBounded_range, hc, hsep⟩

/-- Impossibility corollary for a bounded continuous velocity field `v : ℝ² → ℝ²` rotated by
`EuclideanGeometry.rot90LI`. -/
theorem not_exists_bounded_continuous_velocity_field_separation :
    ¬ ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      Continuous v ∧ Bornology.IsBounded (Set.range v) ∧ 0 < c ∧
      ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
        c * ‖v x - v y‖ < |inner ℝ (x - y) (EuclideanGeometry.rot90LI (v x - v y))| := by
  rintro ⟨v, c, hv_cont, hv_bdd, hc, hsep⟩
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ EuclideanGeometry.rot90LI (v x)
  have hw_cont : Continuous w := EuclideanGeometry.rot90LI.continuous.comp hv_cont
  have hw_bdd : Bornology.IsBounded (Set.range w) := by
    have hrange : Set.range w = EuclideanGeometry.rot90LI '' Set.range v := by
      ext z
      simp [w]
    rw [hrange]
    exact EuclideanGeometry.rot90LI.isometry.lipschitzWith.isBounded_image hv_bdd
  have hw_sep : ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
      c * ‖w x - w y‖ < |inner ℝ (x - y) (w x - w y)| := by
    intro x y hxy
    have hsub : w x - w y = EuclideanGeometry.rot90LI (v x - v y) := by
      simp [w, map_sub]
    rw [hsub, EuclideanGeometry.rot90LI.norm_map]
    exact hsep x y hxy
  exact not_exists_bounded_continuous_universal_separation
    ⟨w, c, hw_cont, hw_bdd, hc, hw_sep⟩

/-- Closest-approach distance identity for two particles moving linearly with distinct velocities
`u = v x - v y ≠ 0` and relative initial position `d = x - y`. -/
theorem iInf_norm_add_smul_eq_abs_inner_rot90LI_div
    {d u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    (⨅ t : ℝ, ‖d + t • u‖) = |inner ℝ d (EuclideanGeometry.rot90LI u)| / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hlag := EuclideanGeometry.planarCross_sq_add_inner_sq u d
  have hcross : EuclideanGeometry.planarCross u d = inner ℝ d (EuclideanGeometry.rot90LI u) := by
    rw [EuclideanGeometry.planarCross_eq_inner_rot90, real_inner_comm,
      EuclideanGeometry.rot90LI_apply]
  have hlower : ∀ t : ℝ, |inner ℝ d (EuclideanGeometry.rot90LI u)| / ‖u‖ ≤ ‖d + t • u‖ := by
    intro t
    have hsq :
        (|inner ℝ d (EuclideanGeometry.rot90LI u)| / ‖u‖) ^ 2 ≤ ‖d + t • u‖ ^ 2 := by
      rw [div_pow, sq_abs, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
        mul_pow, sq_abs]
      have h1 : (inner ℝ d (EuclideanGeometry.rot90LI u)) ^ 2 + (inner ℝ u d) ^ 2 =
          ‖u‖ ^ 2 * ‖d‖ ^ 2 := by
        rw [← hcross]
        exact hlag
      have hcomm : inner ℝ u d = inner ℝ d u := real_inner_comm d u
      rw [hcomm] at h1
      have hid : ‖u‖ ^ 2 * (‖d‖ ^ 2 + 2 * (t * inner ℝ d u) + t ^ 2 * ‖u‖ ^ 2) -
          (inner ℝ d (EuclideanGeometry.rot90LI u)) ^ 2 =
          (t * ‖u‖ ^ 2 + inner ℝ d u) ^ 2 := by
        linarith
      have hnonneg : 0 ≤ (t * ‖u‖ ^ 2 + inner ℝ d u) ^ 2 := sq_nonneg _
      have hdiff : (inner ℝ d (EuclideanGeometry.rot90LI u)) ^ 2 ≤
          ‖u‖ ^ 2 * (‖d‖ ^ 2 + 2 * (t * inner ℝ d u) + t ^ 2 * ‖u‖ ^ 2) := by
        linarith
      exact (div_le_iff₀' (pow_pos hu_pos 2)).mpr hdiff
    nlinarith [norm_nonneg (d + t • u),
      div_nonneg (abs_nonneg (inner ℝ d (EuclideanGeometry.rot90LI u))) hu_pos.le]
  let t₀ : ℝ := -(inner ℝ d u) / ‖u‖ ^ 2
  have ht₀ : ‖d + t₀ • u‖ = |inner ℝ d (EuclideanGeometry.rot90LI u)| / ‖u‖ := by
    have hsq : ‖d + t₀ • u‖ ^ 2 =
        (|inner ℝ d (EuclideanGeometry.rot90LI u)| / ‖u‖) ^ 2 := by
      rw [div_pow, sq_abs, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
        mul_pow, sq_abs]
      have h1 : (inner ℝ d (EuclideanGeometry.rot90LI u)) ^ 2 + (inner ℝ d u) ^ 2 =
          ‖u‖ ^ 2 * ‖d‖ ^ 2 := by
        rw [← hcross, real_inner_comm u d]
        exact hlag
      have hu2 : ‖u‖ ^ 2 ≠ 0 := (pow_pos hu_pos 2).ne'
      dsimp only [t₀]
      field_simp [hu2]
      linarith
    nlinarith [norm_nonneg (d + t₀ • u),
      div_nonneg (abs_nonneg (inner ℝ d (EuclideanGeometry.rot90LI u))) hu_pos.le]
  refine le_antisymm ?_ (le_ciInf hlower)
  calc
    (⨅ t : ℝ, ‖d + t • u‖) ≤ ‖d + t₀ • u‖ :=
      ciInf_le ⟨0, fun _ ⟨t, ht⟩ ↦ ht ▸ norm_nonneg _⟩ t₀
    _ = |inner ℝ d (EuclideanGeometry.rot90LI u)| / ‖u‖ := ht₀

/-- Velocity-field closest-approach impossibility corollary: no bounded continuous velocity field
`v : ℝ² → ℝ²` with distinct velocities for `1 < ‖x - y‖` can enforce a uniform positive strict lower
bound `c > 0` on all two-particle closest-approach distances. -/
theorem not_exists_bounded_continuous_velocity_field_closest_approach :
    ¬ ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      Continuous v ∧ Bornology.IsBounded (Set.range v) ∧ 0 < c ∧
      ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
        v x ≠ v y ∧ c < ⨅ t : ℝ, ‖(x + t • v x) - (y + t • v y)‖ := by
  rintro ⟨v, c, hv_cont, hv_bdd, hc, hsep⟩
  refine not_exists_bounded_continuous_velocity_field_separation
    ⟨v, c, hv_cont, hv_bdd, hc, fun x y hxy ↦ ?_⟩
  obtain ⟨hv_ne, hinf⟩ := hsep x y hxy
  have hu : v x - v y ≠ 0 := sub_ne_zero.mpr hv_ne
  have hrew : (fun t : ℝ ↦ ‖(x + t • v x) - (y + t • v y)‖) =
      fun t : ℝ ↦ ‖(x - y) + t • (v x - v y)‖ := by
    ext t
    rw [show (x + t • v x) - (y + t • v y) = (x - y) + t • (v x - v y) by module]
  rw [hrew, iInf_norm_add_smul_eq_abs_inner_rot90LI_div hu] at hinf
  exact (lt_div_iff₀ (norm_pos_iff.mpr hu)).mp hinf

/-! ### 5. Sharpness witnesses for boundedness and global domain -/

/-- Sharpness witness showing that the boundedness hypothesis is essential: the unbounded
continuous identity map `id : ℝ² → ℝ²` satisfies the strict separation inequality for `c = 1` on
every pair with `1 < ‖x - y‖`. -/
theorem sharpness_unbounded_identity :
    Continuous (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      ¬ Bornology.IsBounded
          (Set.range (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) ∧
      ∀ x y : EuclideanSpace ℝ (Fin 2), 1 < ‖x - y‖ →
        1 * ‖id x - id y‖ < |inner ℝ (x - y) (id x - id y)| := by
  refine ⟨continuous_id, ?_, fun x y hxy ↦ ?_⟩
  · rw [Set.range_id]
    intro hbdd
    obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    let p : EuclideanSpace ℝ (Fin 2) := (max r 0 + 1) • WithLp.toLp 2 ![1, 0]
    have hp := hr (mem_univ p)
    simp only [Metric.mem_closedBall, dist_zero_right, p, norm_smul, Real.norm_eq_abs] at hp
    have hpos : 0 < max r 0 + 1 := by linarith [le_max_right r 0]
    have h0 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simpa using norm_unitCircleVec 0
    rw [abs_of_pos hpos, h0, mul_one] at hp
    linarith [le_max_left r 0]
  · simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖x - y‖)]
    nlinarith

/-- Sharpness witness showing that restricting the domain to a bounded ball admits a bounded
continuous field satisfying the separation inequality on all pairs with `1 < ‖x - y‖` in the
ball. -/
theorem sharpness_bounded_domain :
    ∀ R : ℝ, Continuous (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      Bornology.IsBounded
        ((id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ''
          Metric.closedBall 0 R) ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        1 < ‖x - y‖ → 1 * ‖id x - id y‖ < |inner ℝ (x - y) (id x - id y)| := by
  intro R
  refine ⟨continuous_id, ?_, fun x _ y _ hxy ↦ ?_⟩
  · rw [Set.image_id]
    exact Metric.isBounded_closedBall
  · simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖x - y‖)]
    nlinarith

end Papers.arxiv_2605_23575
