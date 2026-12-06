module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Support-Function Convergence, Sample Convex Hulls, and Relative Compactness

This module develops the support-function, sample convex-hull, thickened-envelope relative
compactness, and almost-sure Hausdorff convergence machinery in separable Banach spaces used in
Youri Davydov, *A counter-example linked to Gaussian convex hulls* (`arXiv:2604.09092v1`):

- **Dual unit-sphere formula for Hausdorff distance**: in any nontrivial real normed space `B`,
  `dist K₁ K₂` on `ConvexBody B` equals the supremum of
  `|K₁.supportFun xstar - K₂.supportFun xstar|` over the dual unit sphere
  `Metric.sphere (0 : StrongDual ℝ B) 1` (`ConvexBody.dist_eq_sSup_sphere_abs_supportFun_sub`).
- **Closed convex hull of two convex bodies**: in any real normed space `B` (without finite
  dimensionality), `convexHull ℝ ((K₁ : Set B) ∪ K₂)` is already compact and closed, yielding the
  operation `ConvexBody.convexHullUnion` with support-function maximum law
  `ConvexBody.supportFun_convexHullUnion`.
- **Sample closed convex hulls**: `ProbabilityTheory.sampleConvexHull`,
  `ProbabilityTheory.sampleConvexHullIcc`, and `ProbabilityTheory.sampleConvexHullBody`, together
  with the finite-maximum support-function identity
  `ProbabilityTheory.supportFun_smul_sampleConvexHullBody`.
- **Relative compactness via thickened compact envelopes**: total boundedness (and closure
  compactness in complete spaces) of sequences of convex bodies eventually contained in every open
  or closed thickening `Metric.cthickening ε K` of a fixed compact set `K`
  (`ConvexBody.totallyBounded_of_eventually_subset_cthickening`), together with the normalized
  sample-hull thickening criterion
  `ProbabilityTheory.eventually_smul_sampleConvexHull_subset_cthickening`.
- **Countable dual-sphere separation and almost-sure support-function convergence**: existence of a
  countable separating subset of the dual unit sphere on a separable normed space
  (`ConvexBody.exists_countable_sphere_separating`), and almost-sure Hausdorff convergence of
  almost-surely totally bounded random convex bodies from pointwise almost-sure convergence of
  their support functions
  (`ProbabilityTheory.exists_convexBody_tendsto_ae_of_supportFun_tendsto_ae`,
  `ProbabilityTheory.exists_isCompact_convex_tendsto_hausdorffDist_ae_of_supportFun_tendsto_ae`).
- **Hausdorff limit compactness and hyperspace union total boundedness**: compactness and convexity
  of closed bounded Hausdorff limits of convex bodies in Banach spaces
  (`ConvexBody.isCompact_and_convex_of_tendsto_hausdorffDist`) and total boundedness of the union of
  a totally bounded family in `TopologicalSpace.NonemptyCompacts α`
  (`TopologicalSpace.NonemptyCompacts.totallyBounded_biUnion_of_totallyBounded`).

## Main declarations

- `ConvexBody.abs_supportFun_sub_le_dist_of_mem_sphere`,
  `ConvexBody.bddAbove_sphere_abs_supportFun_sub`,
  `ConvexBody.dist_eq_sSup_sphere_abs_supportFun_sub`: dual unit-sphere formula for Hausdorff
  distance on `ConvexBody B`.
- `ConvexBody.isCompact_convexHull_union`, `ConvexBody.closure_convexHull_union`,
  `ConvexBody.convexHullUnion`, `ConvexBody.coe_convexHullUnion_eq_convexHull`,
  `ConvexBody.supportFun_convexHullUnion`: closed convex hull of two convex bodies and its support
  function.
- `ProbabilityTheory.sampleConvexHull`, `ProbabilityTheory.sampleConvexHullIcc`,
  `ProbabilityTheory.sampleConvexHullIcc_eq_sampleConvexHull_succ`,
  `ProbabilityTheory.sampleConvexHull_eq_convexHull`, `ProbabilityTheory.sampleConvexHullBody`,
  `ProbabilityTheory.supportFun_sampleConvexHullBody`,
  `ProbabilityTheory.supportFun_smul_sampleConvexHullBody`: sample closed convex hulls and their
  scaled support functions.
- `ConvexBody.totallyBounded_of_eventually_subset_cthickening`,
  `ConvexBody.isCompact_closure_range_of_eventually_subset_cthickening`,
  `ProbabilityTheory.eventually_smul_sampleConvexHull_subset_cthickening`,
  `ProbabilityTheory.eventually_smul_sampleConvexHullIcc_subset_cthickening`,
  `ProbabilityTheory.totallyBounded_range_inv_smul_sampleConvexHullBody`: thickened-envelope
  relative compactness for convex bodies and normalized sample convex hulls.
- `ConvexBody.exists_countable_sphere_separating`,
  `ProbabilityTheory.exists_convexBody_tendsto_ae_of_supportFun_tendsto_ae`,
  `ProbabilityTheory.exists_isCompact_convex_tendsto_hausdorffDist_ae_of_supportFun_tendsto_ae`:
  countable dual-sphere separation and almost-sure Hausdorff convergence from pointwise support
  convergence.
- `ConvexBody.isCompact_and_convex_of_tendsto_hausdorffDist`,
  `ConvexBody.tendsto_of_tendsto_hausdorffDist`,
  `TopologicalSpace.NonemptyCompacts.totallyBounded_biUnion_of_totallyBounded`,
  `ConvexBody.totallyBounded_iUnion_of_totallyBounded_range`: compactness of Hausdorff limits of
  convex bodies and total boundedness of unions over totally bounded hyperspace families.

## Source correspondence

Source file: `Contrexample-engl.tex` (`arXiv:2604.09092v1`).

- Line 194 (`W_n = \mathrm{conv}\{X_1, \dots, X_n\}`): `ProbabilityTheory.sampleConvexHull`,
  `ProbabilityTheory.sampleConvexHullIcc`, `ProbabilityTheory.sampleConvexHullBody`.
- Lines 253–260 (Eqs. (4)–(5)):
  `ConvexBody.totallyBounded_of_eventually_subset_cthickening`,
  `ConvexBody.isCompact_closure_range_of_eventually_subset_cthickening`,
  `ProbabilityTheory.eventually_smul_sampleConvexHull_subset_cthickening`,
  `ProbabilityTheory.eventually_smul_sampleConvexHullIcc_subset_cthickening`,
  `ProbabilityTheory.totallyBounded_range_inv_smul_sampleConvexHullBody`.
- Line 292 (`d_H(K_1, K_2) = \|M_{K_1} - M_{K_2}\|_{\sup}` on `S^*(0, 1)`):
  `ConvexBody.abs_supportFun_sub_le_dist_of_mem_sphere`,
  `ConvexBody.bddAbove_sphere_abs_supportFun_sub`,
  `ConvexBody.dist_eq_sSup_sphere_abs_supportFun_sub`.
- Line 296 (`M_{\mathrm{conv}(K_1, K_2)}(x^*) = \max\{M_{K_1}(x^*), M_{K_2}(x^*)\}`):
  `ConvexBody.convexHullUnion`, `ConvexBody.supportFun_convexHullUnion`.
- Line 301 (`M_n(x^*) = \frac{1}{b(n)} \max_{k \le n} \langle X_k, x^* \rangle`):
  `ProbabilityTheory.supportFun_sampleConvexHullBody`,
  `ProbabilityTheory.supportFun_smul_sampleConvexHullBody`.
- Lines 347–363 (Lemma 2 / Davydov–Paulauskas Lemma 2.7):
  `ConvexBody.exists_countable_sphere_separating`,
  `ProbabilityTheory.exists_convexBody_tendsto_ae_of_supportFun_tendsto_ae`,
  `ProbabilityTheory.exists_isCompact_convex_tendsto_hausdorffDist_ae_of_supportFun_tendsto_ae`.
- Lines 375–376 (concluding Remark on compactness of Hausdorff limits):
  `ConvexBody.isCompact_and_convex_of_tendsto_hausdorffDist`,
  `ConvexBody.tendsto_of_tendsto_hausdorffDist`,
  `TopologicalSpace.NonemptyCompacts.totallyBounded_biUnion_of_totallyBounded`,
  `ConvexBody.totallyBounded_iUnion_of_totallyBounded_range`.
-/

public section

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped Pointwise Topology NNReal

namespace Papers.«arxiv_2604_09092»

/-! ### 1. Dual Unit-Sphere Formula for Hausdorff Distance -/

namespace ConvexBody

open _root_.ConvexBody

section SphereSupportDist

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- For every functional `xstar` on the unit sphere of the continuous dual `StrongDual ℝ B`, the
support-function difference `|K₁.supportFun xstar - K₂.supportFun xstar|` is bounded above by the
Hausdorff distance `dist K₁ K₂`. -/
theorem abs_supportFun_sub_le_dist_of_mem_sphere (K₁ K₂ : ConvexBody B)
    {xstar : StrongDual ℝ B} (hxstar : xstar ∈ Metric.sphere (0 : StrongDual ℝ B) 1) :
    |K₁.supportFun xstar - K₂.supportFun xstar| ≤ dist K₁ K₂ := by
  let f : Metric.closedBall (0 : StrongDual ℝ B) 1 := ⟨xstar, sphere_subset_closedBall hxstar⟩
  calc
    |K₁.supportFun xstar - K₂.supportFun xstar|
      = dist (K₁.radstromEmbedding f) (K₂.radstromEmbedding f) := by
        rw [← Real.dist_eq, radstromEmbedding_apply, radstromEmbedding_apply]
    _ ≤ dist K₁.radstromEmbedding K₂.radstromEmbedding :=
        BoundedContinuousFunction.dist_coe_le_dist f
    _ = dist K₁ K₂ := isometry_radstromEmbedding.dist_eq K₁ K₂

/-- The image of `xstar ↦ |K₁.supportFun xstar - K₂.supportFun xstar|` on the dual unit sphere is
bounded above. -/
theorem bddAbove_sphere_abs_supportFun_sub (K₁ K₂ : ConvexBody B) :
    BddAbove ((fun xstar : StrongDual ℝ B ↦ |K₁.supportFun xstar - K₂.supportFun xstar|) ''
      Metric.sphere 0 1) := by
  refine ⟨dist K₁ K₂, ?_⟩
  rintro _ ⟨xstar, hxstar, rfl⟩
  exact abs_supportFun_sub_le_dist_of_mem_sphere K₁ K₂ hxstar

variable [Nontrivial B] in
/-- In a nontrivial real normed space `B`, the Hausdorff distance between two convex bodies equals
the supremum of `|K₁.supportFun xstar - K₂.supportFun xstar|` over the unit sphere of the
continuous dual `StrongDual ℝ B`. -/
theorem dist_eq_sSup_sphere_abs_supportFun_sub (K₁ K₂ : ConvexBody B) :
    dist K₁ K₂ =
      sSup ((fun xstar : StrongDual ℝ B ↦ |K₁.supportFun xstar - K₂.supportFun xstar|) ''
        Metric.sphere 0 1) := by
  obtain ⟨g, hg_norm, -⟩ := exists_dual_vector' ℝ (0 : B)
  have hg_mem : g ∈ Metric.sphere (0 : StrongDual ℝ B) 1 := mem_sphere_zero_iff_norm.mpr hg_norm
  have hsph_ne : (Metric.sphere (0 : StrongDual ℝ B) 1).Nonempty := ⟨g, hg_mem⟩
  have hbdd := bddAbove_sphere_abs_supportFun_sub K₁ K₂
  refine le_antisymm ?_ ?_
  · rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
    refine csSup_le ((nonempty_closedBall.mpr zero_le_one).image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf_le : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
    by_cases hf0 : f = 0
    · subst hf0
      simp only [supportFun_zero_right, sub_self, abs_zero]
      exact (abs_nonneg _).trans (le_csSup hbdd ⟨g, hg_mem, rfl⟩)
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let u : StrongDual ℝ B := ‖f‖⁻¹ • f
      have hu_mem : u ∈ Metric.sphere (0 : StrongDual ℝ B) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hf_pos.ne']
      have hfu : f = ‖f‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hf_pos.ne']
      have hsupp₁ : K₁.supportFun f = ‖f‖ * K₁.supportFun u := by
        conv_lhs => rw [hfu]
        exact K₁.supportFun_smul_of_nonneg u hf_pos.le
      have hsupp₂ : K₂.supportFun f = ‖f‖ * K₂.supportFun u := by
        conv_lhs => rw [hfu]
        exact K₂.supportFun_smul_of_nonneg u hf_pos.le
      calc
        |K₁.supportFun f - K₂.supportFun f|
          = |‖f‖ * K₁.supportFun u - ‖f‖ * K₂.supportFun u| := by rw [hsupp₁, hsupp₂]
        _ = ‖f‖ * |K₁.supportFun u - K₂.supportFun u| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hf_pos.le]
        _ ≤ 1 * |K₁.supportFun u - K₂.supportFun u| :=
            mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
        _ = |K₁.supportFun u - K₂.supportFun u| := one_mul _
        _ ≤ sSup ((fun xstar : StrongDual ℝ B ↦ |K₁.supportFun xstar - K₂.supportFun xstar|) ''
              Metric.sphere 0 1) :=
            le_csSup hbdd ⟨u, hu_mem, rfl⟩
  · refine csSup_le (hsph_ne.image _) ?_
    rintro _ ⟨xstar, hxstar, rfl⟩
    exact abs_supportFun_sub_le_dist_of_mem_sphere K₁ K₂ hxstar

end SphereSupportDist

/-! ### 2. Closed Convex Hull of Two Convex Bodies & Support Function Max Formula -/

section ConvexHullUnion

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- In any real normed space `B`, the convex hull of the union of two convex bodies is compact
without requiring finite dimensionality. -/
theorem isCompact_convexHull_union (K₁ K₂ : ConvexBody B) :
    IsCompact (convexHull ℝ ((K₁ : Set B) ∪ K₂)) := by
  rw [K₁.convex.convexHull_union K₂.convex K₁.nonempty K₂.nonempty]
  let φ : ℝ × B × B → B := fun p ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2
  have hφ_cont : Continuous φ := by fun_prop
  have heq : convexJoin ℝ (K₁ : Set B) (K₂ : Set B) =
      φ '' (Icc (0 : ℝ) 1 ×ˢ (K₁ : Set B) ×ˢ (K₂ : Set B)) := by
    ext z
    simp only [mem_convexJoin, segment_eq_image, mem_image, mem_prod, mem_Icc, SetLike.mem_coe, φ]
    constructor
    · rintro ⟨x, hx, y, hy, t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨(t, x, y), ⟨⟨ht0, ht1⟩, hx, hy⟩, rfl⟩
    · rintro ⟨⟨t, x, y⟩, ⟨⟨ht0, ht1⟩, hx, hy⟩, rfl⟩
      exact ⟨x, hx, y, hy, t, ⟨ht0, ht1⟩, rfl⟩
  rw [heq]
  exact (isCompact_Icc.prod (K₁.isCompact.prod K₂.isCompact)).image hφ_cont

/-- The closure of `convexHull ℝ ((K₁ : Set B) ∪ K₂)` coincides with
`convexHull ℝ ((K₁ : Set B) ∪ K₂)` because that convex hull is already compact and hence closed. -/
theorem closure_convexHull_union (K₁ K₂ : ConvexBody B) :
    closure (convexHull ℝ ((K₁ : Set B) ∪ K₂)) = convexHull ℝ ((K₁ : Set B) ∪ K₂) :=
  (isCompact_convexHull_union K₁ K₂).isClosed.closure_eq

/-- The closed convex hull `closure (convexHull ℝ ((K₁ : Set B) ∪ K₂))` of two convex bodies
packaged as a `ConvexBody B`. -/
def convexHullUnion (K₁ K₂ : ConvexBody B) : ConvexBody B where
  carrier := closure (convexHull ℝ ((K₁ : Set B) ∪ K₂))
  convex' := (convex_convexHull ℝ ((K₁ : Set B) ∪ K₂)).closure
  isCompact' := (closure_convexHull_union K₁ K₂).symm ▸ isCompact_convexHull_union K₁ K₂
  nonempty' := ((K₁.nonempty.mono subset_union_left).convexHull).closure

/-- Definitional unfolding of `ConvexBody.convexHullUnion`. -/
theorem convexHullUnion_def (K₁ K₂ : ConvexBody B) :
    convexHullUnion K₁ K₂ =
      ⟨closure (convexHull ℝ ((K₁ : Set B) ∪ K₂)),
        (convex_convexHull ℝ ((K₁ : Set B) ∪ K₂)).closure,
        (closure_convexHull_union K₁ K₂).symm ▸ isCompact_convexHull_union K₁ K₂,
        ((K₁.nonempty.mono subset_union_left).convexHull).closure⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_convexHullUnion (K₁ K₂ : ConvexBody B) :
    (convexHullUnion K₁ K₂ : Set B) = closure (convexHull ℝ ((K₁ : Set B) ∪ K₂)) :=
  (rfl)

/-- Because `convexHull ℝ ((K₁ : Set B) ∪ K₂)` is already closed, the carrier of
`convexHullUnion K₁ K₂` equals `convexHull ℝ ((K₁ : Set B) ∪ K₂)`. -/
theorem coe_convexHullUnion_eq_convexHull (K₁ K₂ : ConvexBody B) :
    (convexHullUnion K₁ K₂ : Set B) = convexHull ℝ ((K₁ : Set B) ∪ K₂) :=
  closure_convexHull_union K₁ K₂

@[simp, grind =]
theorem mem_convexHullUnion {K₁ K₂ : ConvexBody B} {x : B} :
    x ∈ convexHullUnion K₁ K₂ ↔ x ∈ closure (convexHull ℝ ((K₁ : Set B) ∪ K₂)) :=
  Iff.rfl

/-- `K₁` is contained in `convexHullUnion K₁ K₂`. -/
theorem le_convexHullUnion_left (K₁ K₂ : ConvexBody B) :
    K₁ ≤ convexHullUnion K₁ K₂ :=
  subset_union_left.trans ((subset_convexHull ℝ _).trans subset_closure)

/-- `K₂` is contained in `convexHullUnion K₁ K₂`. -/
theorem le_convexHullUnion_right (K₁ K₂ : ConvexBody B) :
    K₂ ≤ convexHullUnion K₁ K₂ :=
  subset_union_right.trans ((subset_convexHull ℝ _).trans subset_closure)

/-- The support function of the closed convex hull of two convex bodies is the pointwise maximum
of their support functions:
`h_{\overline{\mathrm{conv}}(K₁ ∪ K₂)}(x^*) = \max(h_{K₁}(x^*), h_{K₂}(x^*))`. -/
@[simp, grind =]
theorem supportFun_convexHullUnion (K₁ K₂ : ConvexBody B) (xstar : StrongDual ℝ B) :
    (convexHullUnion K₁ K₂).supportFun xstar =
      max (K₁.supportFun xstar) (K₂.supportFun xstar) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (convexHullUnion K₁ K₂).supportFun_le_iff.mpr ?_
    let H : Set B := xstar ⁻¹' Iic (max (K₁.supportFun xstar) (K₂.supportFun xstar))
    have hH_cl : IsClosed H := isClosed_Iic.preimage xstar.continuous
    have hH_conv : Convex ℝ H := (convex_Iic _).linear_preimage xstar.toLinearMap
    have hsub : (K₁ : Set B) ∪ K₂ ⊆ H := by
      rintro x (hx | hx)
      · exact (K₁.apply_le_supportFun xstar hx).trans (le_max_left _ _)
      · exact (K₂.apply_le_supportFun xstar hx).trans (le_max_right _ _)
    exact closure_minimal (convexHull_min hsub hH_conv) hH_cl
  · exact K₁.supportFun_le_iff.mpr fun x hx ↦
      (convexHullUnion K₁ K₂).apply_le_supportFun xstar (le_convexHullUnion_left K₁ K₂ hx)
  · exact K₂.supportFun_le_iff.mpr fun x hx ↦
      (convexHullUnion K₁ K₂).apply_le_supportFun xstar (le_convexHullUnion_right K₁ K₂ hx)

end ConvexHullUnion

end ConvexBody

/-! ### 3. Sample Closed Convex Hulls & Support Function Formula -/

namespace ProbabilityTheory

section SampleConvexHull

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The closed convex hull `closure (convexHull ℝ (X '' Set.Iio n))` of the first `n` elements
`{X 0, ..., X (n - 1)}` of a sequence `X : ℕ → B`. -/
def sampleConvexHull (X : ℕ → B) (n : ℕ) : Set B :=
  closure (convexHull ℝ (X '' Set.Iio n))

/-- Definitional unfolding of `ProbabilityTheory.sampleConvexHull`. -/
theorem sampleConvexHull_def (X : ℕ → B) (n : ℕ) :
    sampleConvexHull X n = closure (convexHull ℝ (X '' Set.Iio n)) :=
  (rfl)

/-- The 1-indexed closed convex hull `closure (convexHull ℝ (X '' Set.Icc 1 n))` of
`{X 1, ..., X n}` for a sequence `X : ℕ → B`. -/
def sampleConvexHullIcc (X : ℕ → B) (n : ℕ) : Set B :=
  closure (convexHull ℝ (X '' Set.Icc 1 n))

/-- Definitional unfolding of `ProbabilityTheory.sampleConvexHullIcc`. -/
theorem sampleConvexHullIcc_def (X : ℕ → B) (n : ℕ) :
    sampleConvexHullIcc X n = closure (convexHull ℝ (X '' Set.Icc 1 n)) :=
  (rfl)

/-- Bridge identifying the 1-indexed sample convex hull `sampleConvexHullIcc X n` with the
0-indexed `sampleConvexHull` of the shifted sequence `fun k ↦ X (k + 1)`. -/
theorem sampleConvexHullIcc_eq_sampleConvexHull_succ (X : ℕ → B) (n : ℕ) :
    sampleConvexHullIcc X n = sampleConvexHull (fun k ↦ X (k + 1)) n := by
  rw [sampleConvexHullIcc_def, sampleConvexHull_def]
  congr 2
  ext y
  simp only [mem_image, mem_Icc, mem_Iio]
  constructor
  · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
    refine ⟨m - 1, by omega, ?_⟩
    congr 1
    omega
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩

/-- Because `X '' Set.Iio n` is finite, its convex hull is already compact and closed, so
`sampleConvexHull X n = convexHull ℝ (X '' Set.Iio n)`. -/
theorem sampleConvexHull_eq_convexHull (X : ℕ → B) (n : ℕ) :
    sampleConvexHull X n = convexHull ℝ (X '' Set.Iio n) :=
  (((finite_lt_nat n).image X).isCompact_convexHull ℝ).isClosed.closure_eq

/-- Every sample closed convex hull `sampleConvexHull X n` is compact. -/
theorem isCompact_sampleConvexHull (X : ℕ → B) (n : ℕ) :
    IsCompact (sampleConvexHull X n) := by
  rw [sampleConvexHull_eq_convexHull]
  exact ((finite_lt_nat n).image X).isCompact_convexHull ℝ

/-- Every sample closed convex hull `sampleConvexHull X n` is closed. -/
theorem isClosed_sampleConvexHull (X : ℕ → B) (n : ℕ) :
    IsClosed (sampleConvexHull X n) :=
  isClosed_closure

/-- Every sample closed convex hull `sampleConvexHull X n` is convex over `ℝ`. -/
theorem convex_sampleConvexHull (X : ℕ → B) (n : ℕ) :
    Convex ℝ (sampleConvexHull X n) :=
  (convex_convexHull ℝ (X '' Set.Iio n)).closure

/-- Every sample point `X k` with `k < n` belongs to `sampleConvexHull X n`. -/
theorem subset_sampleConvexHull (X : ℕ → B) {k n : ℕ} (hk : k < n) :
    X k ∈ sampleConvexHull X n :=
  subset_closure (subset_convexHull ℝ (X '' Set.Iio n) ⟨k, hk, rfl⟩)

/-- Monotonicity of `sampleConvexHull X n` in the sample size `n`. -/
theorem sampleConvexHull_mono (X : ℕ → B) {m n : ℕ} (hmn : m ≤ n) :
    sampleConvexHull X m ⊆ sampleConvexHull X n :=
  closure_mono (convexHull_mono (image_mono (Iio_subset_Iio hmn)))

/-- For `1 ≤ n`, `sampleConvexHull X n` is nonempty. -/
theorem sampleConvexHull_nonempty (X : ℕ → B) {n : ℕ} (hn : 1 ≤ n) :
    (sampleConvexHull X n).Nonempty :=
  ⟨X 0, subset_sampleConvexHull X (by omega)⟩

/-- For `1 ≤ n`, the sample closed convex hull `sampleConvexHull X n` packaged as a
`ConvexBody B`. -/
def sampleConvexHullBody (X : ℕ → B) {n : ℕ} (hn : 1 ≤ n) : ConvexBody B where
  carrier := sampleConvexHull X n
  convex' := convex_sampleConvexHull X n
  isCompact' := isCompact_sampleConvexHull X n
  nonempty' := sampleConvexHull_nonempty X hn

/-- Definitional unfolding of `ProbabilityTheory.sampleConvexHullBody`. -/
theorem sampleConvexHullBody_def (X : ℕ → B) {n : ℕ} (hn : 1 ≤ n) :
    sampleConvexHullBody X hn =
      ⟨sampleConvexHull X n, convex_sampleConvexHull X n, isCompact_sampleConvexHull X n,
        sampleConvexHull_nonempty X hn⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_sampleConvexHullBody (X : ℕ → B) {n : ℕ} (hn : 1 ≤ n) :
    (sampleConvexHullBody X hn : Set B) = sampleConvexHull X n :=
  (rfl)

@[simp, grind =]
theorem mem_sampleConvexHullBody {X : ℕ → B} {n : ℕ} {hn : 1 ≤ n} {x : B} :
    x ∈ sampleConvexHullBody X hn ↔ x ∈ sampleConvexHull X n :=
  Iff.rfl

/-- The support function of `sampleConvexHullBody X hn` at `xstar` equals the maximum of
`xstar (X k)` over `k ∈ Finset.range n`. -/
@[simp, grind =]
theorem supportFun_sampleConvexHullBody (X : ℕ → B) {n : ℕ} (hn : 1 ≤ n)
    (xstar : StrongDual ℝ B) :
    (sampleConvexHullBody X hn).supportFun xstar =
      ((Finset.range n).image (fun k ↦ xstar (X k))).max' (by simp; omega) := by
  let S : Finset ℝ := (Finset.range n).image (fun k ↦ xstar (X k))
  have hne : S.Nonempty := by simp [S]; omega
  let M : ℝ := S.max' hne
  change (sampleConvexHullBody X hn).supportFun xstar = M
  refine le_antisymm ?_ ?_
  · refine (sampleConvexHullBody X hn).supportFun_le_iff.mpr ?_
    let H : Set B := xstar ⁻¹' Iic M
    have hH_cl : IsClosed H := isClosed_Iic.preimage xstar.continuous
    have hH_conv : Convex ℝ H := (convex_Iic M).linear_preimage xstar.toLinearMap
    have hsub : X '' Set.Iio n ⊆ H := by
      rintro _ ⟨k, hk, rfl⟩
      exact S.le_max' (xstar (X k)) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
    exact closure_minimal (convexHull_min hsub hH_conv) hH_cl
  · obtain ⟨k, hk_mem, hfk⟩ := Finset.mem_image.mp (S.max'_mem hne)
    have hk : k < n := Finset.mem_range.mp hk_mem
    have hfk' : xstar (X k) = M := hfk
    rw [← hfk']
    exact (sampleConvexHullBody X hn).apply_le_supportFun xstar (subset_sampleConvexHull X hk)

/-- For `1 ≤ n` and `0 ≤ c`, the support function of the dilated sample convex hull
`c • sampleConvexHullBody X hn` equals `c * max_{k < n} xstar (X k)`. -/
theorem supportFun_smul_sampleConvexHullBody (X : ℕ → B) {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : 0 ≤ c) (xstar : StrongDual ℝ B) :
    (c • sampleConvexHullBody X hn).supportFun xstar =
      c * (((Finset.range n).image (fun k ↦ xstar (X k))).max' (by simp; omega)) := by
  rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg hc, supportFun_sampleConvexHullBody]

end SampleConvexHull

end ProbabilityTheory

/-! ### 4. Relative Compactness via Thickened Compact Envelope -/

namespace ConvexBody

section ThickenedCompactEnvelope

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- If a sequence `S : ℕ → ConvexBody B` is eventually contained in the closed `ε`-thickening
`Metric.cthickening ε K` of a fixed compact set `K ⊆ B` for every `ε > 0`, then `Set.range S` is
totally bounded in the Hausdorff metric on `ConvexBody B`. -/
theorem totallyBounded_of_eventually_subset_cthickening {K : Set B} (hK : IsCompact K)
    {S : ℕ → ConvexBody B}
    (hS : ∀ ε > 0, ∀ᶠ n in atTop, (S n : Set B) ⊆ Metric.cthickening ε K) :
    TotallyBounded (Set.range S) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hS 1 zero_lt_one)
    obtain ⟨x, hx⟩ := (S N).nonempty
    have hx_empty : x ∈ (∅ : Set B) := by
      simpa [cthickening_empty] using hN N le_rfl hx
    exact hx_empty.elim
  · rw [Metric.totallyBounded_iff]
    intro δ hδ
    let η : ℝ := δ / 7
    have hη : 0 < η := by positivity
    obtain ⟨t₀, ht₀_fin, ht₀_cov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded η hη
    let F : Finset B := ht₀_fin.toFinset
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hS η hη)
    have hnear : ∀ n ≥ N, ∀ x ∈ S n, ∃ y ∈ F, dist x y ≤ 3 * η := by
      intro n hn x hx
      have hx_th : infEDist x K ≤ ENNReal.ofReal η := mem_cthickening_iff.mp (hN n hn hx)
      have hlt : infEDist x K < ENNReal.ofReal (2 * η) :=
        hx_th.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
      obtain ⟨z, hzK, hxz⟩ := (infEDist_lt_iff.mp hlt)
      have hxz' : dist x z < 2 * η := by
        rw [edist_dist] at hxz
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hxz
      obtain ⟨y, hy_t₀, hzy⟩ := mem_iUnion₂.mp (ht₀_cov hzK)
      refine ⟨y, ht₀_fin.mem_toFinset.mpr hy_t₀, ?_⟩
      have hzy' : dist z y < η := mem_ball.mp hzy
      linarith [dist_triangle x z y]
    let A : ℕ → Finset B := fun n ↦ F.filter (fun y ↦ ∃ x ∈ S n, dist x y ≤ 3 * η)
    have hdist_eq : ∀ {n m : ℕ}, N ≤ n → N ≤ m → A n = A m → dist (S n) (S m) < δ := by
      intro n m hn hm hAnm
      have hle : dist (S n) (S m) ≤ 6 * η := by
        refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
        · intro x hx
          obtain ⟨y, hyF, hxy⟩ := hnear n hn x hx
          have hyAn : y ∈ A n := Finset.mem_filter.mpr ⟨hyF, x, hx, hxy⟩
          have hyAm : y ∈ A m := hAnm ▸ hyAn
          obtain ⟨_, x', hx'm, hx'y⟩ := Finset.mem_filter.mp hyAm
          exact ⟨x', hx'm, (dist_triangle x y x').trans (by rw [dist_comm y x']; linarith)⟩
        · intro x' hx'
          obtain ⟨y, hyF, hx'y⟩ := hnear m hm x' hx'
          have hyAm : y ∈ A m := Finset.mem_filter.mpr ⟨hyF, x', hx', hx'y⟩
          have hyAn : y ∈ A n := hAnm.symm ▸ hyAm
          obtain ⟨_, x, hxn, hxy⟩ := Finset.mem_filter.mp hyAn
          exact ⟨x, hxn, (dist_triangle x' y x).trans (by rw [dist_comm y x]; linarith)⟩
      exact hle.trans_lt (by dsimp [η]; linarith)
    let sub : Set (Finset B) := {Q ∈ (F.powerset : Set (Finset B)) | ∃ m ≥ N, A m = Q}
    have hsub_fin : sub.Finite := F.powerset.finite_toSet.sep _
    have : Finite sub := hsub_fin.to_subtype
    let tailRep : sub → ConvexBody B := fun Q ↦ S Q.2.2.choose
    let T : Set (ConvexBody B) := (S '' Set.Iio N) ∪ Set.range tailRep
    refine ⟨T, ((finite_lt_nat N).image S).union (finite_range tailRep), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [mem_iUnion₂]
    rcases lt_or_ge n N with hn_lt | hn_ge
    · exact ⟨S n, Or.inl ⟨n, hn_lt, rfl⟩, mem_ball_self hδ⟩
    · have hAn_sub : A n ∈ sub :=
        ⟨Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ F)), n, hn_ge, rfl⟩
      let Q : sub := ⟨A n, hAn_sub⟩
      have hm_spec : N ≤ Q.2.2.choose ∧ A Q.2.2.choose = A n := Q.2.2.choose_spec
      refine ⟨tailRep Q, Or.inr ⟨Q, rfl⟩, ?_⟩
      rw [mem_ball]
      exact hdist_eq hn_ge hm_spec.1 hm_spec.2.symm

/-- In a complete real normed space `B`, if `S : ℕ → ConvexBody B` is eventually contained in
`Metric.cthickening ε K` for a compact set `K` and every `ε > 0`, then `closure (Set.range S)` is
compact in `ConvexBody B`. -/
theorem isCompact_closure_range_of_eventually_subset_cthickening [CompleteSpace B]
    {K : Set B} (hK : IsCompact K) {S : ℕ → ConvexBody B}
    (hS : ∀ ε > 0, ∀ᶠ n in atTop, (S n : Set B) ⊆ Metric.cthickening ε K) :
    IsCompact (closure (Set.range S)) :=
  (totallyBounded_of_eventually_subset_cthickening hK hS).closure.isCompact_of_isClosed
    isClosed_closure

end ThickenedCompactEnvelope

end ConvexBody

namespace ProbabilityTheory

section SampleHullThickening

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma inv_smul_point_mem_add_closedBall_of_tail {V : ConvexBody B} (hV0 : 0 ∈ V)
    {b : ℕ → ℝ} {N₀ : ℕ} (hb_mono : MonotoneOn b (Set.Ici N₀))
    {R : ℝ} (hR_pos : 0 < R) (hR : ∀ v ∈ V, ‖v‖ ≤ R) {X : ℕ → B}
    {ε : ℝ} (hε : 0 < ε) {k n : ℕ} (hkN₀ : N₀ ≤ k) (hkn : k ≤ n) (hb_k : 1 ≤ b k)
    (hdist_k : Metric.infDist (X k) (((1 + ε / (4 * R)) * b k) • (V : Set B)) ≤ ε / 4) :
    (b n)⁻¹ • X k ∈ (V : Set B) + Metric.closedBall (0 : B) ε := by
  let δ : ℝ := ε / (4 * R)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hb_le : b k ≤ b n := hb_mono hkN₀ (hkN₀.trans hkn) hkn
  have hb_n_ge : 1 ≤ b n := hb_k.trans hb_le
  have hb_n_pos : 0 < b n := zero_lt_one.trans_le hb_n_ge
  let c₁ : ℝ≥0 := ⟨(1 + δ) * b k, by positivity⟩
  let c₂ : ℝ≥0 := ⟨(1 + δ) * b n, by positivity⟩
  have hc_le : c₁ ≤ c₂ := mul_le_mul_of_nonneg_left hb_le (by positivity)
  have hsmul_sub : ((1 + δ) * b k) • (V : Set B) ⊆ ((1 + δ) * b n) • (V : Set B) :=
    V.smul_le_of_le hV0 hc_le
  have hinf_n : Metric.infDist (X k) (((1 + δ) * b n) • (V : Set B)) ≤ ε / 4 :=
    (infDist_le_infDist_of_subset hsmul_sub V.nonempty.smul_set).trans hdist_k
  have hcpt_n : IsCompact (((1 + δ) * b n) • (V : Set B)) := V.isCompact.smul _
  obtain ⟨w, hw, hdw⟩ := hcpt_n.exists_infDist_eq_dist V.nonempty.smul_set (X k)
  obtain ⟨v, hv, rfl⟩ := mem_smul_set.mp hw
  have hbn_inv_le : (b n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb_n_ge
  have hscaled_w : (b n)⁻¹ • (((1 + δ) * b n) • v) = (1 + δ) • v := by
    rw [smul_smul, inv_mul_eq_div, mul_div_assoc, div_self hb_n_pos.ne', mul_one]
  have hδR : δ * R = ε / 4 := by
    dsimp [δ]
    have hR_ne : R ≠ 0 := hR_pos.ne'
    field_simp
  have hdist_v : ‖(b n)⁻¹ • X k - v‖ ≤ ε := by
    rw [← dist_eq_norm]
    calc
      dist ((b n)⁻¹ • X k) v
        ≤ dist ((b n)⁻¹ • X k) ((1 + δ) • v) + dist ((1 + δ) • v) v := dist_triangle _ _ _
      _ = dist ((b n)⁻¹ • X k) ((b n)⁻¹ • (((1 + δ) * b n) • v)) + ‖δ • v‖ := by
          rw [hscaled_w, dist_eq_norm ((1 + δ) • v) v, add_smul, one_smul, add_sub_cancel_left]
      _ = (b n)⁻¹ * dist (X k) (((1 + δ) * b n) • v) + δ * ‖v‖ := by
          rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hb_n_pos.le),
            norm_smul, Real.norm_of_nonneg hδ_pos.le]
      _ ≤ 1 * (ε / 4) + δ * R := by
          gcongr
          · rw [← hdw]; exact hinf_n
          · exact hR v hv
      _ = ε / 4 + ε / 4 := by rw [one_mul, hδR]
      _ ≤ ε := by linarith
  exact ⟨v, hv, (b n)⁻¹ • X k - v, mem_closedBall_zero_iff.mpr hdist_v, add_sub_cancel _ _⟩

private lemma eventually_smul_closure_convexHull_subset_cthickening {V : ConvexBody B}
    (hV0 : 0 ∈ V) {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop)
    (hb_mono : ∃ N₀, MonotoneOn b (Set.Ici N₀)) {X : ℕ → B}
    (hX : ∀ ε > 0, Tendsto (fun n : ℕ ↦ Metric.infDist (X n) (((1 + ε) * b n) • (V : Set B)))
      atTop (𝓝 0))
    {I : ℕ → Set ℕ} (hI_fin : ∀ n, (I n).Finite) (hI_le : ∀ n k, k ∈ I n → k ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (b n)⁻¹ • closure (convexHull ℝ (X '' I n)) ⊆ Metric.cthickening ε (V : Set B) := by
  obtain ⟨N₀, hmono⟩ := hb_mono
  obtain ⟨R, hR_pos, hR⟩ := V.isBounded.exists_pos_norm_le
  let δ : ℝ := ε / (4 * R)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hX_ev : ∀ᶠ k in atTop,
      Metric.infDist (X k) (((1 + δ) * b k) • (V : Set B)) ≤ ε / 4 :=
    ((tendsto_order.mp (hX δ hδ_pos)).2 (ε / 4) (by positivity)).mono fun _ hk ↦ hk.le
  have hb_one : ∀ᶠ k in atTop, 1 ≤ b k := tendsto_atTop.mp hb_top 1
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hX_ev.and hb_one)
  let M : ℕ := max N₀ M₁
  let C_init : ℝ := ∑ j ∈ Finset.range M, ‖X j‖
  have hb_large : ∀ᶠ n in atTop, max 1 (C_init / ε + 1) ≤ b n :=
    tendsto_atTop.mp hb_top (max 1 (C_init / ε + 1))
  filter_upwards [eventually_ge_atTop M, hb_large] with n hnM hbn_large
  have hbn_one : 1 ≤ b n := (le_max_left _ _).trans hbn_large
  have hbn_pos : 0 < b n := zero_lt_one.trans_le hbn_one
  let W : Set B := (V : Set B) + Metric.closedBall (0 : B) ε
  have hW_conv : Convex ℝ W := V.convex.add (convex_closedBall 0 ε)
  have hW_sub_th : W ⊆ Metric.cthickening ε (V : Set B) := by
    rintro _ ⟨v, hv, u, hu, rfl⟩
    refine mem_cthickening_of_dist_le (v + u) v ε (V : Set B) hv ?_
    simpa [dist_eq_norm, mem_closedBall_zero_iff] using hu
  have hpts : X '' I n ⊆ b n • W := by
    rintro _ ⟨k, hkI, rfl⟩
    have hkn : k ≤ n := hI_le n k hkI
    have hmemW : (b n)⁻¹ • X k ∈ W := by
      rcases lt_or_ge k M with hkM | hkM
      · have hnorm_le : ‖X k‖ ≤ C_init :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hkM)
        have hbn_bound : C_init / ε < b n := by
          have := (le_max_right 1 (C_init / ε + 1)).trans hbn_large
          linarith
        have hscaled_norm : ‖(b n)⁻¹ • X k‖ ≤ ε := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbn_pos.le), inv_mul_eq_div,
            div_le_iff₀ hbn_pos]
          have h1 : C_init ≤ ε * b n := by
            have := (div_lt_iff₀ hε).mp hbn_bound
            linarith
          exact hnorm_le.trans h1
        exact ⟨0, hV0, (b n)⁻¹ • X k, mem_closedBall_zero_iff.mpr hscaled_norm, zero_add _⟩
      · have hkN₀ : N₀ ≤ k := (le_max_left N₀ M₁).trans hkM
        have hkM₁ : M₁ ≤ k := (le_max_right N₀ M₁).trans hkM
        exact inv_smul_point_mem_add_closedBall_of_tail hV0 hmono hR_pos hR hε
          hkN₀ hkn (hM₁ k hkM₁).2 (hM₁ k hkM₁).1
    exact ⟨(b n)⁻¹ • X k, hmemW, smul_inv_smul₀ hbn_pos.ne' (X k)⟩
  have hcl_eq : closure (convexHull ℝ (X '' I n)) = convexHull ℝ (X '' I n) :=
    (((hI_fin n).image X).isCompact_convexHull ℝ).isClosed.closure_eq
  rw [hcl_eq]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hwW, rfl⟩ := mem_smul_set.mp (convexHull_min hpts (hW_conv.smul (b n)) hz)
  dsimp only
  rw [inv_smul_smul₀ hbn_pos.ne']
  exact hW_sub_th hwW

/-- If `0 ∈ V`, `b n → +∞` with `b` eventually monotone, and
`Metric.infDist (X n) (((1 + ε) * b n) • V) → 0` for every `ε > 0`, then for every `ε > 0` one
eventually has `(b n)⁻¹ • sampleConvexHull X n ⊆ Metric.cthickening ε V`. -/
theorem eventually_smul_sampleConvexHull_subset_cthickening {V : ConvexBody B} (hV0 : 0 ∈ V)
    {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop) (hb_mono : ∃ N₀, MonotoneOn b (Set.Ici N₀))
    {X : ℕ → B}
    (hX : ∀ ε > 0, Tendsto (fun n : ℕ ↦ Metric.infDist (X n) (((1 + ε) * b n) • (V : Set B)))
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (b n)⁻¹ • sampleConvexHull X n ⊆ Metric.cthickening ε (V : Set B) :=
  eventually_smul_closure_convexHull_subset_cthickening hV0 hb_top hb_mono hX
    finite_lt_nat (fun _ _ hk ↦ le_of_lt hk) hε

/-- 1-indexed counterpart of `eventually_smul_sampleConvexHull_subset_cthickening` for
`sampleConvexHullIcc X n = closure (convexHull ℝ (X '' Set.Icc 1 n))`. -/
theorem eventually_smul_sampleConvexHullIcc_subset_cthickening {V : ConvexBody B} (hV0 : 0 ∈ V)
    {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop) (hb_mono : ∃ N₀, MonotoneOn b (Set.Ici N₀))
    {X : ℕ → B}
    (hX : ∀ ε > 0, Tendsto (fun n : ℕ ↦ Metric.infDist (X n) (((1 + ε) * b n) • (V : Set B)))
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (b n)⁻¹ • sampleConvexHullIcc X n ⊆ Metric.cthickening ε (V : Set B) :=
  eventually_smul_closure_convexHull_subset_cthickening hV0 hb_top hb_mono hX
    (fun n ↦ finite_Icc 1 n) (fun _ _ hk ↦ hk.2) hε

/-- Under the hypotheses of `eventually_smul_sampleConvexHull_subset_cthickening`, the range of
the normalized sample convex-hull sequence
`fun n : ℕ ↦ (b (n + 1))⁻¹ • sampleConvexHullBody X (Nat.le_add_left 1 n)` is totally bounded in
`ConvexBody B`. -/
theorem totallyBounded_range_inv_smul_sampleConvexHullBody {V : ConvexBody B} (hV0 : 0 ∈ V)
    {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop) (hb_mono : ∃ N₀, MonotoneOn b (Set.Ici N₀))
    {X : ℕ → B}
    (hX : ∀ ε > 0, Tendsto (fun n : ℕ ↦ Metric.infDist (X n) (((1 + ε) * b n) • (V : Set B)))
      atTop (𝓝 0)) :
    TotallyBounded (Set.range fun n : ℕ ↦
      (b (n + 1))⁻¹ • sampleConvexHullBody X (Nat.le_add_left 1 n)) := by
  refine ConvexBody.totallyBounded_of_eventually_subset_cthickening V.isCompact fun ε hε ↦ ?_
  have hev := eventually_smul_sampleConvexHull_subset_cthickening hV0 hb_top hb_mono hX hε
  exact (tendsto_add_atTop_nat 1).eventually hev

end SampleHullThickening

end ProbabilityTheory

/-! ### 5. Countable Dual-Sphere Separation & Almost-Sure Support Convergence -/

namespace ConvexBody

open _root_.ConvexBody

section CountableSphereSeparation

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- For a unit-sphere functional `θ`, evaluating `K ↦ K.supportFun θ.1` on `ConvexBody B` is
continuous with respect to the Hausdorff metric. -/
theorem continuous_supportFun_of_mem_sphere {θ : StrongDual ℝ B}
    (hθ : θ ∈ Metric.sphere (0 : StrongDual ℝ B) 1) :
    Continuous fun K : ConvexBody B ↦ K.supportFun θ := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun K₁ K₂ ↦ ?_).continuous
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_supportFun_sub_le_dist_of_mem_sphere K₁ K₂ hθ

variable [SeparableSpace B] in
/-- In a separable real normed space `B`, there exists a countable subset `Θ₀` of the dual unit
sphere `Metric.sphere (0 : StrongDual ℝ B) 1` whose support-function evaluations uniquely separate
all convex bodies in `B`. -/
theorem exists_countable_sphere_separating :
    ∃ Θ₀ : Set (Metric.sphere (0 : StrongDual ℝ B) 1),
      Θ₀.Countable ∧
        ∀ K₁ K₂ : ConvexBody B,
          (∀ θ ∈ Θ₀, K₁.supportFun θ.1 = K₂.supportFun θ.1) → K₁ = K₂ := by
  rcases subsingleton_or_nontrivial B with hB_sub | hB_nontriv
  · refine ⟨∅, countable_empty, fun K₁ K₂ _ ↦ ConvexBody.ext ?_⟩
    rw [Subsingleton.eq_univ_of_nonempty K₁.nonempty,
      Subsingleton.eq_univ_of_nonempty K₂.nonempty]
  · have : SecondCountableTopology (ConvexBody B) :=
      isClosedEmbedding_toNonemptyCompacts.toIsInducing.secondCountableTopology
    let U : Metric.sphere (0 : StrongDual ℝ B) 1 → Set (ConvexBody B × ConvexBody B) :=
      fun θ ↦ {p | p.1.supportFun θ.1 ≠ p.2.supportFun θ.1}
    have hU_open : ∀ θ, IsOpen (U θ) := fun θ ↦
      isOpen_ne_fun ((continuous_supportFun_of_mem_sphere θ.2).comp continuous_fst)
        ((continuous_supportFun_of_mem_sphere θ.2).comp continuous_snd)
    obtain ⟨Θ₀, hΘ₀_cnt, hΘ₀_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
    refine ⟨Θ₀, hΘ₀_cnt, fun K₁ K₂ hEq ↦ ?_⟩
    by_contra hne
    have hmem_union : (K₁, K₂) ∈ ⋃ θ, U θ := by
      rw [mem_iUnion]
      by_contra hnot
      push Not at hnot
      have hdist0 : dist K₁ K₂ = 0 := by
        rw [dist_eq_sSup_sphere_abs_supportFun_sub]
        have himg : ((fun xstar : StrongDual ℝ B ↦ |K₁.supportFun xstar - K₂.supportFun xstar|) ''
            Metric.sphere 0 1) = {(0 : ℝ)} := by
          obtain ⟨g, hg_norm, -⟩ := exists_dual_vector' ℝ (0 : B)
          have hg_mem : g ∈ Metric.sphere (0 : StrongDual ℝ B) 1 :=
            mem_sphere_zero_iff_norm.mpr hg_norm
          ext r
          simp only [mem_image, mem_singleton_iff]
          constructor
          · rintro ⟨xstar, hxstar, rfl⟩
            have heq : K₁.supportFun xstar = K₂.supportFun xstar := by
              have h := hnot ⟨xstar, hxstar⟩
              dsimp [U] at h
              push Not at h
              exact h
            simp [heq]
          · rintro rfl
            refine ⟨g, hg_mem, ?_⟩
            have heq : K₁.supportFun g = K₂.supportFun g := by
              have h := hnot ⟨g, hg_mem⟩
              dsimp [U] at h
              push Not at h
              exact h
            simp [heq]
        rw [himg, csSup_singleton]
      exact hne (dist_eq_zero.mp hdist0)
    rw [← hΘ₀_cov, mem_iUnion₂] at hmem_union
    obtain ⟨θ, hθ, hne_θ⟩ := hmem_union
    exact hne_θ (hEq θ hθ)

end CountableSphereSeparation

end ConvexBody

namespace ProbabilityTheory

section SupportConvergenceAE

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private lemma tendsto_of_totallyBounded_of_countable_supportFun_tendsto
    {Θ₀ : Set (Metric.sphere (0 : StrongDual ℝ B) 1)}
    (hΘ₀_sep : ∀ K₁ K₂ : ConvexBody B,
      (∀ θ ∈ Θ₀, K₁.supportFun θ.1 = K₂.supportFun θ.1) → K₁ = K₂)
    {S : ℕ → ConvexBody B} (hTB : TotallyBounded (Set.range S))
    {A : ConvexBody B}
    (hS : ∀ θ ∈ Θ₀, Tendsto (fun n ↦ (S n).supportFun θ.1) atTop (𝓝 (A.supportFun θ.1))) :
    Tendsto S atTop (𝓝 A) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let α : ℕ → ℕ := fun k ↦ Nat.recOn k (hfreq 0).choose (fun _ prev ↦ (hfreq (prev + 1)).choose)
  have hα_step : ∀ k, α k + 1 ≤ α (k + 1) := fun k ↦ (hfreq (α k + 1)).choose_spec.1
  have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun k ↦ hα_step k
  have hα_dist : ∀ k, ε ≤ dist (S (α k)) A := by
    intro k
    cases k with
    | zero => exact (hfreq 0).choose_spec.2
    | succ m => exact (hfreq (α m + 1)).choose_spec.2
  have hmem_cl : ∀ k, S (α k) ∈ closure (Set.range S) :=
    fun k ↦ subset_closure (mem_range_self (α k))
  have hcpt_cl : IsCompact (closure (Set.range S)) :=
    hTB.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨A', _, β, hβ_mono, hlim⟩ := hcpt_cl.tendsto_subseq hmem_cl
  have hA'_eq : A' = A := by
    refine hΘ₀_sep A' A fun θ hθ ↦ ?_
    have h1 : Tendsto (fun m ↦ (S (α (β m))).supportFun θ.1) atTop (𝓝 (A'.supportFun θ.1)) :=
      (ConvexBody.continuous_supportFun_of_mem_sphere θ.2).continuousAt.tendsto.comp hlim
    have h2 : Tendsto (fun m ↦ (S (α (β m))).supportFun θ.1) atTop (𝓝 (A.supportFun θ.1)) :=
      (hS θ hθ).comp (hα_mono.comp hβ_mono).tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  subst hA'_eq
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ε hε
  have hlt : dist (S (α (β M))) A' < ε := hM M le_rfl
  linarith [hlt, hα_dist (β M)]

variable [SeparableSpace B]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- In a complete separable real normed space `B`, if a sequence `K : ℕ → Ω → ConvexBody B` of
random convex bodies on a probability space `(Ω, P)` is almost surely totally bounded and its
support functions converge almost surely at each dual unit-sphere functional `θ` to a
deterministic value `φ θ`, then `φ` is the support function on the unit sphere of a deterministic
convex body `A : ConvexBody B` and `K n ω → A` in `ConvexBody B` almost surely. -/
theorem exists_convexBody_tendsto_ae_of_supportFun_tendsto_ae
    {K : ℕ → Ω → ConvexBody B} {φ : Metric.sphere (0 : StrongDual ℝ B) 1 → ℝ}
    (hTB : ∀ᵐ ω ∂P, TotallyBounded (Set.range fun n ↦ K n ω))
    (hφ : ∀ θ : Metric.sphere (0 : StrongDual ℝ B) 1,
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (K n ω).supportFun θ.1) atTop (𝓝 (φ θ))) :
    ∃ A : ConvexBody B,
      (∀ θ : Metric.sphere (0 : StrongDual ℝ B) 1, φ θ = A.supportFun θ.1) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ K n ω) atTop (𝓝 A) := by
  obtain ⟨Θ₀, hΘ₀_cnt, hΘ₀_sep⟩ := ConvexBody.exists_countable_sphere_separating (B := B)
  have hφ_Θ₀ : ∀ᵐ ω ∂P, ∀ θ ∈ Θ₀,
      Tendsto (fun n ↦ (K n ω).supportFun θ.1) atTop (𝓝 (φ θ)) :=
    (ae_ball_iff hΘ₀_cnt).mpr fun θ _ ↦ hφ θ
  have hGood := hTB.and hφ_Θ₀
  obtain ⟨ω₀, hTB₀, hφ₀⟩ := hGood.exists
  have hmem₀ : ∀ n, K n ω₀ ∈ closure (Set.range fun m ↦ K m ω₀) :=
    fun n ↦ subset_closure (mem_range_self n)
  have hcpt₀ : IsCompact (closure (Set.range fun m ↦ K m ω₀)) :=
    hTB₀.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨A, _, ψ, hψ_mono, hψ_lim⟩ := hcpt₀.tendsto_subseq hmem₀
  have hφ_on_Θ₀ : ∀ θ ∈ Θ₀, φ θ = A.supportFun θ.1 := by
    intro θ hθ
    have h1 : Tendsto (fun m ↦ (K (ψ m) ω₀).supportFun θ.1) atTop (𝓝 (φ θ)) :=
      (hφ₀ θ hθ).comp hψ_mono.tendsto_atTop
    have h2 : Tendsto (fun m ↦ (K (ψ m) ω₀).supportFun θ.1) atTop (𝓝 (A.supportFun θ.1)) :=
      (ConvexBody.continuous_supportFun_of_mem_sphere θ.2).continuousAt.tendsto.comp hψ_lim
    exact tendsto_nhds_unique h1 h2
  have hAE_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ K n ω) atTop (𝓝 A) := by
    filter_upwards [hGood] with ω ⟨hTB_ω, hφ_ω⟩
    refine tendsto_of_totallyBounded_of_countable_supportFun_tendsto hΘ₀_sep hTB_ω fun θ hθ ↦ ?_
    rw [← hφ_on_Θ₀ θ hθ]
    exact hφ_ω θ hθ
  refine ⟨A, fun θ ↦ ?_, hAE_tendsto⟩
  obtain ⟨ω₁, hlim₁, hφ₁⟩ := (hAE_tendsto.and (hφ θ)).exists
  have hsupp₁ : Tendsto (fun n ↦ (K n ω₁).supportFun θ.1) atTop (𝓝 (A.supportFun θ.1)) :=
    (ConvexBody.continuous_supportFun_of_mem_sphere θ.2).continuousAt.tendsto.comp hlim₁
  exact tendsto_nhds_unique hφ₁ hsupp₁

/-- Hausdorff-distance formulation of `exists_convexBody_tendsto_ae_of_supportFun_tendsto_ae`,
concluding `∀ᵐ ω ∂P, Tendsto (fun n ↦ Metric.hausdorffDist (K n ω : Set B) (A : Set B)) atTop (𝓝 0)`
for the deterministic limit convex body `A`. -/
theorem exists_isCompact_convex_tendsto_hausdorffDist_ae_of_supportFun_tendsto_ae
    {K : ℕ → Ω → ConvexBody B} {φ : Metric.sphere (0 : StrongDual ℝ B) 1 → ℝ}
    (hTB : ∀ᵐ ω ∂P, TotallyBounded (Set.range fun n ↦ K n ω))
    (hφ : ∀ θ : Metric.sphere (0 : StrongDual ℝ B) 1,
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (K n ω).supportFun θ.1) atTop (𝓝 (φ θ))) :
    ∃ A : ConvexBody B,
      (∀ θ : Metric.sphere (0 : StrongDual ℝ B) 1, φ θ = A.supportFun θ.1) ∧
        ∀ᵐ ω ∂P,
          Tendsto (fun n ↦ Metric.hausdorffDist (K n ω : Set B) (A : Set B)) atTop (𝓝 0) := by
  obtain ⟨A, hA_supp, hAE⟩ := exists_convexBody_tendsto_ae_of_supportFun_tendsto_ae hTB hφ
  refine ⟨A, hA_supp, ?_⟩
  filter_upwards [hAE] with ω hω
  simpa only [ConvexBody.hausdorffDist_coe] using tendsto_iff_dist_tendsto_zero.mp hω

end SupportConvergenceAE

end ProbabilityTheory

/-! ### 6. Hausdorff Limit Compactness & Hyperspace Union Total Boundedness -/

namespace TopologicalSpace.NonemptyCompacts

/-- In a metric space `α`, if `𝒮 : Set (NonemptyCompacts α)` is totally bounded in the Hausdorff
metric, then the union `⋃ K ∈ 𝒮, (K : Set α)` is totally bounded in `α`. -/
theorem totallyBounded_biUnion_of_totallyBounded {α : Type*} [MetricSpace α]
    {𝒮 : Set (NonemptyCompacts α)} (h𝒮 : TotallyBounded 𝒮) :
    TotallyBounded (⋃ K ∈ 𝒮, (K : Set α)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨𝒯, h𝒯_fin, h𝒯_cov⟩ := Metric.totallyBounded_iff.mp h𝒮 (ε / 2) (half_pos hε)
  have hU₀_cpt : IsCompact (⋃ L ∈ 𝒯, (L : Set α)) :=
    h𝒯_fin.isCompact_biUnion fun L _ ↦ L.isCompact
  obtain ⟨F, hF_fin, hF_cov⟩ :=
    Metric.totallyBounded_iff.mp hU₀_cpt.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨F, hF_fin, ?_⟩
  rintro x hx
  obtain ⟨K, hK𝒮, hxK⟩ := mem_iUnion₂.mp hx
  obtain ⟨L, hL𝒯, hKL⟩ := mem_iUnion₂.mp (h𝒯_cov hK𝒮)
  have hKL_lt : hausdorffDist (K : Set α) (L : Set α) < ε / 2 := mem_ball.mp hKL
  obtain ⟨z, hzL, hxz⟩ := exists_dist_lt_of_hausdorffDist_lt hxK hKL_lt (edist_ne_top K L)
  obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hF_cov (mem_iUnion₂.mpr ⟨L, hL𝒯, hzL⟩))
  rw [mem_iUnion₂]
  refine ⟨y, hyF, mem_ball.mpr ?_⟩
  have hzy' : dist z y < ε / 2 := mem_ball.mp hzy
  linarith [dist_triangle x z y]

end TopologicalSpace.NonemptyCompacts

namespace ConvexBody

open _root_.ConvexBody

section HausdorffLimitCompactness

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- If `S : ℕ → ConvexBody B` has totally bounded range in `ConvexBody B`, then the union
`⋃ n, (S n : Set B)` is totally bounded in `B`. -/
theorem totallyBounded_iUnion_of_totallyBounded_range {S : ℕ → ConvexBody B}
    (hS : TotallyBounded (Set.range S)) :
    TotallyBounded (⋃ n : ℕ, (S n : Set B)) := by
  have himg : TotallyBounded (toNonemptyCompacts '' Set.range S) :=
    hS.image isometry_toNonemptyCompacts.uniformContinuous
  have hunion :
      (⋃ K ∈ toNonemptyCompacts '' Set.range S, (K : Set B)) = ⋃ n : ℕ, (S n : Set B) := by
    ext x
    simp
  rw [← hunion]
  open _root_.Papers.«arxiv_2604_09092».TopologicalSpace.NonemptyCompacts in
  exact totallyBounded_biUnion_of_totallyBounded himg

variable [CompleteSpace B]

/-- In a complete real normed space `B`, if a sequence `S : ℕ → ConvexBody B` converges in
Hausdorff distance to a nonempty closed bounded set `V : Set B`, then `V` is both compact and
convex over `ℝ`. -/
theorem isCompact_and_convex_of_tendsto_hausdorffDist {S : ℕ → ConvexBody B} {V : Set B}
    (hV_ne : V.Nonempty) (hV_cl : IsClosed V) (hV_bdd : Bornology.IsBounded V)
    (hlim : Tendsto (fun n ↦ Metric.hausdorffDist (S n : Set B) V) atTop (𝓝 0)) :
    IsCompact V ∧ Convex ℝ V := by
  have hV_tb : TotallyBounded V := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 (ε / 2) (half_pos hε)).exists
    have hVS_lt : hausdorffDist V (S n : Set B) < ε / 2 := by rwa [hausdorffDist_comm]
    have hed_ne : hausdorffEDist V (S n : Set B) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded hV_ne (S n).nonempty hV_bdd (S n).isBounded
    obtain ⟨F, hF_fin, hF_cov⟩ :=
      Metric.totallyBounded_iff.mp (S n).isCompact.totallyBounded (ε / 2) (half_pos hε)
    refine ⟨F, hF_fin, fun v hv ↦ ?_⟩
    obtain ⟨x, hxSn, hvx⟩ := exists_dist_lt_of_hausdorffDist_lt hv hVS_lt hed_ne
    obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF_cov hxSn)
    rw [mem_iUnion₂]
    refine ⟨y, hyF, mem_ball.mpr ?_⟩
    have hxy' : dist x y < ε / 2 := mem_ball.mp hxy
    linarith [dist_triangle v x y]
  have hV_cpt : IsCompact V := isCompact_iff_totallyBounded_isComplete.mpr ⟨hV_tb, hV_cl.isComplete⟩
  let Vnc : NonemptyCompacts B := ⟨⟨V, hV_cpt⟩, hV_ne⟩
  have hlim_nc : Tendsto (fun n ↦ (S n).toNonemptyCompacts) atTop (𝓝 Vnc) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact hlim
  have hV_conv : Convex ℝ V :=
    NonemptyCompacts.isClosed_setOf_convex.mem_of_tendsto hlim_nc
      (Eventually.of_forall fun n ↦ (S n).convex)
  exact ⟨hV_cpt, hV_conv⟩

/-- Under the hypotheses of `isCompact_and_convex_of_tendsto_hausdorffDist`, the sequence
`S : ℕ → ConvexBody B` converges in `ConvexBody B` to the bundled convex body with carrier `V`. -/
theorem tendsto_of_tendsto_hausdorffDist {S : ℕ → ConvexBody B} {V : Set B}
    (hV_ne : V.Nonempty) (hV_cl : IsClosed V) (hV_bdd : Bornology.IsBounded V)
    (hlim : Tendsto (fun n ↦ Metric.hausdorffDist (S n : Set B) V) atTop (𝓝 0)) :
    Tendsto S atTop (𝓝 ⟨V,
      (isCompact_and_convex_of_tendsto_hausdorffDist hV_ne hV_cl hV_bdd hlim).2,
      (isCompact_and_convex_of_tendsto_hausdorffDist hV_ne hV_cl hV_bdd hlim).1,
      hV_ne⟩) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact hlim

end HausdorffLimitCompactness

end ConvexBody

end Papers.«arxiv_2604_09092»

end
