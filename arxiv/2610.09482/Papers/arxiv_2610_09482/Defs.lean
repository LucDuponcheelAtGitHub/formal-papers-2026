module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriel Lacerda, "Typical expansive measures for
infinite-dimensional maps", arXiv:2610.09482 (v1), https://arxiv.org/abs/2610.09482. Original paper
copyright (c) 2026 Gabriel Lacerda, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ProductMeasure

import PaperLib.Topology.Dimension.EuclideanDimension

/-!
# The Hilbert Cube Shift, Oxtoby–Ulam Product Measures, Full Support, and Infinite Dimension

This module sets up the phase space, shift dynamics, canonical product probability measures,
topological support properties, and infinite Lebesgue covering dimension for the Hilbert cube
$\mathbf{Q} = [0, 1]^{\mathbb{Z}}$ (`ℤ → unitInterval`).

Specifically, we formalize:
1. The dyadically weighted compatible metric
   $\rho(\xi, \eta) = \sum_{i \in \mathbb{Z}} |\xi_i - \eta_i| / 2^{|i|}$
   (`Papers.«arxiv-2610.09482».hilbertCubeMetricSpace`), whose induced topology is definitionally
   `Pi.topologicalSpace`, the two-sided shift homeomorphism $\sigma$
   (`Papers.«arxiv-2610.09482».hilbertCubeShift`),
   and the all-zero fixed point $\xi_*$ (`Papers.«arxiv-2610.09482».hilbertCubeZero`).
2. The product Lebesgue measure $\mathfrak{L} = \mathrm{Leb}^{\mathbb{Z}}$
   (`Papers.«arxiv-2610.09482».hilbertCubeLebesgue`), Oxtoby–Ulam good measures $\nu = \mathrm{Leb}
   \circ \varphi$
   on $[0, 1]$ (`Papers.«arxiv-2610.09482».IsGoodIntervalMeasure`), their two-sided product measures
   $\mathfrak{N} = \nu^{\mathbb{Z}}$ (`Papers.«arxiv-2610.09482».hilbertCubeProductMeasure`), and
   shift invariance
   of infinite product measures
   (`Papers.«arxiv-2610.09482».measurePreserving_twoSidedShift_infinitePi`).
3. Positivity on nonempty open sets for arbitrary infinite products of open-positive probability
   measures (`Papers.«arxiv-2610.09482».isOpenPosMeasure_infinitePi`), together with full
   topological support of
   $\mathfrak{L}$ and $\mathfrak{N}$ on $\mathbf{Q}$.
4. Infinite Lebesgue covering dimension $\dim(\mathbf{Q}) = \top$
   (`Papers.«arxiv-2610.09482».not_hasCoveringDimLE_hilbertCube`,
   `Papers.«arxiv-2610.09482».not_hasFiniteCoveringDim_hilbertCube`,
   `Papers.«arxiv-2610.09482».coveringDim_hilbertCube`) via closed embeddings of all
   finite-dimensional unit cubes
   $[0, 1]^{n + 1}$.

## Main declarations

- `Papers.«arxiv-2610.09482».hilbertCubeMetricSpace`,
  `Papers.«arxiv-2610.09482».hilbertCubeMetricSpace_toTopologicalSpace`,
  `Papers.«arxiv-2610.09482».hilbertCube_dist_eq`,
  `Papers.«arxiv-2610.09482».hilbertCube_dist_summable`.
- `Papers.«arxiv-2610.09482».hilbertCubeShift`, `Papers.«arxiv-2610.09482».hilbertCubeZero`,
  `Papers.«arxiv-2610.09482».hilbertCubeShift_zpow_hilbertCubeZero`.
- `Papers.«arxiv-2610.09482».hilbertCubeLebesgue`,
  `Papers.«arxiv-2610.09482».IsGoodIntervalMeasure`,
  `Papers.«arxiv-2610.09482».isGoodIntervalMeasure_iff_forall_measurableSet`,
  `Papers.«arxiv-2610.09482».hilbertCubeProductMeasure`,
  `Papers.«arxiv-2610.09482».measurePreserving_twoSidedShift_infinitePi`,
  `Papers.«arxiv-2610.09482».measurePreserving_hilbertCubeShift_lebesgue`,
  `Papers.«arxiv-2610.09482».IsGoodIntervalMeasure.measurePreserving_hilbertCubeShift_product`.
- `Papers.«arxiv-2610.09482».isOpenPosMeasure_infinitePi`,
  `Papers.«arxiv-2610.09482».instIsOpenPosMeasureVolumeUnitInterval`,
  `Papers.«arxiv-2610.09482».instIsOpenPosMeasureHilbertCubeLebesgue`,
  `Papers.«arxiv-2610.09482».support_hilbertCubeLebesgue`,
  `Papers.«arxiv-2610.09482».IsGoodIntervalMeasure.support_hilbertCubeProductMeasure`.
- `Papers.«arxiv-2610.09482».not_hasCoveringDimLE_hilbertCube`,
  `Papers.«arxiv-2610.09482».not_hasFiniteCoveringDim_hilbertCube`,
  `Papers.«arxiv-2610.09482».coveringDim_hilbertCube`.

## Source correspondence

Corresponds to Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*,
`arXiv:2610.09482v1`:

- Section 1 and Section 2 (`\label{eq:metric_hilbert_cube}`, Section 2.2):
  `Papers.«arxiv-2610.09482».hilbertCubeMetricSpace`,
  `Papers.«arxiv-2610.09482».hilbertCubeMetricSpace_toTopologicalSpace`,
  `Papers.«arxiv-2610.09482».hilbertCube_dist_eq`, `Papers.«arxiv-2610.09482».hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».hilbertCubeZero`,
  `Papers.«arxiv-2610.09482».hilbertCubeShift_zpow_hilbertCubeZero`.
- Section 1 and Section 2 (`\label{theo:shift-map-measure-expansive}` setup):
  `Papers.«arxiv-2610.09482».hilbertCubeLebesgue`,
  `Papers.«arxiv-2610.09482».IsGoodIntervalMeasure`,
  `Papers.«arxiv-2610.09482».isGoodIntervalMeasure_volume`,
  `Papers.«arxiv-2610.09482».IsGoodIntervalMeasure.exists_homeomorph_apply_eq_volume_image`,
  `Papers.«arxiv-2610.09482».isGoodIntervalMeasure_iff_forall_measurableSet`,
  `Papers.«arxiv-2610.09482».hilbertCubeProductMeasure`,
  `Papers.«arxiv-2610.09482».measurePreserving_twoSidedShift_infinitePi`,
  `Papers.«arxiv-2610.09482».measurePreserving_hilbertCubeShift_lebesgue`,
  `Papers.«arxiv-2610.09482».IsGoodIntervalMeasure.measurePreserving_hilbertCubeShift_product`.
- Section 2 (`\label{coro:dense_set_expansive_measures}` full-support proof):
  `Papers.«arxiv-2610.09482».isOpenPosMeasure_infinitePi`,
  `Papers.«arxiv-2610.09482».instIsOpenPosMeasureHilbertCubeLebesgue`,
  `Papers.«arxiv-2610.09482».support_hilbertCubeLebesgue`,
  `Papers.«arxiv-2610.09482».IsGoodIntervalMeasure.support_hilbertCubeProductMeasure`.
- Section 1 (`\label{theo:shift-map-measure-expansive}` infinite-dimensional phase space):
  `Papers.«arxiv-2610.09482».not_hasCoveringDimLE_hilbertCube`,
  `Papers.«arxiv-2610.09482».not_hasFiniteCoveringDim_hilbertCube`,
  `Papers.«arxiv-2610.09482».coveringDim_hilbertCube`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09482

open Dynamics MeasureTheory
open scoped ENNReal Topology unitInterval

/-! ### Hilbert cube metric, shift homeomorphism, and all-zero fixed point -/

section HilbertCubeTopologyAndShift

/-- Dyadically weighted compatible metric space structure on the Hilbert cube
$\mathbf{Q} = [0, 1]^{\mathbb{Z}}$ (`ℤ → unitInterval`), with distance
$\rho(\xi, \eta) = \sum_{i \in \mathbb{Z}} |\xi_i - \eta_i| / 2^{|i|}$ and induced topology
definitionally equal to `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def hilbertCubeMetricSpace : MetricSpace (ℤ → unitInterval) :=
  shiftWeightedMetricSpace unitInterval

/-- Definitional unfolding of `Papers.«arxiv-2610.09482».hilbertCubeMetricSpace`. -/
lemma hilbertCubeMetricSpace_def :
    hilbertCubeMetricSpace = shiftWeightedMetricSpace unitInterval := rfl

/-- The topology induced by `Papers.«arxiv-2610.09482».hilbertCubeMetricSpace` is definitionally
`Pi.topologicalSpace`. -/
theorem hilbertCubeMetricSpace_toTopologicalSpace :
    hilbertCubeMetricSpace.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := rfl

/-- Summability of the dyadically weighted coordinate series
$i \mapsto |\xi_i - \eta_i| / 2^{|i|}$ for any $\xi, \eta \in [0, 1]^{\mathbb{Z}}$. -/
theorem hilbertCube_dist_summable (ξ η : ℤ → unitInterval) :
    Summable (fun i : ℤ ↦ |(ξ i : ℝ) - (η i : ℝ)| / (2 : ℝ) ^ i.natAbs) := by
  simpa only [Subtype.dist_eq, Real.dist_eq] using shiftWeightedDist_summable ξ η

/-- Explicit series formula for the Hilbert cube metric:
$\rho(\xi, \eta) = \sum_{i \in \mathbb{Z}} |\xi_i - \eta_i| / 2^{|i|}$. -/
theorem hilbertCube_dist_eq (ξ η : ℤ → unitInterval) :
    @dist (ℤ → unitInterval) hilbertCubeMetricSpace.toDist ξ η =
      ∑' i : ℤ, |(ξ i : ℝ) - (η i : ℝ)| / (2 : ℝ) ^ i.natAbs := by
  change shiftWeightedDist ξ η = _
  rw [shiftWeightedDist_def]
  refine tsum_congr fun i ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq]

/-- The two-sided shift homeomorphism $\sigma : [0, 1]^{\mathbb{Z}} \simeq_t [0, 1]^{\mathbb{Z}}$
on the Hilbert cube, sending $\xi$ to $i \mapsto \xi_{i + 1}$. -/
def hilbertCubeShift : (ℤ → unitInterval) ≃ₜ (ℤ → unitInterval) :=
  twoSidedShift unitInterval

/-- Definitional unfolding of `Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
lemma hilbertCubeShift_def : hilbertCubeShift = twoSidedShift unitInterval := rfl

@[simp, grind =]
lemma hilbertCubeShift_apply (ξ : ℤ → unitInterval) (i : ℤ) :
    hilbertCubeShift ξ i = ξ (i + 1) := rfl

@[simp, grind =]
lemma hilbertCubeShift_symm_apply (ξ : ℤ → unitInterval) (i : ℤ) :
    hilbertCubeShift.symm ξ i = ξ (i - 1) := rfl

@[simp]
lemma hilbertCubeShift_iterate_apply (n : ℕ) (ξ : ℤ → unitInterval) (i : ℤ) :
    (⇑hilbertCubeShift)^[n] ξ i = ξ (i + n) := by
  rw [hilbertCubeShift_def, twoSidedShift_iterate_apply]

@[simp]
lemma hilbertCubeShift_zpow_apply (k : ℤ) (ξ : ℤ → unitInterval) (i : ℤ) :
    ((hilbertCubeShift ^ k) ξ) i = ξ (i + k) := by
  rw [hilbertCubeShift_def, twoSidedShift_zpow_apply]

/-- The distinguished all-zero point $\xi_* = (\dots, 0; 0, 0, \dots)$ in the Hilbert cube
`ℤ → unitInterval`. -/
def hilbertCubeZero : ℤ → unitInterval := fun _ ↦ 0

/-- Definitional unfolding of `Papers.«arxiv-2610.09482».hilbertCubeZero`. -/
lemma hilbertCubeZero_def : hilbertCubeZero = fun _ : ℤ ↦ (0 : unitInterval) := rfl

@[simp, grind =]
lemma hilbertCubeZero_apply (i : ℤ) : hilbertCubeZero i = 0 := rfl

/-- Real coercion of any coordinate of `Papers.«arxiv-2610.09482».hilbertCubeZero`. -/
lemma coe_hilbertCubeZero_apply (i : ℤ) : (hilbertCubeZero i : ℝ) = 0 := rfl

@[simp]
lemma hilbertCubeShift_hilbertCubeZero : hilbertCubeShift hilbertCubeZero = hilbertCubeZero := by
  ext i
  simp

/-- Every integer power of the shift $\sigma$ fixes the all-zero point $\xi_*$. -/
@[simp]
theorem hilbertCubeShift_zpow_hilbertCubeZero (k : ℤ) :
    (hilbertCubeShift ^ k) hilbertCubeZero = hilbertCubeZero := by
  ext i
  simp

end HilbertCubeTopologyAndShift

/-! ### Open-positivity on `[0, 1]` and infinite product measures -/

section OpenPosInfinitePi

/-- Canonical Lebesgue measure `MeasureTheory.volume` on `unitInterval` assigns strictly positive
measure to every nonempty open subset of `[0, 1]`. -/
scoped instance instIsOpenPosMeasureVolumeUnitInterval :
    (MeasureTheory.volume : MeasureTheory.Measure unitInterval).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  by_cases hx1 : (x : ℝ) < 1
  · let y : unitInterval :=
      ⟨min ((x : ℝ) + r / 2) 1, le_min (by linarith [x.2.1]) zero_le_one, min_le_right _ _⟩
    have hxy : (x : ℝ) < (y : ℝ) := lt_min (by linarith) hx1
    have hsub : Set.Ico x y ⊆ U := fun z hz ↦ hball <| by
      have hxz : (x : ℝ) ≤ (z : ℝ) := hz.1
      have hzy : (z : ℝ) < (y : ℝ) := hz.2
      have hy_le : (y : ℝ) ≤ (x : ℝ) + r / 2 := min_le_left _ _
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxz)]
      linarith
    have hpos : 0 < MeasureTheory.volume (Set.Ico x y) := by
      rw [unitInterval.volume_Ico, ENNReal.ofReal_pos]
      linarith
    exact (hpos.trans_le (measure_mono hsub)).ne'
  · have hx_eq : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
    let y : unitInterval :=
      ⟨max (1 - r / 2) 0, le_max_right _ _, max_le (by linarith) zero_le_one⟩
    have hyx : (y : ℝ) < (x : ℝ) := by
      rw [hx_eq]
      exact max_lt (by linarith) zero_lt_one
    have hsub : Set.Ioc y x ⊆ U := fun z hz ↦ hball <| by
      have hyz : (y : ℝ) < (z : ℝ) := hz.1
      have hzx : (z : ℝ) ≤ (x : ℝ) := hz.2
      have hle_y : 1 - r / 2 ≤ (y : ℝ) := le_max_left _ _
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hzx)]
      linarith
    have hpos : 0 < MeasureTheory.volume (Set.Ioc y x) := by
      rw [unitInterval.volume_Ioc, ENNReal.ofReal_pos]
      linarith
    exact (hpos.trans_le (measure_mono hsub)).ne'

private lemma prod_pi_infinitePi_map_eq {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, MeasureTheory.Measure (α i))
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)] (F : Finset ι) [DecidablePred (· ∈ F)] :
    ((Measure.pi fun i : F ↦ μ i.1).prod
        (Measure.infinitePi fun i : {i // i ∉ F} ↦ μ i.1)).map
      (MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ F)).symm = Measure.infinitePi μ := by
  set e := (MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ F)).symm
  refine Measure.eq_infinitePi μ fun s t ht ↦ ?_
  classical
  rw [e.map_apply]
  have hpi : (s : Set ι).pi t = Set.univ.pi (fun i ↦ if i ∈ s then t i else Set.univ) := by
    ext x
    simp [Set.mem_pi]
  have hpre : e ⁻¹' (s : Set ι).pi t =
      (Set.univ.pi fun i : F ↦ if i.1 ∈ s then t i.1 else Set.univ) ×ˢ
        ((s.subtype (· ∉ F) : Set {i // i ∉ F}).pi fun i ↦ t i.1) := by
    rw [hpi]
    refine (Equiv.preimage_piEquivPiSubtypeProd_symm_pi (· ∈ F)
      (fun i ↦ if i ∈ s then t i else Set.univ)).trans ?_
    congr 1
    ext z
    simp [Set.mem_pi]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.infinitePi_pi _ (fun i _ ↦ ht i.1)]
  have h1 : (∏ i : F, μ i.1 (if i.1 ∈ s then t i.1 else Set.univ)) =
      ∏ i ∈ s with i ∈ F, μ i (t i) := by
    rw [Finset.prod_coe_sort (f := fun i ↦ μ i (if i ∈ s then t i else Set.univ)) F,
      ← Finset.prod_filter_mul_prod_filter_not F (· ∈ s)]
    have hrest : (∏ i ∈ F with i ∉ s, μ i (if i ∈ s then t i else Set.univ)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by rw [ite_eq_right (Finset.mem_filter.mp hi).2, measure_univ]
    have hfilt : F.filter (· ∈ s) = s.filter (· ∈ F) := by ext i; simp [and_comm]
    rw [hrest, mul_one, hfilt]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_left (Finset.mem_filter.mp hi).1]
  have h2 : (∏ i ∈ s.subtype (· ∉ F), μ i.1 (t i.1)) = ∏ i ∈ s with i ∉ F, μ i (t i) :=
    s.prod_subtype_eq_prod_filter (fun i ↦ μ i (t i))
  rw [h1, h2, Finset.prod_filter_mul_prod_filter_not]

/-- Any arbitrary product `MeasureTheory.Measure.infinitePi μ` of probability measures `μ i` that
are positive on nonempty open sets is itself positive on nonempty open sets in the product
topology. -/
theorem isOpenPosMeasure_infinitePi {ι : Type*} {α : ι → Type*}
    [∀ i, TopologicalSpace (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, MeasureTheory.Measure (α i))
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, (μ i).IsOpenPosMeasure] :
    (MeasureTheory.Measure.infinitePi μ).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  classical
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  set e := (MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ F)).symm
  let μ₁ : Measure (∀ i : F, α i.1) := Measure.pi fun i : F ↦ μ i.1
  let μ₂ : Measure (∀ i : {i // i ∉ F}, α i.1) := Measure.infinitePi fun i ↦ μ i.1
  let M : Set (∀ i, α i) := toMeasurable (Measure.infinitePi μ) U
  have hM_meas : MeasurableSet (e ⁻¹' M) :=
    (measurableSet_toMeasurable _ _).preimage e.measurable
  have hmap_M : Measure.infinitePi μ M = (μ₁.prod μ₂) (e ⁻¹' M) := by
    have h := congrArg (fun ν : Measure (∀ i, α i) ↦ ν M) (prod_pi_infinitePi_map_eq μ F).symm
    exact h.trans (e.map_apply M)
  have hU_eq : Measure.infinitePi μ U = ∫⁻ z, μ₁ ((·, z) ⁻¹' (e ⁻¹' M)) ∂μ₂ := by
    rw [← measure_toMeasurable U, hmap_M, Measure.prod_apply_symm hM_meas]
  have hpos : 0 < ∏ i : F, μ i.1 (u i.1) :=
    CanonicallyOrderedAdd.prod_pos.mpr fun i _ ↦
      (hu i.1 i.2).1.measure_pos (μ i.1) ⟨x i.1, (hu i.1 i.2).2⟩
  have hle : (∏ i : F, μ i.1 (u i.1)) ≤ Measure.infinitePi μ U := by
    rw [hU_eq]
    have hconst : (∏ i : F, μ i.1 (u i.1)) = ∫⁻ _, (∏ i : F, μ i.1 (u i.1)) ∂μ₂ := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hconst]
    refine lintegral_mono fun z ↦ ?_
    rw [← Measure.pi_pi]
    refine measure_mono fun y hy ↦ subset_toMeasurable _ _ (hsub fun j hj ↦ ?_)
    have hjF : j ∈ F := Finset.mem_coe.mp hj
    have heval : (e (y, z)) j = y ⟨j, hjF⟩ := by
      change (if h : j ∈ F then y ⟨j, h⟩ else z ⟨j, h⟩) = y ⟨j, hjF⟩
      exact dite_eq_left hjF
    rw [heval]
    exact hy ⟨j, hjF⟩ trivial
  exact (hpos.trans_le hle).ne'

end OpenPosInfinitePi

/-! ### Product Lebesgue measure, Oxtoby–Ulam good measures, shift invariance, and full support -/

section HilbertCubeMeasures

/-- The product Lebesgue probability measure $\mathfrak{L} = \mathrm{Leb}^{\mathbb{Z}}$ on the
Hilbert cube `ℤ → unitInterval`. -/
noncomputable def hilbertCubeLebesgue : MeasureTheory.Measure (ℤ → unitInterval) :=
  MeasureTheory.Measure.infinitePi fun _ : ℤ ↦
    (MeasureTheory.volume : MeasureTheory.Measure unitInterval)

/-- Definitional unfolding of `Papers.«arxiv-2610.09482».hilbertCubeLebesgue`. -/
lemma hilbertCubeLebesgue_def :
    hilbertCubeLebesgue =
      MeasureTheory.Measure.infinitePi fun _ : ℤ ↦
        (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := rfl

/-- The product Lebesgue measure `Papers.«arxiv-2610.09482».hilbertCubeLebesgue` is a probability
measure on
`ℤ → unitInterval`. -/
scoped instance instIsProbabilityMeasureHilbertCubeLebesgue :
    MeasureTheory.IsProbabilityMeasure hilbertCubeLebesgue := by
  rw [hilbertCubeLebesgue_def]
  infer_instance

/-- A Borel measure $\nu$ on $[0, 1]$ (`unitInterval`) is a *good measure* (or Oxtoby–Ulam measure)
if $\nu = \varphi^{-1}_* \mathrm{Leb}$ for some self-homeomorphism
$\varphi : [0, 1] \simeq_t [0, 1]$, equivalently $\nu(A) = \mathrm{Leb}(\varphi(A))$ for all Borel
sets $A \subseteq [0, 1]$. -/
def IsGoodIntervalMeasure (ν : MeasureTheory.Measure unitInterval) : Prop :=
  ∃ φ : unitInterval ≃ₜ unitInterval, ν = MeasureTheory.Measure.map φ.symm MeasureTheory.volume

/-- Definitional unfolding of `Papers.«arxiv-2610.09482».IsGoodIntervalMeasure`. -/
lemma isGoodIntervalMeasure_def (ν : MeasureTheory.Measure unitInterval) :
    IsGoodIntervalMeasure ν =
      ∃ φ : unitInterval ≃ₜ unitInterval,
        ν = MeasureTheory.Measure.map φ.symm MeasureTheory.volume := rfl

@[simp, grind =]
lemma isGoodIntervalMeasure_iff {ν : MeasureTheory.Measure unitInterval} :
    IsGoodIntervalMeasure ν ↔
      ∃ φ : unitInterval ≃ₜ unitInterval,
        ν = MeasureTheory.Measure.map φ.symm MeasureTheory.volume := Iff.rfl

/-- Canonical Lebesgue measure `MeasureTheory.volume` on `unitInterval` is a good measure. -/
theorem isGoodIntervalMeasure_volume : IsGoodIntervalMeasure MeasureTheory.volume :=
  ⟨Homeomorph.refl unitInterval, by simp⟩

/-- Every good measure on `unitInterval` is a probability measure. -/
theorem IsGoodIntervalMeasure.isProbabilityMeasure {ν : MeasureTheory.Measure unitInterval}
    (hν : IsGoodIntervalMeasure ν) : MeasureTheory.IsProbabilityMeasure ν := by
  rcases hν with ⟨φ, rfl⟩
  exact (Measure.isProbabilityMeasure_map_iff
    φ.symm.continuous.measurable.aemeasurable).mpr inferInstance

/-- Every good measure on `unitInterval` assigns strictly positive measure to nonempty open sets. -/
theorem IsGoodIntervalMeasure.isOpenPosMeasure {ν : MeasureTheory.Measure unitInterval}
    (hν : IsGoodIntervalMeasure ν) : ν.IsOpenPosMeasure := by
  rcases hν with ⟨φ, rfl⟩
  exact φ.symm.continuous.isOpenPosMeasure_map φ.symm.surjective

/-- Every good measure $\nu$ on `unitInterval` satisfies $\nu(A) = \mathrm{Leb}(\varphi(A))$ for
some self-homeomorphism $\varphi : [0, 1] \simeq_t [0, 1]$ and all subsets $A \subseteq [0, 1]$. -/
theorem IsGoodIntervalMeasure.exists_homeomorph_apply_eq_volume_image
    {ν : MeasureTheory.Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    ∃ φ : unitInterval ≃ₜ unitInterval,
      ∀ A : Set unitInterval, ν A = MeasureTheory.volume (⇑φ '' A) := by
  rcases hν with ⟨φ, rfl⟩
  refine ⟨φ, fun A ↦ ?_⟩
  have hmap :
      Measure.map (⇑φ.symm) MeasureTheory.volume A = MeasureTheory.volume (⇑φ.symm ⁻¹' A) :=
    φ.symm.toMeasurableEquiv.map_apply A
  rw [hmap, φ.image_eq_preimage_symm]

/-- Borel-set characterization of good (Oxtoby–Ulam) measures on `unitInterval`: $\nu$ is a good
measure if and only if there exists $\varphi : [0, 1] \simeq_t [0, 1]$ such that
$\nu(A) = \mathrm{Leb}(\varphi(A))$ for every measurable set $A \subseteq [0, 1]$. -/
theorem isGoodIntervalMeasure_iff_forall_measurableSet {ν : MeasureTheory.Measure unitInterval} :
    IsGoodIntervalMeasure ν ↔
      ∃ φ : unitInterval ≃ₜ unitInterval,
        ∀ A : Set unitInterval, MeasurableSet A → ν A = MeasureTheory.volume (⇑φ '' A) := by
  refine ⟨fun hν ↦ ?_, fun ⟨φ, hφ⟩ ↦ ⟨φ, Measure.ext fun A hA ↦ ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := hν.exists_homeomorph_apply_eq_volume_image
    exact ⟨φ, fun A _ ↦ hφ A⟩
  · rw [hφ A hA, Measure.map_apply φ.symm.continuous.measurable hA, φ.image_eq_preimage_symm]

/-- The two-sided infinite product measure $\mathfrak{N} = \nu^{\mathbb{Z}}$ on the Hilbert cube
`ℤ → unitInterval` induced by a measure $\nu$ on `[0, 1]`. -/
noncomputable def hilbertCubeProductMeasure (ν : MeasureTheory.Measure unitInterval) :
    MeasureTheory.Measure (ℤ → unitInterval) :=
  MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν

/-- Definitional unfolding of `Papers.«arxiv-2610.09482».hilbertCubeProductMeasure`. -/
lemma hilbertCubeProductMeasure_def (ν : MeasureTheory.Measure unitInterval) :
    hilbertCubeProductMeasure ν = MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν := rfl

@[simp]
theorem hilbertCubeProductMeasure_volume :
    hilbertCubeProductMeasure MeasureTheory.volume = hilbertCubeLebesgue := rfl

/-- For any good measure $\nu$ on `unitInterval`, the induced product measure
`Papers.«arxiv-2610.09482».hilbertCubeProductMeasure ν` is a probability measure on `ℤ →
unitInterval`. -/
theorem IsGoodIntervalMeasure.isProbabilityMeasure_hilbertCubeProductMeasure
    {ν : MeasureTheory.Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    MeasureTheory.IsProbabilityMeasure (hilbertCubeProductMeasure ν) := by
  have : MeasureTheory.IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [hilbertCubeProductMeasure_def]
  infer_instance

/-- Over any topological measurable space $\alpha$ equipped with a probability measure $\nu$, the
two-sided shift `Dynamics.twoSidedShift α` preserves the infinite product measure
`MeasureTheory.Measure.infinitePi (fun _ : ℤ ↦ ν)`. -/
theorem measurePreserving_twoSidedShift_infinitePi {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (ν : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure ν] :
    MeasureTheory.MeasurePreserving (twoSidedShift α)
      (MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν)
      (MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν) where
  measurable := Measurable.of_eval fun k ↦ by
    simpa only [twoSidedShift_apply] using measurable_pi_apply (k + 1)
  map_eq := by
    have heq : (⇑(twoSidedShift α) : (ℤ → α) → (ℤ → α)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ α) (Equiv.addRight (1 : ℤ)).symm) := by
      ext x k
      rw [twoSidedShift_apply, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      rfl
    rw [heq]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ ↦ ν) (Equiv.addRight (1 : ℤ)).symm

/-- The Hilbert cube shift $\sigma$ preserves the product Lebesgue measure $\mathfrak{L}$. -/
theorem measurePreserving_hilbertCubeShift_lebesgue :
    MeasureTheory.MeasurePreserving hilbertCubeShift hilbertCubeLebesgue hilbertCubeLebesgue := by
  rw [hilbertCubeShift_def, hilbertCubeLebesgue_def]
  exact measurePreserving_twoSidedShift_infinitePi MeasureTheory.volume

/-- For any good measure $\nu$ on `unitInterval`, the Hilbert cube shift $\sigma$ preserves the
product measure $\mathfrak{N} = \nu^{\mathbb{Z}}$. -/
theorem IsGoodIntervalMeasure.measurePreserving_hilbertCubeShift_product
    {ν : MeasureTheory.Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    MeasureTheory.MeasurePreserving hilbertCubeShift
      (hilbertCubeProductMeasure ν) (hilbertCubeProductMeasure ν) := by
  have : MeasureTheory.IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [hilbertCubeShift_def, hilbertCubeProductMeasure_def]
  exact measurePreserving_twoSidedShift_infinitePi ν

/-- The product Lebesgue measure $\mathfrak{L}$ assigns strictly positive measure to every nonempty
open subset of the Hilbert cube `ℤ → unitInterval`. -/
scoped instance instIsOpenPosMeasureHilbertCubeLebesgue : hilbertCubeLebesgue.IsOpenPosMeasure := by
  rw [hilbertCubeLebesgue_def]
  exact isOpenPosMeasure_infinitePi _

/-- The product Lebesgue measure $\mathfrak{L}$ has full topological support on the Hilbert cube
`ℤ → unitInterval`. -/
theorem support_hilbertCubeLebesgue : hilbertCubeLebesgue.support = Set.univ :=
  Measure.support_eq_univ

/-- For any good measure $\nu$ on `unitInterval`, the product measure
$\mathfrak{N} = \nu^{\mathbb{Z}}$ assigns strictly positive measure to every nonempty open subset of
`ℤ → unitInterval`. -/
theorem IsGoodIntervalMeasure.isOpenPosMeasure_hilbertCubeProductMeasure
    {ν : MeasureTheory.Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    (hilbertCubeProductMeasure ν).IsOpenPosMeasure := by
  have : MeasureTheory.IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  rw [hilbertCubeProductMeasure_def]
  exact isOpenPosMeasure_infinitePi _

/-- For any good measure $\nu$ on `unitInterval`, the product measure
$\mathfrak{N} = \nu^{\mathbb{Z}}$ has full topological support on the Hilbert cube
`ℤ → unitInterval`. -/
theorem IsGoodIntervalMeasure.support_hilbertCubeProductMeasure
    {ν : MeasureTheory.Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    (hilbertCubeProductMeasure ν).support = Set.univ := by
  have : (hilbertCubeProductMeasure ν).IsOpenPosMeasure :=
    hν.isOpenPosMeasure_hilbertCubeProductMeasure
  exact Measure.support_eq_univ

end HilbertCubeMeasures

/-! ### Infinite Lebesgue covering dimension of the Hilbert cube -/

section HilbertCubeDimension

private def unitCubeToHilbertCube (k : ℕ) (x : Set.Icc (0 : Fin k → ℝ) 1) (i : ℤ) :
    unitInterval :=
  if 0 ≤ i then
    if hk : i.toNat < k then
      ⟨x.1 ⟨i.toNat, hk⟩, x.2.1 ⟨i.toNat, hk⟩, x.2.2 ⟨i.toNat, hk⟩⟩
    else 0
  else 0

private lemma continuous_unitCubeToHilbertCube (k : ℕ) :
    Continuous (unitCubeToHilbertCube k) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h0 : 0 ≤ i
  · by_cases hk : i.toNat < k
    · have heq : (fun x : Set.Icc (0 : Fin k → ℝ) 1 ↦ unitCubeToHilbertCube k x i) =
          fun x ↦ ⟨x.1 ⟨i.toNat, hk⟩, x.2.1 ⟨i.toNat, hk⟩, x.2.2 ⟨i.toNat, hk⟩⟩ := by
        funext x
        simp [unitCubeToHilbertCube, h0, hk]
      rw [heq]
      exact ((continuous_apply (⟨i.toNat, hk⟩ : Fin k)).comp continuous_subtype_val).subtype_mk _
    · have heq : (fun x : Set.Icc (0 : Fin k → ℝ) 1 ↦ unitCubeToHilbertCube k x i) =
          fun _ ↦ (0 : unitInterval) := by
        funext x
        simp [unitCubeToHilbertCube, h0, hk]
      rw [heq]
      exact continuous_const
  · have heq : (fun x : Set.Icc (0 : Fin k → ℝ) 1 ↦ unitCubeToHilbertCube k x i) =
        fun _ ↦ (0 : unitInterval) := by
      funext x
      simp [unitCubeToHilbertCube, h0]
    rw [heq]
    exact continuous_const

private lemma injective_unitCubeToHilbertCube (k : ℕ) :
    Function.Injective (unitCubeToHilbertCube k) := by
  intro x y hxy
  refine Subtype.ext (funext fun j ↦ ?_)
  have hj := congrArg (Subtype.val : unitInterval → ℝ) (congrFun hxy (j.1 : ℤ))
  have h0 : (0 : ℤ) ≤ (j.1 : ℤ) := Nat.cast_nonneg j.1
  have htoNat : (j.1 : ℤ).toNat = j.1 := Int.toNat_natCast j.1
  have hk : (j.1 : ℤ).toNat < k := by rw [htoNat]; exact j.2
  simp only [unitCubeToHilbertCube, ite_eq_left h0, dite_eq_left hk] at hj
  have hfin : (⟨(j.1 : ℤ).toNat, hk⟩ : Fin k) = j := Fin.ext htoNat
  rwa [hfin] at hj

/-- For every $n \in \mathbb{N}$, the Hilbert cube `ℤ → unitInterval` does not have Lebesgue
covering dimension at most $n$. -/
theorem not_hasCoveringDimLE_hilbertCube (n : ℕ) : ¬ HasCoveringDimLE (ℤ → unitInterval) n := by
  intro hdim
  have : CompactSpace (Set.Icc (0 : Fin (n + 1) → ℝ) 1) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hcube : HasCoveringDimLT (Set.Icc (0 : Fin (n + 1) → ℝ) 1) (n + 1) :=
    ((continuous_unitCubeToHilbertCube (n + 1)).isClosedEmbedding
      (injective_unitCubeToHilbertCube (n + 1))).hasCoveringDimLT hdim
  exact not_hasCoveringDimLT_unitCube_pi (n + 1) hcube

/-- The Hilbert cube `ℤ → unitInterval` does not have finite Lebesgue covering dimension. -/
theorem not_hasFiniteCoveringDim_hilbertCube : ¬ HasFiniteCoveringDim (ℤ → unitInterval) :=
  fun ⟨n, hn⟩ ↦ not_hasCoveringDimLE_hilbertCube n hn

/-- The Lebesgue covering dimension of the Hilbert cube `ℤ → unitInterval` is $\top$. -/
theorem coveringDim_hilbertCube : coveringDim (ℤ → unitInterval) = ⊤ :=
  coveringDim_eq_top_iff.mpr not_hasFiniteCoveringDim_hilbertCube

end HilbertCubeDimension

end Papers.arxiv_2610_09482
