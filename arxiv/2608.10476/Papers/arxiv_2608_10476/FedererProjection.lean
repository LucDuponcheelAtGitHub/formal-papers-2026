module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.FedererProjection
public import Papers.arxiv_2608_10476.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Federer's Projection Theorem and the $d$-Lines Corollary

This module specializes the general Federer projection theorem and bi-Lipschitz patch
decomposition from `PaperLib.MeasureTheory.Geometric.FedererProjection` to `Euc d` and deduces
the `$d$-lines` corollary (`arXiv:2608.10476v1`).

## Main declarations

- `orthoCoordProj`, `projMultiplicity`: orthogonal coordinate projections relative to an
  orthonormal basis and their projected multiplicity integrals.
- `aemeasurable_fiber_orthoCoordProj_basisFun`: `μH[1]`-a.e. measurability of the fiber counting
  function for Borel `1`-rectifiable sets.
- `federerProjection`, `federerProjection_toReal`, `exists_pos_measure_proj_of_rectifiable`,
  `hasGoodWitnessProperty_orthoCoordProj`: Federer's projection inequality and good-witness
  consequences.
- `starProjection_span_unit`, `hausdorffMeasure_inner_smul_unit`,
  `hausdorffMeasure_starProjection_span_unit`, `federer_d_linearForms`, `federer_d_lines`: the
  `$d$-lines` corollary for linearly independent lines and linear functionals.

## Source correspondence

- `main.tex:103–122` (`thm:federerprojection-intro`): `orthoCoordProj`, `projMultiplicity`,
  `federerProjection`, `federerProjection_toReal`, `exists_pos_measure_proj_of_rectifiable`,
  `hasGoodWitnessProperty_orthoCoordProj`.
- `main.tex:276–284` (`subsec:backgroundrelatedwork-intro`): `starProjection_span_unit`,
  `hausdorffMeasure_inner_smul_unit`, `hausdorffMeasure_starProjection_span_unit`,
  `federer_d_linearForms`, `federer_d_lines`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_10476

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Orthogonal coordinate projections and projected multiplicity -/

/-- Orthogonal coordinate projection `π_j(x) = x_j` relative to an orthonormal basis `b` of
`Euc d`, specialized from `MeasureTheory.basisCoordProj`. -/
@[expose] noncomputable def orthoCoordProj {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    (j : Fin d) (x : Euc d) : ℝ :=
  MeasureTheory.basisCoordProj b j x

theorem orthoCoordProj_def {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    (j : Fin d) :
    orthoCoordProj b j = fun x => MeasureTheory.basisCoordProj b j x :=
  rfl

theorem orthoCoordProj_eq_basisCoordProj {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    (j : Fin d) :
    orthoCoordProj b j = MeasureTheory.basisCoordProj b j :=
  rfl

@[simp, grind =]
theorem orthoCoordProj_apply {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    (j : Fin d) (x : Euc d) :
    orthoCoordProj b j x = b.repr x j :=
  (b.repr_apply_apply x j).symm

/-- Coordinate projection along `b` expressed via inner product with `b j`. -/
theorem orthoCoordProj_eq_inner {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    (j : Fin d) (x : Euc d) :
    orthoCoordProj b j x = ⟪b j, x⟫ :=
  rfl

/-- For the standard orthonormal basis, `orthoCoordProj` is the `j`-th coordinate `x j`. -/
theorem orthoCoordProj_basisFun {d : ℕ} (j : Fin d) (x : Euc d) :
    orthoCoordProj (EuclideanSpace.basisFun (Fin d) ℝ) j x = x j :=
  EuclideanSpace.basisFun_inner (Fin d) ℝ x j

/-- Every orthogonal coordinate projection is `1`-Lipschitz. -/
theorem lipschitzWith_orthoCoordProj {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    (j : Fin d) :
    LipschitzWith 1 (orthoCoordProj b j) :=
  MeasureTheory.lipschitzWith_basisCoordProj b j

/-- The projected multiplicity integral `a_j = ∫_{π_j(E)} H^0(π_j⁻¹(y) ∩ E) dH^1(y)` for
`orthoCoordProj b j`. -/
@[expose] noncomputable def projMultiplicity {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    (E : Set (Euc d)) (j : Fin d) : ℝ≥0∞ :=
  ∫⁻ y in orthoCoordProj b j '' E, μH[0] (orthoCoordProj b j ⁻¹' {y} ∩ E) ∂μH[1]

theorem projMultiplicity_def {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    (E : Set (Euc d)) (j : Fin d) :
    projMultiplicity b E j =
      ∫⁻ y in orthoCoordProj b j '' E, μH[0] (orthoCoordProj b j ⁻¹' {y} ∩ E) ∂μH[1] :=
  rfl

/-- Unconstrained integral form of `projMultiplicity`, via
`MeasureTheory.setLIntegral_image_fiberMultiplicity_eq`. -/
theorem projMultiplicity_eq_lintegral {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    (E : Set (Euc d)) (j : Fin d) :
    projMultiplicity b E j = ∫⁻ y, μH[0] (orthoCoordProj b j ⁻¹' {y} ∩ E) ∂μH[1] :=
  (MeasureTheory.setLIntegral_image_fiberMultiplicity_eq (orthoCoordProj b j) E).trans
    (MeasureTheory.fiberMultiplicityIntegral_def (orthoCoordProj b j) E)

/-! ### Fiber measurability and Federer's Projection Theorem -/

/-- For any Borel `1`-rectifiable set `E ⊆ Euc d`, the fiber cardinality function
`y ↦ μH[0] (orthoCoordProj (EuclideanSpace.basisFun (Fin d) ℝ) j ⁻¹' {y} ∩ E)` is
`μH[1]`-a.e. measurable on `ℝ`. -/
theorem aemeasurable_fiber_orthoCoordProj_basisFun {d : ℕ} {E : Set (Euc d)}
    (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E) (j : Fin d) :
    AEMeasurable
      (fun y => μH[0] (orthoCoordProj (EuclideanSpace.basisFun (Fin d) ℝ) j ⁻¹' {y} ∩ E))
      μH[1] := by
  obtain ⟨T, γ, B, K, hTm, hTdisj, hTE, hγLip, hBm, hBinj, hBim, hTnull⟩ :=
    MeasureTheory.exists_borel_bilipschitz_patch_partition hEm hEr
  let π := MeasureTheory.basisCoordProj (EuclideanSpace.basisFun (Fin d) ℝ) j
  let R := E \ ⋃ n, T n
  have hRm : MeasurableSet R := hEm.diff (MeasurableSet.iUnion hTm)
  have hUnion : E = (⋃ n, T n) ∪ R := (union_sdiff_cancel (iUnion_subset hTE)).symm
  have hRnull_ae : ∀ᵐ y ∂μH[1], μH[0] (π ⁻¹' {y} ∩ R) = 0 := by
    have hRnull1 : μHE[Module.finrank ℝ ℝ + 0] R = 0 := by
      simpa only [Module.finrank_self, add_zero,
        Measure.euclideanHausdorffMeasure_one] using hTnull
    have hae := (MeasureTheory.lipschitzWith_basisCoordProj (EuclideanSpace.basisFun (Fin d) ℝ) j)
      |>.lipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero (volume : Measure ℝ)
        hRnull1
    rw [← hausdorffMeasure_real] at hae
    filter_upwards [hae] with y hy
    rw [Measure.euclideanHausdorffMeasure_eq_zero_iff, Nat.cast_zero] at hy
    rwa [inter_comm]
  have hFiberAE :
      (fun y => μH[0] (orthoCoordProj (EuclideanSpace.basisFun (Fin d) ℝ) j ⁻¹' {y} ∩ E))
        =ᵐ[μH[1]] fun y => ∑' n, μH[0] (π ⁻¹' {y} ∩ T n) := by
    filter_upwards [hRnull_ae] with y hy
    have hPreMeas : MeasurableSet (π ⁻¹' {y}) :=
      (measurableSet_singleton y).preimage π.continuous.measurable
    have hEq : π ⁻¹' {y} ∩ E = (⋃ n, π ⁻¹' {y} ∩ T n) ∪ (π ⁻¹' {y} ∩ R) := by
      rw [hUnion, inter_union_distrib_left, inter_iUnion]
    have hDisjT : Pairwise fun m n => Disjoint (π ⁻¹' {y} ∩ T m) (π ⁻¹' {y} ∩ T n) :=
      fun m n hmn => (hTdisj hmn).mono inter_subset_right inter_subset_right
    have hDisjR : Disjoint (⋃ n, π ⁻¹' {y} ∩ T n) (π ⁻¹' {y} ∩ R) := by
      rw [← inter_iUnion]
      exact disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right
    change μH[0] (π ⁻¹' {y} ∩ E) = ∑' n, μH[0] (π ⁻¹' {y} ∩ T n)
    rw [hEq, measure_union hDisjR (hPreMeas.inter hRm),
      measure_iUnion hDisjT fun n => hPreMeas.inter (hTm n), hy, add_zero]
  refine AEMeasurable.congr (AEMeasurable.tsum fun n => ?_) hFiberAE.symm
  have hbase :=
    ((MeasureTheory.lipschitzWith_basisCoordProj (EuclideanSpace.basisFun (Fin d) ℝ) j).comp
      (hγLip n)).aemeasurable_tsum_fiber (hBm n).nullMeasurableSet
      (g := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
  rw [Module.finrank_self, Measure.euclideanHausdorffMeasure_one] at hbase
  refine hbase.congr (Eventually.of_forall fun y => ?_)
  dsimp only
  have hMeas : MeasurableSet (π ⁻¹' {y} ∩ T n) :=
    ((measurableSet_singleton y).preimage π.continuous.measurable).inter (hTm n)
  have hIm : γ n '' (B n ∩ (π ∘ γ n) ⁻¹' {y}) = π ⁻¹' {y} ∩ T n := by
    rw [preimage_comp, image_inter_preimage, hBim n, inter_comm]
  rw [ENNReal.tsum_set_one, ← ((hBinj n).mono inter_subset_left).encard_image, hIm,
    ← Measure.count_apply hMeas, ← TauCeti.hausdorffMeasure_zero_eq_count]

/-- **Federer's Projection Theorem** (`thm:federerprojection-intro`): for any orthonormal basis `b`
of `Euc d` and any Borel `1`-rectifiable set `E ⊆ Euc d`, letting `a j := projMultiplicity b E j`,
one has `(∑ j, a j ^ 2) ^ (1 / 2) ≤ μH[1] E ≤ ∑ j, a j`. Delegated to
`MeasureTheory.federer_projection_inequality`. -/
theorem federerProjection {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    {E : Set (Euc d)} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E) :
    (∑ j : Fin d, projMultiplicity b E j ^ 2) ^ (1 / 2 : ℝ) ≤ μH[1] E ∧
      μH[1] E ≤ ∑ j : Fin d, projMultiplicity b E j :=
  MeasureTheory.federer_projection_inequality b hEm hEr

/-- Real-valued form of Federer's Projection Theorem when `μH[1] E < ⊤`:
`√(∑ j, (a j).toReal ^ 2) ≤ (μH[1] E).toReal ≤ ∑ j, (a j).toReal`. Delegated to
`MeasureTheory.toReal_federer_projection_inequality`. -/
theorem federerProjection_toReal {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Euc d))
    {E : Set (Euc d)} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hEtop : μH[1] E < ⊤) :
    Real.sqrt (∑ j : Fin d, (projMultiplicity b E j).toReal ^ 2) ≤ (μH[1] E).toReal ∧
      (μH[1] E).toReal ≤ ∑ j : Fin d, (projMultiplicity b E j).toReal :=
  MeasureTheory.toReal_federer_projection_inequality b hEm hEr hEtop

/-- Every Borel `1`-rectifiable set `E ⊆ Euc d` with `0 < μH[1] E` (possibly infinite) has at
least one coordinate projection of positive `1`-dimensional Hausdorff measure relative to any
orthonormal basis `b`. -/
theorem exists_pos_measure_proj_of_rectifiable {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Euc d)) {E : Set (Euc d)} (hEm : MeasurableSet E)
    (hEr : TauCeti.CountablyRectifiable 1 E) (hEpos : 0 < μH[1] E) :
    ∃ j : Fin d, 0 < μH[1] (orthoCoordProj b j '' E) := by
  by_contra h
  push Not at h
  have hzero (j : Fin d) : projMultiplicity b E j = 0 := by
    rw [projMultiplicity_def]
    exact setLIntegral_measure_zero _ _ (nonpos_iff_eq_zero.mp (h j))
  have hle := (federerProjection b hEm hEr).2
  simp only [hzero, Finset.sum_const_zero] at hle
  exact hEpos.not_ge hle

/-- The coordinate projections associated with any orthonormal basis of `Euc d` have the good
witness property for rectifiable `1`-sets. -/
theorem hasGoodWitnessProperty_orthoCoordProj {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Euc d)) :
    HasGoodWitnessProperty (orthoCoordProj b) := fun _ hE =>
  exists_pos_measure_proj_of_rectifiable b hE.1 hE.2.1 hE.2.2.1

/-! ### The $d$-lines corollary of Federer's theorem -/

/-- Orthogonal projection onto the line `ℝ ∙ v` spanned by a unit vector `v` is `x ↦ ⟪x, v⟫ • v`.
-/
theorem starProjection_span_unit {d : ℕ} {v : Euc d} (hv : ‖v‖ = 1) (x : Euc d) :
    (Submodule.span ℝ {v}).starProjection x = ⟪x, v⟫ • v := by
  simp [Submodule.starProjection_singleton, hv, real_inner_comm]

/-- For a unit vector `v`, the `1`-dimensional Hausdorff measure of `(fun x => ⟪x, v⟫ • v) '' E`
equals that of `(fun x => ⟪x, v⟫) '' E`. -/
theorem hausdorffMeasure_inner_smul_unit {d : ℕ} {v : Euc d} (hv : ‖v‖ = 1)
    (E : Set (Euc d)) :
    μH[1] ((fun x : Euc d => ⟪x, v⟫ • v) '' E) = μH[1] ((fun x : Euc d => ⟪x, v⟫) '' E) := by
  have himg : (fun x : Euc d => ⟪x, v⟫ • v) '' E =
      (fun r : ℝ => r • v) '' ((fun x : Euc d => ⟪x, v⟫) '' E) := by
    rw [Set.image_image]
  rw [himg, hausdorffMeasure_smul_right_image]
  have hnn : ‖v‖₊ = 1 := by ext; exact hv
  rw [hnn, one_smul]

/-- For a unit vector `v`, the `1`-dimensional Hausdorff measure of the orthogonal projection of `E`
onto the line `ℝ ∙ v` equals that of `(fun x => ⟪x, v⟫) '' E`. -/
theorem hausdorffMeasure_starProjection_span_unit {d : ℕ} {v : Euc d} (hv : ‖v‖ = 1)
    (E : Set (Euc d)) :
    μH[1] ((Submodule.span ℝ {v}).starProjection '' E) =
      μH[1] ((fun x : Euc d => ⟪x, v⟫) '' E) := by
  have hfun : (Submodule.span ℝ {v}).starProjection '' E =
      (fun x : Euc d => ⟪x, v⟫ • v) '' E := by
    refine Set.image_congr fun x _ => ?_
    exact starProjection_span_unit hv x
  rw [hfun, hausdorffMeasure_inner_smul_unit hv E]

/-- Linear-forms form of the `$d$-lines` corollary of Federer's theorem: for any linearly
independent family `e : Fin d → Euc d` and Borel `1`-rectifiable set `E ⊆ Euc d` with
`0 < μH[1] E`, at least one linear functional `x ↦ ⟪x, e j⟫` maps `E` to a set of positive
`1`-dimensional Hausdorff measure. Delegated to
`MeasureTheory.exists_continuousLinearMap_image_hausdorffMeasure_one_pos`. -/
theorem federer_d_linearForms {d : ℕ} {e : Fin d → Euc d} (he : LinearIndependent ℝ e)
    {E : Set (Euc d)} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hEpos : 0 < μH[1] E) :
    ∃ j : Fin d, 0 < μH[1] ((fun x : Euc d => ⟪x, e j⟫) '' E) := by
  let B := basisOfLinearIndependentOfCardEqFinrank' e he (by simp)
  have hL : ∀ x : Euc d, (∀ j : Fin d, innerSL ℝ (e j) x = 0) → x = 0 := by
    intro x hx
    have hxrep : ∑ j : Fin d, B.repr x j • e j = x := by
      simpa [B] using B.sum_repr x
    have hsq : ‖x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [← hxrep]
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [inner_smul_right, real_inner_comm, show ⟪e j, x⟫ = 0 from hx j, mul_zero]
    simpa [norm_eq_zero] using hsq
  obtain ⟨j, hj⟩ :=
    MeasureTheory.exists_continuousLinearMap_image_hausdorffMeasure_one_pos
      hEm hEr hEpos (fun j => innerSL ℝ (e j)) hL
  refine ⟨j, ?_⟩
  have him : ((fun x : Euc d => ⟪x, e j⟫) '' E) = (innerSL ℝ (e j)) '' E :=
    Set.image_congr fun x _ => real_inner_comm (e j) x
  rwa [him]

/-- **The `$d$-lines` corollary of Federer's theorem** (`main.tex:276–284`): given unit vectors
`e : Fin d → Euc d` that are linearly independent and a Borel `1`-rectifiable set `E ⊆ Euc d`
with `0 < μH[1] E`, at least one orthogonal projection `(Submodule.span ℝ {e j}).starProjection`
maps `E` to a set of positive `1`-dimensional Hausdorff measure. -/
theorem federer_d_lines {d : ℕ} {e : Fin d → Euc d} (he_norm : ∀ j, ‖e j‖ = 1)
    (he_ind : LinearIndependent ℝ e) {E : Set (Euc d)} (hEm : MeasurableSet E)
    (hEr : TauCeti.CountablyRectifiable 1 E) (hEpos : 0 < μH[1] E) :
    ∃ j : Fin d, 0 < μH[1] ((Submodule.span ℝ {e j}).starProjection '' E) := by
  obtain ⟨j, hj⟩ := federer_d_linearForms he_ind hEm hEr hEpos
  exact ⟨j, (hausdorffMeasure_starProjection_span_unit (he_norm j) E).symm ▸ hj⟩

end Papers.arxiv_2608_10476
