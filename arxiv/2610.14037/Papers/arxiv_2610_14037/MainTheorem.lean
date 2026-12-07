module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Sharp Antipode-Neighbor
   Bounds in Every Dimension", arXiv:2610.14037v1, https://arxiv.org/abs/2610.14037v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14037.CommonDirections
public import Papers.arxiv_2610_14037.Sharpness

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
import PaperLib.Geometry.Sphere.Cap
import PaperLib.Geometry.Sphere.Girard
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2610_14037.FenchelYoung
import Papers.arxiv_2610_14037.SupportingCaps
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Sharp Antipode-Neighbor Bounds in Every Dimension

Formalization of the main weighted measure bound (`thm:weighted`), the discrete finite-point
corollary (`cor:main`), and their proofs from Section 1 and Section 5 of Samuel Korsky,
"Sharp Antipode-Neighbor Bounds in Every Dimension" (`arXiv:2610.14037`), in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2610.14037».weighted_antipode_neighbor_bound`: for every `d ≥ 1`, there exists
  `c > 0` depending only on `d` such that every compactly supported finite Borel measure `μ` on
  `EuclideanSpace ℝ (Fin d)` with `diam μ.support ≤ 1` and every `0 < ε < 1` satisfy
  `c * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε ≤ neighborMeasure μ ε`.
* `Papers.«arxiv-2610.14037».sharp_antipode_neighbor_bound`: for every `d ≥ 1`, there exists
  `c > 0` depending only on `d` such that every finite subset `P` of `EuclideanSpace ℝ (Fin d)`
  with `diam P ≤ 1` and every `0 < ε < 1` satisfy
  `c * ε ^ (((d : ℝ) - 1) / 2) * (antipodeCount P ε : ℝ) ≤ (neighborCount P ε : ℝ)`.
* `Papers.«arxiv-2610.14037».mainTheorem_witnesses`: concrete non-vacuity sanity witnesses
  instantiating `weighted_antipode_neighbor_bound` on `sharpSphereMeasure 2` (`d = 2`,
  `ε = 1 / 20`) and `sharp_antipode_neighbor_bound` on `sharpOneDimFinset` (`d = 1`, `ε = 1 / 4`)
  and the 4-point planar diamond `{(-1 / 2, 0), (1 / 2, 0), (0, -1 / 2), (0, 1 / 2)}` (`d = 2`,
  `ε = 1 / 4`).

## Source correspondence

* `Antipodes_3.tex`:
  - Section 1, `\label{thm:weighted}` and `\label{eq:weighted-main-bound}`:
    `weighted_antipode_neighbor_bound`.
  - Section 1, `\label{cor:main}` and `\label{eq:main-bound}`:
    `sharp_antipode_neighbor_bound`.
  - Section 5, proof of `\label{thm:weighted}` (`\label{eq:diameter-range}`,
    `\label{eq:neighbor-cell-bound}`, `\label{eq:convex-hull-diameter}`,
    `\label{eq:antipode-cell-bound}`, `\label{eq:entrywise-incidence}`) and proof of
    `\label{cor:main}`: `weighted_antipode_neighbor_bound`, `sharp_antipode_neighbor_bound`.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2610_14037

/-! ### Higher-Dimensional Small-Scale Weighted Bound (`2 ≤ d`, `0 < ε < 1 / 10`) -/

section HighDimSmallEps

private lemma weighted_antipode_neighbor_high_dim_small_eps {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ),
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
        IsCompact μ.support →
        Metric.diam μ.support ≤ 1 →
        ∀ {ε : ℝ}, 0 < ε → ε < 1 / 10 →
          c * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε ≤
            neighborMeasure μ ε := by
  let E := EuclideanSpace ℝ (Fin d)
  let σSphere : Measure (Metric.sphere (0 : E) 1) :=
    (MeasureTheory.volume : Measure E).toSphere
  have hσ_univ : σSphere Set.univ = ENNReal.ofReal (TauCeti.roundSphereVolume (d - 1)) := by
    have hd_cast : (((d - 1 : ℕ) : ℝ) + 1) = (d : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
      TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (d - 1), hd_cast]
  have hσ_finite : IsFiniteMeasure σSphere :=
    ⟨by rw [hσ_univ]; exact ENNReal.ofReal_lt_top⟩
  let V_d : ℝ := (σSphere Set.univ).toReal
  have hVd_eq : V_d = TauCeti.roundSphereVolume (d - 1) := by
    dsimp only [V_d]
    rw [hσ_univ, ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (d - 1)).le]
  have hVd_pos : 0 < V_d := hVd_eq ▸ TauCeti.roundSphereVolume_pos (d - 1)
  obtain ⟨C_cap, hC_cap, hcap_l2⟩ := supporting_cap_l2_bound_sq hd
  obtain ⟨b₁, hb₁, _, _, hgeo⟩ :=
    MeasureTheory.uniformSphereMeasure_real_closedSphericalCap_bounds hd
  let c_small : ℝ := (V_d * b₁) / (C_cap ^ 2 * (1 + 20 * Real.sqrt (d : ℝ)) ^ d)
  have hc_small_pos : 0 < c_small := by positivity
  refine ⟨c_small, hc_small_pos, ?_⟩
  intro μ _ hsupp_cpt hdiam ε hε0 hε_lt
  classical
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ.prod μ)
      (s := {q : E × E | 1 - ε ≤ dist q.1 q.2})) with hA0 | hA_pos
  · rw [← antipodeMeasure_def] at hA0
    rw [← hA0, mul_zero]
    exact measureReal_nonneg
  · rw [← antipodeMeasure_def] at hA_pos
    let D : ℝ := Metric.diam μ.support
    have hD_le : D ≤ 1 := hdiam
    have hD_ge : 1 - ε ≤ D := by
      by_contra hlt
      push Not at hlt
      have hsupp_prod_compl : (μ.prod μ) (μ.support ×ˢ μ.support)ᶜ = 0 :=
        Measure.measure_prod_compl_eq_zero Measure.measure_compl_support
          Measure.measure_compl_support
      have hsub_compl :
          {q : E × E | 1 - ε ≤ dist q.1 q.2} ⊆ (μ.support ×ˢ μ.support)ᶜ := by
        intro q hq hsupp
        have hq_dist : dist q.1 q.2 ≤ D :=
          Metric.dist_le_diam_of_mem hsupp_cpt.isBounded hsupp.1 hsupp.2
        have hq_ge : 1 - ε ≤ dist q.1 q.2 := hq
        linarith
      have hnull : (μ.prod μ) {q : E × E | 1 - ε ≤ dist q.1 q.2} = 0 :=
        measure_mono_null hsub_compl hsupp_prod_compl
      have hA_zero : antipodeMeasure μ ε = 0 := by
        rw [antipodeMeasure_def, measureReal_def, hnull, ENNReal.toReal_zero]
      linarith
    have hsqrtd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
    let δ : ℝ := ε / (10 * Real.sqrt (d : ℝ))
    have hδ_pos : 0 < δ := by positivity
    let r₀ : ℝ := ε / 20
    have hr₀_pos : 0 < r₀ := by positivity
    have hr₀_eq : Real.sqrt (d : ℝ) * δ / 2 = r₀ := by
      dsimp only [δ, r₀]
      field_simp [hsqrtd_pos.ne']
      norm_num
    let gridCenter (k : Fin d → ℤ) : E := WithLp.toLp 2 (fun i ↦ (k i : ℝ) * δ)
    let cellIndex (x : E) : Fin d → ℤ := fun i ↦ ⌊x i / δ + 1 / 2⌋
    let cellSet (z : E) : Set E := {x | gridCenter (cellIndex x) = z}
    have hcellIndex_meas : Measurable cellIndex := by
      refine Measurable.of_eval fun i ↦ ?_
      exact Int.measurable_floor.comp
        ((((EuclideanSpace.proj i).continuous.measurable).div_const δ).add_const (1 / 2))
    have hgridCenter_meas : Measurable gridCenter := measurable_of_countable gridCenter
    have hcell_meas : ∀ z : E, MeasurableSet (cellSet z) := fun z ↦
      (hgridCenter_meas.comp hcellIndex_meas) (measurableSet_singleton z)
    have hcell_disj : ∀ z₁ z₂ : E, z₁ ≠ z₂ → Disjoint (cellSet z₁) (cellSet z₂) := by
      intro z₁ z₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
    have hdist_cell : ∀ {x z : E}, x ∈ cellSet z → dist x z ≤ r₀ := by
      intro x z hxz
      have hcoord : ∀ i : Fin d, |x i - z i| ≤ δ / 2 := fun i ↦ by
        have hzi : z i = (cellIndex x i : ℝ) * δ := by
          rw [← hxz]
        have hlo : (cellIndex x i : ℝ) ≤ x i / δ + 1 / 2 := Int.floor_le _
        have hhi : x i / δ + 1 / 2 < (cellIndex x i : ℝ) + 1 := Int.lt_floor_add_one _
        have h1 : (cellIndex x i : ℝ) * δ ≤ (x i / δ + 1 / 2) * δ :=
          mul_le_mul_of_nonneg_right hlo hδ_pos.le
        have h2 : (x i / δ + 1 / 2) * δ < ((cellIndex x i : ℝ) + 1) * δ :=
          mul_lt_mul_of_pos_right hhi hδ_pos
        have hmul_eq : (x i / δ + 1 / 2) * δ = x i + δ / 2 := by
          field_simp [hδ_pos.ne']
        rw [hmul_eq] at h1 h2
        rw [hzi, abs_le]
        constructor <;> linarith
      have hsq : dist x z ^ 2 ≤ r₀ ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]
        calc
          ∑ i : Fin d, dist (x i) (z i) ^ 2
              = ∑ i : Fin d, (x i - z i) ^ 2 := by simp [Real.dist_eq, sq_abs]
          _ ≤ ∑ _i : Fin d, (δ / 2) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
          _ = (d : ℝ) * (δ / 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = r₀ ^ 2 := by
                rw [← hr₀_eq]
                simp only [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
                ring
      exact (sq_le_sq₀ dist_nonneg hr₀_pos.le).1 hsq
    have hdist_same_cell : ∀ {z x y : E}, x ∈ cellSet z → y ∈ cellSet z → dist x y ≤ ε := by
      intro z x y hx hy
      calc
        dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ ≤ r₀ + r₀ := add_le_add (hdist_cell hx) (by rw [dist_comm]; exact hdist_cell hy)
        _ = ε / 10 := by dsimp only [r₀]; ring
        _ ≤ ε := by linarith
    obtain ⟨R₀, hR₀⟩ := hsupp_cpt.isBounded.subset_closedBall (0 : E)
    let R : ℝ := max R₀ 0
    have hR_nn : 0 ≤ R := le_max_right R₀ 0
    let N : ℤ := Int.ceil (R / δ + 2)
    have hN_ge : R / δ + 2 ≤ (N : ℝ) := Int.le_ceil _
    let K_box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-N) N
    let Γ_cand : Finset E := K_box.image gridCenter
    let Γ : Finset E := Γ_cand.filter fun z ↦ (cellSet z ∩ μ.support).Nonempty
    have hcellIndex_mem_box : ∀ x ∈ μ.support, cellIndex x ∈ K_box := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro i
      have hx_ball : x ∈ Metric.closedBall (0 : E) R₀ := hR₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
      have hxi_abs : |x i| ≤ R := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le x i).trans (hx_ball.trans (le_max_left R₀ 0))
      have hxi_bounds := abs_le.mp hxi_abs
      have hdiv_lo : -(R / δ) ≤ x i / δ := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hxi_bounds.1 hδ_pos.le
      have hdiv_hi : x i / δ ≤ R / δ := div_le_div_of_nonneg_right hxi_bounds.2 hδ_pos.le
      have hfl_lo : x i / δ + 1 / 2 - 1 < (cellIndex x i : ℝ) := Int.sub_one_lt_floor _
      have hfl_hi : (cellIndex x i : ℝ) ≤ x i / δ + 1 / 2 := Int.floor_le _
      have hk_lo_real : ((-N : ℤ) : ℝ) ≤ (cellIndex x i : ℝ) := by
        push_cast
        linarith
      have hk_hi_real : (cellIndex x i : ℝ) ≤ (N : ℝ) := by linarith
      exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp hk_lo_real, Int.cast_le.mp hk_hi_real⟩
    have hcenter_mem_Γ : ∀ x ∈ μ.support, gridCenter (cellIndex x) ∈ Γ := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨cellIndex x, hcellIndex_mem_box x hx, rfl⟩, ⟨x, rfl, hx⟩⟩
    have hΓ_grid : ∀ z ∈ Γ, isGridPoint δ z := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
      intro i
      exact ⟨k i, rfl⟩
    have hΓ_witness : ∀ z ∈ Γ, ∃ x ∈ μ.support, x ∈ cellSet z ∧ dist x z ≤ r₀ := by
      intro z hz
      obtain ⟨x, hxz, hxsupp⟩ := (Finset.mem_filter.mp hz).2
      exact ⟨x, hxsupp, hxz, hdist_cell hxz⟩
    let m : E → ℝ := fun z ↦ μ.real (cellSet z)
    have hm_nonneg : ∀ z : E, 0 ≤ m z := fun _ ↦ measureReal_nonneg
    have hneighbor_ge : ∑ z ∈ Γ, m z ^ 2 ≤ neighborMeasure μ ε := by
      have hdisj_prod : PairwiseDisjoint (Γ : Set E) fun z ↦ cellSet z ×ˢ cellSet z := by
        intro z₁ _ z₂ _ hne
        dsimp only [onFun]
        rw [Set.disjoint_left]
        intro q hq₁ hq₂
        exact hne (hq₁.1.symm.trans hq₂.1)
      have hmeas_prod : ∀ z ∈ Γ, MeasurableSet (cellSet z ×ˢ cellSet z) := fun z _ ↦
        (hcell_meas z).prod (hcell_meas z)
      have hsub_neighbor :
          (⋃ z ∈ Γ, cellSet z ×ˢ cellSet z) ⊆ {q : E × E | dist q.1 q.2 ≤ ε} := by
        intro q hq
        simp only [Set.mem_iUnion, Set.mem_prod] at hq
        obtain ⟨z, _, hq1, hq2⟩ := hq
        exact hdist_same_cell hq1 hq2
      calc
        ∑ z ∈ Γ, m z ^ 2
            = ∑ z ∈ Γ, (μ.prod μ).real (cellSet z ×ˢ cellSet z) := by
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                rw [measureReal_prod_prod, sq]
        _ = (μ.prod μ).real (⋃ z ∈ Γ, cellSet z ×ˢ cellSet z) := by
              rw [measureReal_biUnion_finset hdisj_prod hmeas_prod]
        _ ≤ (μ.prod μ).real {q : E × E | dist q.1 q.2 ≤ ε} :=
              measureReal_mono hsub_neighbor (measure_ne_top _ _)
        _ = neighborMeasure μ ε := rfl
    let B : Set E := convexHull ℝ (Γ : Set E)
    have hB_cpt : IsCompact B := Γ.finite_toSet.isCompact_convexHull ℝ
    have hB_conv : Convex ℝ B := convex_convexHull ℝ (Γ : Set E)
    have hΓ_sub_B : (Γ : Set E) ⊆ B := subset_convexHull ℝ (Γ : Set E)
    let Δ : ℝ := D + 2 * r₀
    have hΔ_nonneg : 0 ≤ Δ := add_nonneg Metric.diam_nonneg (by positivity)
    have hΔ_lt : Δ < 11 / 10 := by
      dsimp only [Δ, r₀]
      linarith
    have hΓ_dist_le : ∀ z ∈ Γ, ∀ w ∈ Γ, dist z w ≤ Δ := by
      intro z hz w hw
      obtain ⟨x, hx_supp, _, hzx⟩ := hΓ_witness z hz
      obtain ⟨y, hy_supp, _, hyw⟩ := hΓ_witness w hw
      have hxy : dist x y ≤ D := Metric.dist_le_diam_of_mem hsupp_cpt.isBounded hx_supp hy_supp
      calc
        dist z w ≤ dist z x + dist x y + dist y w := dist_triangle4 z x y w
        _ ≤ r₀ + D + r₀ := by
              rw [dist_comm z x]
              exact add_le_add (add_le_add hzx hxy) hyw
        _ = Δ := by dsimp only [Δ]; ring
    have hB_diam : Metric.diam B ≤ Δ := by
      have hΓ_B : ∀ z ∈ Γ, ∀ b ∈ B, dist z b ≤ Δ := by
        intro z hz
        have hsub_ball : (Γ : Set E) ⊆ Metric.closedBall z Δ := by
          intro w hw
          rw [Metric.mem_closedBall, dist_comm]
          exact hΓ_dist_le z hz w hw
        have hB_ball : B ⊆ Metric.closedBall z Δ :=
          convexHull_min hsub_ball (convex_closedBall z Δ)
        intro b hb
        have hb_mem := hB_ball hb
        rw [Metric.mem_closedBall, dist_comm] at hb_mem
        exact hb_mem
      refine Metric.diam_le_of_forall_dist_le hΔ_nonneg fun b₁ hb₁ b₂ hb₂ ↦ ?_
      have hsub_ball : (Γ : Set E) ⊆ Metric.closedBall b₁ Δ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_comm]
        rw [dist_comm]
        exact hΓ_B z hz b₁ hb₁
      have hB_ball : B ⊆ Metric.closedBall b₁ Δ :=
        convexHull_min hsub_ball (convex_closedBall b₁ Δ)
      have hb₂_mem := hB_ball hb₂
      rw [Metric.mem_closedBall, dist_comm] at hb₂_mem
      exact hb₂_mem
    let pairAdj (z w : E) : Prop :=
      ∃ x ∈ μ.support ∩ cellSet z, ∃ y ∈ μ.support ∩ cellSet w, 1 - ε ≤ dist x y
    let E_anti : Finset (E × E) := (Γ ×ˢ Γ).filter fun q ↦ pairAdj q.1 q.2
    have hantipode_le : antipodeMeasure μ ε ≤ ∑ q ∈ E_anti, m q.1 * m q.2 := by
      have hsupp_prod_compl : (μ.prod μ) (μ.support ×ˢ μ.support)ᶜ = 0 :=
        Measure.measure_prod_compl_eq_zero Measure.measure_compl_support
          Measure.measure_compl_support
      have hA_eq :
          antipodeMeasure μ ε =
            (μ.prod μ).real ((μ.support ×ˢ μ.support) ∩ {q : E × E | 1 - ε ≤ dist q.1 q.2}) := by
        rw [antipodeMeasure_def]
        refine measureReal_congr ?_
        filter_upwards [ae_iff.mpr hsupp_prod_compl] with q hq
        exact ⟨fun h ↦ ⟨hq, h⟩, fun h ↦ h.2⟩
      have hA_sub :
          (μ.support ×ˢ μ.support) ∩ {q : E × E | 1 - ε ≤ dist q.1 q.2} ⊆
            ⋃ q ∈ E_anti, cellSet q.1 ×ˢ cellSet q.2 := by
        rintro ⟨x, y⟩ ⟨⟨hx_supp, hy_supp⟩, hxy⟩
        let z := gridCenter (cellIndex x)
        let w := gridCenter (cellIndex y)
        have hzw_mem : (z, w) ∈ E_anti := by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hcenter_mem_Γ x hx_supp, hcenter_mem_Γ y hy_supp⟩, ?_⟩
          exact ⟨x, ⟨hx_supp, rfl⟩, y, ⟨hy_supp, rfl⟩, hxy⟩
        exact Set.mem_biUnion hzw_mem ⟨rfl, rfl⟩
      calc
        antipodeMeasure μ ε
            = (μ.prod μ).real ((μ.support ×ˢ μ.support) ∩ {q : E × E | 1 - ε ≤ dist q.1 q.2}) :=
              hA_eq
        _ ≤ (μ.prod μ).real (⋃ q ∈ E_anti, cellSet q.1 ×ˢ cellSet q.2) :=
              measureReal_mono hA_sub (measure_ne_top _ _)
        _ ≤ ∑ q ∈ E_anti, (μ.prod μ).real (cellSet q.1 ×ˢ cellSet q.2) :=
              measureReal_biUnion_finset_le E_anti (fun q ↦ cellSet q.1 ×ˢ cellSet q.2)
        _ = ∑ q ∈ E_anti, m q.1 * m q.2 := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [measureReal_prod_prod]
    let I (z : E) (u : Metric.sphere (0 : E) 1) : ℝ :=
      (supportingCap B z (2 * ε)).indicator (fun _ ↦ (1 : ℝ)) u
    let eNeg : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have hneg_eq : (fun u : Metric.sphere (0 : E) 1 ↦ -u) = eNeg.sphereEquiv 1 :=
      funext fun u ↦ Subtype.ext (by simp [eNeg])
    have hneg_meas : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ -u) := by
      rw [hneg_eq]
      exact (eNeg.isometry_sphereEquiv 1).continuous.measurable
    have hmp_neg :
        MeasurePreserving (fun u : Metric.sphere (0 : E) 1 ↦ -u) σSphere σSphere := by
      rw [hneg_eq]
      exact InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume eNeg
    have hI_meas : ∀ z : E, Measurable (I z) := fun z ↦
      measurable_const.indicator (measurableSet_supportingCap hB_cpt z (2 * ε))
    have hint_pair : ∀ z w : E, Integrable (fun u ↦ I z u * I w (-u)) σSphere := by
      intro z w
      refine Integrable.of_bound ((hI_meas z).mul ((hI_meas w).comp hneg_meas)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |I z u| ≤ 1 := by
        dsimp only [I]
        by_cases h : u ∈ supportingCap B z (2 * ε) <;> simp [h]
      have hb2 : |I w (-u)| ≤ 1 := by
        dsimp only [I]
        by_cases h : -u ∈ supportingCap B w (2 * ε) <;> simp [h]
      exact (mul_le_mul hb1 hb2 (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    have hentrywise : ∀ q ∈ E_anti,
        V_d * b₁ * ε ^ (((d : ℝ) - 1) / 2) ≤ ∫ u, I q.1 u * I q.2 (-u) ∂σSphere := by
      rintro ⟨z, w⟩ hq
      have hq_prod := Finset.mem_filter.mp hq
      have hzΓ : z ∈ Γ := (Finset.mem_product.mp hq_prod.1).1
      have hwΓ : w ∈ Γ := (Finset.mem_product.mp hq_prod.1).2
      obtain ⟨x, ⟨_, hxz⟩, y, ⟨_, hyw⟩, hxy⟩ := hq_prod.2
      have hzx : dist x z ≤ r₀ := hdist_cell hxz
      have hyw' : dist y w ≤ r₀ := hdist_cell hyw
      have hr_ge : 1 - 11 / 10 * ε ≤ dist z w := by
        have htri : dist x y ≤ dist x z + dist z w + dist w y := dist_triangle4 x z w y
        rw [dist_comm w y] at htri
        dsimp only [r₀] at hzx hyw'
        linarith
      have hr_pos : 0 < dist z w := by linarith
      have hκ : Δ - dist z w ≤ 6 / 5 * ε := by
        dsimp only [Δ, r₀]
        linarith
      have hρ0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
      have hρ1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have hτ : 6 / 5 * ε + Δ * (Real.sqrt ε) ^ 2 / 2 ≤ 2 * ε := by
        rw [Real.sq_sqrt hε0.le]
        nlinarith
      let v₀ : E := (dist z w)⁻¹ • (z - w)
      have hv₀_norm : ‖v₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), ← dist_eq_norm,
          inv_mul_cancel₀ hr_pos.ne']
      let v : Metric.sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
      let cap : Set (Metric.sphere (0 : E) 1) :=
        Metric.closedSphericalCap (v : E) (Real.cos (Real.sqrt ε))
      have hρ_mem : Real.sqrt ε ∈ Set.Icc 0 Real.pi :=
        ⟨hρ0, hρ1.trans (by linarith [Real.two_le_pi])⟩
      have hcap_sub : ∀ u ∈ cap,
          u ∈ supportingCap B z (2 * ε) ∧ (-u) ∈ supportingCap B w (2 * ε) := by
        intro u hu
        rw [Metric.mem_closedSphericalCap] at hu
        have hcos : ⟪(u : E), (v : E)⟫ =
            Real.cos (InnerProductGeometry.angle (u : E) (v : E)) :=
          InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere u) hv₀_norm
        rw [hcos] at hu
        have hθ_mem : InnerProductGeometry.angle (u : E) (v : E) ∈ Set.Icc 0 Real.pi :=
          ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
        have hangle : InnerProductGeometry.angle (u : E) v₀ ≤ Real.sqrt ε := by
          by_contra hlt
          push Not at hlt
          have hanti := Real.strictAntiOn_cos hρ_mem hθ_mem hlt
          linarith
        exact angle_ball_subset_supportingCap_inter_neg hB_cpt hB_conv hB_diam
          (hΓ_sub_B hzΓ) (hΓ_sub_B hwΓ) hr_pos hκ hτ hangle
      have hgeo_v := (hgeo v hρ_mem).1
      have hpow_rpow : (Real.sqrt ε) ^ (d - 1) = ε ^ (((d : ℝ) - 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul hε0.le,
          Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        congr 1
        ring
      rw [hpow_rpow] at hgeo_v
      have hσ_cap : σSphere.real cap =
          V_d * (TauCeti.Probability.uniformSphereMeasure E).real cap := by
        rw [TauCeti.Probability.uniformSphereMeasure_def, measureReal_def, measureReal_def,
          smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
        change (σSphere cap).toReal = V_d * (V_d⁻¹ * (σSphere cap).toReal)
        rw [mul_inv_cancel_left₀ hVd_pos.ne']
      have hcap_le : V_d * b₁ * ε ^ (((d : ℝ) - 1) / 2) ≤ σSphere.real cap := by
        rw [hσ_cap]
        calc
          V_d * b₁ * ε ^ (((d : ℝ) - 1) / 2) = V_d * (b₁ * ε ^ (((d : ℝ) - 1) / 2)) := by ring
          _ ≤ V_d * (TauCeti.Probability.uniformSphereMeasure E).real cap :=
                mul_le_mul_of_nonneg_left hgeo_v hVd_pos.le
      have hcap_meas : MeasurableSet cap :=
        (Metric.isClosed_closedSphericalCap (v : E) (Real.cos (Real.sqrt ε))).measurableSet
      have hint_cap : Integrable (cap.indicator (fun _ ↦ (1 : ℝ))) σSphere :=
        (integrable_const (1 : ℝ)).indicator hcap_meas
      have hcap_eq_int : σSphere.real cap = ∫ u, cap.indicator (fun _ ↦ (1 : ℝ)) u ∂σSphere :=
        (integral_indicator_one hcap_meas).symm
      have hmono_int :
          ∫ u, cap.indicator (fun _ ↦ (1 : ℝ)) u ∂σSphere ≤
            ∫ u, I z u * I w (-u) ∂σSphere := by
        refine integral_mono hint_cap (hint_pair z w) fun u ↦ ?_
        by_cases hu : u ∈ cap
        · obtain ⟨huz, huw⟩ := hcap_sub u hu
          simp [hu, I, huz, huw]
        · simp only [Set.indicator_of_notMem hu]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      exact hcap_le.trans (hcap_eq_int.trans_le hmono_int)
    have hprod_int : ∀ z w : E,
        Integrable (fun u ↦ (m z * I z u) * (m w * I w (-u))) σSphere := fun z w ↦ by
      have heq : (fun u ↦ (m z * I z u) * (m w * I w (-u))) =
          fun u ↦ (m z * m w) * (I z u * I w (-u)) := by
        ext u
        ring
      rw [heq]
      exact (hint_pair z w).const_mul (m z * m w)
    have hsum_anti_le :
        V_d * b₁ * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε ≤
          ∑ q ∈ Γ ×ˢ Γ, ∫ u, (m q.1 * I q.1 u) * (m q.2 * I q.2 (-u)) ∂σSphere := by
      have hmul1 :
          V_d * b₁ * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε ≤
            V_d * b₁ * ε ^ (((d : ℝ) - 1) / 2) * ∑ q ∈ E_anti, m q.1 * m q.2 :=
        mul_le_mul_of_nonneg_left hantipode_le (by positivity)
      have hmul2 :
          V_d * b₁ * ε ^ (((d : ℝ) - 1) / 2) * ∑ q ∈ E_anti, m q.1 * m q.2 ≤
            ∑ q ∈ E_anti, ∫ u, (m q.1 * I q.1 u) * (m q.2 * I q.2 (-u)) ∂σSphere := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hm_nn : 0 ≤ m q.1 * m q.2 := mul_nonneg (hm_nonneg q.1) (hm_nonneg q.2)
        have hstep := mul_le_mul_of_nonneg_right (hentrywise q hq) hm_nn
        have heq :
            (∫ u, I q.1 u * I q.2 (-u) ∂σSphere) * (m q.1 * m q.2) =
              ∫ u, (m q.1 * I q.1 u) * (m q.2 * I q.2 (-u)) ∂σSphere := by
          rw [mul_comm, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          ring
        linarith
      have hmul3 :
          ∑ q ∈ E_anti, ∫ u, (m q.1 * I q.1 u) * (m q.2 * I q.2 (-u)) ∂σSphere ≤
            ∑ q ∈ Γ ×ˢ Γ, ∫ u, (m q.1 * I q.1 u) * (m q.2 * I q.2 (-u)) ∂σSphere := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ ↦ ?_
        refine integral_nonneg fun u ↦ ?_
        exact mul_nonneg
          (mul_nonneg (hm_nonneg q.1) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (mul_nonneg (hm_nonneg q.2) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      exact hmul1.trans (hmul2.trans hmul3)
    let F : Metric.sphere (0 : E) 1 → ℝ := supportingCapOp B Γ (2 * ε) m
    have hsum_eq_int :
        ∑ q ∈ Γ ×ˢ Γ, ∫ u, (m q.1 * I q.1 u) * (m q.2 * I q.2 (-u)) ∂σSphere =
          ∫ u, F u * F (-u) ∂σSphere := by
      rw [← integral_finsetSum (Γ ×ˢ Γ) fun q _ ↦ hprod_int q.1 q.2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum]
      simp only [F, supportingCapOp_apply, I]
      rfl
    have hint_F2 : Integrable (fun u ↦ (F u) ^ 2) σSphere :=
      integrable_supportingCapOp_sq hB_cpt Γ (2 * ε) m
    have hint_F_neg2 : Integrable (fun u ↦ (F (-u)) ^ 2) σSphere := by
      refine Integrable.of_bound
        (((measurable_supportingCapOp hB_cpt Γ (2 * ε) m).comp hneg_meas).pow_const 2
          ).aestronglyMeasurable
        ((∑ z ∈ Γ, |m z|) ^ 2) (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (supportingCapOp_abs_le B Γ (2 * ε) m (-u)) 2
    have hint_FFneg : Integrable (fun u ↦ F u * F (-u)) σSphere := by
      refine Integrable.of_bound
        ((measurable_supportingCapOp hB_cpt Γ (2 * ε) m).mul
          ((measurable_supportingCapOp hB_cpt Γ (2 * ε) m).comp hneg_meas)).aestronglyMeasurable
        ((∑ z ∈ Γ, |m z|) ^ 2) (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (supportingCapOp_abs_le B Γ (2 * ε) m u)
        (supportingCapOp_abs_le B Γ (2 * ε) m (-u)) (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hint_Fneg_eq : ∫ u, (F (-u)) ^ 2 ∂σSphere = ∫ u, (F u) ^ 2 ∂σSphere := by
      have hm_map : AEStronglyMeasurable (fun u ↦ (F u) ^ 2)
          (σSphere.map (fun u : Metric.sphere (0 : E) 1 ↦ -u)) := by
        rw [hmp_neg.map_eq]
        exact hint_F2.aestronglyMeasurable
      have hmap := (integral_map (μ := σSphere) hneg_meas.aemeasurable hm_map).symm
      rw [hmp_neg.map_eq] at hmap
      exact hmap
    have hcs_int : ∫ u, F u * F (-u) ∂σSphere ≤ ∫ u, (F u) ^ 2 ∂σSphere := by
      have hhalf :
          ∫ u, F u * F (-u) ∂σSphere ≤ ∫ u, ((F u) ^ 2 + (F (-u)) ^ 2) / 2 ∂σSphere := by
        refine integral_mono hint_FFneg ((hint_F2.add hint_F_neg2).div_const 2) fun u ↦ ?_
        linarith [sq_nonneg (F u - F (-u))]
      have hdiv :
          ∫ u, ((F u) ^ 2 + (F (-u)) ^ 2) / 2 ∂σSphere =
            (∫ u, (F u) ^ 2 ∂σSphere + ∫ u, (F (-u)) ^ 2 ∂σSphere) / 2 := by
        rw [integral_div, integral_add hint_F2 hint_F_neg2]
      linarith [hhalf, hdiv, hint_Fneg_eq]
    have hcap_bound := hcap_l2 hB_cpt hδ_pos Γ hΓ_grid
      (subset_convexHull ℝ (Γ : Set E)) (by positivity : 0 < 2 * ε) m
    have hratio : 1 + (2 * ε) / δ = 1 + 20 * Real.sqrt (d : ℝ) := by
      dsimp only [δ]
      field_simp [hε0.ne', hsqrtd_pos.ne']
      ring
    rw [hratio] at hcap_bound
    have hcomb :
        V_d * b₁ * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε ≤
          C_cap ^ 2 * (1 + 20 * Real.sqrt (d : ℝ)) ^ d * neighborMeasure μ ε := by
      calc
        V_d * b₁ * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε
            ≤ ∑ q ∈ Γ ×ˢ Γ, ∫ u, (m q.1 * I q.1 u) * (m q.2 * I q.2 (-u)) ∂σSphere :=
              hsum_anti_le
        _ = ∫ u, F u * F (-u) ∂σSphere := hsum_eq_int
        _ ≤ ∫ u, (F u) ^ 2 ∂σSphere := hcs_int
        _ ≤ C_cap ^ 2 * (1 + 20 * Real.sqrt (d : ℝ)) ^ d * ∑ z ∈ Γ, m z ^ 2 := hcap_bound
        _ ≤ C_cap ^ 2 * (1 + 20 * Real.sqrt (d : ℝ)) ^ d * neighborMeasure μ ε :=
              mul_le_mul_of_nonneg_left hneighbor_ge (by positivity)
    have hden_pos : 0 < C_cap ^ 2 * (1 + 20 * Real.sqrt (d : ℝ)) ^ d := by positivity
    rw [mul_comm (C_cap ^ 2 * _), ← div_le_iff₀ hden_pos] at hcomb
    calc
      c_small * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε
          = (V_d * b₁ * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε) /
              (C_cap ^ 2 * (1 + 20 * Real.sqrt (d : ℝ)) ^ d) := by
            dsimp only [c_small]
            ring
      _ ≤ neighborMeasure μ ε := hcomb

end HighDimSmallEps

/-! ### Main Weighted and Discrete Antipode-Neighbor Theorems -/

section MainTheorems

/-- Weighted antipode-neighbor estimate: for every `d ≥ 1`, there exists `c > 0` depending only on
`d` such that every compactly supported finite positive Borel measure `μ` on
`EuclideanSpace ℝ (Fin d)` with `diam μ.support ≤ 1` and every `0 < ε < 1` satisfy
`c * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε ≤ neighborMeasure μ ε`. -/
theorem weighted_antipode_neighbor_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ c > (0 : ℝ),
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ],
        IsCompact μ.support →
        Metric.diam μ.support ≤ 1 →
        ∀ {ε : ℝ}, 0 < ε → ε < 1 →
          c * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε ≤
            neighborMeasure μ ε := by
  have hprob :
      ∃ c > (0 : ℝ),
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
          IsCompact μ.support →
          Metric.diam μ.support ≤ 1 →
          ∀ {ε : ℝ}, 0 < ε → ε < 1 →
            c * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε ≤
              neighborMeasure μ ε := by
    obtain ⟨c_large, hc_large, h_large⟩ := weighted_antipode_neighbor_of_one_tenth_le hd
    rcases eq_or_lt_of_le hd with rfl | hd_gt
    · refine ⟨min c_large (1 / 2), lt_min hc_large (by norm_num), ?_⟩
      intro μ _ hsupp_cpt hdiam ε hε0 hε1
      by_cases hε_ge : 1 / 10 ≤ ε
      · have h := h_large μ hsupp_cpt hdiam hε_ge hε1
        simp only [Nat.cast_one] at h ⊢
        have hrpow_nn : 0 ≤ ε ^ (((1 : ℝ) - 1) / 2) := Real.rpow_nonneg hε0.le _
        have hA_nn : 0 ≤ antipodeMeasure μ ε := measureReal_nonneg
        have hmin : min c_large (1 / 2) ≤ c_large := min_le_left _ _
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmin hrpow_nn) hA_nn).trans h
      · have h := weighted_antipode_neighbor_dim_one μ hsupp_cpt hdiam ε
        simp only [Nat.cast_one]
        have hrpow_one : ε ^ (((1 : ℝ) - 1) / 2) = 1 := by norm_num
        rw [hrpow_one, mul_one]
        have hA_nn : 0 ≤ antipodeMeasure μ ε := measureReal_nonneg
        have hmin : min c_large (1 / 2) ≤ 1 / 2 := min_le_right _ _
        exact (mul_le_mul_of_nonneg_right hmin hA_nn).trans h
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨c_small, hc_small, h_small⟩ := weighted_antipode_neighbor_high_dim_small_eps hd2
      refine ⟨min c_large c_small, lt_min hc_large hc_small, ?_⟩
      intro μ _ hsupp_cpt hdiam ε hε0 hε1
      have hrpow_nn : 0 ≤ ε ^ (((d : ℝ) - 1) / 2) := Real.rpow_nonneg hε0.le _
      have hA_nn : 0 ≤ antipodeMeasure μ ε := measureReal_nonneg
      by_cases hε_ge : 1 / 10 ≤ ε
      · have h := h_large μ hsupp_cpt hdiam hε_ge hε1
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hrpow_nn) hA_nn).trans h
      · push Not at hε_ge
        have h := h_small μ hsupp_cpt hdiam hε0 hε_ge
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hrpow_nn) hA_nn).trans h
  obtain ⟨c, hc_pos, hprob_bound⟩ := hprob
  refine ⟨c, hc_pos, ?_⟩
  intro μ _ hsupp_cpt hdiam ε hε0 hε1
  by_cases hμ0 : μ Set.univ = 0
  · have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    simp [neighborMeasure_def, antipodeMeasure_def, hzero]
  · have hμ_top : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    let M : ℝ≥0∞ := μ Set.univ
    let μ₁ : Measure (EuclideanSpace ℝ (Fin d)) := M⁻¹ • μ
    have hμ₁_prob : IsProbabilityMeasure μ₁ := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ0 hμ_top]
    have hM_inv_ne0 : M⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hμ_top
    have hsupp_eq : μ₁.support = μ.support :=
      Measure.support_smul_measure M⁻¹ μ hM_inv_ne0
    have hbound₁ := hprob_bound μ₁ (hsupp_eq ▸ hsupp_cpt) (hsupp_eq ▸ hdiam) hε0 hε1
    have hN_smul : neighborMeasure μ₁ ε = (M⁻¹).toReal ^ 2 * neighborMeasure μ ε :=
      neighborMeasure_smul ε
    have hA_smul : antipodeMeasure μ₁ ε = (M⁻¹).toReal ^ 2 * antipodeMeasure μ ε :=
      antipodeMeasure_smul ε
    rw [hN_smul, hA_smul] at hbound₁
    have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hμ0 hμ_top
    have hMinv_pos : 0 < (M⁻¹).toReal := by
      rw [ENNReal.toReal_inv]
      exact inv_pos.mpr hM_pos
    have hsq_pos : 0 < (M⁻¹).toReal ^ 2 := sq_pos_of_pos hMinv_pos
    have hmul_le :
        (M⁻¹).toReal ^ 2 * (c * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε) ≤
          (M⁻¹).toReal ^ 2 * neighborMeasure μ ε := by
      calc
        (M⁻¹).toReal ^ 2 * (c * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε)
            = c * ε ^ (((d : ℝ) - 1) / 2) * ((M⁻¹).toReal ^ 2 * antipodeMeasure μ ε) := by ring
        _ ≤ (M⁻¹).toReal ^ 2 * neighborMeasure μ ε := hbound₁
    exact le_of_mul_le_mul_left hmul_le hsq_pos

/-- Sharp discrete antipode-neighbor estimate: for every `d ≥ 1`, there exists `c > 0` depending
only on `d` such that every finite subset `P` of `EuclideanSpace ℝ (Fin d)` with `diam P ≤ 1` and
every `0 < ε < 1` satisfy
`c * ε ^ (((d : ℝ) - 1) / 2) * (antipodeCount P ε : ℝ) ≤ (neighborCount P ε : ℝ)`. -/
theorem sharp_antipode_neighbor_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ c > (0 : ℝ),
      ∀ (P : Finset (EuclideanSpace ℝ (Fin d))),
        Metric.diam (P : Set (EuclideanSpace ℝ (Fin d))) ≤ 1 →
        ∀ {ε : ℝ}, 0 < ε → ε < 1 →
          c * ε ^ (((d : ℝ) - 1) / 2) * (antipodeCount P ε : ℝ) ≤
            (neighborCount P ε : ℝ) := by
  obtain ⟨c, hc_pos, hbound⟩ := weighted_antipode_neighbor_bound hd
  refine ⟨c, hc_pos, fun P hdiam ε hε0 hε1 ↦ ?_⟩
  have h := hbound (countingMeasure P) (isCompact_support_countingMeasure P)
    (by rwa [support_countingMeasure]) hε0 hε1
  rwa [antipodeMeasure_countingMeasure, neighborMeasure_countingMeasure] at h

end MainTheorems

/-! ### Concrete Non-Vacuity Sanity Witnesses -/

section Witnesses

private lemma dist_planarDiamond (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![c, d]) =
      Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rfl

/-- Concrete non-vacuity sanity witnesses instantiating `weighted_antipode_neighbor_bound` on
`sharpSphereMeasure 2` (`d = 2`, `ε = 1 / 20`) and `sharp_antipode_neighbor_bound` on
`sharpOneDimFinset` (`d = 1`, `ε = 1 / 4`) and the 4-point planar diamond
`{(-1 / 2, 0), (1 / 2, 0), (0, -1 / 2), (0, 1 / 2)}` (`d = 2`, `ε = 1 / 4`). -/
theorem mainTheorem_witnesses :
    let P₂ : Finset (EuclideanSpace ℝ (Fin 2)) :=
      { WithLp.toLp 2 ![-1 / 2, 0], WithLp.toLp 2 ![1 / 2, 0],
        WithLp.toLp 2 ![0, -1 / 2], WithLp.toLp 2 ![0, 1 / 2] }
    (IsProbabilityMeasure (sharpSphereMeasure 2) ∧
      IsCompact (sharpSphereMeasure 2).support ∧
      Metric.diam (sharpSphereMeasure 2).support = 1 ∧
      0 < antipodeMeasure (sharpSphereMeasure 2) (1 / 20) ∧
      ∃ c₂ > (0 : ℝ),
        c₂ * (1 / 20 : ℝ) ^ (((2 : ℝ) - 1) / 2) *
          antipodeMeasure (sharpSphereMeasure 2) (1 / 20) ≤
          neighborMeasure (sharpSphereMeasure 2) (1 / 20)) ∧
    (Metric.diam (sharpOneDimFinset : Set (EuclideanSpace ℝ (Fin 1))) = 1 ∧
      antipodeCount sharpOneDimFinset (1 / 4) = 2 ∧
      neighborCount sharpOneDimFinset (1 / 4) = 2 ∧
      ∃ c₁ > (0 : ℝ),
        c₁ * (1 / 4 : ℝ) ^ (((1 : ℝ) - 1) / 2) *
          (antipodeCount sharpOneDimFinset (1 / 4) : ℝ) ≤
          (neighborCount sharpOneDimFinset (1 / 4) : ℝ)) ∧
    (P₂.card = 4 ∧
      Metric.diam (P₂ : Set (EuclideanSpace ℝ (Fin 2))) = 1 ∧
      antipodeCount P₂ (1 / 4) = 4 ∧
      neighborCount P₂ (1 / 4) = 4 ∧
      ∃ c₂ > (0 : ℝ),
        c₂ * (1 / 4 : ℝ) ^ (((2 : ℝ) - 1) / 2) * (antipodeCount P₂ (1 / 4) : ℝ) ≤
          (neighborCount P₂ (1 / 4) : ℝ)) := by
  classical
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 0]
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1 / 2]
  let q₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  let P₂ : Finset (EuclideanSpace ℝ (Fin 2)) := {q₀, q₁, q₂, q₃}
  have hprob_sph : IsProbabilityMeasure (sharpSphereMeasure 2) :=
    isProbabilityMeasure_sharpSphereMeasure (by norm_num)
  have hcpt_sph : IsCompact (sharpSphereMeasure 2).support :=
    isCompact_support_sharpSphereMeasure 2
  have hdiam_sph : Metric.diam (sharpSphereMeasure 2).support = 1 :=
    diam_support_sharpSphereMeasure (by norm_num)
  obtain ⟨a₁, ha₁, _, _, hA_asymp⟩ := sharpSphereMeasure_antipode_asymptotics (by norm_num : 2 ≤ 2)
  have hA_sph_pos : 0 < antipodeMeasure (sharpSphereMeasure 2) (1 / 20) :=
    lt_of_lt_of_le (by positivity) (hA_asymp (by norm_num) (by norm_num)).1
  obtain ⟨c₂, hc₂_pos, hbound₂⟩ := weighted_antipode_neighbor_bound (by norm_num : 1 ≤ 2)
  have hw_sph := hbound₂ (sharpSphereMeasure 2) hcpt_sph hdiam_sph.le
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1)
  have hdiam_1d : Metric.diam (sharpOneDimFinset : Set (EuclideanSpace ℝ (Fin 1))) = 1 :=
    diam_sharpOneDimFinset
  have hA_1d : antipodeCount sharpOneDimFinset (1 / 4) = 2 :=
    antipodeCount_sharpOneDimFinset_eq_two (by norm_num) (by norm_num)
  have hN_1d : neighborCount sharpOneDimFinset (1 / 4) = 2 :=
    neighborCount_sharpOneDimFinset_eq_two (by norm_num) (by norm_num)
  obtain ⟨c₁, hc₁_pos, hbound₁_disc⟩ := sharp_antipode_neighbor_bound (by norm_num : 1 ≤ 1)
  have hs_1d := hbound₁_disc sharpOneDimFinset hdiam_1d.le
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  have hne01 : q₀ ≠ q₁ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [q₀, q₁] at this
  have hne02 : q₀ ≠ q₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [q₀, q₂] at this
  have hne03 : q₀ ≠ q₃ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [q₀, q₃] at this
  have hne12 : q₁ ≠ q₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [q₁, q₂] at this
  have hne13 : q₁ ≠ q₃ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [q₁, q₃] at this
  have hne23 : q₂ ≠ q₃ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [q₂, q₃] at this
  have hcard_P₂ : P₂.card = 4 := by
    dsimp only [P₂]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hne23
    · simp [hne12, hne13]
    · simp [hne01, hne02, hne03]
  have hd01 : dist q₀ q₁ = 1 := by
    rw [dist_planarDiamond]; norm_num
  have hd23 : dist q₂ q₃ = 1 := by
    rw [dist_planarDiamond]; norm_num
  have hd_orth_lt_one : ∀ x ∈ P₂, ∀ y ∈ P₂, dist x y ≤ 1 := by
    intro x hx y hy
    simp only [P₂, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      · rw [dist_planarDiamond]
        exact Real.sqrt_le_one.mpr (by norm_num)
  have hdiam_P₂ : Metric.diam (P₂ : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
      exact hd_orth_lt_one x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)
    · exact hd01.symm.le.trans (Metric.dist_le_diam_of_mem P₂.finite_toSet.isBounded
        (Finset.mem_coe.mpr (by simp [P₂])) (Finset.mem_coe.mpr (by simp [P₂])))
  have hinv_sqrt2_gt : (1 / 4 : ℝ) < (Real.sqrt 2)⁻¹ := by
    have hlt : Real.sqrt 2 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [inv_eq_one_div, lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    linarith
  have hinv_sqrt2_lt : (Real.sqrt 2)⁻¹ < 3 / 4 := by
    have hlt : (4 / 3 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [inv_eq_one_div, div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    linarith
  have hA_P₂_set :
      ((P₂ ×ˢ P₂).filter fun q ↦ 1 - (1 / 4 : ℝ) ≤ dist q.1 q.2) =
        {(q₀, q₁), (q₁, q₀), (q₂, q₃), (q₃, q₂)} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, P₂]
    constructor
    · rintro ⟨⟨hq1, hq2⟩, hdist⟩
      rcases hq1 with h1 | h1 | h1 | h1 <;> rcases hq2 with h2 | h2 | h2 | h2 <;>
        rw [h1, h2, dist_planarDiamond] at hdist
      · norm_num at hdist
      · exact Or.inl (Prod.ext h1 h2)
      · exfalso; norm_num at hdist; linarith
      · exfalso; norm_num at hdist; linarith
      · exact Or.inr (Or.inl (Prod.ext h1 h2))
      · norm_num at hdist
      · exfalso; norm_num at hdist; linarith
      · exfalso; norm_num at hdist; linarith
      · exfalso; norm_num at hdist; linarith
      · exfalso; norm_num at hdist; linarith
      · norm_num at hdist
      · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
      · exfalso; norm_num at hdist; linarith
      · exfalso; norm_num at hdist; linarith
      · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))
      · norm_num at hdist
    · rintro (rfl | rfl | rfl | rfl) <;>
        refine ⟨⟨by simp, by simp⟩, ?_⟩ <;>
        rw [dist_planarDiamond] <;> norm_num
  have hA_P₂ : antipodeCount P₂ (1 / 4) = 4 := by
    rw [antipodeCount_eq_card, hA_P₂_set,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne23]
    · simp [hne12, hne13]
    · simp [hne01, hne02, hne03]
  have hN_P₂_set :
      ((P₂ ×ˢ P₂).filter fun q ↦ dist q.1 q.2 ≤ (1 / 4 : ℝ)) =
        {(q₀, q₀), (q₁, q₁), (q₂, q₂), (q₃, q₃)} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, P₂]
    constructor
    · rintro ⟨⟨hq1, hq2⟩, hdist⟩
      rcases hq1 with h1 | h1 | h1 | h1 <;> rcases hq2 with h2 | h2 | h2 | h2 <;>
        rw [h1, h2, dist_planarDiamond] at hdist
      · exact Or.inl (Prod.ext h1 h2)
      · norm_num at hdist
      · exfalso; norm_num at hdist; linarith
      · exfalso; norm_num at hdist; linarith
      · norm_num at hdist
      · exact Or.inr (Or.inl (Prod.ext h1 h2))
      · exfalso; norm_num at hdist; linarith
      · exfalso; norm_num at hdist; linarith
      · exfalso; norm_num at hdist; linarith
      · exfalso; norm_num at hdist; linarith
      · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
      · norm_num at hdist
      · exfalso; norm_num at hdist; linarith
      · exfalso; norm_num at hdist; linarith
      · norm_num at hdist
      · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))
    · rintro (rfl | rfl | rfl | rfl) <;>
        refine ⟨⟨by simp, by simp⟩, ?_⟩ <;>
        rw [dist_planarDiamond] <;> norm_num
  have hN_P₂ : neighborCount P₂ (1 / 4) = 4 := by
    rw [neighborCount_eq_card, hN_P₂_set,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne23]
    · simp [hne12, hne13]
    · simp [hne01, hne02, hne03]
  obtain ⟨c₂', hc₂'_pos, hbound₂_disc⟩ := sharp_antipode_neighbor_bound (by norm_num : 1 ≤ 2)
  have hs_P₂ := hbound₂_disc P₂ hdiam_P₂.le
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  exact ⟨⟨hprob_sph, hcpt_sph, hdiam_sph, hA_sph_pos, c₂, hc₂_pos, hw_sph⟩,
    ⟨hdiam_1d, hA_1d, hN_1d, c₁, hc₁_pos, by simpa using hs_1d⟩,
    ⟨hcard_P₂, hdiam_P₂, hA_P₂, hN_P₂, c₂', hc₂'_pos, hs_P₂⟩⟩

end Witnesses

end Papers.arxiv_2610_14037

end
