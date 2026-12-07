module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Unit-Square Spatial Geometry, Grid Tilings, and Cost-Factor Estimates

Spatial probability, planar grid tilings, and edge-cost tail/moment bounds on $[0, 1]^2$
(`EuclideanSpace ℝ (Fin 2)`).

## Main declarations

- `unitSquare`, `unitSquare_def`, `mem_unitSquare_iff`, `unitSquare_measurableSet`,
  `volume_unitSquare`, `HasBoundedUnitSquareDensity`, `hasBoundedUnitSquareDensity_iff`,
  `hasBoundedUnitSquareDensity_uniform`, `instIsProbabilityMeasureRestrictUnitSquare`,
  `measure_compl_unitSquare_eq_zero`, `measureReal_ge_of_hasBoundedUnitSquareDensity`,
  `measureReal_le_of_hasBoundedUnitSquareDensity`.
- `dist_le_sqrt_two_of_mem_unitSquare`, `volume_closedBall_inter_unitSquare_le`,
  `volume_closedBall_inter_unitSquare_ge`, `prob_dist_le_ge`, `prob_dist_lt_ge`,
  `prob_dist_le_le`, `prob_dist_lt_le`, `ae_dist_pos`.
- `gridCell`, `gridCell_def`, `gridCell_subset_unitSquare`, `gridCell_measurableSet`,
  `pairwise_disjoint_gridCell`, `iUnion_gridCell_eq_unitSquare`, `volume_gridCell`,
  `measureReal_gridCell_bounds`, `dist_le_of_mem_gridCell`, `dist_le_of_mem_adjacent_gridCell`,
  `dist_le_four_div_of_mem_adjacent_gridCell`, `exists_grid_side_in_Ico`.
- `spatialMastFactor`, `spatialMastFactor_def`, `spatialMstFactor`, `spatialMstFactor_def`,
  `spatialMastFactor_tail_le`, `integrable_sq_spatialMastFactor`, `spatialMast_cost_tail_bounds`,
  `spatialMast_cost_sq_not_integrable`, `spatialMast_dom_cond_of_heavy_tail`,
  `spatialMst_cost_cdf_le`, `spatialMst_dom_cond_of_power_law`.

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`), Sections 2, 6, 7, 10, 11: unit-square density bounds,
  Euclidean grid tilings, and spatial MAST/MST cost-factor tail and CDF domination estimates.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace Papers.arxiv_2609_26162

/-- The unit square $[0, 1]^2 \subset \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}

theorem unitSquare_def :
    unitSquare = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1} := by rfl

@[grind =]
theorem mem_unitSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquare ↔ x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1 := by rfl

private lemma measurableSet_box_sets {s₀ s₁ : Set ℝ} (h₀ : MeasurableSet s₀)
    (h₁ : MeasurableSet s₁) : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s₀ ∧ x 1 ∈ s₁} :=
  (h₀.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (h₁.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)

private lemma volume_box_sets {s₀ s₁ : Set ℝ} (h₀ : MeasurableSet s₀) (h₁ : MeasurableSet s₁) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x | x 0 ∈ s₀ ∧ x 1 ∈ s₁} =
      volume s₀ * volume s₁ := by
  let rect : Set (Fin 2 → ℝ) := univ.pi fun i ↦ if i = 0 then s₀ else s₁
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s₀ ∧ x 1 ∈ s₁} := by
    ext x; simp [rect, Fin.forall_fin_two]
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by split_ifs <;> assumption).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _; rw [Measure.pi_pi]
  simp [Fin.prod_univ_two]

private lemma volume_box_Icc (a₀ b₀ a₁ b₁ : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {x | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁} =
      ENNReal.ofReal (b₀ - a₀) * ENNReal.ofReal (b₁ - a₁) := by
  rw [volume_box_sets measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]

/-- `unitSquare` is Borel measurable. -/
theorem unitSquare_measurableSet : MeasurableSet unitSquare :=
  measurableSet_box_sets measurableSet_Icc measurableSet_Icc

/-- The Lebesgue measure of `unitSquare` is `1`. -/
@[simp]
theorem volume_unitSquare : (volume : Measure (EuclideanSpace ℝ (Fin 2))) unitSquare = 1 := by
  rw [unitSquare_def, volume_box_Icc]; norm_num

/-- `μ` has density `f` on `unitSquare` bounded between `ε₁ > 0` and `ε₂ ≥ ε₁`. -/
def HasBoundedUnitSquareDensity (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ε₁ ε₂ : ℝ) : Prop :=
  0 < ε₁ ∧ ε₁ ≤ ε₂ ∧ Measurable f ∧ (∀ x ∈ unitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂) ∧
    μ = (volume.restrict unitSquare).withDensity (fun x ↦ ENNReal.ofReal (f x))

@[grind =]
theorem hasBoundedUnitSquareDensity_iff (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ε₁ ε₂ : ℝ) :
    HasBoundedUnitSquareDensity μ f ε₁ ε₂ ↔
      0 < ε₁ ∧ ε₁ ≤ ε₂ ∧ Measurable f ∧ (∀ x ∈ unitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂) ∧
        μ = (volume.restrict unitSquare).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

/-- `volume.restrict unitSquare` has constant density `1` on `unitSquare` with `ε₁ = ε₂ = 1`. -/
theorem hasBoundedUnitSquareDensity_uniform :
    HasBoundedUnitSquareDensity (volume.restrict unitSquare) (fun _ ↦ 1) 1 1 :=
  ⟨one_pos, le_rfl, measurable_const, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, by simp⟩

/-- `volume.restrict unitSquare` is a probability measure. -/
instance instIsProbabilityMeasureRestrictUnitSquare :
    IsProbabilityMeasure (volume.restrict unitSquare) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitSquare]⟩

private lemma volume_inter_unitSquare_ne_top (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (s ∩ unitSquare) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
    (measure_mono inter_subset_right)

private lemma isFiniteMeasure_of_hasBoundedUnitSquareDensity
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) : IsFiniteMeasure μ := by
  rcases hμ with ⟨_, _, _, hb, rfl⟩; refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono_ae <| (ae_restrict_mem unitSquare_measurableSet).mono
    fun x hx ↦ ENNReal.ofReal_le_ofReal (hb x hx).2) ?_
  rw [lintegral_const, Measure.restrict_apply_univ, volume_unitSquare, mul_one]
  exact ENNReal.ofReal_lt_top

/-- Under `HasBoundedUnitSquareDensity`, `unitSquareᶜ` has `μ`-measure zero. -/
theorem measure_compl_unitSquare_eq_zero {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) : μ unitSquareᶜ = 0 := by
  rcases hμ with ⟨_, _, _, _, rfl⟩
  exact withDensity_absolutelyContinuous _ _ <| by
    rw [Measure.restrict_apply unitSquare_measurableSet.compl, compl_inter_self, measure_empty]

/-- Lower bound on `μ.real s` for measurable `s` under `HasBoundedUnitSquareDensity`. -/
theorem measureReal_ge_of_hasBoundedUnitSquareDensity {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s) :
    ε₁ * (volume (s ∩ unitSquare)).toReal ≤ μ.real s := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_hasBoundedUnitSquareDensity hμ
  rcases hμ with ⟨hε₁, _, _, hb, rfl⟩
  have hle : ENNReal.ofReal ε₁ * volume (s ∩ unitSquare) ≤
      ((volume.restrict unitSquare).withDensity (fun x ↦ ENNReal.ofReal (f x))) s := by
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, ← setLIntegral_const]
    exact setLIntegral_mono' (hs.inter unitSquare_measurableSet) fun x hx ↦
      ENNReal.ofReal_le_ofReal (hb x hx.2).1
  rw [measureReal_def]; have hto := ENNReal.toReal_mono (measure_ne_top _ s) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε₁.le] at hto

/-- Upper bound on `μ.real s` for measurable `s` under `HasBoundedUnitSquareDensity`. -/
theorem measureReal_le_of_hasBoundedUnitSquareDensity {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s) :
    μ.real s ≤ ε₂ * (volume (s ∩ unitSquare)).toReal := by
  rcases hμ with ⟨hε₁, hε₁₂, _, hb, rfl⟩
  have hle : ((volume.restrict unitSquare).withDensity (fun x ↦ ENNReal.ofReal (f x))) s ≤
      ENNReal.ofReal ε₂ * volume (s ∩ unitSquare) := by
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, ← setLIntegral_const]
    exact setLIntegral_mono' (hs.inter unitSquare_measurableSet) fun x hx ↦
      ENNReal.ofReal_le_ofReal (hb x hx.2).2
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_inter_unitSquare_ne_top s)) hle
  rw [measureReal_def]; rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hε₁.le.trans hε₁₂)] at hto

/-- Any two points in `unitSquare` have Euclidean distance at most $\sqrt{2}$. -/
theorem dist_le_sqrt_two_of_mem_unitSquare {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquare) (hy : y ∈ unitSquare) : dist x y ≤ Real.sqrt 2 := by
  rw [EuclideanSpace.dist_eq]; rcases hx with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases hy with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  refine Real.sqrt_le_sqrt ?_; simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]; nlinarith

/-- Lebesgue area upper bound for a closed ball intersected with `unitSquare`. -/
theorem volume_closedBall_inter_unitSquare_le (x : EuclideanSpace ℝ (Fin 2)) {y : ℝ} (hy : 0 ≤ y) :
    (volume (Metric.closedBall x y ∩ unitSquare)).toReal ≤ Real.pi * y ^ 2 := by
  have hfin : volume (Metric.closedBall x y) ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono hfin
    (measure_mono (inter_subset_left : Metric.closedBall x y ∩ unitSquare ⊆ Metric.closedBall x y))
  rwa [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hy, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm] at hto

/-- Lebesgue area lower bound `(1 / 2) * y ^ 2` for `Metric.closedBall x y ∩ unitSquare` when
`x ∈ unitSquare` and `0 ≤ y ≤ 1 / 2`, via an inward square of side `y / √2`. -/
theorem volume_closedBall_inter_unitSquare_ge {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquare) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    (1 / 2 : ℝ) * y ^ 2 ≤ (volume (Metric.closedBall x y ∩ unitSquare)).toReal := by
  set r : ℝ := y / Real.sqrt 2; have hr0 : 0 ≤ r := div_nonneg hy0 (Real.sqrt_nonneg 2)
  have hr1 : r ≤ 1 / 2 := (div_le_self hy0 (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))).trans hy1
  let a : Fin 2 → ℝ := fun i ↦ if x i ≤ 1 / 2 then x i else x i - r
  let b : Fin 2 → ℝ := fun i ↦ if x i ≤ 1 / 2 then x i + r else x i
  have hcoord (i : Fin 2) (hxi : x i ∈ Set.Icc 0 1) :
      Set.Icc (a i) (b i) ⊆ Set.Icc 0 1 ∧ b i - a i = r ∧
        ∀ t ∈ Set.Icc (a i) (b i), |t - x i| ≤ r := by
    dsimp only [a, b]; split_ifs with h
    · exact ⟨fun _ ht ↦ ⟨hxi.1.trans ht.1, ht.2.trans (by linarith)⟩, by ring,
        fun _ ht ↦ abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · exact ⟨fun _ ht ↦ ⟨by linarith [ht.1, not_le.mp h, hr1], ht.2.trans hxi.2⟩, by ring,
        fun _ ht ↦ abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hc0 := hcoord 0 hx.1; have hc1 := hcoord 1 hx.2
  have hsub : {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Icc (a 0) (b 0) ∧
      z 1 ∈ Set.Icc (a 1) (b 1)} ⊆ Metric.closedBall x y ∩ unitSquare := by
    intro z hz; refine ⟨?_, ⟨hc0.1 hz.1, hc1.1 hz.2⟩⟩
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hsq (i : Fin 2) (hi : |z i - x i| ≤ r) : dist (z i) (x i) ^ 2 ≤ r ^ 2 := by
      rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    exact (Real.sqrt_le_sqrt ((add_le_add (hsq 0 (hc0.2.2 _ hz.1))
      (hsq 1 (hc1.2.2 _ hz.2))).trans_eq (by
        dsimp [r]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring))).trans_eq (Real.sqrt_sq hy0)
  have hvol_box : volume {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Icc (a 0) (b 0) ∧
      z 1 ∈ Set.Icc (a 1) (b 1)} = ENNReal.ofReal ((1 / 2 : ℝ) * y ^ 2) := by
    rw [volume_box_Icc, hc0.2.1, hc1.2.1, ← ENNReal.ofReal_mul hr0]
    congr 1; dsimp [r]; rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hto := ENNReal.toReal_mono (volume_inter_unitSquare_ne_top _) (measure_mono hsub)
  rwa [hvol_box, ENNReal.toReal_ofReal (by positivity)] at hto

private lemma prod_closedBall_measure {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] (y : ℝ) :
    (μ.prod μ) {p | dist p.1 p.2 ≤ y} = ∫⁻ x, μ (Metric.closedBall x y) ∂μ := by
  rw [Measure.prod_apply (measurableSet_le continuous_dist.measurable measurable_const)]
  exact lintegral_congr fun x ↦ by congr 1; ext z; simp [Metric.mem_closedBall, dist_comm]

private lemma prob_dist_le_ge_nonneg {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} [IsProbabilityMeasure μ]
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    (ε₁ / 2) * y ^ 2 ≤ (μ.prod μ).real {p | dist p.1 p.2 ≤ y} := by
  have hε₁_pos : 0 < ε₁ := hμ.1
  have hae_le : ∀ᵐ x ∂μ, ENNReal.ofReal ((ε₁ / 2) * y ^ 2) ≤ μ (Metric.closedBall x y) := by
    filter_upwards [ae_iff.mpr (measure_compl_unitSquare_eq_zero hμ)] with x hx
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have hlow : (ε₁ / 2) * y ^ 2 ≤ μ.real (Metric.closedBall x y) :=
      ((by ring : (ε₁ / 2) * y ^ 2 = ε₁ * ((1 / 2 : ℝ) * y ^ 2)).trans_le
        (mul_le_mul_of_nonneg_left (volume_closedBall_inter_unitSquare_ge hx hy0 hy1)
          hε₁_pos.le)).trans (measureReal_ge_of_hasBoundedUnitSquareDensity hμ
            Metric.isClosed_closedBall.measurableSet)
    exact ENNReal.ofReal_le_ofReal hlow
  have hmeas_le : ENNReal.ofReal ((ε₁ / 2) * y ^ 2) ≤ (μ.prod μ) {p | dist p.1 p.2 ≤ y} := by
    rw [prod_closedBall_measure]
    exact (by rw [lintegral_const, measure_univ, mul_one] :
      ENNReal.ofReal ((ε₁ / 2) * y ^ 2) = ∫⁻ _, ENNReal.ofReal ((ε₁ / 2) * y ^ 2) ∂μ).trans_le
      (lintegral_mono_ae hae_le)
  rw [measureReal_def]; have hto := ENNReal.toReal_mono (measure_ne_top (μ.prod μ) _) hmeas_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Lower bound on `(μ.prod μ).real {p | dist p.1 p.2 ≤ y}` for `0 < y < 1 / 2`. -/
theorem prob_dist_le_ge {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} [IsProbabilityMeasure μ]
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    (ε₁ / 2) * y ^ 2 ≤ (μ.prod μ).real {p | dist p.1 p.2 ≤ y} :=
  prob_dist_le_ge_nonneg hμ hy0.le hy1.le

/-- Lower bound on `(μ.prod μ).real {p | dist p.1 p.2 < y}` for `0 < y < 1 / 2`. -/
theorem prob_dist_lt_ge {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} [IsProbabilityMeasure μ]
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    (ε₁ / 2) * (y / 2) ^ 2 ≤ (μ.prod μ).real {p | dist p.1 p.2 < y} :=
  (prob_dist_le_ge hμ (by positivity : 0 < y / 2) (by linarith)).trans
    (measureReal_mono fun _ (hp : dist _ _ ≤ y / 2) ↦ lt_of_le_of_lt hp (by linarith))

private lemma prob_dist_le_le_nonneg {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} [IsProbabilityMeasure μ]
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) {y : ℝ} (hy : 0 ≤ y) :
    (μ.prod μ).real {p | dist p.1 p.2 ≤ y} ≤ (ε₂ * Real.pi) * y ^ 2 := by
  have hε₂_nn : 0 ≤ ε₂ := hμ.1.le.trans hμ.2.1
  have hbound : ∀ x, μ (Metric.closedBall x y) ≤ ENNReal.ofReal ((ε₂ * Real.pi) * y ^ 2) :=
    fun x ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Metric.closedBall x y))]
      exact ENNReal.ofReal_le_ofReal (((measureReal_le_of_hasBoundedUnitSquareDensity hμ
        Metric.isClosed_closedBall.measurableSet).trans (mul_le_mul_of_nonneg_left
        (volume_closedBall_inter_unitSquare_le x hy) hε₂_nn)).trans_eq (by ring))
  have hmeas_le : (μ.prod μ) {p | dist p.1 p.2 ≤ y} ≤
      ENNReal.ofReal ((ε₂ * Real.pi) * y ^ 2) := by
    rw [prod_closedBall_measure]
    exact (lintegral_mono hbound).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  rw [measureReal_def]; have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Upper bound on `(μ.prod μ).real {p | dist p.1 p.2 ≤ y}` for `0 < y`. -/
theorem prob_dist_le_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} [IsProbabilityMeasure μ]
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) {y : ℝ} (hy : 0 < y) :
    (μ.prod μ).real {p | dist p.1 p.2 ≤ y} ≤ (ε₂ * Real.pi) * y ^ 2 :=
  prob_dist_le_le_nonneg hμ hy.le

/-- Upper bound on `(μ.prod μ).real {p | dist p.1 p.2 < y}` for `0 < y`. -/
theorem prob_dist_lt_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} [IsProbabilityMeasure μ]
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) {y : ℝ} (hy : 0 < y) :
    (μ.prod μ).real {p | dist p.1 p.2 < y} ≤ (ε₂ * Real.pi) * y ^ 2 :=
  (measureReal_mono fun _ hp ↦ le_of_lt (hp : dist _ _ < y)).trans (prob_dist_le_le hμ hy)

/-- Two independent draws from `μ` almost surely have strictly positive distance. -/
theorem ae_dist_pos {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} [IsProbabilityMeasure μ]
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) : ∀ᵐ p ∂(μ.prod μ), 0 < dist p.1 p.2 := by
  have hreal : (μ.prod μ).real {p | dist p.1 p.2 ≤ 0} = 0 :=
    le_antisymm (by simpa using prob_dist_le_le_nonneg hμ (y := 0) le_rfl) measureReal_nonneg
  rw [measureReal_eq_zero_iff (measure_ne_top _ _)] at hreal
  rw [ae_iff]; convert hreal using 2; simp

private def gridInterval (m k : ℕ) : Set ℝ :=
  if k + 1 < m then Set.Ico ((k : ℝ) / m) ((k + 1 : ℝ) / m)
  else Set.Icc ((k : ℝ) / m) ((k + 1 : ℝ) / m)

private lemma gridInterval_measurableSet (m k : ℕ) : MeasurableSet (gridInterval m k) := by
  dsimp [gridInterval]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

private lemma gridInterval_subset_closed {m k : ℕ} :
    gridInterval m k ⊆ Set.Icc ((k : ℝ) / m) ((k + 1 : ℝ) / m) := by
  dsimp [gridInterval]; split_ifs <;> [exact Set.Ico_subset_Icc_self; exact Subset.rfl]

private lemma gridInterval_subset_Icc {m k : ℕ} (hk : k < m) :
    gridInterval m k ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht ↦
  ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) / m).trans (gridInterval_subset_closed ht).1,
    (gridInterval_subset_closed ht).2.trans
      ((div_le_one (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hk))).mpr
        (by exact_mod_cast hk))⟩

private lemma gridInterval_disjoint {m k₁ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m) (hne : k₁ ≠ k₂) :
    Disjoint (gridInterval m k₁) (gridInterval m k₂) := by
  wlog hlt : k₁ < k₂
  · exact (this hk₂ hk₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k₂) hk₂)
  rw [disjoint_left]; intro t ht₁ ht₂
  dsimp [gridInterval] at ht₁; simp [lt_of_le_of_lt hlt hk₂] at ht₁
  have hle : ((k₁ : ℝ) + 1) / m ≤ (k₂ : ℝ) / m :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlt) hm0.le
  linarith [ht₁.2, (gridInterval_subset_closed ht₂).1]

private lemma exists_mem_gridInterval {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin m, t ∈ gridInterval m k.1 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · refine ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, ?_⟩
    dsimp [gridInterval]; simp only [Nat.sub_add_cancel hm, lt_self_iff_false, ↓reduceIte,
      Nat.cast_sub hm, Nat.cast_one]
    rw [show ((m : ℝ) - 1 + 1) / m = 1 from by field_simp [hm0.ne']; ring]
    exact ⟨(div_le_one hm0).mpr (by linarith), le_rfl⟩
  · set k := Nat.floor (t * m)
    have hk_le : (k : ℝ) ≤ t * m := Nat.floor_le (mul_nonneg ht.1 hm0.le)
    have hlt_k1 : t * m < (k : ℝ) + 1 := Nat.lt_floor_add_one (t * m)
    have hkm : k < m := by
      rw [← @Nat.cast_lt ℝ]; exact hk_le.trans_lt ((mul_lt_iff_lt_one_left hm0).mpr ht1)
    refine ⟨⟨k, hkm⟩, ?_⟩
    dsimp [gridInterval]; split_ifs <;> exact ⟨(div_le_iff₀ hm0).mpr hk_le,
      by first | exact (lt_div_iff₀ hm0).mpr hlt_k1 | exact ((lt_div_iff₀ hm0).mpr hlt_k1).le⟩

private lemma volume_gridInterval {m k : ℕ} (hm : 1 ≤ m) :
    volume (gridInterval m k) = ENNReal.ofReal (1 / (m : ℝ)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub : ((k : ℝ) + 1) / m - (k : ℝ) / m = 1 / m := by ring
  dsimp [gridInterval]; split_ifs <;> [rw [Real.volume_Ico, hsub]; rw [Real.volume_Icc, hsub]]

private def snakeRow (m i : ℕ) : ℕ := i / m
private def snakeCol (m i : ℕ) : ℕ := if (i / m) % 2 = 0 then i % m else m - 1 - i % m

private lemma pos_of_fin_mul {m : ℕ} (i : Fin (m * m)) : 0 < m := by
  by_contra h; have : m = 0 := by omega
  subst this; exact Fin.elim0 i

private lemma snakeRow_lt {m : ℕ} {i : Fin (m * m)} : snakeRow m i.1 < m :=
  Nat.div_lt_of_lt_mul i.2

private lemma snakeCol_lt {m : ℕ} {i : Fin (m * m)} : snakeCol m i.1 < m := by
  have hm0 := pos_of_fin_mul i; have hmod := Nat.mod_lt i.1 hm0
  dsimp [snakeCol]; split_ifs <;> omega

/-- The `i`-th cell (`i : Fin (m * m)`) in the boustrophedon `m × m` partition of `unitSquare`. -/
def gridCell (m : ℕ) (i : Fin (m * m)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  let r := i.1 / m; let c := i.1 % m
  let col := if r % 2 = 0 then c else m - 1 - c
  {x | (if col + 1 < m then x 0 ∈ Set.Ico ((col : ℝ) / m) ((col + 1 : ℝ) / m)
        else x 0 ∈ Set.Icc ((col : ℝ) / m) ((col + 1 : ℝ) / m)) ∧
       (if r + 1 < m then x 1 ∈ Set.Ico ((r : ℝ) / m) ((r + 1 : ℝ) / m)
        else x 1 ∈ Set.Icc ((r : ℝ) / m) ((r + 1 : ℝ) / m))}

theorem gridCell_def (m : ℕ) (i : Fin (m * m)) :
    gridCell m i =
      let r := i.1 / m; let c := i.1 % m
      let col := if r % 2 = 0 then c else m - 1 - c
      {x : EuclideanSpace ℝ (Fin 2) |
        (if col + 1 < m then x 0 ∈ Set.Ico ((col : ℝ) / m) ((col + 1 : ℝ) / m)
         else x 0 ∈ Set.Icc ((col : ℝ) / m) ((col + 1 : ℝ) / m)) ∧
        (if r + 1 < m then x 1 ∈ Set.Ico ((r : ℝ) / m) ((r + 1 : ℝ) / m)
         else x 1 ∈ Set.Icc ((r : ℝ) / m) ((r + 1 : ℝ) / m))} := by rfl

private lemma gridCell_eq_box (m : ℕ) (i : Fin (m * m)) :
    gridCell m i = {x | x 0 ∈ gridInterval m (snakeCol m i.1) ∧
      x 1 ∈ gridInterval m (snakeRow m i.1)} := by
  ext x; dsimp [gridCell, gridInterval, snakeCol, snakeRow]
  by_cases hc : (if i.1 / m % 2 = 0 then i.1 % m else m - 1 - i.1 % m) + 1 < m <;>
    by_cases hr : i.1 / m + 1 < m <;> simp [hc, hr]

/-- Every grid cell `gridCell m i` is contained in `unitSquare`. -/
theorem gridCell_subset_unitSquare {m : ℕ} (i : Fin (m * m)) : gridCell m i ⊆ unitSquare := by
  rw [gridCell_eq_box]
  exact fun _ hx ↦ ⟨gridInterval_subset_Icc snakeCol_lt hx.1,
    gridInterval_subset_Icc snakeRow_lt hx.2⟩

/-- Every grid cell `gridCell m i` is Borel measurable. -/
theorem gridCell_measurableSet (m : ℕ) (i : Fin (m * m)) : MeasurableSet (gridCell m i) := by
  rw [gridCell_eq_box]
  exact measurableSet_box_sets (gridInterval_measurableSet _ _) (gridInterval_measurableSet _ _)

/-- Distinct grid cells `gridCell m i` and `gridCell m j` are disjoint. -/
theorem pairwise_disjoint_gridCell (m : ℕ) : Pairwise (Disjoint on gridCell m) := by
  intro i j hij; dsimp only [onFun]; rw [gridCell_eq_box, gridCell_eq_box, disjoint_left]
  intro x hxi hxj; by_cases hrow : snakeRow m i.1 = snakeRow m j.1
  · have hcol_ne : snakeCol m i.1 ≠ snakeCol m j.1 := by
      have hm0 := pos_of_fin_mul i; dsimp [snakeRow] at hrow; dsimp [snakeCol]
      have hdm1 := Nat.div_add_mod i.1 m; have hdm2 := Nat.div_add_mod j.1 m
      have hmod : i.1 % m ≠ j.1 % m := fun hc ↦ hij (Fin.ext (by rw [hrow] at hdm1; linarith))
      have hc1 := Nat.mod_lt i.1 hm0; have hc2 := Nat.mod_lt j.1 hm0
      rw [← hrow]; split_ifs <;> omega
    exact (gridInterval_disjoint (snakeCol_lt (i := i)) (snakeCol_lt (i := j))
      hcol_ne).notMem_of_mem_left hxi.1 hxj.1
  · exact (gridInterval_disjoint (snakeRow_lt (i := i)) (snakeRow_lt (i := j))
      hrow).notMem_of_mem_left hxi.2 hxj.2

/-- For `1 ≤ m`, the `m * m` grid cells cover `unitSquare`. -/
theorem iUnion_gridCell_eq_unitSquare {m : ℕ} (hm : 1 ≤ m) :
    ⋃ i : Fin (m * m), gridCell m i = unitSquare := by
  refine Subset.antisymm (iUnion_subset fun i ↦ gridCell_subset_unitSquare i) fun x hx ↦ ?_
  obtain ⟨col, hcol⟩ := exists_mem_gridInterval hm hx.1
  obtain ⟨r, hr⟩ := exists_mem_gridInterval hm hx.2
  let c : ℕ := if r.1 % 2 = 0 then col.1 else m - 1 - col.1
  have hc : c < m := by dsimp [c]; split_ifs <;> omega
  refine mem_iUnion.mpr ⟨⟨r.1 * m + c, by nlinarith [r.2]⟩, ?_⟩; rw [gridCell_eq_box]
  have hrow_eq : snakeRow m (r.1 * m + c) = r.1 := by
    dsimp [snakeRow]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hc, zero_add]
  have hcol_eq : snakeCol m (r.1 * m + c) = col.1 := by
    have hmod : (r.1 * m + c) % m = c := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    dsimp [snakeCol]; rw [show (r.1 * m + c) / m = r.1 from hrow_eq, hmod]; dsimp [c]
    split_ifs <;> omega
  rw [hcol_eq, hrow_eq]; exact ⟨hcol, hr⟩

/-- The Lebesgue area of `gridCell m i` is `1 / (m : ℝ) ^ 2`. -/
theorem volume_gridCell {m : ℕ} (i : Fin (m * m)) :
    (volume (gridCell m i)).toReal = 1 / (m : ℝ) ^ 2 := by
  have hm := pos_of_fin_mul i
  rw [gridCell_eq_box, volume_box_sets (gridInterval_measurableSet _ _)
    (gridInterval_measurableSet _ _), volume_gridInterval hm, volume_gridInterval hm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Under `HasBoundedUnitSquareDensity`, `μ.real (gridCell m i) ∈ [ε₁ / m ^ 2, ε₂ / m ^ 2]`. -/
theorem measureReal_gridCell_bounds {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    {m : ℕ} (i : Fin (m * m)) :
    ε₁ / (m : ℝ) ^ 2 ≤ μ.real (gridCell m i) ∧ μ.real (gridCell m i) ≤ ε₂ / (m : ℝ) ^ 2 := by
  have hinter : gridCell m i ∩ unitSquare = gridCell m i :=
    inter_eq_left.mpr (gridCell_subset_unitSquare i)
  have hge := measureReal_ge_of_hasBoundedUnitSquareDensity hμ (gridCell_measurableSet m i)
  have hle := measureReal_le_of_hasBoundedUnitSquareDensity hμ (gridCell_measurableSet m i)
  rw [hinter, volume_gridCell] at hge hle
  exact ⟨by simpa [div_eq_mul_inv] using hge, by simpa [div_eq_mul_inv] using hle⟩

private lemma dist_coord_same_le {m k : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (ha : a ∈ gridInterval m k) (hb : b ∈ gridInterval m k) : dist a b ≤ 1 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha' := gridInterval_subset_closed ha; have hb' := gridInterval_subset_closed hb
  have hd : ((k : ℝ) + 1) / m - (k : ℝ) / m = 1 / m := by ring
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith [ha'.1, hb'.2], by linarith [ha'.2, hb'.1]⟩

private lemma dist_coord_step_le {m k₁ k₂ : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (ha : a ∈ gridInterval m k₁) (hb : b ∈ gridInterval m k₂)
    (hk : k₂ = k₁ + 1 ∨ k₁ = k₂ + 1) : dist a b ≤ 2 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m : (0 : ℝ) ≤ 2 / m := by positivity
  have ha' := gridInterval_subset_closed ha; have hb' := gridInterval_subset_closed hb
  rw [Real.dist_eq, abs_le]; rcases hk with rfl | rfl
  · push_cast at hb'; have h1 : ((k₁ : ℝ) + 1 + 1) / m - (k₁ : ℝ) / m = 2 / m := by ring
    exact ⟨by linarith [ha'.1, hb'.2], by linarith [ha'.2, hb'.1, h2m]⟩
  · push_cast at ha'; have h1 : ((k₂ : ℝ) + 1 + 1) / m - (k₂ : ℝ) / m = 2 / m := by ring
    exact ⟨by linarith [ha'.1, hb'.2, h2m], by linarith [ha'.2, hb'.1]⟩

private lemma dist_le_sqrt_div_of_coord_le {m : ℕ} (hm : 1 ≤ m)
    {x y : EuclideanSpace ℝ (Fin 2)} {a b s : ℝ} (h0 : dist (x 0) (y 0) ≤ a / m)
    (h1 : dist (x 1) (y 1) ≤ b / m) (hs : a ^ 2 + b ^ 2 = s) :
    dist x y ≤ Real.sqrt s / m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hsq : dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2 ≤ s / (m : ℝ) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (dist_nonneg (x := x 0) (y := y 0)) h0 2,
      pow_le_pow_left₀ (dist_nonneg (x := x 1) (y := y 1)) h1 2,
      show (a / (m : ℝ)) ^ 2 + (b / (m : ℝ)) ^ 2 = s / (m : ℝ) ^ 2 by rw [← hs]; ring]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by
    rw [Real.sqrt_div (by rw [← hs]; positivity), Real.sqrt_sq hm0.le])

/-- Two points in the same grid cell `gridCell m i` are at distance at most `√2 / m`. -/
theorem dist_le_of_mem_gridCell {m : ℕ} {i : Fin (m * m)} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gridCell m i) (hy : y ∈ gridCell m i) : dist x y ≤ Real.sqrt 2 / m := by
  have hm := pos_of_fin_mul i; rw [gridCell_eq_box] at hx hy
  exact dist_le_sqrt_div_of_coord_le hm (dist_coord_same_le hm hx.1 hy.1)
    (dist_coord_same_le hm hx.2 hy.2) (by norm_num)

/-- Points in snake-adjacent grid cells `gridCell m i` and `gridCell m ⟨i + 1, hi⟩` are at
distance at most `√5 / m`. -/
theorem dist_le_of_mem_adjacent_gridCell {m : ℕ} {i : Fin (m * m)} (hi : i.1 + 1 < m * m)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridCell m i)
    (hy : y ∈ gridCell m ⟨i.1 + 1, hi⟩) : dist x y ≤ Real.sqrt 5 / m := by
  have hm := pos_of_fin_mul i; rw [gridCell_eq_box] at hx hy
  set r₁ := snakeRow m i.1; set r₂ := snakeRow m (i.1 + 1)
  set c₁ := snakeCol m i.1; set c₂ := snakeCol m (i.1 + 1)
  have hsteps : (r₂ = r₁ ∧ (c₂ = c₁ + 1 ∨ c₁ = c₂ + 1)) ∨ (c₂ = c₁ ∧ r₂ = r₁ + 1) := by
    dsimp [r₁, r₂, c₁, c₂, snakeRow, snakeCol]
    have hdm : i.1 = m * (i.1 / m) + i.1 % m := (Nat.div_add_mod i.1 m).symm
    by_cases hmod : i.1 % m + 1 < m
    · left
      rw [show (i.1 + 1) / m = i.1 / m from by
          rw [show i.1 + 1 = m * (i.1 / m) + (i.1 % m + 1) by omega, Nat.mul_add_div hm,
            Nat.div_eq_of_lt hmod, add_zero],
        show (i.1 + 1) % m = i.1 % m + 1 from by
          rw [show i.1 + 1 = m * (i.1 / m) + (i.1 % m + 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hmod]]
      refine ⟨rfl, ?_⟩; split_ifs <;> [left; right] <;> omega
    · right
      have hmod_eq : i.1 % m = m - 1 := by have := Nat.mod_lt i.1 hm; omega
      have hmul : i.1 + 1 = m * (i.1 / m + 1) := by rw [mul_add, mul_one]; omega
      rw [show (i.1 + 1) / m = i.1 / m + 1 from by rw [hmul, Nat.mul_div_right _ hm],
        show (i.1 + 1) % m = 0 from by rw [hmul, Nat.mul_mod_right], hmod_eq]
      refine ⟨?_, rfl⟩
      by_cases hp : (i.1 / m) % 2 = 0
      · have hp2 : (i.1 / m + 1) % 2 ≠ 0 := by omega
        simp [hp, hp2]
      · have hp2 : (i.1 / m + 1) % 2 = 0 := by omega
        simp [hp, hp2]
  rcases hsteps with ⟨hr, hc⟩ | ⟨hc, hr⟩
  · exact dist_le_sqrt_div_of_coord_le hm (dist_coord_step_le hm hx.1 hy.1 hc)
      (dist_coord_same_le hm hx.2 (hr ▸ hy.2)) (by norm_num)
  · exact dist_le_sqrt_div_of_coord_le hm (dist_coord_same_le hm hx.1 (hc ▸ hy.1))
      (dist_coord_step_le hm hx.2 hy.2 (Or.inl hr)) (by norm_num)

/-- Points in snake-adjacent grid cells `gridCell m i` and `gridCell m ⟨i + 1, hi⟩` are at
distance at most `4 / m`. -/
theorem dist_le_four_div_of_mem_adjacent_gridCell {m : ℕ} {i : Fin (m * m)}
    (hi : i.1 + 1 < m * m) {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridCell m i)
    (hy : y ∈ gridCell m ⟨i.1 + 1, hi⟩) : dist x y ≤ 4 / m :=
  (dist_le_of_mem_adjacent_gridCell hi hx hy).trans <| div_le_div_of_nonneg_right
    ((Real.sqrt_le_sqrt (by norm_num : (5 : ℝ) ≤ 16)).trans_eq
      (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]))
    (Nat.cast_nonneg m)

/-- For any `0 < s ≤ 1 / 2`, there exists `m ≥ 1` with `1 / m ∈ [s, 2 * s)`. -/
theorem exists_grid_side_in_Ico {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) :
    ∃ m : ℕ, 1 ≤ m ∧ s ≤ 1 / (m : ℝ) ∧ 1 / (m : ℝ) < 2 * s := by
  set m := Nat.floor (1 / s)
  have h2le : (2 : ℝ) ≤ 1 / s := (le_div_iff₀ hs0).mpr (by linarith)
  have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast h2le)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_le : (m : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  refine ⟨m, by omega, (le_div_iff₀ hm_pos).mpr (by rwa [mul_comm, ← le_div_iff₀ hs0]), ?_⟩
  have hlt := Nat.lt_floor_add_one (1 / s); have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have h1 : 1 / (2 * s) < (m : ℝ) := by rw [show 1 / (2 * s) = (1 / s) / 2 by ring]; linarith
  rw [div_lt_iff₀ hm_pos, mul_comm (2 * s) (m : ℝ)]
  exact (div_lt_iff₀ (by positivity : 0 < 2 * s)).mp h1

/-- The spatial MAST cost factor $d(x, y)^{-\alpha}$. -/
def spatialMastFactor (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ := dist x y ^ (-α)

theorem spatialMastFactor_def (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    spatialMastFactor α x y = dist x y ^ (-α) := by rfl

/-- The spatial MST cost factor $(d(x, y) / \sqrt{2})^{\alpha}$. -/
def spatialMstFactor (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (dist x y / Real.sqrt 2) ^ α

theorem spatialMstFactor_def (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    spatialMstFactor α x y = (dist x y / Real.sqrt 2) ^ α := by rfl

private lemma spatialMastFactor_nonneg (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ spatialMastFactor α x y := Real.rpow_nonneg dist_nonneg _

private lemma dist_lt_of_lt_spatialMastFactor {α x : ℝ} (hα : 0 < α) (hx : 0 < x)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp : x < spatialMastFactor α p₁ p₂) :
    dist p₁ p₂ < x ^ (-(1 / α)) := by
  have hpos : 0 < dist p₁ p₂ := by
    by_contra h0; dsimp [spatialMastFactor] at hp
    rw [le_antisymm (not_lt.mp h0) dist_nonneg, Real.zero_rpow (by linarith)] at hp; linarith
  have hpow : x < dist p₁ p₂ ^ (-α) := hp; rw [Real.rpow_neg dist_nonneg] at hpow
  have hlt := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hpos α).le
    ((lt_inv_comm₀ hx (Real.rpow_pos_of_pos hpos α)).mp hpow) (by positivity : 0 < 1 / α)
  rwa [← Real.rpow_mul hpos.le, mul_one_div_cancel hα.ne', Real.rpow_one,
    Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at hlt

/-- Tail upper bound for `spatialMastFactor`:
`(μ.prod μ).real {p | x < spatialMastFactor α p.1 p.2} ≤ (ε₂ * π) * x ^ (-2 / α)`. -/
theorem spatialMastFactor_tail_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ α x : ℝ} [IsProbabilityMeasure μ]
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) (hα : 0 < α) (hx : 0 < x) :
    (μ.prod μ).real {p | x < spatialMastFactor α p.1 p.2} ≤
      (ε₂ * Real.pi) * x ^ (-(2 / α)) := by
  refine ((measureReal_mono fun _ hp ↦ dist_lt_of_lt_spatialMastFactor hα hx hp).trans
    (prob_dist_lt_le hμ (Real.rpow_pos_of_pos hx _))).trans_eq ?_
  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

private lemma measureReal_iUnion_le_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (E : ℕ → Set Ω) (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hg : Summable g)
    (hE : ∀ k, P.real (E k) ≤ g k) : P.real (⋃ k : ℕ, E k) ≤ ∑' k : ℕ, g k := by
  have h1 : P (⋃ k : ℕ, E k) ≤ ∑' k : ℕ, ENNReal.ofReal (g k) :=
    (measure_iUnion_le E).trans (tsum_le_tsum fun k ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E k))]; exact ENNReal.ofReal_le_ofReal (hE k))
  rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hg] at h1; rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hg0))

/-- For `0 < α < 1`, `(spatialMastFactor α p.1 p.2) ^ 2` is integrable under `μ.prod μ`. -/
theorem integrable_sq_spatialMastFactor {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ α : ℝ} [IsProbabilityMeasure μ]
    (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂) (hα0 : 0 < α) (hα1 : α < 1) :
    Integrable (fun p ↦ (spatialMastFactor α p.1 p.2) ^ 2) (μ.prod μ) := by
  let g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ (spatialMastFactor α p.1 p.2) ^ 2
  have hg_meas : Measurable g := (continuous_dist.measurable.pow_const _).pow_const 2
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩; change ∫⁻ p, ‖g p‖ₑ ∂(μ.prod μ) < ⊤
  simp_rw [show ∀ p, ‖g p‖ₑ = ENNReal.ofReal (g p) from fun p ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
  rw [lintegral_eq_lintegral_meas_lt (μ.prod μ) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hg_meas.aemeasurable]
  have h1 : ∫⁻ t in Set.Ioc (0 : ℝ) 1, (μ.prod μ) {p | t < g p} ∂volume < ⊤ :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ (measure_mono (subset_univ _)).trans_eq
      measure_univ).trans_lt (by
        rw [setLIntegral_const, one_mul, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  have hε₂_nn : 0 ≤ ε₂ := hμ.1.le.trans hμ.2.1
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ (ε₂ * Real.pi) * t ^ (-(1 / α))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by rw [neg_lt_neg_iff, one_lt_div hα0]; exact hα1 :
      -(1 / α) < -1) zero_lt_one).const_mul (ε₂ * Real.pi)
  have h2 : ∫⁻ t in Set.Ioi (1 : ℝ), (μ.prod μ) {p | t < g p} ∂volume < ⊤ := by
    refine (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans_lt hint_rpow.2
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hsub : {p | t < g p} ⊆ {p | Real.sqrt t < spatialMastFactor α p.1 p.2} := fun p hp ↦
      lt_of_pow_lt_pow_left₀ 2 (spatialMastFactor_nonneg α p.1 p.2)
        (by dsimp [g] at hp; rwa [Real.sq_sqrt ht0.le])
    have htail : (μ.prod μ) {p | t < g p} ≤ ENNReal.ofReal ((ε₂ * Real.pi) * t ^ (-(1 / α))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.prod μ) _)]
      refine ENNReal.ofReal_le_ofReal (((measureReal_mono hsub).trans
        (spatialMastFactor_tail_le hμ hα0 (Real.sqrt_pos.mpr ht0))).trans_eq ?_)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, show (1 / 2 : ℝ) * -(2 / α) = -(1 / α) by ring]
    exact htail.trans_eq (by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg
      (by positivity) (Real.rpow_nonneg ht0.le _))])
  exact ((lintegral_mono_set (fun t ht ↦ (le_or_gt t 1).imp (fun h ↦ ⟨ht, h⟩) id)).trans
    (lintegral_union_le _ _ _)).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)

private lemma spatialMast_cost_tail_ge {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hν0 : νW (Set.Iic 0) = 0) (hα : 0 < α) :
    ∃ c₀ > 0, ∃ x₀ > 0, ∀ x > x₀,
      c₀ / x ^ (2 / α) ≤ ((μ.prod μ).prod νW).real
        {q | x < spatialMastFactor α q.1.1 q.1.2 * q.2} := by
  have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ici (1 / (n + 1 : ℝ)) := by
    ext w; simp only [mem_Ioi, mem_iUnion, mem_Ici]
    exact ⟨fun hw ↦ (exists_nat_one_div_lt hw).imp fun _ h ↦ h.le,
      fun ⟨_, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
  have htend : Tendsto (fun n : ℕ ↦ νW (Set.Ici (1 / (n + 1 : ℝ)))) atTop (𝓝 1) := by
    have hmono : Monotone fun n : ℕ ↦ Set.Ici (1 / (n + 1 : ℝ)) := fun _ _ hmn _ hw ↦
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)).trans hw
    have hlim := tendsto_measure_iUnion_atTop (μ := νW) hmono
    simp only [Function.comp_def, ← hunion] at hlim
    rwa [show νW (Set.Ioi 0) = 1 from by
      rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), hν0, measure_univ];
        simp] at hlim
  obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp htend).1 (1 / 2) (by norm_num)).exists
  set w₀ : ℝ := 1 / (n₀ + 1 : ℝ); have hw₀ : 0 < w₀ := by positivity
  have hν_half : 1 / 2 ≤ νW.real (Set.Ici w₀) := by
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top νW _) hn₀.le
  have hε₁_pos : 0 < ε₁ := hμ.1
  refine ⟨(ε₁ / 16) * w₀ ^ (2 / α), by positivity, w₀ * 2 ^ α, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_trans (by positivity) hx
  have hsub : {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      x / w₀ < spatialMastFactor α p.1 p.2} ×ˢ Set.Ici w₀ ⊆
      {q | x < spatialMastFactor α q.1.1 q.1.2 * q.2} := fun q ⟨hq1, hq2⟩ ↦ by
    dsimp at hq1 hq2 ⊢
    exact ((mul_lt_mul_of_pos_right hq1 hw₀).trans_le' (by field_simp [hw₀.ne']; rfl)).trans_le
      (mul_le_mul_of_nonneg_left hq2 (spatialMastFactor_nonneg α q.1.1 q.1.2))
  set y : ℝ := (w₀ / x) ^ (1 / α)
  have hy0 : 0 < y := Real.rpow_pos_of_pos (div_pos hw₀ hx_pos) _
  have hy1 : y < 1 / 2 := by
    have hwx : w₀ / x < (1 / 2 : ℝ) ^ α := by
      rw [div_lt_iff₀ hx_pos, mul_comm ((1 / 2 : ℝ) ^ α) x,
        ← div_lt_iff₀ (by positivity : 0 < (1 / 2 : ℝ) ^ α),
        show w₀ / (1 / 2 : ℝ) ^ α = w₀ * 2 ^ α from by
          rw [div_eq_mul_inv, one_div, Real.inv_rpow (by norm_num), inv_inv]]
      exact hx
    exact (Real.rpow_lt_rpow (div_nonneg hw₀.le hx_pos.le) hwx (by positivity)).trans_eq
      (by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hα.ne', Real.rpow_one])
  have hae_eq : {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      x / w₀ < spatialMastFactor α p.1 p.2} =ᵐ[μ.prod μ] {p | dist p.1 p.2 < y} := by
    filter_upwards [ae_dist_pos hμ] with p hp; simp only [spatialMastFactor]
    refine ⟨fun hgt ↦ (dist_lt_of_lt_spatialMastFactor hα (div_pos hx_pos hw₀) hgt).trans_eq
      (by rw [Real.rpow_neg (div_pos hx_pos hw₀).le, Real.div_rpow hx_pos.le hw₀.le, inv_div,
        ← Real.div_rpow hw₀.le hx_pos.le]), fun hlt ↦ ?_⟩
    have hpow := Real.rpow_lt_rpow dist_nonneg hlt hα
    rw [show y ^ α = w₀ / x from by
      dsimp [y]; rw [← Real.rpow_mul (div_nonneg hw₀.le hx_pos.le), one_div_mul_cancel hα.ne',
        Real.rpow_one], ← inv_div x w₀] at hpow
    rw [Real.rpow_neg dist_nonneg]
    exact (lt_inv_comm₀ (Real.rpow_pos_of_pos hp α) (div_pos hx_pos hw₀)).mp hpow
  have hdist_ge := (prob_dist_lt_ge hμ hy0 hy1).trans_eq (measureReal_congr hae_eq).symm
  have hy_sq : y ^ 2 = w₀ ^ (2 / α) / x ^ (2 / α) := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hw₀.le hx_pos.le),
      Real.div_rpow hw₀.le hx_pos.le, show (1 / α) * (2 : ℕ) = 2 / α by push_cast; ring]
  calc
    ((ε₁ / 16) * w₀ ^ (2 / α)) / x ^ (2 / α) = ((ε₁ / 2) * (y / 2) ^ 2) * (1 / 2) := by
      rw [div_pow, hy_sq]; ring
    _ ≤ (μ.prod μ).real {p | x / w₀ < spatialMastFactor α p.1 p.2} * νW.real (Set.Ici w₀) :=
        mul_le_mul hdist_ge hν_half (by norm_num) measureReal_nonneg
    _ ≤ ((μ.prod μ).prod νW).real {q | x < spatialMastFactor α q.1.1 q.1.2 * q.2} := by
        rw [← measureReal_prod_prod]; exact measureReal_mono hsub

private lemma rpow_succ_sub_ge {p : ℝ} (hp : 0 < p) (k : ℕ) :
    (p + 1) * (k : ℝ) ^ p ≤ (k + 1 : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p + 1)) (Set.Icc (k : ℝ) (k + 1 : ℝ)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)
  have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) (k + 1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ (p + 1)) ((p + 1) * t ^ p) t := fun _ ht ↦ by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := p + 1)
      (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg k) ht.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (p + 1))
    (fun t : ℝ ↦ (p + 1) * t ^ p) (by linarith : (k : ℝ) < k + 1) hcont hderiv
  rw [show (k + 1 : ℝ) - k = 1 by ring, div_one] at hslope; rw [← hslope]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg k) hξ.1.le hp.le) (by positivity)

private lemma sum_indicator_rpow_sub_le {p : ℝ} (hp : 0 < p) (N : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∑ k ∈ Finset.range N, (Set.Ici (k + 1 : ℝ)).indicator
      (fun _ ↦ (k + 1 : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1)) w ≤ min (N : ℝ) w ^ (p + 1) := by
  induction N with
  | zero => simp [Real.rpow_nonneg (le_min le_rfl hw)]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hN : (N + 1 : ℝ) ≤ w
    · rw [min_eq_left (by linarith : (N : ℝ) ≤ w)] at ih
      rw [show min ((N + 1 : ℕ) : ℝ) w = N + 1 from by push_cast; exact min_eq_left hN,
        indicator_of_mem (by simpa [mem_Ici] using hN)]
      linarith
    · rw [indicator_of_notMem (by simpa [mem_Ici] using not_le.mp hN), add_zero]
      exact ih.trans (Real.rpow_le_rpow (le_min (Nat.cast_nonneg N) hw)
        (min_le_min (by exact_mod_cast Nat.le_succ N) le_rfl) (by positivity))

private lemma summable_rpow_tail_of_integrable {νW : Measure ℝ} [IsProbabilityMeasure νW]
    (hν0 : νW (Set.Iic 0) = 0) {p : ℝ} (hp : 0 < p)
    (hW : Integrable (fun w ↦ w ^ (p + 1)) νW) :
    Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ p * νW.real (Set.Ici (k : ℝ)) := by
  rw [← summable_nat_add_iff 2]
  have hae0 : ∀ᵐ w ∂νW, 0 ≤ w := by
    rw [ae_iff]; exact measure_mono_null (fun w hw ↦ (not_le.mp hw).le) hν0
  let C : ℝ := 3 ^ p / (p + 1)
  refine summable_of_sum_range_le (c := C * ∫ w, w ^ (p + 1) ∂νW)
    (fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) p) measureReal_nonneg) fun N ↦ ?_
  have hterm : ∀ k : ℕ, ((k + 2 : ℕ) + 1 : ℝ) ^ p * νW.real (Set.Ici ((k + 2 : ℕ) : ℝ)) ≤
      C * (((k + 1 + 1 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) *
        νW.real (Set.Ici ((k + 2 : ℕ) : ℝ))) := fun k ↦ by
    have hpow : (((k + 2 : ℕ) + 1 : ℝ)) ^ p ≤ 3 ^ p * (k + 1 : ℝ) ^ p :=
      (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hp.le).trans_eq
        (Real.mul_rpow (by norm_num) (by positivity))
    have hsub := rpow_succ_sub_ge hp (k + 1); push_cast at hsub
    have hpow_le : (k + 1 : ℝ) ^ p ≤
        ((k + 1 + 1 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) / (p + 1) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right (hpow.trans (mul_le_mul_of_nonneg_left hpow_le
      (by positivity))) measureReal_nonneg).trans_eq (by dsimp [C]; ring)
  let gfn : ℕ → ℝ → ℝ := fun m w ↦
    (Set.Ici (m + 1 : ℝ)).indicator (fun _ ↦ (m + 1 : ℝ) ^ (p + 1) - (m : ℝ) ^ (p + 1)) w
  have hg_int : ∀ m : ℕ, Integrable (gfn m) νW := fun _ ↦
    (integrable_const _).indicator measurableSet_Ici
  have hg_eq : ∀ k : ℕ, ((k + 1 + 1 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) *
      νW.real (Set.Ici ((k + 2 : ℕ) : ℝ)) = ∫ w, gfn (k + 1) w ∂νW := fun k ↦ by
    dsimp [gfn]; rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
      mul_comm]
    have hset : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hval : ((k : ℝ) + 1 + 1) ^ (p + 1) - ((k : ℝ) + 1) ^ (p + 1) =
        (((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) - ((k + 1 : ℕ) : ℝ) ^ (p + 1) := by push_cast; rfl
    rw [hset, hval]
  have hsum2 : ∑ k ∈ Finset.range N, ((k + 1 + 1 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) *
      νW.real (Set.Ici ((k + 2 : ℕ) : ℝ)) ≤ ∫ w, w ^ (p + 1) ∂νW := by
    simp_rw [hg_eq]; rw [← integral_finsetSum _ fun k _ ↦ hg_int (k + 1)]
    refine integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hg_int (k + 1)) hW ?_
    filter_upwards [hae0] with w hw
    have hshift : ∑ k ∈ Finset.range N, gfn (k + 1) w ≤ ∑ m ∈ Finset.range (N + 1), gfn m w := by
      rw [Finset.sum_range_succ']
      refine le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ ?_) _)
      simp [Real.zero_rpow (by positivity : p + 1 ≠ 0)]
    exact hshift.trans ((sum_indicator_rpow_sub_le hp (N + 1) hw).trans
      (Real.rpow_le_rpow (le_min (Nat.cast_nonneg _) hw) (min_le_right _ _) (by positivity)))
  exact ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left hsum2 (by positivity))

/-- Scaling tail bounds for spatial MAST edge cost `spatialMastFactor α q.1.1 q.1.2 * q.2`. -/
theorem spatialMast_cost_tail_bounds {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hν0 : νW (Set.Iic 0) = 0) (hα : 0 < α)
    (hW : Integrable (fun w ↦ w ^ (2 / α + 1)) νW) :
    ∃ D > 0, ∀ x > D,
      1 / (D * x ^ (2 / α)) ≤ ((μ.prod μ).prod νW).real
        {q | x < spatialMastFactor α q.1.1 q.1.2 * q.2} ∧
      ((μ.prod μ).prod νW).real {q | x < spatialMastFactor α q.1.1 q.1.2 * q.2} ≤
        D / x ^ (2 / α) := by
  obtain ⟨c₀, hc₀, x₀, hx₀, hge⟩ := spatialMast_cost_tail_ge hμ hν0 hα
  have hsum := summable_rpow_tail_of_integrable hν0 (by positivity : 0 < 2 / α) hW
  have hε₂_nn : 0 ≤ ε₂ := hμ.1.le.trans hμ.2.1
  let C_hi : ℝ := (ε₂ * Real.pi) *
    ∑' k : ℕ, (k + 1 : ℝ) ^ (2 / α) * νW.real (Set.Ici (k : ℝ))
  have hup : ∀ x > 0, ((μ.prod μ).prod νW).real
      {q | x < spatialMastFactor α q.1.1 q.1.2 * q.2} ≤ C_hi / x ^ (2 / α) := fun x hx ↦ by
    let E : ℕ → Set ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ) := fun k ↦
      {p | x / (k + 1 : ℝ) < spatialMastFactor α p.1 p.2} ×ˢ Set.Ico (k : ℝ) (k + 1 : ℝ)
    have hsub : {q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ |
        x < spatialMastFactor α q.1.1 q.1.2 * q.2} ⊆ ⋃ k : ℕ, E k := fun q hq ↦ by
      dsimp at hq
      have hq2 : 0 < q.2 := by
        by_contra hle; linarith [mul_nonpos_of_nonneg_of_nonpos
          (spatialMastFactor_nonneg α q.1.1 q.1.2) (not_lt.mp hle)]
      refine mem_iUnion.mpr ⟨Nat.floor q.2, ?_, Nat.floor_le hq2.le, Nat.lt_floor_add_one q.2⟩
      dsimp; rw [div_lt_iff₀ (by positivity)]
      exact hq.trans_le (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one q.2).le
        (spatialMastFactor_nonneg α q.1.1 q.1.2))
    have hterm : ∀ k : ℕ, ((μ.prod μ).prod νW).real (E k) ≤
        ((ε₂ * Real.pi) / x ^ (2 / α)) *
          ((k + 1 : ℝ) ^ (2 / α) * νW.real (Set.Ici (k : ℝ))) := fun k ↦ by
      rw [measureReal_prod_prod]
      have h1 := spatialMastFactor_tail_le hμ hα (by positivity : 0 < x / (k + 1 : ℝ))
      rw [Real.rpow_neg (by positivity), Real.div_rpow hx.le (by positivity), inv_div] at h1
      exact (mul_le_mul h1 (measureReal_mono Set.Ico_subset_Ici_self) measureReal_nonneg
        (by positivity)).trans_eq (by ring)
    have hunion := measureReal_iUnion_le_tsum E _ (fun _ ↦ by positivity) (hsum.mul_left _) hterm
    rw [tsum_mul_left] at hunion
    exact (measureReal_mono hsub).trans (hunion.trans_eq (by dsimp [C_hi]; ring))
  set D := max x₀ (max (1 / c₀) (max C_hi 1))
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨D, hD_pos, fun x hx ↦ ?_⟩
  have hx_x₀ : x₀ < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx_pos : 0 < x := hx₀.trans hx_x₀
  have hD_ge1 : 1 / c₀ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD_ge2 : C_hi ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨?_, (hup x hx_pos).trans (div_le_div_of_nonneg_right hD_ge2 (by positivity))⟩
  have hinv : 1 / D ≤ c₀ := by rwa [div_le_iff₀ hD_pos, mul_comm, ← div_le_iff₀ hc₀]
  exact ((by ring : 1 / (D * x ^ (2 / α)) = (1 / D) / x ^ (2 / α)).trans_le
    (div_le_div_of_nonneg_right hinv (by positivity))).trans (hge x hx_x₀)

/-- For `1 ≤ α`, the squared spatial MAST edge cost is not integrable. -/
theorem spatialMast_cost_sq_not_integrable {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hν0 : νW (Set.Iic 0) = 0) (hα : 1 ≤ α) :
    ¬ Integrable (fun q ↦ (spatialMastFactor α q.1.1 q.1.2 * q.2) ^ 2)
      ((μ.prod μ).prod νW) := by
  intro hg; let P := (μ.prod μ).prod νW
  let g : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ → ℝ :=
    fun q ↦ (spatialMastFactor α q.1.1 q.1.2 * q.2) ^ 2
  have hlt : ∫⁻ t in Set.Ioi (0 : ℝ), P {q | t < g q} < ⊤ := by
    rw [← lintegral_eq_lintegral_meas_lt P (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hg.aemeasurable]
    exact hg.lintegral_lt_top
  have hanti : Antitone fun t : ℝ ↦ P.real {q | t < g q} := fun _ _ hab ↦
    measureReal_mono fun _ hq ↦ lt_of_le_of_lt hab hq
  have hint_tail : IntegrableOn (fun t : ℝ ↦ P.real {q | t < g q}) (Set.Ioi 0) := by
    refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
    rwa [setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top P _)]]
  obtain ⟨c₀, hc₀, x₀, hx₀, hge⟩ := spatialMast_cost_tail_ge hμ hν0 (by linarith : 0 < α)
  let a : ℝ := max 1 (x₀ ^ 2); have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdom : IntegrableOn (fun t : ℝ ↦ c₀ * t ^ (-(1 / α))) (Set.Ioi a) := by
    refine (hint_tail.mono_set (Set.Ioi_subset_Ioi ha0.le)).mono'
      ((measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ha0.trans ht
    have hsqrt_gt : x₀ < Real.sqrt t := by
      rw [← Real.sqrt_sq hx₀.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg x₀) (lt_of_le_of_lt (le_max_right _ _) ht)
    have hsub : {q | Real.sqrt t < spatialMastFactor α q.1.1 q.1.2 * q.2} ⊆ {q | t < g q} := by
      intro q hq; dsimp at hq ⊢
      have hsq := pow_lt_pow_left₀ hq (by positivity) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt ht_pos.le] at hsq
    have hlow : c₀ * t ^ (-(1 / α)) ≤ P.real {q | t < g q} := by
      refine ((hge (Real.sqrt t) hsqrt_gt).trans (measureReal_mono hsub)).trans_eq' ?_
      rw [show (Real.sqrt t) ^ (2 / α) = t ^ (1 / α) from by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring,
        Real.rpow_neg ht_pos.le, div_eq_mul_inv]
    rwa [Real.norm_of_nonneg (by positivity)]
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / α))) (Set.Ioi a) :=
    (hdom.const_mul c₀⁻¹).congr (Eventually.of_forall fun t ↦ by simp [hc₀.ne'])
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := a)
    (by rw [neg_le_neg_iff]; exact div_le_one_of_le₀ hα (by positivity)) hrpow_int

private lemma spatialMast_tail_le_of_heavy_tail {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α s B₂ : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hα0 : 0 < α) (hαs : α < 2 / (s + 1)) (hs : 1 < s)
    (hB₂ : 0 < B₂) (hW_all : ∀ y > 0, νW.real (Set.Ioi y) ≤ B₂ / y ^ s) :
    ∃ C > 0, ∀ x > 0, ((μ.prod μ).prod νW).real
      {q | x < spatialMastFactor α q.1.1 q.1.2 * q.2} ≤ C / x ^ s := by
  have hs0 : 0 < s := by linarith
  have h2α_gt : s + 1 < 2 / α := by
    rw [lt_div_iff₀ hα0]; rw [lt_div_iff₀ (by linarith)] at hαs; linarith
  have hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ (s - 2 / α) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hε₂_nn : 0 ≤ ε₂ := hμ.1.le.trans hμ.2.1
  let K : ℝ := (ε₂ * Real.pi * (2 : ℝ) ^ (2 / α)) * max (B₂ * (2 : ℝ) ^ s) 1
  let C : ℝ := B₂ + K * ∑' k : ℕ, (k : ℝ) ^ (s - 2 / α)
  have hC_pos : 0 < C := by
    have : 0 ≤ K * ∑' k : ℕ, (k : ℝ) ^ (s - 2 / α) :=
      mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  let E : ℕ → Set ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ) := fun k ↦
    if k = 0 then univ ×ˢ Set.Ioi x
    else {p | (k : ℝ) ≤ spatialMastFactor α p.1 p.2} ×ˢ Set.Ioi (x / (k + 1 : ℝ))
  have hsub : {q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ |
      x < spatialMastFactor α q.1.1 q.1.2 * q.2} ⊆ ⋃ k : ℕ, E k := fun q hq ↦ by
    dsimp at hq
    have hrf_pos : 0 < spatialMastFactor α q.1.1 q.1.2 := by
      by_contra h0
      rw [le_antisymm (not_lt.mp h0) (spatialMastFactor_nonneg α q.1.1 q.1.2), zero_mul] at hq
      linarith
    have hq2_pos : 0 < q.2 := by
      by_contra hle; linarith [mul_nonpos_of_nonneg_of_nonpos hrf_pos.le (not_lt.mp hle)]
    set k := Nat.floor (spatialMastFactor α q.1.1 q.1.2)
    refine mem_iUnion.mpr ⟨k, ?_⟩; dsimp [E]; split_ifs with hk0
    · refine ⟨mem_univ _, ?_⟩
      have hlt1 : spatialMastFactor α q.1.1 q.1.2 < 1 := by
        simpa [k, hk0] using Nat.lt_floor_add_one (spatialMastFactor α q.1.1 q.1.2)
      exact hq.trans (by nlinarith)
    · refine ⟨Nat.floor_le hrf_pos.le, ?_⟩
      simp only [mem_Ioi, div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)]
      exact hq.trans_le ((mul_le_mul_of_nonneg_right
        (Nat.lt_floor_add_one (spatialMastFactor α q.1.1 q.1.2)).le hq2_pos.le).trans_eq
        (mul_comm _ _))
  let g : ℕ → ℝ := fun k ↦ if k = 0 then B₂ / x ^ s else (K / x ^ s) * (k : ℝ) ^ (s - 2 / α)
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ by
    dsimp [g]; split_ifs <;>
      [positivity; exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    exact (((summable_nat_add_iff 1).mpr hsum).mul_left (K / x ^ s)).congr fun k ↦ by simp [g]
  have hterm : ∀ k : ℕ, ((μ.prod μ).prod νW).real (E k) ≤ g k := fun k ↦ by
    dsimp [E, g]; split_ifs with hk0
    · rw [measureReal_prod_prod, probReal_univ, one_mul]; exact hW_all x hx
    · rw [measureReal_prod_prod]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have h1 : (μ.prod μ).real {p | (k : ℝ) ≤ spatialMastFactor α p.1 p.2} ≤
          (ε₂ * Real.pi * (2 : ℝ) ^ (2 / α)) * (k : ℝ) ^ (-(2 / α)) := by
        refine (measureReal_mono fun _ hp ↦ lt_of_lt_of_le (half_lt_self hk_pos) hp).trans
          ((spatialMastFactor_tail_le hμ hα0 (by positivity)).trans_eq ?_)
        rw [Real.rpow_neg (by positivity), Real.div_rpow hk_pos.le (by norm_num), inv_div,
          div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]; ring
      have h2 : νW.real (Set.Ioi (x / (k + 1 : ℝ))) ≤
          max (B₂ * (2 : ℝ) ^ s) 1 * ((k : ℝ) ^ s / x ^ s) := by
        by_cases hkx : (k : ℝ) ≤ x
        · have hk1 : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
            have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
            linarith
          have hpow : (k + 1 : ℝ) ^ s ≤ (2 : ℝ) ^ s * (k : ℝ) ^ s :=
            (Real.rpow_le_rpow (by positivity) hk1 hs0.le).trans_eq
              (Real.mul_rpow (by norm_num) hk_pos.le)
          calc
            νW.real (Set.Ioi (x / (k + 1 : ℝ))) ≤ B₂ / (x / (k + 1 : ℝ)) ^ s :=
                hW_all _ (by positivity)
            _ = B₂ * ((k + 1 : ℝ) ^ s / x ^ s) := by
                rw [Real.div_rpow hx.le (by positivity), div_div_eq_mul_div]; ring
            _ ≤ (B₂ * (2 : ℝ) ^ s) * ((k : ℝ) ^ s / x ^ s) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                  ((div_le_div_of_nonneg_right hpow (by positivity : 0 ≤ x ^ s)).trans_eq
                    (mul_div_assoc _ _ _)) hB₂.le
            _ ≤ max (B₂ * (2 : ℝ) ^ s) 1 * ((k : ℝ) ^ s / x ^ s) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · have h1_le : 1 ≤ (k : ℝ) ^ s / x ^ s := (one_le_div (Real.rpow_pos_of_pos hx s)).mpr
            (Real.rpow_le_rpow hx.le (not_le.mp hkx).le hs0.le)
          exact measureReal_le_one.trans (by nlinarith [le_max_right (B₂ * (2 : ℝ) ^ s) 1])
      have hpow_mul : (ε₂ * Real.pi * (2 : ℝ) ^ (2 / α) * (k : ℝ) ^ (-(2 / α))) *
          (max (B₂ * (2 : ℝ) ^ s) 1 * ((k : ℝ) ^ s / x ^ s)) =
          (K / x ^ s) * ((k : ℝ) ^ s * (k : ℝ) ^ (-(2 / α))) := by dsimp [K]; ring
      refine ((mul_le_mul h1 h2 measureReal_nonneg (by positivity)).trans_eq hpow_mul).trans_eq ?_
      rw [← Real.rpow_add hk_pos, sub_eq_add_neg]
  have htsum_eq : ∑' k : ℕ, g k = C / x ^ s := by
    rw [hg_sum.tsum_eq_zero_add]
    have hg_tail : ∑' k : ℕ, g (k + 1) = (K / x ^ s) * ∑' k : ℕ, (k : ℝ) ^ (s - 2 / α) := by
      rw [hsum.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith), zero_add,
        ← tsum_mul_left]
      exact tsum_congr fun k ↦ by simp [g]
    rw [show g 0 = B₂ / x ^ s from by simp [g], hg_tail]; dsimp [C]; ring
  exact (measureReal_mono hsub).trans
    ((measureReal_iUnion_le_tsum E g hg0 hg_sum hterm).trans_eq htsum_eq)

/-- For heavy-tailed edge weights (`s > 1`) and `0 < α < 2 / (s + 1)`, the edge weight ccdf
dominates the spatial MAST edge cost ccdf in the sense of `(dom_cond)`. -/
theorem spatialMast_dom_cond_of_heavy_tail {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α s : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hα0 : 0 < α) (hαs : α < 2 / (s + 1)) (hs : 1 < s)
    (hW : ∃ A₁ A₂ x₀, 0 < A₁ ∧ 0 < A₂ ∧ 0 < x₀ ∧
      ∀ x ≥ x₀, A₁ / x ^ s ≤ νW.real (Set.Ioi x) ∧ νW.real (Set.Ioi x) ≤ A₂ / x ^ s) :
    ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x > 0, νW.real (Set.Ioi x) ≥
      c₁ * ((μ.prod μ).prod νW).real {q | c₂ * x < spatialMastFactor α q.1.1 q.1.2 * q.2} := by
  rcases hW with ⟨A₁, A₂, x₀, hA₁, hA₂, hx₀, hW_bds⟩; have hs0 : 0 < s := by linarith
  let B₂ : ℝ := max A₂ (x₀ ^ s); have hB₂_pos : 0 < B₂ := lt_of_lt_of_le hA₂ (le_max_left _ _)
  have hW_all : ∀ y > 0, νW.real (Set.Ioi y) ≤ B₂ / y ^ s := fun y hy ↦ by
    by_cases hyx₀ : x₀ ≤ y
    · exact (hW_bds y hyx₀).2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hpow : y ^ s ≤ x₀ ^ s := Real.rpow_le_rpow hy.le (not_le.mp hyx₀).le hs0.le
      have h1 : (1 : ℝ) ≤ x₀ ^ s / y ^ s := (one_le_div (Real.rpow_pos_of_pos hy s)).mpr hpow
      exact (measureReal_le_one.trans h1).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨C, hC_pos, htail_le⟩ :=
    spatialMast_tail_le_of_heavy_tail hμ hα0 hαs hs hB₂_pos hW_all
  refine ⟨min (A₁ / C) (A₁ / x₀ ^ s), 1, lt_min (div_pos hA₁ hC_pos)
    (div_pos hA₁ (Real.rpow_pos_of_pos hx₀ s)), one_pos, fun x hx ↦ ?_⟩
  rw [one_mul]; by_cases hx_ge : x₀ ≤ x
  · calc
      min (A₁ / C) (A₁ / x₀ ^ s) *
          ((μ.prod μ).prod νW).real {q | x < spatialMastFactor α q.1.1 q.1.2 * q.2}
          ≤ (A₁ / C) * (C / x ^ s) :=
            mul_le_mul (min_le_left _ _) (htail_le x hx) measureReal_nonneg (by positivity)
      _ = A₁ / x ^ s := by field_simp [hC_pos.ne']
      _ ≤ νW.real (Set.Ioi x) := (hW_bds x hx_ge).1
  · exact ((mul_le_mul (min_le_right _ _) measureReal_le_one measureReal_nonneg
      (by positivity)).trans_eq (mul_one _)).trans ((hW_bds x₀ le_rfl).1.trans
        (measureReal_mono (Set.Ioi_subset_Ioi (not_le.mp hx_ge).le)))

private lemma ioc_zero_one_eq_iUnion :
    Set.Ioc (0 : ℝ) 1 = ⋃ k : ℕ, Set.Ioc (1 / (k + 2 : ℝ)) (1 / (k + 1 : ℝ)) := by
  ext w; simp only [mem_Ioc, mem_iUnion]
  refine ⟨fun ⟨hw0, hw1⟩ ↦ ?_, fun ⟨_, hk1, hk2⟩ ↦
    ⟨lt_trans (by positivity) hk1, hk2.trans ((div_le_one (by positivity)).mpr (by linarith))⟩⟩
  set k := Nat.floor (1 / w) - 1
  have hk1 : k + 1 = Nat.floor (1 / w) :=
    Nat.sub_add_cancel (Nat.le_floor (by simpa using (one_le_div hw0).mpr hw1))
  have hlo : (k + 1 : ℝ) ≤ 1 / w := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ 1 / w)
    rwa [← hk1, Nat.cast_add, Nat.cast_one] at hfl
  have hhi : 1 / w < (k + 2 : ℝ) := by
    have hfl := Nat.lt_floor_add_one (1 / w)
    rw [← hk1, Nat.cast_add, Nat.cast_one] at hfl; linarith
  refine ⟨k, ?_, ?_⟩ <;> [rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hw0];
    rw [le_div_iff₀ (by positivity), mul_comm, ← le_div_iff₀ hw0]] <;> assumption

private lemma dist_le_of_spatialMstFactor_le {α r : ℝ} (hα : 0 < α)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp : spatialMstFactor α p₁ p₂ ≤ r) :
    dist p₁ p₂ ≤ Real.sqrt 2 * r ^ (1 / α) := by
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (div_nonneg dist_nonneg (Real.sqrt_nonneg 2)) _) hp
    (by positivity : 0 ≤ 1 / α)
  rwa [← Real.rpow_mul (div_nonneg dist_nonneg (Real.sqrt_nonneg 2)),
    mul_one_div_cancel hα.ne', Real.rpow_one,
    div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), mul_comm] at hpow

private lemma rpow_k_add_two_le {p : ℝ} (hp : 0 ≤ p) (k : ℕ) :
    (k + 2 : ℝ) ^ p ≤ (2 : ℝ) ^ p * (k + 1 : ℝ) ^ p :=
  (Real.rpow_le_rpow (by positivity) (by linarith : (k + 2 : ℝ) ≤ 2 * (k + 1 : ℝ)) hp).trans_eq
    (Real.mul_rpow (by norm_num) (by positivity))

private lemma spatialMst_cdf_term_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α x : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hα : 0 < α) (hx0 : 0 < x) (k : ℕ) :
    ((μ.prod μ).prod νW).real ({p | dist p.1 p.2 ≤ Real.sqrt 2 * ((k + 2 : ℝ) * x) ^ (1 / α)} ×ˢ
        Set.Ioc (1 / (k + 2 : ℝ)) (1 / (k + 1 : ℝ))) ≤
      (2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (2 / α) * x ^ (2 / α)) *
        (((k + 1 : ℕ) : ℝ) ^ (2 / α) * νW.real (Set.Iic (1 / (k + 1 : ℝ)))) := by
  have hε₂_nn : 0 ≤ ε₂ := hμ.1.le.trans hμ.2.1; rw [measureReal_prod_prod]
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hrad_pos : 0 < Real.sqrt 2 * ((k + 2 : ℝ) * x) ^ (1 / α) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.rpow_pos_of_pos (mul_pos hk2_pos hx0) _)
  have h1 := prob_dist_le_le hμ hrad_pos
  have hsq_eq : (Real.sqrt 2 * ((k + 2 : ℝ) * x) ^ (1 / α)) ^ 2 =
      2 * ((k + 2 : ℝ) ^ (2 / α) * x ^ (2 / α)) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (mul_nonneg hk2_pos.le hx0.le), Real.mul_rpow hk2_pos.le hx0.le,
      show (1 / α) * (2 : ℕ) = 2 / α by push_cast; ring]
  rw [hsq_eq] at h1
  have h1' : (μ.prod μ).real {p | dist p.1 p.2 ≤ Real.sqrt 2 * ((k + 2 : ℝ) * x) ^ (1 / α)} ≤
      (ε₂ * Real.pi) * (2 * ((2 : ℝ) ^ (2 / α) * ((k + 1 : ℕ) : ℝ) ^ (2 / α) *
        x ^ (2 / α))) := by
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (by positivity))
    simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using mul_le_mul_of_nonneg_right
      (rpow_k_add_two_le (by positivity : 0 ≤ 2 / α) k) (Real.rpow_nonneg hx0.le (2 / α))
  exact (mul_le_mul h1' (measureReal_mono Set.Ioc_subset_Iic_self) measureReal_nonneg
    (by positivity)).trans_eq (by ring)

/-- Edge-cost cdf upper bound for spatial MST when edge weights are supported on `(0, 1]`. -/
theorem spatialMst_cost_cdf_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hν0 : νW (Set.Iic 0) = 0) (hν1 : νW (Set.Ioi 1) = 0) (hα : 0 < α)
    (hsum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (2 / α) *
      νW.real (Set.Iic (1 / (k + 1 : ℝ)))) :
    ∃ C > 0, ∀ x ∈ Set.Ioo 0 1,
      ((μ.prod μ).prod νW).real {q | spatialMstFactor α q.1.1 q.1.2 * q.2 ≤ x} ≤
        C * x ^ (2 / α) := by
  let P := (μ.prod μ).prod νW
  have hae_w : ∀ᵐ q ∂P, q.2 ∈ Set.Ioc (0 : ℝ) 1 := by
    have hIoc : νW (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
      rw [show (Set.Ioc (0 : ℝ) 1)ᶜ = Set.Iic 0 ∪ Set.Ioi 1 by
        ext y; simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]
        rcases le_or_gt y 0 with h | h <;> simp [h, not_lt]]
      exact measure_union_null hν0 hν1
    have hprod : P (univ ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ) = 0 := by rw [Measure.prod_prod, hIoc, mul_zero]
    rw [ae_iff]; convert hprod using 2; ext q; simp
  have hε₂_nn : 0 ≤ ε₂ := hμ.1.le.trans hμ.2.1
  let C₀ : ℝ := 2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (2 / α) *
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (2 / α) * νW.real (Set.Iic (1 / (k + 1 : ℝ)))
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  let c : ℝ := 2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (2 / α) * x ^ (2 / α)
  let E : ℕ → Set ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ) := fun k ↦
    {p | dist p.1 p.2 ≤ Real.sqrt 2 * ((k + 2 : ℝ) * x) ^ (1 / α)} ×ˢ
      Set.Ioc (1 / (k + 2 : ℝ)) (1 / (k + 1 : ℝ))
  have hae_sub : ∀ᵐ q ∂P,
      q ∈ {q | spatialMstFactor α q.1.1 q.1.2 * q.2 ≤ x} → q ∈ ⋃ k : ℕ, E k := by
    filter_upwards [hae_w] with q hq2 hq
    rw [ioc_zero_one_eq_iUnion, mem_iUnion] at hq2; obtain ⟨k, hk⟩ := hq2
    refine mem_iUnion.mpr ⟨k, ?_, hk⟩
    have hle1 : spatialMstFactor α q.1.1 q.1.2 * (1 / (k + 2 : ℝ)) ≤ x :=
      (mul_le_mul_of_nonneg_left hk.1.le (Real.rpow_nonneg
        (div_nonneg dist_nonneg (Real.sqrt_nonneg 2)) _)).trans hq
    rw [mul_one_div, div_le_iff₀ (by positivity), mul_comm x] at hle1
    exact dist_le_of_spatialMstFactor_le hα hle1
  have hunion := measureReal_iUnion_le_tsum (P := P) E
    (fun k ↦ c * (((k + 1 : ℕ) : ℝ) ^ (2 / α) * νW.real (Set.Iic (1 / (k + 1 : ℝ)))))
    (fun _ ↦ by positivity) (hsum.mul_left c) (spatialMst_cdf_term_le hμ hα hx0)
  rw [tsum_mul_left] at hunion
  exact ((measureReal_mono_ae (P := P) hae_sub).trans hunion).trans
    ((by dsimp [c, C₀]; ring : _ = C₀ * x ^ (2 / α)).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0.le _)))

private lemma ae_spatialMst_mem_Ioc {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hν0 : νW (Set.Iic 0) = 0) (hα0 : 0 < α) :
    ∀ᵐ q ∂((μ.prod μ).prod νW),
      spatialMstFactor α q.1.1 q.1.2 ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < q.2 := by
  have hmem_sq : (μ.prod μ) {p | ¬ (p.1 ∈ unitSquare ∧ p.2 ∈ unitSquare)} = 0 := by
    have h1 : (μ.prod μ) (unitSquareᶜ ×ˢ univ) = 0 := by
      rw [Measure.prod_prod, measure_compl_unitSquare_eq_zero hμ, zero_mul]
    have h2 : (μ.prod μ) (univ ×ˢ unitSquareᶜ) = 0 := by
      rw [Measure.prod_prod, measure_compl_unitSquare_eq_zero hμ, mul_zero]
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null h1 h2)
    rcases not_and_or.mp hp with h | h <;> [exact Or.inl ⟨h, trivial⟩; exact Or.inr ⟨trivial, h⟩]
  have hsub : {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      ¬ spatialMstFactor α p.1 p.2 ∈ Set.Ioc (0 : ℝ) 1} ⊆
      {p | ¬ (p.1 ∈ unitSquare ∧ p.2 ∈ unitSquare)} ∪ {p | ¬ 0 < dist p.1 p.2} := by
    intro p hp; by_contra hnot; apply hp
    rcases not_or.mp hnot with ⟨hsq, hpos⟩; rw [mem_ofPred_eq, not_not] at hsq hpos
    have hr0 : 0 < dist p.1 p.2 / Real.sqrt 2 := div_pos hpos (Real.sqrt_pos.mpr (by norm_num))
    exact ⟨Real.rpow_pos_of_pos hr0 α, Real.rpow_le_one hr0.le
      ((div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
        (dist_le_sqrt_two_of_mem_unitSquare hsq.1 hsq.2)) hα0.le⟩
  have hm1 : ((μ.prod μ).prod νW)
      ({p | ¬ spatialMstFactor α p.1 p.2 ∈ Set.Ioc (0 : ℝ) 1} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, measure_mono_null hsub (measure_union_null hmem_sq
      (ae_iff.mp (ae_dist_pos hμ))), zero_mul]
  have hm2 : ((μ.prod μ).prod νW) (univ ×ˢ Set.Iic 0) = 0 := by
    rw [Measure.prod_prod, hν0, mul_zero]
  exact (ae_iff.mpr (by convert hm1 using 2; ext q; simp)).and
    (ae_iff.mpr (by convert hm2 using 2; ext q; simp [not_lt]))

private lemma spatialMst_power_law_term_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α δ x : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hδ0 : 0 < δ) (hα0 : 0 < α) (hx0 : 0 < x)
    (hF_all : ∀ y > 0, νW.real (Set.Iic y) ≤ y ^ (1 / δ)) (k : ℕ) :
    ((μ.prod μ).prod νW).real ({p | spatialMstFactor α p.1 p.2 ≤ 1 / (k + 1 : ℝ)} ×ˢ
        Set.Iic ((k + 2 : ℝ) * x)) ≤
      (2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (1 / δ) * x ^ (1 / δ)) *
        (k + 1 : ℝ) ^ (1 / δ - 2 / α) := by
  have hε₂_nn : 0 ≤ ε₂ := hμ.1.le.trans hμ.2.1; rw [measureReal_prod_prod]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h1 : (μ.prod μ).real {p | spatialMstFactor α p.1 p.2 ≤ 1 / (k + 1 : ℝ)} ≤
      2 * (ε₂ * Real.pi) * (k + 1 : ℝ) ^ (-(2 / α)) := by
    refine (measureReal_mono fun _ hp ↦ dist_le_of_spatialMstFactor_le hα0 hp).trans
      ((prob_dist_le_le hμ (mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (Real.rpow_pos_of_pos (one_div_pos.mpr hk1_pos) _))).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (one_div_nonneg.mpr hk1_pos.le), one_div, Real.inv_rpow hk1_pos.le,
      ← Real.rpow_neg hk1_pos.le, show -(1 / α * (2 : ℕ)) = -(2 / α) by push_cast; ring]
    ring
  have h2 : νW.real (Set.Iic ((k + 2 : ℝ) * x)) ≤
      (2 : ℝ) ^ (1 / δ) * (k + 1 : ℝ) ^ (1 / δ) * x ^ (1 / δ) := by
    refine (hF_all _ (mul_pos hk2_pos hx0)).trans ?_
    rw [Real.mul_rpow hk2_pos.le hx0.le]
    exact mul_le_mul_of_nonneg_right (rpow_k_add_two_le (by positivity) k)
      (Real.rpow_nonneg hx0.le _)
  have hmul : (2 * (ε₂ * Real.pi) * (k + 1 : ℝ) ^ (-(2 / α))) *
      ((2 : ℝ) ^ (1 / δ) * (k + 1 : ℝ) ^ (1 / δ) * x ^ (1 / δ)) =
      (2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (1 / δ) * x ^ (1 / δ)) *
        ((k + 1 : ℝ) ^ (1 / δ) * (k + 1 : ℝ) ^ (-(2 / α))) := by ring
  refine (mul_le_mul h1 h2 measureReal_nonneg (by positivity)).trans_eq (hmul.trans ?_)
  rw [← Real.rpow_add hk1_pos, ← sub_eq_add_neg]

private lemma summable_shift_power_law {α δ : ℝ} (hδ0 : 0 < δ) (hα0 : 0 < α)
    (hα_lt : α < 2 * δ / (1 + δ)) :
    Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ (1 / δ - 2 / α) := by
  have h_exp : 1 / δ - 2 / α < -1 := by
    rw [lt_div_iff₀ (by linarith : 0 < 1 + δ)] at hα_lt
    have h2α : (1 + δ) / δ < 2 / α := by
      rw [lt_div_iff₀ hα0, div_mul_eq_mul_div, div_lt_iff₀ hδ0]; linarith
    have : (1 + δ) / δ = 1 / δ + 1 := by field_simp [hδ0.ne']
    linarith
  exact ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr h_exp)).congr fun k ↦ by
    push_cast; rfl

private lemma ae_sub_spatialMst_power_law {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α x : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hν0 : νW (Set.Iic 0) = 0) (hα0 : 0 < α) :
    ∀ᵐ q ∂((μ.prod μ).prod νW),
      q ∈ {q | spatialMstFactor α q.1.1 q.1.2 * q.2 ≤ x} →
        q ∈ ⋃ k : ℕ, {p | spatialMstFactor α p.1 p.2 ≤ 1 / (k + 1 : ℝ)} ×ˢ
          Set.Iic ((k + 2 : ℝ) * x) := by
  filter_upwards [ae_spatialMst_mem_Ioc hμ hν0 hα0] with q ⟨hq1, hq2⟩ hq
  rw [ioc_zero_one_eq_iUnion, mem_iUnion] at hq1; obtain ⟨k, hk⟩ := hq1
  refine mem_iUnion.mpr ⟨k, hk.2, ?_⟩
  have h1 : (1 / (k + 2 : ℝ)) * q.2 ≤ x :=
    (mul_le_mul_of_nonneg_right hk.1.le hq2.le).trans hq
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hk2_pos] at h1
  exact h1.trans_eq (mul_comm x _)

private lemma spatialMst_cdf_le_of_power_law {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α δ x : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hν0 : νW (Set.Iic 0) = 0) (hδ0 : 0 < δ) (hα0 : 0 < α)
    (hα_lt : α < 2 * δ / (1 + δ)) (hF_all : ∀ y > 0, νW.real (Set.Iic y) ≤ y ^ (1 / δ))
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ((μ.prod μ).prod νW).real {q | spatialMstFactor α q.1.1 q.1.2 * q.2 ≤ x} ≤
      (2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (1 / δ) * ∑' k : ℕ, (k + 1 : ℝ) ^ (1 / δ - 2 / α)) *
        x ^ (1 / δ) := by
  have hx0 : 0 < x := hx.1; have hε₂_nn : 0 ≤ ε₂ := hμ.1.le.trans hμ.2.1
  have hsum := summable_shift_power_law hδ0 hα0 hα_lt
  have hc0 : 0 ≤ 2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (1 / δ) * x ^ (1 / δ) := by positivity
  have hunion := measureReal_iUnion_le_tsum
    (Ω := (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ) (P := (μ.prod μ).prod νW)
    (fun k : ℕ ↦ {p | spatialMstFactor α p.1 p.2 ≤ 1 / (k + 1 : ℝ)} ×ˢ Set.Iic ((k + 2 : ℝ) * x))
    (fun k : ℕ ↦ (2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (1 / δ) * x ^ (1 / δ)) *
      (k + 1 : ℝ) ^ (1 / δ - 2 / α))
    (fun k : ℕ ↦ mul_nonneg hc0 (Real.rpow_nonneg (by positivity : 0 ≤ (k : ℝ) + 1) _))
    (hsum.mul_left _) (spatialMst_power_law_term_le hμ hδ0 hα0 hx0 hF_all)
  have h0 := measureReal_mono_ae (Ω := (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ)
    (P := (μ.prod μ).prod νW) (ae_sub_spatialMst_power_law (x := x) hμ hν0 hα0)
  exact (h0.trans hunion).trans_eq ((tsum_mul_left
    (f := fun k : ℕ ↦ (k + 1 : ℝ) ^ (1 / δ - 2 / α))
    (a := 2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (1 / δ) * x ^ (1 / δ))).trans (mul_right_comm _ _ _))

/-- For power-law edge weights near `0` with exponent `1 / δ` (`0 < δ < 1`) and
`0 < α < 2 * δ / (1 + δ)`, the edge weight cdf dominates the spatial MST edge cost cdf in the
sense of `(sandwich_cond)`. -/
theorem spatialMst_dom_cond_of_power_law {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} {νW : Measure ℝ} {α δ : ℝ}
    [IsProbabilityMeasure μ] (hμ : HasBoundedUnitSquareDensity μ f ε₁ ε₂)
    [IsProbabilityMeasure νW] (hν0 : νW (Set.Iic 0) = 0) (hν1 : νW (Set.Ioi 1) = 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα_lt : α < 2 * δ / (1 + δ))
    (hF : ∀ x ∈ Set.Ioo 0 1, νW.real (Set.Iic x) = x ^ (1 / δ)) :
    ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x > 0, νW.real (Set.Iic x) ≥
      c₁ * ((μ.prod μ).prod νW).real {q | spatialMstFactor α q.1.1 q.1.2 * q.2 ≤ c₂ * x} := by
  have hF_all : ∀ y > 0, νW.real (Set.Iic y) ≤ y ^ (1 / δ) := fun y hy ↦ by
    by_cases hy1 : y < 1
    · exact (hF y ⟨hy, hy1⟩).le
    · have hexp : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
      exact (measureReal_le_one.trans (by simp)).trans
        (Real.rpow_le_rpow zero_le_one (not_lt.mp hy1) (by linarith))
  have hν_one : νW.real (Set.Iic 1) = 1 := by
    rw [measureReal_def, ← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), hν1,
      measure_univ]; simp
  set D : ℝ := 2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (1 / δ) * ∑' k : ℕ, (k + 1 : ℝ) ^ (1 / δ - 2 / α)
  have hM_pos : 0 < max D 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1 / max D 1, 1, one_div_pos.mpr hM_pos, one_pos, fun x hx ↦ ?_⟩
  rw [one_mul]; by_cases hx1 : x < 1
  · calc
      (1 / max D 1) * ((μ.prod μ).prod νW).real {q | spatialMstFactor α q.1.1 q.1.2 * q.2 ≤ x}
          ≤ (1 / max D 1) * (D * x ^ (1 / δ)) := mul_le_mul_of_nonneg_left
            (spatialMst_cdf_le_of_power_law hμ hν0 hδ0 hα0 hα_lt hF_all ⟨hx, hx1⟩) (by positivity)
      _ = (D / max D 1) * x ^ (1 / δ) := by ring
      _ ≤ 1 * x ^ (1 / δ) :=
            mul_le_mul_of_nonneg_right ((div_le_one hM_pos).mpr (le_max_left _ _)) (by positivity)
      _ = νW.real (Set.Iic x) := by rw [one_mul, hF x ⟨hx, hx1⟩]
  · exact ((mul_le_mul ((div_le_one hM_pos).mpr (le_max_right _ _)) measureReal_le_one
      measureReal_nonneg zero_le_one).trans_eq (by rw [one_mul, hν_one])).trans
      (measureReal_mono (Set.Iic_subset_Iic.mpr (not_lt.mp hx1)))

end Papers.arxiv_2609_26162

end
