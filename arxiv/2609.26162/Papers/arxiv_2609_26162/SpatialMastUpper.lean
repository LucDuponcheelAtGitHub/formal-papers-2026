module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_26162.RandomMarkedGraph
public import Papers.arxiv_2609_26162.SpatialGeometry

import Papers.arxiv_2609_26162.MastUpper
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Spatial MAST Upper Bounds, Expectation, and Variance

Formalization of `spatialMastNu`, the spatial MAST upper-bound, expectation, and variance estimates
(`thm_spat_mast_b`), and the unbounded second moment of the spatial edge-cost law when
`1 ≤ α` (`spatialMast_edgeCostMeasure_sq_not_integrable`), from Theorem 2.3 and Section 6 of
Ghurumuruhan Ganesan, *"Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights"* (`arXiv:2609.26162v1`).

## Main declarations

- `spatialMastNu`, `spatialMastNu_def`, `spatialMastNu_of_lt`, `spatialMastNu_of_le`: logarithmic
  scale factor `ν_n` in Theorem 2.3(b).
- `spatialMast_edgeCostMeasure_sq_not_integrable`: unbounded second moment of the spatial MAST
  edge-cost distribution `edgeCostMeasure` when `1 ≤ α`.
- `thm_spat_mast_b`: expectation, high-probability upper deviation, and (`α < 2 / 3`) variance
  bounds for spatial MASTs on `[0, 1]^2` (Theorem 2.3(b), eq. `(2.19)`).

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`):
  - Section 2, Theorem 2.3(b) (lines 340–355, eq. `(2.19)`):
    `spatialMastNu`, `thm_spat_mast_b`, `spatialMast_edgeCostMeasure_sq_not_integrable`.
  - Section 6 (lines 1265–1306): proof of Theorem 2.3(b).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal

local notation "Pt" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Scale Factor `spatialMastNu` and Positive-Diagonal Spatial Factor -/

/-- Logarithmic scale factor `ν_n`: `1` for `0 < α < 2 / 3`, and `Real.log n` for
`2 / 3 ≤ α < 1`. -/
def spatialMastNu (α : ℝ) (n : ℕ) : ℝ :=
  if α < 2 / 3 then 1 else Real.log n

/-- Definitional unfolding of `spatialMastNu`. -/
theorem spatialMastNu_def (α : ℝ) (n : ℕ) :
    spatialMastNu α n = if α < 2 / 3 then 1 else Real.log n := by rfl

/-- When `α < 2 / 3`, `spatialMastNu α n` equals `1`. -/
@[simp] theorem spatialMastNu_of_lt {α : ℝ} (h : α < 2 / 3) (n : ℕ) :
    spatialMastNu α n = 1 := by simp [spatialMastNu_def, h]

/-- When `2 / 3 ≤ α`, `spatialMastNu α n` equals `Real.log n`. -/
@[simp] theorem spatialMastNu_of_le {α : ℝ} (h : 2 / 3 ≤ α) (n : ℕ) :
    spatialMastNu α n = Real.log n := by simp [spatialMastNu_def, not_lt.mpr h]

/-- Symmetry of `spatialMastFactor α`. -/
theorem spatialMastFactor_symm (α : ℝ) (x y : Pt) :
    spatialMastFactor α x y = spatialMastFactor α y x := by
  rw [spatialMastFactor_def, spatialMastFactor_def, dist_comm]

/-- Nonnegativity of `spatialMastFactor α`. -/
theorem spatialMastFactor_nn (α : ℝ) (x y : Pt) : 0 ≤ spatialMastFactor α x y := by
  rw [spatialMastFactor_def]; exact Real.rpow_nonneg dist_nonneg _

/-- Uncurried measurability of `spatialMastFactor α`. -/
theorem measurable_spatialMastFactor (α : ℝ) :
    Measurable (uncurry (spatialMastFactor α)) := by
  have heq : uncurry (spatialMastFactor α) = fun p : Pt × Pt ↦ dist p.1 p.2 ^ (-α) := by
    ext ⟨x, y⟩; exact spatialMastFactor_def α x y
  rw [heq]; exact continuous_dist.measurable.pow_const (-α)

private def posSpatialMastFactor (α : ℝ) (x y : Pt) : ℝ :=
  if dist x y = 0 then 1 else spatialMastFactor α x y

private lemma posSpatialMastFactor_pos (α : ℝ) (x y : Pt) : 0 < posSpatialMastFactor α x y := by
  dsimp [posSpatialMastFactor]; split_ifs with h
  · exact one_pos
  · rw [spatialMastFactor_def]
    exact Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm h)) _

private lemma posSpatialMastFactor_symm (α : ℝ) (x y : Pt) :
    posSpatialMastFactor α x y = posSpatialMastFactor α y x := by
  dsimp [posSpatialMastFactor]; rw [dist_comm x y, spatialMastFactor_symm]

private lemma measurable_posSpatialMastFactor (α : ℝ) :
    Measurable (uncurry (posSpatialMastFactor α)) := by
  have heq : uncurry (posSpatialMastFactor α) =
      fun p : Pt × Pt ↦ if dist p.1 p.2 = 0 then 1 else spatialMastFactor α p.1 p.2 := by
    ext ⟨x, y⟩; rfl
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun continuous_dist.measurable measurable_const)
    measurable_const (measurable_spatialMastFactor α)

private lemma edgeCostMeasure_posSpatialMastFactor_eq {ε₁ ε₂ : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (α : ℝ) :
    edgeCostMeasure μX μW (posSpatialMastFactor α) =
      edgeCostMeasure μX μW (spatialMastFactor α) := by
  rw [edgeCostMeasure_def, edgeCostMeasure_def]
  have hnull : ((μX.prod μX).prod μW) ({p : Pt × Pt | ¬ 0 < dist p.1 p.2} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, ae_iff.mp (ae_dist_pos hμX), zero_mul]
  have hae : ∀ᵐ q : (Pt × Pt) × ℝ ∂((μX.prod μX).prod μW), 0 < dist q.1.1 q.1.2 :=
    ae_iff.mpr (by convert hnull using 2; ext ⟨p, w⟩; simp)
  refine Measure.map_congr (hae.mono fun q hq ↦ ?_)
  simp [posSpatialMastFactor, hq.ne']

/-- Distinct vertex marks have strictly positive Euclidean distance almost surely under
`graphMeasure` when vertex marks satisfy `HasBoundedUnitSquareDensity`. -/
theorem ae_distinct_marks_dist_pos {n : ℕ} {ε₁ ε₂ : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] {pEdge : Edge n → ℝ}
    (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂(graphMeasure μX μW pEdge), ∀ u v : Fin n, u ≠ v →
      0 < dist (vertexMark ω u) (vertexMark ω v) := by
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  rw [eventually_all]; intro u; rw [eventually_all]; intro v
  by_cases huv : u = v
  · exact ae_of_all _ fun _ hne ↦ absurd huv hne
  · have hlaw : HasLaw (fun ω : GraphConfig n Pt ↦ (vertexMark ω u, vertexMark ω v))
        (μX.prod μX) (graphMeasure μX μW pEdge) :=
      (TauCeti.measurePreserving_eval_pair (graphCoordMeasure μX μW pEdge)
        (a := .inl u) (b := .inl v) (by simpa using huv)).hasLaw
    have hm : MeasurableSet {p : Pt × Pt | 0 < dist p.1 p.2} :=
      measurableSet_lt measurable_const continuous_dist.measurable
    have h0 : (graphMeasure μX μW pEdge)
        ((fun ω ↦ (vertexMark ω u, vertexMark ω v)) ⁻¹' {p : Pt × Pt | 0 < dist p.1 p.2}ᶜ) =
        0 := by
      rw [← Measure.map_apply ((measurable_vertexMark u).prodMk (measurable_vertexMark v)) hm.compl,
        hlaw.map_eq]
      exact ae_iff.mp (ae_dist_pos hμX)
    exact (ae_iff.mpr h0).mono fun _ h _ ↦ h

private lemma ae_mastCost_posSpatialMastFactor_eq {n : ℕ} {ε₁ ε₂ : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] {pEdge : Edge n → ℝ}
    (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) (α : ℝ) :
    mastCost (posSpatialMastFactor α) =ᵐ[graphMeasure μX μW pEdge]
      mastCost (spatialMastFactor α) := by
  filter_upwards [ae_distinct_marks_dist_pos μX hμX μW hp] with ω hdist
  rw [mastCost_def, mastCost_def]; congr 1; ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  by_cases huv : u = v
  · subst huv; simp
  · rw [edgeCostFn_mk (posSpatialMastFactor_symm α) ω huv,
      edgeCostFn_mk (spatialMastFactor_symm α) ω huv]
    simp [posSpatialMastFactor, (hdist u v huv).ne']

/-! ### 2. Spatial MAST Upper Bounds, Expectation, and Variance (`thm_spat_mast_b`) -/

/-- A measure assigning zero mass to `Iic 0` is supported on `[0, ∞)` almost surely. -/
theorem ae_nonneg_of_Iic_zero {μW : Measure ℝ} (hW_pos : μW (Iic 0) = 0) :
    ∀ᵐ w ∂μW, 0 ≤ w :=
  ae_iff.mpr (measure_mono_null (fun _ hw ↦ (not_le.mp hw).le) hW_pos)

private lemma integrable_rpow_of_le {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {q s : ℝ} (hq0 : 0 ≤ q) (hqs : q ≤ s)
    (hW_mom : Integrable (fun w : ℝ ↦ w ^ s) μW) :
    Integrable (fun w : ℝ ↦ w ^ q) μW := by
  refine ((integrable_const (1 : ℝ)).add hW_mom).mono'
    (measurable_id.pow_const q).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_of_Iic_zero hW_pos] with w hw0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hw0 q)]; change w ^ q ≤ 1 + w ^ s
  have hs_nn : 0 ≤ w ^ s := Real.rpow_nonneg hw0 s
  by_cases hw1 : w ≤ 1
  · linarith [Real.rpow_le_one hw0 hw1 hq0]
  · linarith [Real.rpow_le_rpow_of_exponent_le (not_le.mp hw1).le hqs]

private lemma integrable_sq_edgeCostMeasure_spatial {ε₁ ε₂ α : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hW_sq : Integrable (fun w : ℝ ↦ w ^ 2) μW) :
    Integrable (fun x : ℝ ↦ x ^ 2) (edgeCostMeasure μX μW (spatialMastFactor α)) := by
  rw [edgeCostMeasure_def]
  have hf : Measurable (fun q : (Pt × Pt) × ℝ ↦ spatialMastFactor α q.1.1 q.1.2 * q.2) :=
    ((measurable_spatialMastFactor α).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))).mul measurable_snd
  rw [integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable hf.aemeasurable]
  have hfn : (fun x : ℝ ↦ x ^ 2) ∘ (fun q : (Pt × Pt) × ℝ ↦
      spatialMastFactor α q.1.1 q.1.2 * q.2) =
      fun q : (Pt × Pt) × ℝ ↦ (spatialMastFactor α q.1.1 q.1.2) ^ 2 * q.2 ^ 2 := by
    ext q; simp [mul_pow]
  rw [hfn]; exact (integrable_sq_spatialMastFactor hμX hα0 hα1).mul_prod hW_sq

private lemma integrable_id_and_le_of_sq_prob {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν) :
    Integrable id ν ∧ ∫ x, x ∂ν ≤ 1 + max (∫ x, x ^ 2 ∂ν) 1 := by
  have hint1 : Integrable id ν :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hint2).integrable
      one_le_two
  have h12 : Integrable (fun x : ℝ ↦ (1 : ℝ) + x ^ 2) ν := (integrable_const 1).add hint2
  have hle : ∫ x, x ∂ν ≤ 1 + ∫ x, x ^ 2 ∂ν :=
    (integral_mono hint1 h12 fun x ↦ by dsimp; nlinarith [sq_nonneg (x - 1)]).trans_eq
      (by rw [integral_add (integrable_const 1) hint2, integral_const]; simp)
  exact ⟨hint1, hle.trans (by linarith [le_max_left (∫ x, x ^ 2 ∂ν) 1])⟩

private lemma memLp_two_mastCost_of_sq {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (uncurry r))
    (hr_nn : ∀ x y, 0 ≤ r x y) (hr_symm : ∀ x y, r x y = r y x)
    (hc_int2 : Integrable (fun x : ℝ ↦ x ^ 2) (edgeCostMeasure μX μW r)) :
    MemLp (mastCost r) 2 (graphMeasure μX μW pEdge) := by
  have := isProbabilityMeasure_graphMeasure μX μW hp
  have := isProbabilityMeasure_edgeCostMeasure μX μW hr_meas
  have hc_lp : MemLp id 2 (edgeCostMeasure μX μW r) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hc_int2
  have hStop : MemLp (fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1) 2 (graphMeasure μX μW pEdge) :=
    memLp_finsetSum Finset.univ fun e _ ↦ hc_lp.comp_measurePreserving
      ⟨measurable_edgeCostFn hr_meas e.1, (hasLaw_edgeCostFn μX μW hp hr_meas hr_symm e).map_eq⟩
  refine hStop.mono' (measurable_mastCost hr_meas).aestronglyMeasurable ?_
  have hae_w : ∀ᵐ ω ∂(graphMeasure μX μW pEdge), ∀ e : Edge n, 0 ≤ edgeWeight ω e := by
    rw [eventually_all]; intro e
    have h0 : (graphMeasure μX μW pEdge) ((fun ω ↦ edgeWeight ω e) ⁻¹' Iic 0) = 0 := by
      rwa [← (hasLaw_edgeWeight μX μW hp e).map_eq,
        Measure.map_apply (measurable_edgeWeight e) measurableSet_Iic] at hW_pos
    exact ae_iff.mpr (measure_mono_null (fun _ hω ↦ (not_le.mp hω).le) h0)
  filter_upwards [hae_w] with ω hW
  rw [Real.norm_of_nonneg (mastCost_nonneg hr_nn hW)]
  exact mastCost_le_sum_edgeCostFn hr_nn hW

/-- For `1 ≤ α`, the spatial MAST edge-cost distribution
`edgeCostMeasure μX μW (spatialMastFactor α)` has infinite second moment. -/
theorem spatialMast_edgeCostMeasure_sq_not_integrable {ε₁ ε₂ α : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0) (hα : 1 ≤ α) :
    ¬ Integrable (fun x : ℝ ↦ x ^ 2) (edgeCostMeasure μX μW (spatialMastFactor α)) := by
  rw [edgeCostMeasure_def]
  have hf : Measurable (fun q : (Pt × Pt) × ℝ ↦ spatialMastFactor α q.1.1 q.1.2 * q.2) :=
    ((measurable_spatialMastFactor α).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))).mul measurable_snd
  rw [integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable hf.aemeasurable]
  exact spatialMast_cost_sq_not_integrable hμX hW_pos hα

/-- Spatial MAST upper deviation, expectation, and variance bounds: for spatial random marked
graphs on `unitSquare` with density bounded between `ε₁` and `ε₂`, `0 < α < 1`, and positive
edge weights with finite `s`-th moment (`s ≥ 2 / α + 1`), `E[mastCost] ≤
γ * n * (n * p) ^ (α / 2)`,
`P(mastCost ≤ γ * n * ν_n * (n * p) ^ (α / 2)) ≥ 1 - γ / log n - γ * p`, and when `α < 2 / 3`,
`Var(mastCost) ≤ γ₀ * n² * p * (n * p) ^ α`. -/
theorem thm_spat_mast_b {ε₁ ε₂ α s : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX]
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    (hα0 : 0 < α) (hα1 : α < 1) (hs : 2 / α + 1 ≤ s)
    (hW_mom : Integrable (fun w : ℝ ↦ w ^ s) μW) :
    ∃ γ > 0, ∃ γ₀ > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → γ * Real.log n / n ≤ p →
        let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
        let r := spatialMastFactor α
        ∫ ω, mastCost r ω ∂P ≤ γ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) ∧
          P.real {ω | mastCost r ω ≤ γ * (n : ℝ) * spatialMastNu α n * ((n : ℝ) * p) ^ (α / 2)} ≥
            1 - γ / Real.log n - γ * p ∧
          (α < 2 / 3 → variance (mastCost r) P ≤
            γ₀ * (n : ℝ) ^ 2 * p * ((n : ℝ) * p) ^ α) := by
  have hs_gt3 : 3 < 2 / α + 1 := by
    have : 2 < 2 / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  have hW_2a1 : Integrable (fun w : ℝ ↦ w ^ (2 / α + 1)) μW :=
    integrable_rpow_of_le hW_pos (by positivity) hs hW_mom
  have hW_sq : Integrable (fun w : ℝ ↦ w ^ 2) μW :=
    (integrable_rpow_of_le hW_pos (by norm_num) (by linarith : (2 : ℝ) ≤ s) hW_mom).congr
      (ae_of_all _ fun w ↦ Real.rpow_two w)
  obtain ⟨D, hD_pos, htail_D⟩ := spatialMast_cost_tail_bounds hμX hW_pos hα0 hW_2a1
  let r_pos := posSpatialMastFactor α
  have hrp_meas := measurable_posSpatialMastFactor α
  have hrp_pos := posSpatialMastFactor_pos α
  have hrp_symm := posSpatialMastFactor_symm α
  have hμc_eq := edgeCostMeasure_posSpatialMastFactor_eq μX hμX μW α
  let μ_c := edgeCostMeasure μX μW r_pos
  have : IsProbabilityMeasure μ_c := isProbabilityMeasure_edgeCostMeasure μX μW hrp_meas
  have hc_int2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_c := by
    dsimp [μ_c]; rw [hμc_eq]
    exact integrable_sq_edgeCostMeasure_spatial μX hμX μW hα0 hα1 hW_sq
  let B_mom2 : ℝ := max (∫ x, x ^ 2 ∂μ_c) 1
  have hBmom2_pos : 0 < B_mom2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨hc_int1, hc_mom1⟩ := integrable_id_and_le_of_sq_prob hc_int2
  let B_mom1 : ℝ := 1 + B_mom2
  let K_y : ℝ := max D 1
  have hKy_ge1 : 1 ≤ K_y := le_max_right D 1
  have hKy_pos : 0 < K_y := zero_lt_one.trans_le hKy_ge1
  have hs_gt1 : 1 < 2 / α := by
    have : 2 < 2 / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  obtain ⟨M_exp, hM_exp, γ_exp, hγ_exp, hexp_bd⟩ :=
    mastCost_expectation_le_of_tail (A₀ := 1 / 6) (B₀ := 2 * 1) (s := 2 / α) (C_tail := D)
      (y₀ := K_y) (B_mom := B_mom1) (by norm_num) (by norm_num) hs_gt1 hD_pos hKy_pos
      (by dsimp [B_mom1]; positivity)
  let C_E : ℝ := γ_exp * K_y
  have hCE_pos : 0 < C_E := mul_pos hγ_exp hKy_pos
  have hccdf_tail : ∀ {n : ℕ} {p : ℝ}, 0 < p → 1 ≤ (n : ℝ) * p →
      let y_n := K_y * ((n : ℝ) * p) ^ (α / 2)
      K_y ≤ y_n ∧ ∀ j : ℕ, ccdf μ_c ((2 : ℝ) ^ (j + 1) * y_n) ≤
        D / (((2 : ℝ) ^ j) ^ (2 / α) * ((n : ℝ) * p)) := by
    intro n p hp0 hnp1 y_n
    have hrpow_ge1 : 1 ≤ ((n : ℝ) * p) ^ (α / 2) := Real.one_le_rpow hnp1 (by positivity)
    have hyn_ge : K_y ≤ y_n := le_mul_of_one_le_right hKy_pos.le hrpow_ge1
    refine ⟨hyn_ge, fun j ↦ ?_⟩
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have harg_gt : D < (2 : ℝ) ^ (j + 1) * y_n := by
      have h1 : 2 * K_y ≤ (2 : ℝ) ^ (j + 1) * y_n := by
        rw [pow_succ']; nlinarith [hKy_pos]
      linarith [le_max_left D 1]
    have hf_map : Measurable (fun q : (Pt × Pt) × ℝ ↦ spatialMastFactor α q.1.1 q.1.2 * q.2) :=
      ((measurable_spatialMastFactor α).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))).mul measurable_snd
    have hccdf_eq : ccdf μ_c ((2 : ℝ) ^ (j + 1) * y_n) =
        ((μX.prod μX).prod μW).real
          {q | (2 : ℝ) ^ (j + 1) * y_n < spatialMastFactor α q.1.1 q.1.2 * q.2} := by
      dsimp [μ_c]; rw [hμc_eq, ccdf_def, edgeCostMeasure_def, measureReal_def,
        Measure.map_apply hf_map measurableSet_Ioi, ← measureReal_def]; rfl
    rw [hccdf_eq]
    refine (htail_D _ harg_gt).2.trans (div_le_div_of_nonneg_left hD_pos.le (by positivity) ?_)
    have hbase : (2 : ℝ) ^ j * ((n : ℝ) * p) ^ (α / 2) ≤ (2 : ℝ) ^ (j + 1) * y_n := by
      dsimp [y_n]; rw [pow_succ']
      have : 1 * ((2 : ℝ) ^ j * ((n : ℝ) * p) ^ (α / 2)) ≤
          (2 * K_y) * ((2 : ℝ) ^ j * ((n : ℝ) * p) ^ (α / 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ 2 / α)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) * p),
      show (α / 2) * (2 / α) = 1 by field_simp [hα0.ne'], Real.rpow_one] at hpow
  by_cases hα23 : α < 2 / 3
  · have hs_gt2 : 2 < 2 / α := by
      have : 3 < 2 / α := (lt_div_iff₀ hα0).mpr (by linarith)
      linarith
    obtain ⟨M_var, hM_var, γ_var, hγ_var, hvar_bd⟩ :=
      mastCost_variance_le_of_tail (a₀ := 1 / 6) (b₀ := 1) (γ₀ := 1 / 3) (s := 2 / α)
        (C_tail := D) (y₀ := K_y) (B_mom := B_mom2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hs_gt2 hD_pos hKy_pos hBmom2_pos
    let γ₀ : ℝ := γ_var * K_y ^ 2
    have hγ₀_pos : 0 < γ₀ := mul_pos hγ_var (sq_pos_of_pos hKy_pos)
    let γ : ℝ := max (max M_exp M_var) (max (max (2 * C_E) (γ₀ / C_E ^ 2)) (2 / Real.log 2))
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hγ_pos : 0 < γ :=
      lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨γ, hγ_pos, γ₀, hγ₀_pos, 4, fun {n} hn4 {p} hp hp_lb ↦ ?_⟩
    intro P r
    have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp
    have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure μX μW hpE
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge2 : Real.log 2 ≤ Real.log n :=
      Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n))
    have hlog_pos : 0 < Real.log n := hlog2.trans_le hlog_ge2
    have hnp_ge1 : 1 ≤ (n : ℝ) * p := by
      have hnp : γ * Real.log n ≤ (n : ℝ) * p := by
        have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le
        rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
      have hγ_lb : 2 / Real.log 2 ≤ γ := (le_max_right _ _).trans (le_max_right _ _)
      have h2_le := (div_mul_cancel₀ (2 : ℝ) hlog2.ne').symm.trans_le
        (mul_le_mul hγ_lb hlog_ge2 hlog2.le hγ_pos.le)
      linarith
    have hconn := uniformEdgeProb_const hn4 hp
    have hdeg := lemma_deg_b_degCond (by omega : 2 ≤ n) hconn
    obtain ⟨hyn_ge, htail_yn⟩ := hccdf_tail hp.1 hnp_ge1
    have hp_Me : M_exp * Real.log n / n ≤ p :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) hlog_pos.le) hn_pos.le).trans hp_lb
    have hp_Mv : M_var * Real.log n / n ≤ p :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) hlog_pos.le) hn_pos.le).trans hp_lb
    have hae_eq := ae_mastCost_posSpatialMastFactor_eq μX hμX μW hpE α
    have he_rp := hexp_bd (by omega) hp hp_Me hdeg μX μW hW_pos hrp_meas hrp_pos hrp_symm
      hc_int1 hc_mom1 hyn_ge htail_yn
    have hv_rp := hvar_bd (by omega) hconn hp_Mv μX μW hW_pos hrp_meas hrp_pos hrp_symm
      hc_int2 (le_max_left _ _) hyn_ge htail_yn
    have he_r : ∫ ω, mastCost r ω ∂P ≤ C_E * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) :=
      (integral_congr_ae hae_eq.symm).trans_le (he_rp.trans_eq (by dsimp [C_E]; ring))
    have hv_r : variance (mastCost r) P ≤ γ₀ * (n : ℝ) ^ 2 * p * ((n : ℝ) * p) ^ α := by
      rw [variance_congr hae_eq.symm]
      have hsq : (((n : ℝ) * p) ^ (α / 2)) ^ 2 = ((n : ℝ) * p) ^ α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      exact hv_rp.trans_eq (by dsimp [γ₀]; rw [mul_pow, hsq]; ring)
    have hCE_le : C_E ≤ γ / 2 := by
      have : 2 * C_E ≤ γ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      linarith
    refine ⟨he_r.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : C_E ≤ γ) hn_pos.le) (by positivity)), ?_, fun _ ↦ hv_r⟩
    rw [spatialMastNu_of_lt hα23, mul_one]
    have hcongr_set : P.real {ω | mastCost r ω ≤ γ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2)} =
        P.real {ω | mastCost r_pos ω ≤ γ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2)} :=
      measureReal_congr (hae_eq.symm.mono fun ω hω ↦ by dsimp [r, r_pos]; simp [hω])
    rw [hcongr_set]
    let t_dev : ℝ := C_E * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2)
    have ht_pos : 0 < t_dev := by dsimp [t_dev]; positivity
    have hsub : {ω : GraphConfig n Pt | mastCost r_pos ω ≤ γ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2)}ᶜ ⊆
        {ω | t_dev ≤ |mastCost r_pos ω - ∫ ω', mastCost r_pos ω' ∂P|} := fun ω hω ↦ by
      have hgt : γ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) < mastCost r_pos ω := not_le.mp hω
      have hm_le : ∫ ω', mastCost r_pos ω' ∂P ≤ t_dev :=
        he_rp.trans_eq (by dsimp [t_dev, C_E]; ring)
      have h2t : 2 * t_dev ≤ γ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) :=
        (show 2 * t_dev = (2 * C_E) * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) by
          dsimp [t_dev]; ring).trans_le
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
            (by positivity))
      rw [mem_ofPred_eq]; exact le_trans (by linarith) (le_abs_self _)
    have hlp := memLp_two_mastCost_of_sq μX μW hW_pos hpE hrp_meas
      (fun x y ↦ (hrp_pos x y).le) hrp_symm hc_int2
    have hvar_rp : variance (mastCost r_pos) P ≤ γ₀ * (n : ℝ) ^ 2 * p * ((n : ℝ) * p) ^ α := by
      rwa [variance_congr hae_eq]
    have hcheb : P {ω | mastCost r_pos ω ≤ γ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2)}ᶜ ≤
        ENNReal.ofReal (γ * p) := by
      refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hlp ht_pos).trans
        (ENNReal.ofReal_le_ofReal ?_))
      have hquot : (γ₀ * (n : ℝ) ^ 2 * p * ((n : ℝ) * p) ^ α) / t_dev ^ 2 =
          (γ₀ / C_E ^ 2) * p := by
        have hrpow_pos : 0 < ((n : ℝ) * p) ^ (α / 2) := Real.rpow_pos_of_pos (by positivity) _
        have hsq : (((n : ℝ) * p) ^ (α / 2)) ^ 2 = ((n : ℝ) * p) ^ α := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
        dsimp [t_dev]; rw [mul_pow, mul_pow, hsq]
        field_simp [hCE_pos.ne', hn_pos.ne', hrpow_pos.ne']
      have hle_γ : γ₀ / C_E ^ 2 ≤ γ :=
        (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact ((div_le_div_of_nonneg_right hvar_rp (sq_nonneg _)).trans_eq hquot).trans
        (mul_le_mul_of_nonneg_right hle_γ hp.1.le)
    have hcompl_real : P.real {ω | mastCost r_pos ω ≤ γ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2)}ᶜ ≤
        γ * p := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hγ_pos.le hp.1.le))
    have hsum := measureReal_add_measureReal_compl
      (s := {ω : GraphConfig n Pt | mastCost r_pos ω ≤ γ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2)})
      (measurableSet_le (measurable_mastCost hrp_meas) measurable_const) (μ := P)
    rw [probReal_univ] at hsum
    linarith [div_nonneg hγ_pos.le hlog_pos.le]
  · have hα_ge : 2 / 3 ≤ α := not_lt.mp hα23
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let γ : ℝ := max M_exp (max (C_E + 1) (2 / Real.log 2))
    have hγ_ge1 : 1 ≤ γ :=
      (by linarith [hCE_pos] : (1 : ℝ) ≤ C_E + 1).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ_ge1
    refine ⟨γ, hγ_pos, 1, one_pos, 4, fun {n} hn4 {p} hp hp_lb ↦ ?_⟩
    intro P r
    have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp
    have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure μX μW hpE
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge2 : Real.log 2 ≤ Real.log n :=
      Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n))
    have hlog_pos : 0 < Real.log n := hlog2.trans_le hlog_ge2
    have hnp_ge1 : 1 ≤ (n : ℝ) * p := by
      have hnp : γ * Real.log n ≤ (n : ℝ) * p := by
        have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le
        rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
      have hγ_lb : 2 / Real.log 2 ≤ γ := (le_max_right _ _).trans (le_max_right _ _)
      have h2_le := (div_mul_cancel₀ (2 : ℝ) hlog2.ne').symm.trans_le
        (mul_le_mul hγ_lb hlog_ge2 hlog2.le hγ_pos.le)
      linarith
    have hconn := uniformEdgeProb_const hn4 hp
    have hdeg := lemma_deg_b_degCond (by omega : 2 ≤ n) hconn
    obtain ⟨hyn_ge, htail_yn⟩ := hccdf_tail hp.1 hnp_ge1
    have hp_Me : M_exp * Real.log n / n ≤ p :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le)
        hn_pos.le).trans hp_lb
    have hae_eq := ae_mastCost_posSpatialMastFactor_eq μX hμX μW hpE α
    have he_rp := hexp_bd (by omega) hp hp_Me hdeg μX μW hW_pos hrp_meas hrp_pos hrp_symm
      hc_int1 hc_mom1 hyn_ge htail_yn
    have he_r : ∫ ω, mastCost r ω ∂P ≤ C_E * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) :=
      (integral_congr_ae hae_eq.symm).trans_le (he_rp.trans_eq (by dsimp [C_E]; ring))
    have hCE_le : C_E ≤ γ :=
      (by linarith : C_E ≤ C_E + 1).trans ((le_max_left _ _).trans (le_max_right _ _))
    refine ⟨he_r.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE_le hn_pos.le)
        (by positivity)), ?_, fun hlt ↦ absurd hlt hα23⟩
    rw [spatialMastNu_of_le hα_ge]
    let B_up : ℝ := γ * (n : ℝ) * Real.log n * ((n : ℝ) * p) ^ (α / 2)
    have hB_pos : 0 < B_up := by dsimp [B_up]; positivity
    have hcongr_set : P.real {ω | mastCost r ω ≤ B_up} = P.real {ω | mastCost r_pos ω ≤ B_up} :=
      measureReal_congr (hae_eq.symm.mono fun ω hω ↦ by dsimp [r, r_pos]; simp [hω])
    rw [hcongr_set]
    let A_bad : Set (GraphConfig n Pt) := {ω | mastCost r_pos ω ≤ B_up}ᶜ
    have hAbad_meas : MeasurableSet A_bad :=
      (measurableSet_le (measurable_mastCost hrp_meas) measurable_const).compl
    have hlp := memLp_two_mastCost_of_sq μX μW hW_pos hpE hrp_meas
      (fun x y ↦ (hrp_pos x y).le) hrp_symm hc_int2
    have hmast_int : Integrable (mastCost r_pos) P := hlp.integrable one_le_two
    have hae_nn : 0 ≤ᵐ[P] mastCost r_pos := by
      have hae_w : ∀ᵐ ω ∂P, ∀ e : Edge n, 0 ≤ edgeWeight ω e := by
        rw [eventually_all]; intro e
        have h0 : P ((fun ω ↦ edgeWeight ω e) ⁻¹' Iic 0) = 0 := by
          rwa [← (hasLaw_edgeWeight μX μW hpE e).map_eq,
            Measure.map_apply (measurable_edgeWeight e) measurableSet_Iic] at hW_pos
        exact ae_iff.mpr (measure_mono_null (fun _ hω ↦ (not_le.mp hω).le) h0)
      exact hae_w.mono fun _ hW ↦ mastCost_nonneg (fun x y ↦ (hrp_pos x y).le) hW
    have hmarkov : B_up * P.real A_bad ≤ ∫ ω, mastCost r_pos ω ∂P := by
      have h1 : P.real A_bad * B_up = ∫ _ in A_bad, B_up ∂P := by
        rw [setIntegral_const, smul_eq_mul]
      have h2 : ∫ _ in A_bad, B_up ∂P ≤ ∫ ω in A_bad, mastCost r_pos ω ∂P :=
        setIntegral_mono_on integrableOn_const hmast_int.integrableOn hAbad_meas
          fun _ hω ↦ (not_le.mp hω).le
      have h3 : ∫ ω in A_bad, mastCost r_pos ω ∂P ≤ ∫ ω, mastCost r_pos ω ∂P :=
        setIntegral_le_integral hmast_int hae_nn
      linarith
    have hbad_le : P.real A_bad ≤ γ / Real.log n := by
      have hdiv : P.real A_bad ≤ (C_E * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2)) / B_up :=
        (le_div_iff₀' hB_pos).mpr (hmarkov.trans (he_rp.trans_eq (by dsimp [C_E]; ring)))
      have heq : (C_E * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2)) / B_up =
          (C_E / γ) / Real.log n := by
        have hrp : 0 < ((n : ℝ) * p) ^ (α / 2) := Real.rpow_pos_of_pos (by positivity) _
        dsimp [B_up]; field_simp [hγ_pos.ne', hn_pos.ne', hlog_pos.ne', hrp.ne']
      have hCE_div : C_E / γ ≤ γ := ((div_le_one hγ_pos).mpr hCE_le).trans hγ_ge1
      exact (hdiv.trans_eq heq).trans (div_le_div_of_nonneg_right hCE_div hlog_pos.le)
    have hsum := measureReal_add_measureReal_compl (s := {ω : GraphConfig n Pt |
      mastCost r_pos ω ≤ B_up})
      (measurableSet_le (measurable_mastCost hrp_meas) measurable_const) (μ := P)
    rw [probReal_univ] at hsum
    have hgp_nn : 0 ≤ γ * p := mul_nonneg hγ_pos.le hp.1.le
    dsimp [A_bad] at hbad_le; linarith

end Papers.arxiv_2609_26162
end
