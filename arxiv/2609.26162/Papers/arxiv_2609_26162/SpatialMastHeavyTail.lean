module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_26162.Distributions
public import Papers.arxiv_2609_26162.RandomMarkedGraph
public import Papers.arxiv_2609_26162.SpatialGeometry

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2609_26162.SpatialMastUpper
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Spatial MAST Heavy-Tail Upper Bound (`1 < s`)

Heavy-tailed high-probability spatial MAST upper bound `spatialMast_whp_upper_of_heavy_tail` for
all `1 < s` and `0 < α < 2 / (s + 1)`, using a single truncation `T = n * (n * p) ^ (1 / s)` and an
Efron–Stein second-moment bound on `(2 * y, T]` (without requiring `s > 2` or finite edge-cost
variance), complementing `cor_example_two_a_expectation` (Corollary 2(a) and Section 7,
lines 361–365, 1346–1386 of `mst_cmb_pap16.tex`, `arXiv:2609.26162v1`).
-/

public section
noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal

local notation "Pt" => EuclideanSpace ℝ (Fin 2)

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

private lemma measureReal_iUnion_le_tsum_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (E : ℕ → Set Ω) (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hg : Summable g)
    (hE : ∀ k, P.real (E k) ≤ g k) : P.real (⋃ k : ℕ, E k) ≤ ∑' k : ℕ, g k := by
  have h1 : P (⋃ k : ℕ, E k) ≤ ∑' k : ℕ, ENNReal.ofReal (g k) :=
    (measure_iUnion_le E).trans (tsum_le_tsum fun k ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E k))]; exact ENNReal.ofReal_le_ofReal (hE k))
  rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hg] at h1; rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hg0))

private lemma posSpatialMastFactor_pointwise_tail_le
    {μX : Measure Pt} [IsProbabilityMeasure μX] {f : Pt → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    {α s B₂ : ℝ} (hα0 : 0 < α) (hαs : α < 2 / (s + 1)) (hs : 1 < s)
    (hB₂ : 0 < B₂) (hW_all : ∀ y > 0, ccdf μW y ≤ B₂ / y ^ s) :
    ∃ C > 0, ∀ (x₀ : Pt) {x : ℝ}, 0 < x →
      (μX.prod μW).real {q : Pt × ℝ | x < posSpatialMastFactor α x₀ q.1 * q.2} ≤ C / x ^ s := by
  have hs0 : 0 < s := by linarith
  have h2α_gt : s + 1 < 2 / α := by
    rw [lt_div_iff₀ hα0]; rw [lt_div_iff₀ (by linarith)] at hαs; linarith
  have hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ (s - 2 / α) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hε₂_nn : 0 ≤ ε₂ := by
    rcases (hasBoundedUnitSquareDensity_iff μX f ε₁ ε₂).mp hμX with ⟨hε₁, hε₁₂, _⟩
    exact hε₁.le.trans hε₁₂
  let K : ℝ := (ε₂ * Real.pi) * max (B₂ * (2 : ℝ) ^ s) 1
  let C : ℝ := B₂ + K * ∑' k : ℕ, (k : ℝ) ^ (s - 2 / α)
  have hC_pos : 0 < C := by
    have : 0 ≤ K * ∑' k : ℕ, (k : ℝ) ^ (s - 2 / α) :=
      mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  refine ⟨C, hC_pos, fun x₀ {x} hx ↦ ?_⟩
  let E : ℕ → Set (Pt × ℝ) := fun k ↦
    if k = 0 then univ ×ˢ Ioi x
    else {z : Pt | (k : ℝ) ≤ posSpatialMastFactor α x₀ z} ×ˢ Ioi (x / (k + 1 : ℝ))
  have hsub : {q : Pt × ℝ | x < posSpatialMastFactor α x₀ q.1 * q.2} ⊆ ⋃ k : ℕ, E k :=
    fun q hq ↦ by
      dsimp at hq
      have hrf_pos : 0 < posSpatialMastFactor α x₀ q.1 := posSpatialMastFactor_pos α x₀ q.1
      have hq2_pos : 0 < q.2 := by
        by_contra hle; linarith [mul_nonpos_of_nonneg_of_nonpos hrf_pos.le (not_lt.mp hle)]
      set k := Nat.floor (posSpatialMastFactor α x₀ q.1)
      refine mem_iUnion.mpr ⟨k, ?_⟩; dsimp [E]; split_ifs with hk0
      · refine ⟨mem_univ _, ?_⟩
        have hlt1 : posSpatialMastFactor α x₀ q.1 < 1 := by
          simpa [k, hk0] using Nat.lt_floor_add_one (posSpatialMastFactor α x₀ q.1)
        exact hq.trans (by nlinarith)
      · refine ⟨Nat.floor_le hrf_pos.le, ?_⟩
        simp only [mem_Ioi, div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)]
        exact hq.trans_le ((mul_le_mul_of_nonneg_right
          (Nat.lt_floor_add_one (posSpatialMastFactor α x₀ q.1)).le hq2_pos.le).trans_eq
          (mul_comm _ _))
  let g : ℕ → ℝ := fun k ↦ if k = 0 then B₂ / x ^ s else (K / x ^ s) * (k : ℝ) ^ (s - 2 / α)
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ by
    dsimp [g]; split_ifs <;>
      [positivity; exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    exact (((summable_nat_add_iff 1).mpr hsum).mul_left (K / x ^ s)).congr fun k ↦ by simp [g]
  have hterm : ∀ k : ℕ, (μX.prod μW).real (E k) ≤ g k := fun k ↦ by
    dsimp [E, g]; split_ifs with hk0
    · rw [measureReal_prod_prod, probReal_univ, one_mul, ← ccdf_def]; exact hW_all x hx
    · rw [measureReal_prod_prod]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hball_sub : {z : Pt | (k : ℝ) ≤ posSpatialMastFactor α x₀ z} ⊆
          Metric.closedBall x₀ ((k : ℝ) ^ (-(1 / α))) := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_comm]
        by_cases hd0 : dist x₀ z = 0
        · rw [hd0]; exact Real.rpow_nonneg hk_pos.le _
        · have hd_pos : 0 < dist x₀ z := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
          have hk_le : (k : ℝ) ≤ dist x₀ z ^ (-α) := by
            change (k : ℝ) ≤ posSpatialMastFactor α x₀ z at hz
            simp only [posSpatialMastFactor, hd0, ↓reduceIte, spatialMastFactor_def] at hz
            exact hz
          rw [Real.rpow_neg hd_pos.le] at hk_le
          have hinv : dist x₀ z ^ α ≤ (k : ℝ)⁻¹ :=
            (le_inv_comm₀ hk_pos (Real.rpow_pos_of_pos hd_pos α)).mp hk_le
          have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hd_pos α).le hinv
            (by positivity : 0 ≤ 1 / α)
          rwa [← Real.rpow_mul hd_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one,
            Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le] at hpow
      have hvol_le : μX.real {z : Pt | (k : ℝ) ≤ posSpatialMastFactor α x₀ z} ≤
          (ε₂ * Real.pi) * (k : ℝ) ^ (-(2 / α)) := by
        refine (measureReal_mono hball_sub).trans
          ((measureReal_le_of_hasBoundedUnitSquareDensity hμX measurableSet_closedBall).trans
            ((mul_le_mul_of_nonneg_left
              (volume_closedBall_inter_unitSquare_le x₀ (Real.rpow_nonneg hk_pos.le _))
              hε₂_nn).trans_eq ?_))
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
        ring_nf
      have h2 : μW.real (Ioi (x / (k + 1 : ℝ))) ≤
          max (B₂ * (2 : ℝ) ^ s) 1 * ((k : ℝ) ^ s / x ^ s) := by
        rw [← ccdf_def]
        by_cases hkx : (k : ℝ) ≤ x
        · have hk1 : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
            have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
            linarith
          have hpow : (k + 1 : ℝ) ^ s ≤ (2 : ℝ) ^ s * (k : ℝ) ^ s :=
            (Real.rpow_le_rpow (by positivity) hk1 hs0.le).trans_eq
              (Real.mul_rpow (by norm_num) hk_pos.le)
          calc
            ccdf μW (x / (k + 1 : ℝ)) ≤ B₂ / (x / (k + 1 : ℝ)) ^ s := hW_all _ (by positivity)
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
          exact (ccdf_le_one μW _).trans (by nlinarith [le_max_right (B₂ * (2 : ℝ) ^ s) 1])
      have hpow_mul : ((ε₂ * Real.pi) * (k : ℝ) ^ (-(2 / α))) *
          (max (B₂ * (2 : ℝ) ^ s) 1 * ((k : ℝ) ^ s / x ^ s)) =
          (K / x ^ s) * ((k : ℝ) ^ s * (k : ℝ) ^ (-(2 / α))) := by dsimp [K]; ring
      refine ((mul_le_mul hvol_le h2 measureReal_nonneg (by positivity)).trans_eq hpow_mul).trans_eq
        ?_
      rw [← Real.rpow_add hk_pos, sub_eq_add_neg]
  have htsum_eq : ∑' k : ℕ, g k = C / x ^ s := by
    rw [hg_sum.tsum_eq_zero_add]
    have hg_tail : ∑' k : ℕ, g (k + 1) = (K / x ^ s) * ∑' k : ℕ, (k : ℝ) ^ (s - 2 / α) := by
      rw [hsum.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith), zero_add,
        ← tsum_mul_left]
      exact tsum_congr fun k ↦ by simp [g]
    rw [show g 0 = B₂ / x ^ s from by simp [g], hg_tail]; dsimp [C]; ring
  exact (measureReal_mono hsub).trans
    ((measureReal_iUnion_le_tsum_local E g hg0 hg_sum hterm).trans_eq htsum_eq)

private lemma edgeCostMeasure_tail_le_of_pointwise {μX : Measure Pt} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW] {α s C : ℝ} (hC : 0 < C)
    (hpt : ∀ (x₀ : Pt) {x : ℝ}, 0 < x →
      (μX.prod μW).real {q : Pt × ℝ | x < posSpatialMastFactor α x₀ q.1 * q.2} ≤ C / x ^ s)
    {x : ℝ} (hx : 0 < x) :
    ccdf (edgeCostMeasure μX μW (posSpatialMastFactor α)) x ≤ C / x ^ s := by
  let r_pos := posSpatialMastFactor α
  have hrp_meas := measurable_posSpatialMastFactor α
  have hf_map : Measurable (fun q : (Pt × Pt) × ℝ ↦ r_pos q.1.1 q.1.2 * q.2) :=
    (hrp_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))).mul measurable_snd
  let S : Set ((Pt × Pt) × ℝ) := {q | x < r_pos q.1.1 q.1.2 * q.2}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hf_map
  have hle_enn : ((μX.prod μX).prod μW) S ≤ ENNReal.ofReal (C / x ^ s) := by
    rw [← lintegral_indicator_one hS_meas]
    have h1 : ∫⁻ q, S.indicator 1 q ∂((μX.prod μX).prod μW) =
        ∫⁻ x₀, ∫⁻ q' : Pt × ℝ,
          {q' : Pt × ℝ | x < r_pos x₀ q'.1 * q'.2}.indicator 1 q' ∂(μX.prod μW) ∂μX := by
      let fS : (Pt × Pt) × ℝ → ℝ≥0∞ := S.indicator 1
      let gS : Pt × Pt → ℝ≥0∞ := fun p ↦ ∫⁻ w : ℝ, fS (p, w) ∂μW
      have hfS_meas : AEMeasurable fS ((μX.prod μX).prod μW) :=
        (measurable_const.indicator hS_meas).aemeasurable
      have hgS_meas : AEMeasurable gS (μX.prod μX) :=
        (measurable_const.indicator hS_meas).lintegral_prod_right'.aemeasurable
      change ∫⁻ q, fS q ∂((μX.prod μX).prod μW) = _
      rw [lintegral_prod fS hfS_meas, lintegral_prod gS hgS_meas]
      refine lintegral_congr fun x₀ ↦ ?_
      let f₀ : Pt × ℝ → ℝ≥0∞ := {q' : Pt × ℝ | x < r_pos x₀ q'.1 * q'.2}.indicator 1
      have hS₀_meas : MeasurableSet {q' : Pt × ℝ | x < r_pos x₀ q'.1 * q'.2} :=
        measurableSet_lt measurable_const
          ((hrp_meas.comp (measurable_const.prodMk measurable_fst)).mul measurable_snd)
      change _ = ∫⁻ q' : Pt × ℝ, f₀ q' ∂(μX.prod μW)
      rw [lintegral_prod f₀ (measurable_const.indicator hS₀_meas).aemeasurable]
      refine lintegral_congr fun x₁ ↦ lintegral_congr fun w ↦ ?_
      simp [fS, f₀, S, Set.indicator]
    rw [h1]
    refine (lintegral_mono fun x₀ ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
    have hS₀_meas : MeasurableSet {q' : Pt × ℝ | x < r_pos x₀ q'.1 * q'.2} :=
      measurableSet_lt measurable_const
        ((hrp_meas.comp (measurable_const.prodMk measurable_fst)).mul measurable_snd)
    rw [lintegral_indicator_one hS₀_meas, ← ENNReal.ofReal_toReal (measure_ne_top (μX.prod μW) _)]
    exact ENNReal.ofReal_le_ofReal (hpt x₀ hx)
  rw [ccdf_def, edgeCostMeasure_def, measureReal_def, Measure.map_apply hf_map measurableSet_Ioi]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma integral_ite_gt_le_of_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {C s a : ℝ} (hC : 0 < C) (hs : 1 < s) (ha : 0 < a)
    (htail : ∀ t ≥ a, ccdf ν t ≤ C / t ^ s) :
    let g : ℝ → ℝ := fun x ↦ if a < x then x else 0
    Integrable g ν ∧ ∫ x, g x ∂ν ≤ C * (1 + 1 / (s - 1)) * a ^ (1 - s) := by
  intro g
  have hg_meas : Measurable g := Measurable.ite measurableSet_Ioi measurable_id measurable_const
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by dsimp [g]; split_ifs with h <;> [linarith; rfl]
  let νg : Measure ℝ := ν.map g
  have hνg_0 : νg (Iio 0) = 0 := by
    rw [Measure.map_apply hg_meas measurableSet_Iio,
      show g ⁻¹' Iio 0 = ∅ from eq_empty_iff_forall_notMem.mpr fun x (hx : g x < 0) ↦
        not_le.mpr hx (hg_nn x), measure_empty]
  have hIoc_bd : ∫⁻ t in Ioc 0 a, νg (Ioi t) ∂volume ≤ ENNReal.ofReal (C * a ^ (1 - s)) := by
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (C / a ^ s))
        measurableSet_Ioc fun t ht ↦ ?_).trans ?_
    · have hpre : g ⁻¹' Ioi t = Ioi a := by
        ext x; simp only [mem_preimage, mem_Ioi, g]; split_ifs with hx
        · exact ⟨fun _ ↦ hx, fun h ↦ lt_of_le_of_lt ht.2 h⟩
        · exact ⟨fun h0 ↦ absurd h0 (not_lt.mpr ht.1.le), fun hax ↦ absurd hax hx⟩
      rw [Measure.map_apply hg_meas measurableSet_Ioi, hpre,
        ← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi a)), ← measureReal_def, ← ccdf_def]
      exact ENNReal.ofReal_le_ofReal (htail a le_rfl)
    · rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by
        rw [div_eq_mul_inv, ← Real.rpow_neg ha.le, mul_assoc, ← Real.rpow_add_one ha.ne',
          neg_add_eq_sub, sub_eq_neg_add, neg_add_eq_sub]))
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ C * t ^ (-s)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) ha).const_mul C
  have hIoi_bd : ∫⁻ t in Ioi a, νg (Ioi t) ∂volume ≤
      ENNReal.ofReal (C * (a ^ (1 - s) / (s - 1))) := by
    have hle_fn : ∫⁻ t in Ioi a, νg (Ioi t) ∂volume ≤
        ∫⁻ t in Ioi a, ENNReal.ofReal (C * t ^ (-s)) ∂volume := by
      refine setLIntegral_mono' measurableSet_Ioi fun t (ht : a < t) ↦ ?_
      have hpre : g ⁻¹' Ioi t = Ioi t := by
        ext x; simp only [mem_preimage, mem_Ioi, g]; split_ifs with hx
        · rfl
        · exact ⟨fun h0 ↦ absurd h0 (not_lt.mpr (ha.le.trans ht.le)),
            fun htx ↦ absurd (lt_trans ht htx) hx⟩
      rw [Measure.map_apply hg_meas measurableSet_Ioi, hpre,
        ← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi t)), ← measureReal_def, ← ccdf_def]
      refine ENNReal.ofReal_le_ofReal ((htail t ht.le).trans_eq ?_)
      rw [div_eq_mul_inv, Real.rpow_neg (ha.trans ht).le]
    refine hle_fn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ mul_nonneg hC.le (Real.rpow_nonneg (ha.trans ht).le _)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h_eq : (-s + 1 : ℝ) = -(s - 1) := by ring
    rw [h_eq, div_neg, neg_div, neg_neg, show -(s - 1) = 1 - s by ring]
  have hlint_g : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤
      ENNReal.ofReal (C * (1 + 1 / (s - 1)) * a ^ (1 - s)) := by
    have hmap : ∫⁻ x, ENNReal.ofReal (g x) ∂ν = ∫⁻ y, ENNReal.ofReal (y ^ (1 : ℝ)) ∂νg := by
      have hm_p1 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (y ^ (1 : ℝ))) :=
        (measurable_id.pow_const (1 : ℝ)).ennreal_ofReal
      rw [show (fun x ↦ ENNReal.ofReal (g x)) = fun x ↦ ENNReal.ofReal (g x ^ (1 : ℝ)) from
        funext fun x ↦ by rw [Real.rpow_one]]
      exact (lintegral_map hm_p1 hg_meas).symm
    rw [hmap, lintegral_rpow_eq_lintegral_ccdf νg hνg_0 zero_lt_one, ENNReal.ofReal_one, one_mul]
    have hcongr : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ ((1 : ℝ) - 1)) * νg (Ioi t) ∂volume =
        ∫⁻ t in Ioi 0, νg (Ioi t) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp [sub_self, Real.rpow_zero]
    rw [hcongr, ← Set.Ioc_union_Ioi_eq_Ioi ha.le,
      Measure.restrict_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
      lintegral_add_measure]
    refine (add_le_add hIoc_bd hIoi_bd).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hg_int : Integrable g ν := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖g x‖ₑ ∂ν < ⊤
    have hnorm : (fun x ↦ ‖g x‖ₑ) = fun x ↦ ENNReal.ofReal (g x) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn x)]
    rw [hnorm]
    exact hlint_g.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
  exact hlint_g

private lemma Ioc_subset_biUnion_dyad (a : ℝ) (k : ℕ) :
    Ioc a ((2 : ℝ) ^ k * a) ⊆
      ⋃ j ∈ Finset.range k, Ioc ((2 : ℝ) ^ j * a) ((2 : ℝ) ^ (j + 1) * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro t ht
    rcases le_or_gt t ((2 : ℝ) ^ k * a) with hle | hgt
    · obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.mp (ih ⟨ht.1, hle⟩)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)),
        hmem⟩
    · exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ⟨hgt, ht.2⟩⟩

private lemma integral_ite_Ioc_sq_le_of_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {C s a b : ℝ} (hC : 0 < C) (_hs : 1 < s) (ha : 0 < a) (hab : a ≤ b) {k : ℕ}
    (hbk : b ≤ (2 : ℝ) ^ k * a) (htail : ∀ t ≥ a, ccdf ν t ≤ C / t ^ s) :
    let g : ℝ → ℝ := fun x ↦ if a < x ∧ x ≤ b then x else 0
    ∫ x, g x ^ 2 ∂ν ≤ 2 * C * a ^ (2 - s) +
      4 * C * a ^ (2 - s) * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (2 - s)) ^ j := by
  intro g
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic) measurable_id measurable_const
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by dsimp [g]; split_ifs with h <;> [linarith [h.1]; rfl]
  have hg_le_b : ∀ x, g x ≤ b := fun x ↦ by
    dsimp [g]; split_ifs with h <;> [exact h.2; exact ha.le.trans hab]
  have hg2_int : Integrable (fun x ↦ g x ^ 2) ν :=
    ((integrable_const (b ^ 2)).mono' (hg_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hg_nn x) (hg_le_b x) 2))
  let νg : Measure ℝ := ν.map g
  have hνg_0 : νg (Iio 0) = 0 := by
    rw [Measure.map_apply hg_meas measurableSet_Iio,
      show g ⁻¹' Iio 0 = ∅ from eq_empty_iff_forall_notMem.mpr fun x (hx : g x < 0) ↦
        not_le.mpr hx (hg_nn x), measure_empty]
  have hIoc0_bd : ∫⁻ t in Ioc 0 a, ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) * νg (Ioi t) ∂volume ≤
      ENNReal.ofReal (C * a ^ (2 - s)) := by
    have hev : ∀ᵐ t ∂(volume.restrict (Ioc 0 a)),
        ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) * νg (Ioi t) ≤ ENNReal.ofReal (a * (C / a ^ s)) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
        have hsub : g ⁻¹' Ioi t ⊆ Ioi a := fun x hx ↦ by
          change t < if a < x ∧ x ≤ b then x else 0 at hx
          split_ifs at hx with hax
          · exact hax.1
          · exact absurd hx (not_lt.mpr ht.1.le)
        have hνg_le : νg (Ioi t) ≤ ENNReal.ofReal (C / a ^ s) := by
          rw [Measure.map_apply hg_meas measurableSet_Ioi]
          refine (measure_mono hsub).trans ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi a)), ← measureReal_def, ← ccdf_def]
          exact ENNReal.ofReal_le_ofReal (htail a le_rfl)
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal ht.2) hνg_le).trans_eq
          (ENNReal.ofReal_mul ha.le).symm
    refine (lintegral_mono_ae hev).trans ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [div_eq_mul_inv, ← Real.rpow_neg ha.le,
      show a * (C * a ^ (-s)) * a = C * (a ^ 2 * a ^ (-s)) by ring, ← Real.rpow_two a,
      ← Real.rpow_add ha, show (2 : ℝ) + -s = 2 - s by ring]
  have hIoi_b_zero :
      ∫⁻ t in Ioi b, ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) * νg (Ioi t) ∂volume = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi fun t (ht : b < t) ↦ ?_
    have hem : g ⁻¹' Ioi t = ∅ := eq_empty_iff_forall_notMem.mpr fun x (hx : t < g x) ↦
      not_le.mpr (lt_trans ht hx) (hg_le_b x)
    rw [Pi.zero_apply, Measure.map_apply hg_meas measurableSet_Ioi, hem, measure_empty, mul_zero]
  have hIoc_ab_bd : ∫⁻ t in Ioc a b, ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) * νg (Ioi t) ∂volume ≤
      ∑ j ∈ Finset.range k, ENNReal.ofReal (2 * C * a ^ (2 - s) * ((2 : ℝ) ^ (2 - s)) ^ j) := by
    have hsub_u : Ioc a b ⊆ ⋃ j ∈ Finset.range k, Ioc ((2 : ℝ) ^ j * a) ((2 : ℝ) ^ (j + 1) * a) :=
      (Ioc_subset_Ioc_right hbk).trans (Ioc_subset_biUnion_dyad a k)
    have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint
        (fun j ↦ Ioc ((2 : ℝ) ^ j * a) ((2 : ℝ) ^ (j + 1) * a)) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro t hti htj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hle : (2 : ℝ) ^ (i + 1) * a ≤ (2 : ℝ) ^ j * a :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)) ha.le
        linarith [hti.2, htj.1]
      · have hle : (2 : ℝ) ^ (j + 1) * a ≤ (2 : ℝ) ^ i * a :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)) ha.le
        linarith [hti.1, htj.2]
    refine (lintegral_mono_set hsub_u).trans ?_
    rw [lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let aj : ℝ := (2 : ℝ) ^ j * a
    have haj_pos : 0 < aj := by dsimp [aj]; positivity
    have haj_ge : a ≤ aj := le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
    have hev_j : ∀ᵐ t ∂(volume.restrict (Ioc aj ((2 : ℝ) ^ (j + 1) * a))),
        ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) * νg (Ioi t) ≤
          ENNReal.ofReal ((2 * aj) * (C / aj ^ s)) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
        have hsub : g ⁻¹' Ioi t ⊆ Ioi aj := fun x hx ↦ by
          change t < if a < x ∧ x ≤ b then x else 0 at hx
          split_ifs at hx with hax
          · exact ht.1.trans hx
          · exact absurd hx (not_lt.mpr (haj_pos.le.trans ht.1.le))
        have hνg_le : νg (Ioi t) ≤ ENNReal.ofReal (C / aj ^ s) := by
          rw [Measure.map_apply hg_meas measurableSet_Ioi]
          refine (measure_mono hsub).trans ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi aj)), ← measureReal_def, ← ccdf_def]
          exact ENNReal.ofReal_le_ofReal (htail aj haj_ge)
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (ht.2.trans_eq (by dsimp [aj]; rw [pow_succ']; ring))) hνg_le).trans_eq
          (ENNReal.ofReal_mul (by positivity)).symm
    refine (lintegral_mono_ae hev_j).trans ?_
    rw [setLIntegral_const, Real.volume_Ioc,
      show (2 : ℝ) ^ (j + 1) * a - aj = aj by dsimp [aj]; rw [pow_succ']; ring,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp [aj]
    rw [Real.mul_rpow (by positivity) ha.le, ← Real.rpow_natCast (2 : ℝ) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast ((2 : ℝ) ^ (2 - s)) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show 2 * ((2 : ℝ) ^ (j : ℝ) * a) * (C / ((2 : ℝ) ^ ((j : ℝ) * s) * a ^ s)) *
          ((2 : ℝ) ^ (j : ℝ) * a) =
        2 * C * (a ^ 2 / a ^ s) * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (j : ℝ) /
          (2 : ℝ) ^ ((j : ℝ) * s)) by ring,
      show a ^ 2 / a ^ s = a ^ (2 - s) by
        rw [← Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg ha.le, ← Real.rpow_add ha,
          sub_eq_add_neg],
      show (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (j : ℝ) / (2 : ℝ) ^ ((j : ℝ) * s) =
        (2 : ℝ) ^ ((2 - s) * (j : ℝ)) by
        rw [← Real.rpow_add zero_lt_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_add zero_lt_two]; congr 1; ring]
  have htotal_enn : ENNReal.ofReal (∫ x, g x ^ 2 ∂ν) ≤ ENNReal.ofReal (2 * C * a ^ (2 - s) +
      4 * C * a ^ (2 - s) * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (2 - s)) ^ j) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ fun x ↦ sq_nonneg _)]
    have hmap : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂ν = ∫⁻ y, ENNReal.ofReal (y ^ (2 : ℝ)) ∂νg := by
      have hm_p2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (y ^ (2 : ℝ))) :=
        (measurable_id.pow_const (2 : ℝ)).ennreal_ofReal
      rw [show (fun x ↦ ENNReal.ofReal (g x ^ 2)) = fun x ↦ ENNReal.ofReal (g x ^ (2 : ℝ)) from
        funext fun x ↦ by rw [Real.rpow_two]]
      exact (lintegral_map hm_p2 hg_meas).symm
    rw [hmap, lintegral_rpow_eq_lintegral_ccdf νg hνg_0 zero_lt_two]
    have hsplit1 : Ioi (0 : ℝ) = Ioc 0 a ∪ (Ioc a b ∪ Ioi b) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le, ← Set.Ioc_union_Ioi_eq_Ioi hab]
    rw [hsplit1, Measure.restrict_union (disjoint_left.mpr fun t ht1 ht2 ↦ by
        rcases ht2 with ⟨ht2, _⟩ | (ht2 : b < t) <;> linarith [ht1.2, ht2, hab])
      (measurableSet_Ioc.union measurableSet_Ioi), lintegral_add_measure,
      Measure.restrict_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
      lintegral_add_measure, hIoi_b_zero, add_zero]
    refine (mul_le_mul_of_nonneg_left (add_le_add hIoc0_bd hIoc_ab_bd) zero_le).trans ?_
    rw [mul_add, ← ENNReal.ofReal_mul zero_le_two, Finset.mul_sum]
    have hsum_enn : ∑ j ∈ Finset.range k, ENNReal.ofReal 2 *
          ENNReal.ofReal (2 * C * a ^ (2 - s) * ((2 : ℝ) ^ (2 - s)) ^ j) =
        ENNReal.ofReal (4 * C * a ^ (2 - s) * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (2 - s)) ^ j) := by
      simp_rw [← ENNReal.ofReal_mul zero_le_two]
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_enn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htotal_enn

private lemma card_edge_incident_le {n : ℕ} (hn2 : 2 ≤ n) (v : Fin n) :
    (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).card ≤ n := by
  classical
  let u₀ : Fin n := ⟨if v.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hu₀ : u₀ ≠ v := Fin.ne_of_val_ne (by dsimp [u₀]; split_ifs <;> omega)
  let e₀ : Edge n := mkEdge v u₀ hu₀.symm
  let f : Fin n → Edge n := fun u ↦ if h : u ≠ v then mkEdge v u h.symm else e₀
  have hsub : Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1) ⊆ (Finset.univ.erase v).image f := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨z, hz⟩ := e
    induction z using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hz
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · refine Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩, ?_⟩
        simp only [f, hab.symm, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl
      · refine Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩, ?_⟩
        simp only [f, hab, ne_eq, not_false_eq_true, ↓reduceDIte]; exact Subtype.ext Sym2.eq_swap
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))

private lemma integral_trunc_mul_trunc_incident_le {n : ℕ}
    (μX : Measure Pt) [IsProbabilityMeasure μX]
    (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {p α s y T C_pt : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hy : 0 < y) (hT : 0 < T)
    (hs : 1 < s) (hC_pt : 0 < C_pt)
    (hpt : ∀ (x₀ : Pt) {x : ℝ}, 0 < x →
      (μX.prod μW).real {q : Pt × ℝ | x < posSpatialMastFactor α x₀ q.1 * q.2} ≤ C_pt / x ^ s)
    {v : Fin n} {e₁ e₂ : Edge n} (hv₁ : v ∈ e₁.1) (hv₂ : v ∈ e₂.1) (hne : e₁ ≠ e₂) :
    let r_pos := posSpatialMastFactor α
    let B : Edge n → GraphConfig n Pt → ℝ := fun e ω ↦
      if edgeState ω e = true ∧ 2 * y < edgeCostFn r_pos ω e.1 ∧ edgeCostFn r_pos ω e.1 ≤ T then
        edgeCostFn r_pos ω e.1 else 0
    ∫ ω, B e₁ ω * B e₂ ω ∂(graphMeasure μX μW (fun _ : Edge n ↦ p)) ≤
      (p * (C_pt * (1 + 1 / (s - 1)) * (2 * y) ^ (1 - s))) ^ 2 := by
  intro r_pos B
  have hpIcc : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp
  have := isProbabilityMeasure_graphMeasure μX μW hpIcc
  have := isProbabilityMeasure_graphCoordMeasure μX μW hpIcc
  have := isProbabilityMeasure_bernoulliBoolMeasure (Ioo_subset_Icc_self hp)
  have hrp_meas := measurable_posSpatialMastFactor α
  have hrp_symm := posSpatialMastFactor_symm α
  let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
  let coord := graphCoordMeasure μX μW (fun _ : Edge n ↦ p)
  have hex_other : ∀ e : Edge n, v ∈ e.1 → ∃ u ≠ v, e.1 = s(v, u) := fun e hv ↦ by
    obtain ⟨z, hz⟩ := e; induction z using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hz
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨b, hab.symm, rfl⟩
      · exact ⟨a, hab, Sym2.eq_swap⟩
  obtain ⟨u₁, hu₁, he₁⟩ := hex_other e₁ hv₁
  obtain ⟨u₂, hu₂, he₂⟩ := hex_other e₂ hv₂
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hne (Subtype.ext (by rw [he₁, he₂, h]))
  let ν_rest : Measure (∀ j : {j : Fin n ⊕ Edge n // j ≠ .inl v}, GraphFiber Pt n j.1) :=
    Measure.pi fun j ↦ coord j.1
  have : ∀ j : {j : Fin n ⊕ Edge n // j ≠ .inl v}, IsProbabilityMeasure (coord j.1) :=
    fun j ↦ inferInstance
  have : IsProbabilityMeasure ν_rest := Measure.pi.instIsProbabilityMeasure _
  let g_val : Pt → Pt × (Bool × ℝ) → ℝ := fun x q ↦
    if q.2.1 = true ∧ 2 * y < r_pos x q.1 * q.2.2 ∧ r_pos x q.1 * q.2.2 ≤ T then
      r_pos x q.1 * q.2.2 else 0
  have hm_pair : ∀ x : Pt, Measurable (g_val x) := fun x ↦ by
    have hcost : Measurable (fun q : Pt × (Bool × ℝ) ↦ r_pos x q.1 * q.2.2) :=
      (hrp_meas.comp (measurable_const.prodMk measurable_fst)).mul
        (measurable_snd.comp measurable_snd)
    have hst : MeasurableSet {q : Pt × (Bool × ℝ) | q.2.1 = true} :=
      (MeasurableSet.of_discrete (s := {true})).preimage (measurable_fst.comp measurable_snd)
    refine Measurable.ite ?_ hcost measurable_const
    exact hst.inter ((measurableSet_lt measurable_const hcost).inter
      (measurableSet_le hcost measurable_const))
  have hm_full : Measurable (fun q : Pt × (Pt × (Bool × ℝ)) ↦ g_val q.1 q.2) := by
    have hcost : Measurable (fun q : Pt × (Pt × (Bool × ℝ)) ↦ r_pos q.1 q.2.1 * q.2.2.2) :=
      (hrp_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hst : MeasurableSet {q : Pt × (Pt × (Bool × ℝ)) | q.2.2.1 = true} :=
      (MeasurableSet.of_discrete (s := {true})).preimage
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    refine Measurable.ite ?_ hcost measurable_const
    exact hst.inter ((measurableSet_lt measurable_const hcost).inter
      (measurableSet_le hcost measurable_const))
  have hg_val_nn : ∀ x q, 0 ≤ g_val x q := fun x q ↦ by
    dsimp [g_val]; split_ifs with h <;> [linarith [h.2.1]; rfl]
  have hg_val_le : ∀ x q, g_val x q ≤ T := fun x q ↦ by
    dsimp [g_val]; split_ifs with h <;> [exact h.2.2; exact hT.le]
  let j_u₁ : {j : Fin n ⊕ Edge n // j ≠ .inl v} := ⟨.inl u₁, by simp [hu₁]⟩
  let j_e₁ : {j : Fin n ⊕ Edge n // j ≠ .inl v} := ⟨.inr e₁, by simp⟩
  let j_u₂ : {j : Fin n ⊕ Edge n // j ≠ .inl v} := ⟨.inl u₂, by simp [hu₂]⟩
  let j_e₂ : {j : Fin n ⊕ Edge n // j ≠ .inl v} := ⟨.inr e₂, by simp⟩
  have hB_eq : ∀ ω : GraphConfig n Pt,
      B e₁ ω * B e₂ ω =
        g_val (Equiv.piSplitAt (.inl v) (GraphFiber Pt n) ω).1
          ((Equiv.piSplitAt (.inl v) (GraphFiber Pt n) ω).2 j_u₁,
           (Equiv.piSplitAt (.inl v) (GraphFiber Pt n) ω).2 j_e₁) *
        g_val (Equiv.piSplitAt (.inl v) (GraphFiber Pt n) ω).1
          ((Equiv.piSplitAt (.inl v) (GraphFiber Pt n) ω).2 j_u₂,
           (Equiv.piSplitAt (.inl v) (GraphFiber Pt n) ω).2 j_e₂) := fun ω ↦ by
    have hB_side : ∀ {e : Edge n} {u : Fin n} (hu : u ≠ v) (he : e.1 = s(v, u)),
        B e ω = g_val (ω (.inl v)) (ω (.inl u), ω (.inr e)) := fun {e u} hu he ↦ by
      have hcost : edgeCostFn r_pos ω e.1 = r_pos (ω (.inl v)) (ω (.inl u)) * (ω (.inr e)).2 := by
        rw [he, edgeCostFn_mk hrp_symm ω hu.symm]
        have hmk : mkEdge v u hu.symm = e := Subtype.ext he.symm
        rw [hmk]; rfl
      dsimp [B, g_val, edgeState_def]; rw [hcost]; rfl
    rw [hB_side hu₁ he₁, hB_side hu₂ he₂]; rfl
  let F_pair : GraphFiber Pt n (.inl v) ×
      (∀ j : {j : Fin n ⊕ Edge n // j ≠ .inl v}, GraphFiber Pt n j.1) → ℝ :=
    fun p_sp ↦ g_val p_sp.1 (p_sp.2 j_u₁, p_sp.2 j_e₁) *
      g_val p_sp.1 (p_sp.2 j_u₂, p_sp.2 j_e₂)
  have hm_full_1 : Measurable (fun q : GraphFiber Pt n (.inl v) ×
        (GraphFiber Pt n j_u₁.1 × GraphFiber Pt n j_e₁.1) ↦ g_val q.1 q.2) := hm_full
  have hm_full_2 : Measurable (fun q : GraphFiber Pt n (.inl v) ×
        (GraphFiber Pt n j_u₂.1 × GraphFiber Pt n j_e₂.1) ↦ g_val q.1 q.2) := hm_full
  have hm_F : Measurable F_pair := by
    refine (hm_full_1.comp (measurable_fst.prodMk
      (((measurable_pi_apply j_u₁).comp measurable_snd).prodMk
        ((measurable_pi_apply j_e₁).comp measurable_snd)))).mul ?_
    exact hm_full_2.comp (measurable_fst.prodMk
      (((measurable_pi_apply j_u₂).comp measurable_snd).prodMk
        ((measurable_pi_apply j_e₂).comp measurable_snd)))
  have hF_int : Integrable F_pair ((coord (.inl v)).prod ν_rest) :=
    (integrable_const (T ^ 2)).mono' hm_F.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      have hnn : 0 ≤ F_pair q := mul_nonneg (hg_val_nn _ _) (hg_val_nn _ _)
      rw [Real.norm_of_nonneg hnn]
      exact (mul_le_mul (hg_val_le _ _) (hg_val_le _ _) (hg_val_nn _ _) hT.le).trans_eq
        (sq T).symm)
  have hsplit : MeasurePreserving (Equiv.piSplitAt (.inl v) (GraphFiber Pt n)) P
      ((coord (.inl v)).prod ν_rest) :=
    TauCeti.measurePreserving_piSplitAt coord (.inl v)
  have h_int_split : ∫ ω, B e₁ ω * B e₂ ω ∂P =
      ∫ x : Pt, ∫ ω', g_val x (ω' j_u₁, ω' j_e₁) * g_val x (ω' j_u₂, ω' j_e₂) ∂ν_rest ∂μX := by
    have h_law := hsplit.hasLaw.integral_comp hm_F.aestronglyMeasurable
    dsimp [Function.comp_def] at h_law
    rw [show (fun ω ↦ B e₁ ω * B e₂ ω) =
        fun ω ↦ F_pair (Equiv.piSplitAt (.inl v) (GraphFiber Pt n) ω) from funext hB_eq, h_law]
    exact integral_prod F_pair hF_int
  rw [show graphMeasure μX μW (fun _ : Edge n ↦ p) = P from rfl, h_int_split]
  let C₁ : ℝ := C_pt * (1 + 1 / (s - 1)) * (2 * y) ^ (1 - s)
  have hx_bd : ∀ x : Pt,
      ∫ ω', g_val x (ω' j_u₁, ω' j_e₁) * g_val x (ω' j_u₂, ω' j_e₂) ∂ν_rest ≤ (p * C₁) ^ 2 := by
    intro x
    let S₁ : Set {j : Fin n ⊕ Edge n // j ≠ .inl v} := {j_u₁, j_e₁}
    let S₂ : Set {j : Fin n ⊕ Edge n // j ≠ .inl v} := {j_u₂, j_e₂}
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      rcases hj₁ with rfl | rfl <;> rcases hj₂ with h | h
      · exact hu₁₂ (Sum.inl.inj (congrArg Subtype.val h))
      · exact absurd (congrArg Subtype.val h) (by simp [j_u₁, j_e₂])
      · exact absurd (congrArg Subtype.val h) (by simp [j_e₁, j_u₂])
      · exact hne (Sum.inr.inj (congrArg Subtype.val h))
    let Z : ∀ j : {j : Fin n ⊕ Edge n // j ≠ .inl v},
        (∀ k : {j : Fin n ⊕ Edge n // j ≠ .inl v}, GraphFiber Pt n k.1) → GraphFiber Pt n j.1 :=
      fun j ω' ↦ ω' j
    have hZ_ind : iIndepFun Z ν_rest := iIndepFun_pi fun _ ↦ aemeasurable_id
    have hm_pair_1 : Measurable (fun q : GraphFiber Pt n j_u₁.1 × GraphFiber Pt n j_e₁.1 ↦
        g_val x q) := hm_pair x
    have hm_pair_2 : Measurable (fun q : GraphFiber Pt n j_u₂.1 × GraphFiber Pt n j_e₂.1 ↦
        g_val x q) := hm_pair x
    have hU_meas : Measurable[TauCeti.Probability.blockSigma Z S₁]
        (fun ω' ↦ g_val x (ω' j_u₁, ω' j_e₁)) :=
      hm_pair_1.comp ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Set.mem_insert j_u₁ {j_e₁})).prodMk
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Set.mem_insert_of_mem j_u₁ (Set.mem_singleton j_e₁))))
    have hV_meas : Measurable[TauCeti.Probability.blockSigma Z S₂]
        (fun ω' ↦ g_val x (ω' j_u₂, ω' j_e₂)) :=
      hm_pair_2.comp ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Set.mem_insert j_u₂ {j_e₂})).prodMk
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Set.mem_insert_of_mem j_u₂ (Set.mem_singleton j_e₂))))
    have hind : IndepFun (fun ω' ↦ g_val x (ω' j_u₁, ω' j_e₁))
        (fun ω' ↦ g_val x (ω' j_u₂, ω' j_e₂)) ν_rest :=
      TauCeti.Probability.indepFun_of_measurable_blockSigma
        (hZ_ind.precomp Subtype.val_injective) (fun j _ ↦ measurable_pi_apply j) hdisj
        hU_meas hV_meas
    have hm1 : Measurable (fun ω' : ∀ j : {j : Fin n ⊕ Edge n // j ≠ .inl v}, GraphFiber Pt n j.1 ↦
        g_val x (ω' j_u₁, ω' j_e₁)) :=
      hm_pair_1.comp ((measurable_pi_apply j_u₁).prodMk (measurable_pi_apply j_e₁))
    have hm2 : Measurable (fun ω' : ∀ j : {j : Fin n ⊕ Edge n // j ≠ .inl v}, GraphFiber Pt n j.1 ↦
        g_val x (ω' j_u₂, ω' j_e₂)) :=
      hm_pair_2.comp ((measurable_pi_apply j_u₂).prodMk (measurable_pi_apply j_e₂))
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
      hm1.aestronglyMeasurable hm2.aestronglyMeasurable]
    have hfac : ∀ (u : Fin n) (hu : u ≠ v) (e : Edge n),
        ∫ ω', g_val x (ω' ⟨.inl u, by simp [hu]⟩, ω' ⟨.inr e, by simp⟩) ∂ν_rest ≤
          p * C₁ := fun u hu e ↦ by
      let ju : {j : Fin n ⊕ Edge n // j ≠ .inl v} := ⟨.inl u, by simp [hu]⟩
      let je : {j : Fin n ⊕ Edge n // j ≠ .inl v} := ⟨.inr e, by simp⟩
      have hne_j : ju ≠ je := by simp [ju, je]
      have hmp : MeasurePreserving (fun ω' : ∀ j : {j // j ≠ .inl v}, GraphFiber Pt n j.1 ↦
          (ω' ju, ω' je)) ν_rest (μX.prod ((bernoulliBoolMeasure p).prod μW)) :=
        TauCeti.measurePreserving_eval_pair (fun j ↦ coord j.1) hne_j
      have hm_pair_j : Measurable (fun q : GraphFiber Pt n ju.1 × GraphFiber Pt n je.1 ↦
          g_val x q) := hm_pair x
      have h_law := hmp.hasLaw.integral_comp hm_pair_j.aestronglyMeasurable
      dsimp [Function.comp_def] at h_law
      refine h_law.trans_le ?_
      let g_tc : Pt × ℝ → ℝ := fun q ↦
        if 2 * y < r_pos x q.1 * q.2 ∧ r_pos x q.1 * q.2 ≤ T then r_pos x q.1 * q.2 else 0
      let g_cost : Pt × ℝ → ℝ := fun q ↦ if 2 * y < r_pos x q.1 * q.2 then r_pos x q.1 * q.2 else 0
      have hcost_meas : Measurable (fun q : Pt × ℝ ↦ r_pos x q.1 * q.2) :=
        (hrp_meas.comp (measurable_const.prodMk measurable_fst)).mul measurable_snd
      have hg_tc_meas : Measurable g_tc :=
        Measurable.ite ((measurableSet_lt measurable_const hcost_meas).inter
          (measurableSet_le hcost_meas measurable_const)) hcost_meas measurable_const
      have hg_tc_nn : ∀ q, 0 ≤ g_tc q := fun q ↦ by
        dsimp [g_tc]; split_ifs with h <;> [linarith [h.1]; rfl]
      have hg_tc_le_T : ∀ q, g_tc q ≤ T := fun q ↦ by
        dsimp [g_tc]; split_ifs with h <;> [exact h.2; exact hT.le]
      have hg_tc_int : Integrable g_tc (μX.prod μW) :=
        (integrable_const T).mono' hg_tc_meas.aestronglyMeasurable
          (ae_of_all _ fun q ↦ by rw [Real.norm_of_nonneg (hg_tc_nn q)]; exact hg_tc_le_T q)
      have h_eq1 : ∫ p_ue : Pt × (Bool × ℝ), g_val x p_ue
            ∂(μX.prod ((bernoulliBoolMeasure p).prod μW)) =
          ∫ x₁ : Pt, ∫ bw : Bool × ℝ, g_val x (x₁, bw)
            ∂((bernoulliBoolMeasure p).prod μW) ∂μX :=
        integral_prod _ ((integrable_const T).mono' (hm_pair x).aestronglyMeasurable
          (ae_of_all _ fun q ↦ by rw [Real.norm_of_nonneg (hg_val_nn _ _)]; exact hg_val_le _ _))
      have h_eq2 : ∀ x₁ : Pt, ∫ bw : Bool × ℝ, g_val x (x₁, bw)
            ∂((bernoulliBoolMeasure p).prod μW) =
          p * ∫ w : ℝ, g_tc (x₁, w) ∂μW := fun x₁ ↦ by
        have hm_bw : Measurable (fun bw : Bool × ℝ ↦ g_val x (x₁, bw)) :=
          (hm_pair x).comp (measurable_const.prodMk measurable_id)
        have hi_bw : Integrable (fun bw : Bool × ℝ ↦ g_val x (x₁, bw))
            ((bernoulliBoolMeasure p).prod μW) :=
          (integrable_const T).mono' hm_bw.aestronglyMeasurable
            (ae_of_all _ fun bw ↦ by
              rw [Real.norm_of_nonneg (hg_val_nn _ _)]; exact hg_val_le _ _)
        rw [integral_prod _ hi_bw]
        have hbool : ∀ (F : Bool → ℝ),
            ∫ b : Bool, F b ∂(bernoulliBoolMeasure p) = p * F true + (1 - p) * F false :=
          fun F ↦ by
            rw [bernoulliBoolMeasure_def, integral_add_measure, integral_smul_measure,
              integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
              ENNReal.toReal_ofReal hp.1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le)]
            · exact Integrable.of_finite.smul_measure ENNReal.ofReal_lt_top.ne
            · exact Integrable.of_finite.smul_measure ENNReal.ofReal_lt_top.ne
        rw [hbool]
        have hf_zero : (∫ w : ℝ, g_val x (x₁, (false, w)) ∂μW) = 0 := by simp [g_val]
        have ht_eq : (∫ w : ℝ, g_val x (x₁, (true, w)) ∂μW) = ∫ w : ℝ, g_tc (x₁, w) ∂μW :=
          integral_congr_ae (ae_of_all _ fun w ↦ by simp [g_val, g_tc])
        rw [hf_zero, mul_zero, add_zero, ht_eq]
      rw [h_eq1]
      simp_rw [h_eq2, integral_const_mul, ← integral_prod g_tc hg_tc_int]
      refine mul_le_mul_of_nonneg_left ?_ hp.1.le
      have hcost_map := integral_ite_gt_le_of_tail
        (ν := (μX.prod μW).map (fun q : Pt × ℝ ↦ r_pos x q.1 * q.2))
        hC_pt hs (by positivity : 0 < 2 * y) fun t ht ↦ by
          rw [ccdf_def, measureReal_def, Measure.map_apply hcost_meas measurableSet_Ioi]
          exact hpt x (by linarith)
      have hg_cost_int : Integrable g_cost (μX.prod μW) := by
        have hcomp : g_cost = (fun z : ℝ ↦ if 2 * y < z then z else 0) ∘
            (fun q : Pt × ℝ ↦ r_pos x q.1 * q.2) := rfl
        rw [hcomp]
        exact (integrable_map_measure
          (Measurable.ite measurableSet_Ioi measurable_id measurable_const).aestronglyMeasurable
          hcost_meas.aemeasurable).mp hcost_map.1
      have hg_cost_le : ∫ q, g_cost q ∂(μX.prod μW) ≤ C₁ := by
        have h_map := integral_map (μ := μX.prod μW) hcost_meas.aemeasurable
          ((Measurable.ite measurableSet_Ioi measurable_id measurable_const :
            Measurable (fun x : ℝ ↦ if 2 * y < x then x else 0))).aestronglyMeasurable
        exact h_map.symm.trans_le hcost_map.2
      have hle_gc : ∀ q, g_tc q ≤ g_cost q := fun q ↦ by
        dsimp [g_tc, g_cost]
        by_cases h1 : 2 * y < r_pos x q.1 * q.2 <;> by_cases h2 : r_pos x q.1 * q.2 ≤ T <;>
          simp [h1, h2]
        linarith [hy, h1]
      exact (integral_mono hg_tc_int hg_cost_int hle_gc).trans hg_cost_le
    have hf1 := hfac u₁ hu₁ e₁
    have hf2 := hfac u₂ hu₂ e₂
    have hnn1 : 0 ≤ ∫ ω', g_val x (ω' j_u₁, ω' j_e₁) ∂ν_rest :=
      integral_nonneg fun ω' ↦ hg_val_nn _ _
    have hnn2 : 0 ≤ ∫ ω', g_val x (ω' j_u₂, ω' j_e₂) ∂ν_rest :=
      integral_nonneg fun ω' ↦ hg_val_nn _ _
    have hC₁_pos : 0 ≤ C₁ := by dsimp [C₁]; have := sub_pos.mpr hs; positivity
    exact (mul_le_mul hf1 hf2 hnn2 (mul_nonneg hp.1.le hC₁_pos)).trans_eq (sq (p * C₁)).symm
  refine (integral_mono_of_nonneg (ae_of_all _ fun x ↦ integral_nonneg fun ω' ↦
      mul_nonneg (hg_val_nn _ _) (hg_val_nn _ _)) (integrable_const _)
    (ae_of_all _ hx_bd)).trans_eq (by rw [integral_const, probReal_univ, one_smul])

private lemma indepFun_edgeState_edgeCostFn {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r)) (hr_symm : ∀ x y, r x y = r y x)
    (e : Edge n) :
    IndepFun (fun ω : GraphConfig n S ↦ edgeState ω e)
      (fun ω : GraphConfig n S ↦ edgeCostFn r ω e.1) (graphMeasure μX μW pEdge) := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hz
    have hcost : (fun ω : GraphConfig n S ↦ edgeCostFn r ω s(u, v)) =
        (fun mw : (Fin n → S) × (Edge n → ℝ) ↦
          r (mw.1 u) (mw.1 v) * mw.2 (mkEdge u v huv)) ∘
          (fun ω ↦ (vertexMark ω, edgeWeight ω)) := by
      ext ω; exact edgeCostFn_mk hr_symm ω huv
    have hst : (fun ω : GraphConfig n S ↦ edgeState ω (mkEdge u v huv)) =
        (fun s : Edge n → Bool ↦ s (mkEdge u v huv)) ∘ (fun ω ↦ edgeState ω) := rfl
    change (fun ω : GraphConfig n S ↦ edgeState ω (mkEdge u v huv)) ⟂ᵢ[graphMeasure μX μW pEdge]
      fun ω : GraphConfig n S ↦ edgeCostFn r ω s(u, v)
    rw [hst, hcost]
    refine ProbabilityTheory.IndepFun.comp (indepFun_edgeState_mark_weight μX μW hp)
      Measurable.of_discrete ?_
    have hm1 : Measurable (fun mw : (Fin n → S) × (Edge n → ℝ) ↦ mw.1 u) :=
      (measurable_pi_apply u).comp measurable_fst
    have hm2 : Measurable (fun mw : (Fin n → S) × (Edge n → ℝ) ↦ mw.1 v) :=
      (measurable_pi_apply v).comp measurable_fst
    have hm3 : Measurable (fun mw : (Fin n → S) × (Edge n → ℝ) ↦ mw.2 (mkEdge u v huv)) :=
      (measurable_pi_apply (mkEdge u v huv)).comp measurable_snd
    exact (hr_meas.comp (hm1.prodMk hm2)).mul hm3

private lemma mastCost_le_two_mul_add_trunc {n : ℕ} (hn1 : 1 ≤ n)
    {r : Pt → Pt → ℝ} (_hr_nn : ∀ x y, 0 ≤ r x y)
    {ω : GraphConfig n Pt} (_hW : ∀ e, 0 ≤ edgeWeight ω e) {y T : ℝ} (hy : 0 < y)
    (hno_big : ∀ e : Edge n, ¬ (edgeState ω e = true ∧ T < edgeCostFn r ω e.1)) :
    mastCost r ω ≤ 2 * (n : ℝ) * y +
      ∑ e : Edge n, if edgeState ω e = true ∧ 2 * y < edgeCostFn r ω e.1 ∧
          edgeCostFn r ω e.1 ≤ T then edgeCostFn r ω e.1 else 0 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  rw [mastCost_def]
  obtain ⟨C, T_tree, _, hTG, hT, hsum⟩ := mem_largestCompTreeCosts_iff.mp
    (maxSpanningTreeCost_mem_largestCompTreeCosts (randomGraph ω) (edgeCostFn r ω))
  let emb : Sym2 C.supp ↪ Sym2 (Fin n) := (Function.Embedding.subtype (· ∈ C.supp)).sym2Map
  let toEdge : {e : Sym2 C.supp // e ∈ T_tree.edgeFinset} ↪ Edge n :=
    ⟨fun e ↦ ⟨emb e.1, Sym2.ind (fun a b hz ↦ Sym2.mk_isDiag_iff.not.mpr
        (Subtype.val_injective.ne (T_tree.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hz))))
        e.1 e.2⟩,
      fun _ _ h ↦ Subtype.ext (emb.injective (congrArg Subtype.val h))⟩
  let F : Finset (Edge n) := Finset.univ.map toEdge
  have hF_card : F.card ≤ n := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
    have hcs : Fintype.card C.supp ≤ n :=
      (Fintype.card_subtype_le (· ∈ (C.supp : Set (Fin n)))).trans_eq (Fintype.card_fin n)
    have := hT.card_edgeFinset; omega
  have hF_state : ∀ e ∈ F, edgeState ω e = true := fun e he ↦ by
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_map.mp he
    refine Sym2.ind (fun a b hz ↦ ?_) z hz
    have hadj : (randomGraph ω).Adj a.1 b.1 := hTG (SimpleGraph.mem_edgeFinset.mp hz)
    exact (randomGraph_adj_of_ne ω hadj.ne).mp hadj
  rw [hsum, ← Finset.sum_attach T_tree.edgeFinset
      fun z ↦ edgeCostFn r ω (Sym2.map Subtype.val z),
    ← Finset.univ_eq_attach]
  change (∑ x ∈ Finset.univ, (fun e : Edge n ↦ edgeCostFn r ω e.1) (toEdge x)) ≤ _
  rw [← Finset.sum_map Finset.univ toEdge (fun e ↦ edgeCostFn r ω e.1)]
  let B : Edge n → ℝ := fun e ↦
    if edgeState ω e = true ∧ 2 * y < edgeCostFn r ω e.1 ∧ edgeCostFn r ω e.1 ≤ T then
      edgeCostFn r ω e.1 else 0
  have hF_bd : ∑ e ∈ F, edgeCostFn r ω e.1 ≤ ∑ e ∈ F, (2 * y + B e) := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    have hst := hF_state e he
    have hc_le : edgeCostFn r ω e.1 ≤ T := not_lt.mp fun hgt ↦ hno_big e ⟨hst, hgt⟩
    dsimp [B]
    split_ifs with h
    · linarith
    · have hle2y : edgeCostFn r ω e.1 ≤ 2 * y := not_lt.mp fun hgt ↦ h ⟨hst, hgt, hc_le⟩
      linarith
  have hB_nn : ∀ e : Edge n, 0 ≤ B e := fun e ↦ by
    dsimp [B]; split_ifs with h <;> [linarith [h.2.1]; rfl]
  refine hF_bd.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF_card)
      (by positivity : 0 ≤ 2 * y)).trans_eq (by ring))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun e _ _ ↦ hB_nn e)

/-- High-probability spatial MAST upper bound in the heavy-tailed edge-weight regime for all
`1 < s` and `0 < α < 2 / (s + 1)`: `mastCost (spatialMastFactor α) ω ≤ D₂ * n * (n * p) ^ (1 / s)`
with probability at least `1 - C_err * (n ^ (1 - s) + (Nat.log 2 n + 1) / n)`. -/
theorem spatialMast_whp_upper_of_heavy_tail
    {μX : Measure Pt} [IsProbabilityMeasure μX] {f : Pt → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    {α s : ℝ} (hα0 : 0 < α) (hs : 1 < s) (hα_lt : α < 2 / (s + 1))
    (htail : ∃ A₂ x₀, 0 < A₂ ∧ 0 < x₀ ∧ ∀ x ≥ x₀, ccdf μW x ≤ A₂ / x ^ s) :
    ∃ D₂ > 0, ∃ C_err > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → 1 ≤ (n : ℝ) * p →
        (graphMeasure μX μW (fun _ : Edge n ↦ p)).real
          {ω | mastCost (spatialMastFactor α) ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p) ^ (1 / s)} ≥
            1 - C_err * ((n : ℝ) ^ (1 - s) + (Nat.log 2 n + 1 : ℝ) / (n : ℝ)) := by
  rcases htail with ⟨A₂, x₀, hA₂, hx₀, hW_bds⟩
  have hs0 : 0 < s := zero_lt_one.trans hs
  let B₂ : ℝ := max A₂ (x₀ ^ s)
  have hB₂_pos : 0 < B₂ := lt_of_lt_of_le hA₂ (le_max_left _ _)
  have hW_all : ∀ y > 0, ccdf μW y ≤ B₂ / y ^ s := fun y hy ↦ by
    by_cases hyx₀ : x₀ ≤ y
    · exact (hW_bds y hyx₀).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hpow : y ^ s ≤ x₀ ^ s := Real.rpow_le_rpow hy.le (not_le.mp hyx₀).le hs0.le
      have h1 : (1 : ℝ) ≤ x₀ ^ s / y ^ s := (one_le_div (Real.rpow_pos_of_pos hy s)).mpr hpow
      exact ((ccdf_le_one μW y).trans h1).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨C_pt, hCpt_pos, hpt⟩ :=
    posSpatialMastFactor_pointwise_tail_le hμX hα0 hα_lt hs hB₂_pos hW_all
  let r_pos := posSpatialMastFactor α
  have hrp_meas := measurable_posSpatialMastFactor α
  have hrp_pos := posSpatialMastFactor_pos α
  have hrp_symm := posSpatialMastFactor_symm α
  let μ_c := edgeCostMeasure μX μW r_pos
  have := isProbabilityMeasure_edgeCostMeasure μX μW hrp_meas
  have hmc_tail : ∀ x > 0, ccdf μ_c x ≤ C_pt / x ^ s := fun x hx ↦
    edgeCostMeasure_tail_le_of_pointwise hCpt_pos hpt hx
  let C₁ : ℝ := C_pt * (1 + 1 / (s - 1)) * (2 : ℝ) ^ (1 - s)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; have : 0 < s - 1 := sub_pos.mpr hs; positivity
  let C_E : ℝ := C₁
  let D₂ : ℝ := 2 + 2 * C_E
  have hD₂_pos : 0 < D₂ := by positivity
  let K_diag : ℝ := if s < 2 then 2 * C_pt * (2 : ℝ) ^ (2 - s) +
      4 * C_pt * (2 : ℝ) ^ (2 - s) * (2 : ℝ) ^ (2 - s) / ((2 : ℝ) ^ (2 - s) - 1)
    else 2 * C_pt * (2 : ℝ) ^ (2 - s) + 4 * C_pt * (2 : ℝ) ^ (2 - s)
  have hKdiag_pos : 0 < K_diag := by
    dsimp [K_diag]; split_ifs with hlt
    · have h1 : 1 < (2 : ℝ) ^ (2 - s) := Real.one_lt_rpow one_lt_two (sub_pos.mpr hlt)
      have h2 : 0 < (2 : ℝ) ^ (2 - s) - 1 := sub_pos.mpr h1
      positivity
    · positivity
  let C_err : ℝ := C_pt + (3 * K_diag + C₁ ^ 2) / C_E ^ 2
  have hCerr_pos : 0 < C_err := by positivity
  refine ⟨D₂, hD₂_pos, C_err, hCerr_pos, 4, fun {n} hn4 {p} hp hnp1 ↦ ?_⟩
  have hpIcc : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp
  let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
  have := isProbabilityMeasure_graphMeasure μX μW hpIcc
  let r := spatialMastFactor α
  have hae_eq := ae_mastCost_posSpatialMastFactor_eq μX hμX μW hpIcc α
  have hcongr : P.real {ω | mastCost r ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p) ^ (1 / s)} =
      P.real {ω | mastCost r_pos ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p) ^ (1 / s)} :=
    measureReal_congr (hae_eq.symm.mono fun ω hω ↦ by dsimp [r, r_pos]; simp [hω])
  rw [hcongr]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let y : ℝ := ((n : ℝ) * p) ^ (1 / s)
  have hy_ge1 : 1 ≤ y := Real.one_le_rpow hnp1 (by positivity)
  have hy_pos : 0 < y := zero_lt_one.trans_le hy_ge1
  let T : ℝ := (n : ℝ) * y
  have h2y_le_T : 2 * y ≤ T := by
    dsimp [T]; have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    nlinarith
  have hT_pos : 0 < T := (by positivity : 0 < 2 * y).trans_le h2y_le_T
  have hpy_eq : p * y ^ (-s) = 1 / (n : ℝ) := by
    dsimp [y]
    rw [Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) * p),
      one_div_mul_cancel hs0.ne', Real.rpow_one, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ hp.1.ne', one_mul, one_div]
  let B : Edge n → GraphConfig n Pt → ℝ := fun e ω ↦
    if edgeState ω e = true ∧ 2 * y < edgeCostFn r_pos ω e.1 ∧ edgeCostFn r_pos ω e.1 ≤ T then
      edgeCostFn r_pos ω e.1 else 0
  let S_trunc : GraphConfig n Pt → ℝ := fun ω ↦ ∑ e : Edge n, B e ω
  have hB_meas : ∀ e : Edge n, Measurable (B e) := fun e ↦ by
    refine Measurable.ite ?_ (measurable_edgeCostFn hrp_meas e.1) measurable_const
    exact ((MeasurableSet.of_discrete (s := {true})).preimage (measurable_edgeState e)).inter
      ((measurableSet_lt measurable_const (measurable_edgeCostFn hrp_meas e.1)).inter
        (measurableSet_le (measurable_edgeCostFn hrp_meas e.1) measurable_const))
  have hB_nn : ∀ e ω, 0 ≤ B e ω := fun e ω ↦ by
    dsimp [B]; split_ifs with h <;> [linarith [h.2.1]; rfl]
  have hB_le_T : ∀ e ω, B e ω ≤ T := fun e ω ↦ by
    dsimp [B]; split_ifs with h <;> [exact h.2.2; exact hT_pos.le]
  have hB_lp : ∀ e : Edge n, MemLp (B e) 2 P := fun e ↦
    (memLp_const T).mono' (hB_meas e).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hB_nn e ω)]; exact hB_le_T e ω)
  have hS_meas : Measurable S_trunc := Finset.measurable_sum Finset.univ fun e _ ↦ hB_meas e
  have hS_nn : ∀ ω, 0 ≤ S_trunc ω := fun ω ↦ Finset.sum_nonneg fun e _ ↦ hB_nn e ω
  have hS_le_cardT : ∀ ω, S_trunc ω ≤ (n : ℝ) ^ 2 * T := fun ω ↦
    (Finset.sum_le_sum fun e _ ↦ hB_le_T e ω).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edge]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n 2) hT_pos.le)
  have hS_lp : MemLp S_trunc 2 P :=
    (memLp_const ((n : ℝ) ^ 2 * T)).mono' hS_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hS_nn ω)]; exact hS_le_cardT ω)
  have hind_eb : ∀ e : Edge n,
      IndepFun (fun ω : GraphConfig n Pt ↦ edgeState ω e)
        (fun ω : GraphConfig n Pt ↦ edgeCostFn r_pos ω e.1) P := fun e ↦
    indepFun_edgeState_edgeCostFn μX μW hpIcc hrp_meas hrp_symm e
  have hhf_int : ∀ e : Edge n, Integrable (fun ω : GraphConfig n Pt ↦
      if edgeState ω e = true then (1 : ℝ) else 0) P := fun e ↦
    (integrable_const 1).mono'
      (Measurable.ite ((MeasurableSet.of_discrete (s := {true})).preimage
        (measurable_edgeState e)) measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hhf_exp : ∀ e : Edge n, ∫ ω : GraphConfig n Pt,
      (if edgeState ω e = true then (1 : ℝ) else 0) ∂P = p := fun e ↦ by
    have hm_ind : Measurable (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) :=
      Measurable.of_discrete
    have h_law := (hasLaw_edgeState μX μW hpIcc e).integral_comp hm_ind.aestronglyMeasurable
    dsimp [Function.comp_def] at h_law
    rw [h_law, bernoulliBoolMeasure_def, integral_add_measure, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hp.1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le)]
    · simp
    · exact Integrable.of_finite.smul_measure ENNReal.ofReal_lt_top.ne
    · exact Integrable.of_finite.smul_measure ENNReal.ofReal_lt_top.ne
  have hB_exp : ∀ e : Edge n, ∫ ω, B e ω ∂P ≤ p * C_E * y ^ (1 - s) := fun e ↦ by
    let g_cost : ℝ → ℝ := fun z ↦ if 2 * y < z then z else 0
    have hB_le_mul : ∀ ω : GraphConfig n Pt, B e ω ≤
        (if edgeState ω e = true then (1 : ℝ) else 0) * g_cost (edgeCostFn r_pos ω e.1) :=
      fun ω ↦ by
        dsimp [B, g_cost]
        split_ifs with h1 h2 h3 <;>
          first | exact absurd h1.1 h2 | exact absurd h1.2.1 h3 | linarith [hy_pos]
    have hg_cost_meas : Measurable g_cost :=
      Measurable.ite measurableSet_Ioi measurable_id measurable_const
    have hcost_map := integral_ite_gt_le_of_tail (ν := μ_c) hCpt_pos hs (by positivity : 0 < 2 * y)
      fun t ht ↦ hmc_tail t ((by positivity : 0 < 2 * y).trans_le ht)
    have hgc_int : Integrable (fun ω ↦ g_cost (edgeCostFn r_pos ω e.1)) P :=
      (integrable_map_measure hg_cost_meas.aestronglyMeasurable
        (measurable_edgeCostFn hrp_meas e.1).aemeasurable).mp (by
          change Integrable g_cost (P.map (fun ω ↦ edgeCostFn r_pos ω e.1))
          rw [(hasLaw_edgeCostFn μX μW hpIcc hrp_meas hrp_symm e).map_eq]
          exact hcost_map.1)
    have hind_fg : IndepFun (fun ω : GraphConfig n Pt ↦ if edgeState ω e = true then (1 : ℝ) else 0)
        (fun ω : GraphConfig n Pt ↦ g_cost (edgeCostFn r_pos ω e.1)) P :=
      ProbabilityTheory.IndepFun.comp (hind_eb e)
        (Measurable.of_discrete (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)) hg_cost_meas
    have hmul_int : Integrable (fun ω ↦
        (if edgeState ω e = true then (1 : ℝ) else 0) * g_cost (edgeCostFn r_pos ω e.1)) P :=
      ProbabilityTheory.IndepFun.integrable_mul hind_fg (hhf_int e) hgc_int
    have hgc_exp : ∫ ω, g_cost (edgeCostFn r_pos ω e.1) ∂P ≤ C_E * y ^ (1 - s) := by
      dsimp [P, r_pos, μ_c] at hcost_map ⊢
      have h_law := (hasLaw_edgeCostFn μX μW hpIcc hrp_meas hrp_symm e).integral_comp
        hg_cost_meas.aestronglyMeasurable
      dsimp [Function.comp_def] at h_law
      rw [h_law]
      refine hcost_map.2.trans_eq ?_
      rw [Real.mul_rpow (by norm_num) hy_pos.le]
      dsimp [C_E, C₁]; ring
    have hmono := integral_mono ((hB_lp e).integrable one_le_two) hmul_int hB_le_mul
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_fg
      (hhf_int e).aestronglyMeasurable hgc_int.aestronglyMeasurable, hhf_exp e] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hgc_exp hp.1.le).trans_eq (by ring))
  have hS_exp : ∫ ω, S_trunc ω ∂P ≤ C_E * T := by
    rw [integral_finsetSum Finset.univ fun e _ ↦ (hB_lp e).integrable one_le_two]
    refine (Finset.sum_le_sum fun e _ ↦ hB_exp e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edge]
    have hcard_r : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow n 2
    have h_nn : 0 ≤ p * C_E * y ^ (1 - s) :=
      mul_nonneg (mul_nonneg hp.1.le hC₁_pos.le) (Real.rpow_nonneg hy_pos.le _)
    refine (mul_le_mul_of_nonneg_right hcard_r h_nn).trans_eq ?_
    have hy_pow : y ^ (1 - s) = y * y ^ (-s) := by
      rw [sub_eq_add_neg, Real.rpow_add hy_pos, Real.rpow_one]
    rw [hy_pow, show (n : ℝ) ^ 2 * (p * C_E * (y * y ^ (-s))) =
        C_E * (n : ℝ) * y * ((n : ℝ) * (p * y ^ (-s))) by ring, hpy_eq,
      mul_one_div_cancel hn_pos.ne', mul_one]
    dsimp [T]; ring
  let err_n : ℝ := (n : ℝ) ^ (1 - s) + (Nat.log 2 n + 1 : ℝ) / (n : ℝ)
  have herr_nn : 0 ≤ err_n := by positivity
  have hB_sq : ∀ e : Edge n,
      ∫ ω, B e ω ^ 2 ∂P ≤ p * K_diag * y ^ (2 - s) * (if s < 2 then (n : ℝ) ^ (2 - s)
        else (Nat.log 2 n + 1 : ℝ)) := fun e ↦ by
    let g_sq : ℝ → ℝ := fun z ↦ (if 2 * y < z ∧ z ≤ T then z else 0) ^ 2
    have hB2_eq : ∀ ω : GraphConfig n Pt, B e ω ^ 2 =
        (if edgeState ω e = true then (1 : ℝ) else 0) * g_sq (edgeCostFn r_pos ω e.1) :=
      fun ω ↦ by
        dsimp [B, g_sq]
        by_cases hst : edgeState ω e = true <;> by_cases hy2 : 2 * y < edgeCostFn r_pos ω e.1 <;>
          by_cases hT2 : edgeCostFn r_pos ω e.1 ≤ T <;> simp [hst, hy2, hT2]
    have hg_sq_meas : Measurable g_sq :=
      (Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic)
        measurable_id measurable_const).pow_const 2
    have hgsq_int : Integrable (fun ω ↦ g_sq (edgeCostFn r_pos ω e.1)) P :=
      (integrable_const (T ^ 2)).mono'
        (hg_sq_meas.comp (measurable_edgeCostFn hrp_meas e.1)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ ?_ ?_ 2
          · by_cases h : 2 * y < edgeCostFn r_pos ω e.1 ∧ edgeCostFn r_pos ω e.1 ≤ T
            · simp [h]; linarith [h.1]
            · simp [h]
          · split_ifs with h
            · exact h.2
            · exact hT_pos.le)
    have hind_fg : IndepFun (fun ω : GraphConfig n Pt ↦ if edgeState ω e = true then (1 : ℝ) else 0)
        (fun ω : GraphConfig n Pt ↦ g_sq (edgeCostFn r_pos ω e.1)) P :=
      ProbabilityTheory.IndepFun.comp (hind_eb e)
        (Measurable.of_discrete (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)) hg_sq_meas
    have hmul_eq : ∫ ω, B e ω ^ 2 ∂P = p * ∫ z, g_sq z ∂μ_c := by
      simp_rw [hB2_eq]
      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_fg
          (hhf_int e).aestronglyMeasurable hgsq_int.aestronglyMeasurable, hhf_exp e]
      congr 1
      dsimp [P, r_pos, μ_c]
      have h_law := (hasLaw_edgeCostFn μX μW hpIcc hrp_meas hrp_symm e).integral_comp
        hg_sq_meas.aestronglyMeasurable
      dsimp [Function.comp_def] at h_law
      exact h_law
    rw [hmul_eq, mul_assoc (p * K_diag), mul_assoc p]
    refine mul_le_mul_of_nonneg_left ?_ hp.1.le
    let k : ℕ := Nat.log 2 n + 1
    have hTk : T ≤ (2 : ℝ) ^ k * (2 * y) := by
      have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
      dsimp [T]; nlinarith [hy_pos]
    have hgsq_bd := integral_ite_Ioc_sq_le_of_tail (ν := μ_c) hCpt_pos hs
      (by positivity : 0 < 2 * y) h2y_le_T hTk
      fun t ht ↦ hmc_tail t ((by positivity : 0 < 2 * y).trans_le ht)
    dsimp [g_sq]
    refine hgsq_bd.trans ?_
    have h2y_pow : (2 * y) ^ (2 - s) = (2 : ℝ) ^ (2 - s) * y ^ (2 - s) :=
      Real.mul_rpow (by norm_num) hy_pos.le
    rw [h2y_pow]
    by_cases hs2 : s < 2
    · simp only [hs2, ↓reduceIte]
      let r_g : ℝ := (2 : ℝ) ^ (2 - s)
      have hrg_gt1 : 1 < r_g := Real.one_lt_rpow one_lt_two (sub_pos.mpr hs2)
      have hgeom : ∑ j ∈ Finset.range k, r_g ^ j ≤ r_g ^ k / (r_g - 1) := by
        rw [geom_sum_eq hrg_gt1.ne', div_le_div_iff_of_pos_right (sub_pos.mpr hrg_gt1)]
        linarith
      have hrk_le : r_g ^ k ≤ (2 : ℝ) ^ (2 - s) * (n : ℝ) ^ (2 - s) := by
        have h2k_le : (2 : ℝ) ^ k ≤ 2 * (n : ℝ) := by
          dsimp [k]; rw [pow_succ']
          have hlog_le : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          linarith
        have h1 : r_g ^ k = ((2 : ℝ) ^ k) ^ (2 - s) := by
          dsimp [r_g]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [h1, ← Real.mul_rpow (by norm_num) hn_pos.le]
        exact Real.rpow_le_rpow (by positivity) h2k_le (sub_nonneg.mpr hs2.le)
      have hn2s_ge1 : 1 ≤ (n : ℝ) ^ (2 - s) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (sub_nonneg.mpr hs2.le)
      have ht1 : 2 * C_pt * ((2 : ℝ) ^ (2 - s) * y ^ (2 - s)) ≤
          (2 * C_pt * (2 : ℝ) ^ (2 - s)) * y ^ (2 - s) * (n : ℝ) ^ (2 - s) := by
        calc 2 * C_pt * ((2 : ℝ) ^ (2 - s) * y ^ (2 - s))
            = (2 * C_pt * (2 : ℝ) ^ (2 - s) * y ^ (2 - s)) * 1 := by ring
          _ ≤ (2 * C_pt * (2 : ℝ) ^ (2 - s) * y ^ (2 - s)) * (n : ℝ) ^ (2 - s) :=
              mul_le_mul_of_nonneg_left hn2s_ge1 (by positivity)
          _ = _ := by ring
      have ht2 : 4 * C_pt * ((2 : ℝ) ^ (2 - s) * y ^ (2 - s)) * ∑ j ∈ Finset.range k, r_g ^ j ≤
          (4 * C_pt * (2 : ℝ) ^ (2 - s) * (2 : ℝ) ^ (2 - s) / (r_g - 1)) * y ^ (2 - s) *
            (n : ℝ) ^ (2 - s) := by
        refine (mul_le_mul_of_nonneg_left (hgeom.trans (div_le_div_of_nonneg_right hrk_le
          (sub_pos.mpr hrg_gt1).le)) (by positivity)).trans_eq (by ring)
      calc _ ≤ (2 * C_pt * (2 : ℝ) ^ (2 - s)) * y ^ (2 - s) * (n : ℝ) ^ (2 - s) +
            (4 * C_pt * (2 : ℝ) ^ (2 - s) * (2 : ℝ) ^ (2 - s) / (r_g - 1)) * y ^ (2 - s) *
              (n : ℝ) ^ (2 - s) := add_le_add ht1 ht2
        _ = _ := by dsimp [K_diag, r_g]; simp only [hs2, ↓reduceIte]; ring
    · simp only [hs2, ↓reduceIte]
      have hrg_le1 : (2 : ℝ) ^ (2 - s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
      have hgeom : ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (2 - s)) ^ j ≤ (k : ℝ) := by
        refine (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ (by positivity) hrg_le1).trans ?_
        simp
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by dsimp [k]; exact_mod_cast (by omega : 1 ≤ Nat.log 2 n + 1)
      have ht1 : 2 * C_pt * ((2 : ℝ) ^ (2 - s) * y ^ (2 - s)) ≤
          (2 * C_pt * (2 : ℝ) ^ (2 - s)) * y ^ (2 - s) * (k : ℝ) := by
        calc 2 * C_pt * ((2 : ℝ) ^ (2 - s) * y ^ (2 - s))
            = (2 * C_pt * (2 : ℝ) ^ (2 - s) * y ^ (2 - s)) * 1 := by ring
          _ ≤ (2 * C_pt * (2 : ℝ) ^ (2 - s) * y ^ (2 - s)) * (k : ℝ) :=
              mul_le_mul_of_nonneg_left hk1 (by positivity)
          _ = _ := by ring
      have ht2 : 4 * C_pt * ((2 : ℝ) ^ (2 - s) * y ^ (2 - s)) *
            ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (2 - s)) ^ j ≤
          (4 * C_pt * (2 : ℝ) ^ (2 - s)) * y ^ (2 - s) * (k : ℝ) :=
        (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
      calc _ ≤ (2 * C_pt * (2 : ℝ) ^ (2 - s)) * y ^ (2 - s) * (k : ℝ) +
            (4 * C_pt * (2 : ℝ) ^ (2 - s)) * y ^ (2 - s) * (k : ℝ) := add_le_add ht1 ht2
        _ = _ := by dsimp [K_diag, k]; simp only [hs2, ↓reduceIte]; push_cast; ring
  have hvar_S : variance S_trunc P ≤ (3 * K_diag + C₁ ^ 2) * err_n * T ^ 2 := by
    let gV : Fin n → GraphConfig n Pt → ℝ :=
      fun v ω ↦ ∑ e : Edge n, if v ∉ e.1 then B e ω else 0
    let gE : Edge n → GraphConfig n Pt → ℝ :=
      fun e ω ↦ ∑ e' : Edge n, if e' ≠ e then B e' ω else 0
    have hgV_meas : ∀ v, Measurable (gV v) := fun v ↦
      Finset.measurable_sum Finset.univ fun e _ ↦ by
        by_cases h : v ∉ e.1 <;> simp [h, hB_meas e, measurable_const]
    have hgV_indep : ∀ v ω ω', (∀ j : Fin n ⊕ Edge n, j ≠ .inl v → ω j = ω' j) →
        gV v ω = gV v ω' := fun v ω ω' hj ↦ by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hv : v ∉ e.1
      · simp only [hv]
        obtain ⟨z, hz⟩ := e; induction z using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hz
          have hav : a ≠ v := fun h ↦ hv (h ▸ Sym2.mem_mk_left a b)
          have hbv : b ≠ v := fun h ↦ hv (h ▸ Sym2.mem_mk_right a b)
          have hst : edgeState ω (mkEdge a b hab) = edgeState ω' (mkEdge a b hab) := by
            simp only [edgeState_def, hj (.inr (mkEdge a b hab)) (by simp)]
          have hcost : edgeCostFn r_pos ω s(a, b) = edgeCostFn r_pos ω' s(a, b) := by
            rw [edgeCostFn_mk hrp_symm ω hab, edgeCostFn_mk hrp_symm ω' hab]
            simp only [vertexMark_def, edgeWeight_def]
            rw [hj (.inl a) (by simp [hav]), hj (.inl b) (by simp [hbv]),
              hj (.inr (mkEdge a b hab)) (by simp)]
          change (if edgeState ω (mkEdge a b hab) = true ∧
              2 * y < edgeCostFn r_pos ω s(a, b) ∧ edgeCostFn r_pos ω s(a, b) ≤ T
            then edgeCostFn r_pos ω s(a, b) else 0) = _
          rw [hst, hcost]; rfl
      · simp [hv]
    have hgV_lp : ∀ v, MemLp (gV v) 2 P := fun v ↦
      (memLp_const ((n : ℝ) ^ 2 * T)).mono' (hgV_meas v).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          have hnn : 0 ≤ gV v ω := Finset.sum_nonneg fun e _ ↦ by
            by_cases h : v ∉ e.1 <;> simp [h, hB_nn e ω]
          rw [Real.norm_of_nonneg hnn]
          refine (Finset.sum_le_sum (g := fun _ ↦ T) fun e _ ↦ by
            split_ifs
            · exact hT_pos.le
            · exact hB_le_T e ω).trans ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edge]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n 2) hT_pos.le)
    have hgE_meas : ∀ e, Measurable (gE e) := fun e ↦
      Finset.measurable_sum Finset.univ fun e' _ ↦ by
        by_cases h : e' ≠ e <;> simp [h, hB_meas e', measurable_const]
    have hgE_indep : ∀ e ω ω', (∀ j : Fin n ⊕ Edge n, j ≠ .inr e → ω j = ω' j) →
        gE e ω = gE e ω' := fun e ω ω' hj ↦ by
      dsimp [gE]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      split_ifs with he
      · rfl
      · exact by
          obtain ⟨z, hz⟩ := e'; induction z using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hz
            have hne_inr : (Sum.inr (mkEdge a b hab) : Fin n ⊕ Edge n) ≠ Sum.inr e :=
              fun h ↦ he (Sum.inr.inj h)
            have hst : edgeState ω (mkEdge a b hab) = edgeState ω' (mkEdge a b hab) := by
              simp only [edgeState_def, hj (.inr (mkEdge a b hab)) hne_inr]
            have hcost : edgeCostFn r_pos ω s(a, b) = edgeCostFn r_pos ω' s(a, b) := by
              rw [edgeCostFn_mk hrp_symm ω hab, edgeCostFn_mk hrp_symm ω' hab]
              simp only [vertexMark_def, edgeWeight_def]
              rw [hj (.inl a) (by simp), hj (.inl b) (by simp),
                hj (.inr (mkEdge a b hab)) hne_inr]
            dsimp only [B]
            change (if edgeState ω (mkEdge a b hab) = true ∧
                2 * y < edgeCostFn r_pos ω s(a, b) ∧ edgeCostFn r_pos ω s(a, b) ≤ T then
              edgeCostFn r_pos ω s(a, b) else 0) = _
            simp only [hst, hcost]; rfl
    have hgE_lp : ∀ e, MemLp (gE e) 2 P := fun e ↦
      (memLp_const ((n : ℝ) ^ 2 * T)).mono' (hgE_meas e).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          have hnn : 0 ≤ gE e ω := Finset.sum_nonneg fun e' _ ↦ by
            by_cases h : e' ≠ e <;> simp [h, hB_nn e' ω]
          rw [Real.norm_of_nonneg hnn]
          refine (Finset.sum_le_sum (g := fun _ ↦ T) fun e' _ ↦ by
            split_ifs
            · exact hB_le_T e' ω
            · exact hT_pos.le).trans ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edge]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n 2) hT_pos.le)
    have hes := variance_le_sum_delete_sq_of_memLp μX μW hpIcc hS_meas hS_lp
      hgV_meas hgV_indep hgV_lp hgE_meas hgE_indep hgE_lp
    have hE_diff : ∀ e ω, S_trunc ω - gE e ω = B e ω := fun e ω ↦ by
      dsimp [S_trunc, gE]; rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_eq_single e (fun e' _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ e) h)).trans (by simp)
    have hV_diff : ∀ v ω, S_trunc ω - gV v ω =
        ∑ e ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1), B e ω := fun v ω ↦ by
      dsimp [S_trunc, gV]; rw [← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    have hV_sq_exp : ∑ v : Fin n, ∫ ω, (S_trunc ω - gV v ω) ^ 2 ∂P =
        2 * ∑ e : Edge n, ∫ ω, B e ω ^ 2 ∂P +
          ∑ v : Fin n, ∑ e₁ ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1),
            ∑ e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
              ∫ ω, B e₁ ω * B e₂ ω ∂P := by
      have hv_exp : ∀ v : Fin n, (fun ω ↦ (S_trunc ω - gV v ω) ^ 2) =
          fun ω ↦ (∑ e ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1), B e ω ^ 2) +
            ∑ e₁ ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1),
              ∑ e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
                B e₁ ω * B e₂ ω := fun v ↦ by
        ext ω; rw [hV_diff, sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hdiag_off : ∀ e₁ ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1),
            (∑ e₂ ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1), B e₁ ω * B e₂ ω) =
              B e₁ ω ^ 2 + ∑ e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
                B e₁ ω * B e₂ ω := fun e₁ he₁ ↦ by
          rw [← Finset.add_sum_erase _ _ he₁, sq]
        rw [Finset.sum_congr rfl hdiag_off, Finset.sum_add_distrib]
      have hB_sq_int : ∀ e : Edge n, Integrable (fun ω ↦ B e ω ^ 2) P :=
        fun e ↦ (hB_lp e).integrable_sq
      have hB_mul_int : ∀ e₁ e₂ : Edge n, Integrable (fun ω ↦ B e₁ ω * B e₂ ω) P :=
        fun e₁ e₂ ↦ (hB_lp e₁).integrable_mul (hB_lp e₂)
      have hv_int : ∀ v : Fin n, ∫ ω, (S_trunc ω - gV v ω) ^ 2 ∂P =
          (∑ e ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1), ∫ ω, B e ω ^ 2 ∂P) +
            ∑ e₁ ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1),
              ∑ e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
                ∫ ω, B e₁ ω * B e₂ ω ∂P := fun v ↦ by
        simp_rw [hv_exp v]
        rw [integral_add (integrable_finsetSum _ fun e _ ↦ hB_sq_int e)
            (integrable_finsetSum _ fun e₁ _ ↦ integrable_finsetSum _ fun e₂ _ ↦ hB_mul_int e₁ e₂),
          integral_finsetSum _ fun e _ ↦ hB_sq_int e,
          integral_finsetSum _ fun e₁ _ ↦ integrable_finsetSum _ fun e₂ _ ↦ hB_mul_int e₁ e₂]
        congr 1
        exact Finset.sum_congr rfl fun e₁ _ ↦ integral_finsetSum _ fun e₂ _ ↦ hB_mul_int e₁ e₂
      simp_rw [hv_int, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      have he_two : ∀ e : Edge n,
          (∑ v : Fin n, if v ∈ e.1 then ∫ ω, B e ω ^ 2 ∂P else 0) =
            2 * ∫ ω, B e ω ^ 2 ∂P := fun e ↦ by
        have hcard : (Finset.univ.filter (fun v : Fin n ↦ v ∈ e.1)).card = 2 := by
          rw [show Finset.univ.filter (fun v : Fin n ↦ v ∈ e.1) = e.1.toFinset by
            ext v; simp [Sym2.mem_toFinset]]
          exact Sym2.card_toFinset_of_not_isDiag e.1 e.2
        rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl
      rw [Finset.sum_congr rfl fun e _ ↦ he_two e, ← Finset.mul_sum]
    have hE_sq_exp : ∑ e : Edge n, ∫ ω, (S_trunc ω - gE e ω) ^ 2 ∂P =
        ∑ e : Edge n, ∫ ω, B e ω ^ 2 ∂P :=
      Finset.sum_congr rfl fun e _ ↦ by simp_rw [hE_diff]
    have hdiag_bd : 3 * ∑ e : Edge n, ∫ ω, B e ω ^ 2 ∂P ≤ 3 * K_diag * err_n * T ^ 2 := by
      have hsum_bd : ∑ e : Edge n, ∫ ω, B e ω ^ 2 ∂P ≤ K_diag * err_n * T ^ 2 := by
        refine (Finset.sum_le_sum fun e _ ↦ hB_sq e).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edge]
        have hcard_r : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 :=
          by exact_mod_cast Nat.choose_le_pow n 2
        have h_nonneg : 0 ≤ p * K_diag * y ^ (2 - s) *
            (if s < 2 then (n : ℝ) ^ (2 - s) else (Nat.log 2 n + 1 : ℝ)) := by
          refine mul_nonneg (mul_nonneg (mul_nonneg hp.1.le hKdiag_pos.le)
            (Real.rpow_nonneg hy_pos.le _)) ?_
          split_ifs
          · exact Real.rpow_nonneg hn_pos.le _
          · exact add_nonneg (Nat.cast_nonneg _) zero_le_one
        refine (mul_le_mul_of_nonneg_right hcard_r h_nonneg).trans ?_
        have hy_pow : y ^ (2 - s) = y ^ 2 * y ^ (-s) := by
          rw [sub_eq_add_neg, Real.rpow_add hy_pos, Real.rpow_two]
        by_cases hs2 : s < 2
        · simp only [hs2, ↓reduceIte]
          have h_eq : (n : ℝ) ^ 2 * (p * K_diag * (y ^ 2 * y ^ (-s)) * (n : ℝ) ^ (2 - s)) =
              K_diag * ((n : ℝ) ^ (1 - s)) * T ^ 2 := by
            dsimp [T]; rw [mul_pow, show (n : ℝ) ^ (1 - s) = (n : ℝ) ^ (2 - s) * (n : ℝ)⁻¹ by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring]
            have hpy_eq' : p * y ^ (-s) = (n : ℝ)⁻¹ := by simpa [one_div] using hpy_eq
            calc (n : ℝ) ^ 2 * (p * K_diag * (y ^ 2 * y ^ (-s)) * (n : ℝ) ^ (2 - s))
                = K_diag * ((n : ℝ) ^ (2 - s) * (p * y ^ (-s))) * ((n : ℝ) ^ 2 * y ^ 2) := by ring
              _ = K_diag * ((n : ℝ) ^ (2 - s) * (n : ℝ)⁻¹) * ((n : ℝ) ^ 2 * y ^ 2) := by
                  rw [hpy_eq']
          rw [hy_pow, h_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (by positivity)) hKdiag_pos.le) (sq_nonneg T)
        · simp only [hs2, ↓reduceIte]
          have h_eq : (n : ℝ) ^ 2 * (p * K_diag * (y ^ 2 * y ^ (-s)) * (Nat.log 2 n + 1 : ℝ)) =
              K_diag * ((Nat.log 2 n + 1 : ℝ) / (n : ℝ)) * T ^ 2 := by
            dsimp [T]; rw [mul_pow]
            calc (n : ℝ) ^ 2 * (p * K_diag * (y ^ 2 * y ^ (-s)) * (Nat.log 2 n + 1 : ℝ))
                = K_diag * (Nat.log 2 n + 1 : ℝ) * (p * y ^ (-s)) * ((n : ℝ) ^ 2 * y ^ 2) := by ring
              _ = K_diag * (Nat.log 2 n + 1 : ℝ) * (1 / (n : ℝ)) * ((n : ℝ) ^ 2 * y ^ 2) := by
                  rw [hpy_eq]
              _ = _ := by ring
          rw [hy_pow, h_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (by positivity)) hKdiag_pos.le) (sq_nonneg T)
      linarith
    have hoff_bd : ∑ v : Fin n, ∑ e₁ ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1),
          ∑ e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
            ∫ ω, B e₁ ω * B e₂ ω ∂P ≤ C₁ ^ 2 * err_n * T ^ 2 := by
      have hterm_bd : ∀ v : Fin n,
          ∑ e₁ ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1),
            ∑ e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
              ∫ ω, B e₁ ω * B e₂ ω ∂P ≤
            (n : ℝ) ^ 2 * (p * C₁ * y ^ (1 - s)) ^ 2 := fun v ↦ by
        have h1 : ∀ e₁ ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1),
            ∑ e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
              ∫ ω, B e₁ ω * B e₂ ω ∂P ≤
            (n : ℝ) * (p * C₁ * y ^ (1 - s)) ^ 2 := fun e₁ he₁ ↦ by
          calc ∑ e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
                ∫ ω, B e₁ ω * B e₂ ω ∂P
              ≤ ∑ _e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
                  (p * C₁ * y ^ (1 - s)) ^ 2 := by
                refine Finset.sum_le_sum fun e₂ he₂ ↦ ?_
                have he₂_mem := Finset.mem_erase.mp he₂
                refine (integral_trunc_mul_trunc_incident_le μX μW hp hy_pos hT_pos hs hCpt_pos
                  hpt (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂_mem.2).2
                  he₂_mem.1.symm).trans_eq ?_
                rw [Real.mul_rpow (by norm_num) hy_pos.le]
                dsimp [C₁]; ring
            _ ≤ (n : ℝ) * (p * C₁ * y ^ (1 - s)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard : ((Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁).card ≤ n :=
                  (Finset.card_erase_le).trans (card_edge_incident_le (by omega) v)
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
                  (sq_nonneg (p * C₁ * y ^ (1 - s)))
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard := card_edge_incident_le (by omega : 2 ≤ n) v
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
          (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (p * C₁ * y ^ (1 - s))))).trans_eq
          (by ring)
      refine (Finset.sum_le_sum fun v _ ↦ hterm_bd v).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hy_pow : y ^ (1 - s) = y * y ^ (-s) := by
        rw [sub_eq_add_neg, Real.rpow_add hy_pos, Real.rpow_one]
      have h_eq : (n : ℝ) * ((n : ℝ) ^ 2 * (p * C₁ * y ^ (1 - s)) ^ 2) =
          C₁ ^ 2 * (1 / (n : ℝ)) * T ^ 2 := by
        rw [hy_pow]; dsimp [T]
        calc (n : ℝ) * ((n : ℝ) ^ 2 * (p * C₁ * (y * y ^ (-s))) ^ 2)
            = C₁ ^ 2 * (n : ℝ) * (p * y ^ (-s)) ^ 2 * ((n : ℝ) * y) ^ 2 := by ring
          _ = C₁ ^ 2 * (n : ℝ) * (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * y) ^ 2 := by rw [hpy_eq]
          _ = _ := by field_simp [hn_pos.ne']
      rw [h_eq]
      have h1n_le : 1 / (n : ℝ) ≤ (Nat.log 2 n + 1 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]) hn_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (h1n_le.trans (le_add_of_nonneg_left (by positivity))) (sq_nonneg _)) (sq_nonneg T)
    rw [hV_sq_exp, hE_sq_exp] at hes
    calc variance S_trunc P
        ≤ (2 * ∑ e, ∫ ω, B e ω ^ 2 ∂P +
              ∑ v, ∑ e₁ ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1),
                ∑ e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
                  ∫ ω, B e₁ ω * B e₂ ω ∂P) + ∑ e, ∫ ω, B e ω ^ 2 ∂P := hes
      _ = 3 * ∑ e, ∫ ω, B e ω ^ 2 ∂P +
            ∑ v, ∑ e₁ ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1),
              ∑ e₂ ∈ (Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)).erase e₁,
                ∫ ω, B e₁ ω * B e₂ ω ∂P := by ring
      _ ≤ 3 * K_diag * err_n * T ^ 2 + C₁ ^ 2 * err_n * T ^ 2 :=
          add_le_add hdiag_bd hoff_bd
      _ = (3 * K_diag + C₁ ^ 2) * err_n * T ^ 2 := by ring
  let E_big : Set (GraphConfig n Pt) :=
    {ω | ∃ e : Edge n, edgeState ω e = true ∧ T < edgeCostFn r_pos ω e.1}
  have hE_eq : E_big = ⋃ e : Edge n,
      {ω | edgeState ω e = true ∧ T < edgeCostFn r_pos ω e.1} := by
    ext ω; simp [E_big]
  have hEbig_meas : MeasurableSet E_big := by
    rw [hE_eq]
    exact MeasurableSet.iUnion fun e ↦
      ((MeasurableSet.of_discrete (s := {true})).preimage (measurable_edgeState e)).inter
        (measurableSet_lt measurable_const (measurable_edgeCostFn hrp_meas e.1))
  have hEbig_le : P.real E_big ≤ C_pt * (n : ℝ) ^ (1 - s) := by
    rw [hE_eq]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hterm_e : ∀ e : Edge n,
        P.real {ω | edgeState ω e = true ∧ T < edgeCostFn r_pos ω e.1} ≤
          p * (C_pt / T ^ s) := fun e ↦ by
      have hm1 : MeasurableSet ({true} : Set Bool) := MeasurableSet.of_discrete
      have hm2 : MeasurableSet (Ioi T) := measurableSet_Ioi
      have hind_set := ProbabilityTheory.IndepFun.measure_inter_preimage_eq_mul
        (hind_eb e) {true} (Ioi T) hm1 hm2
      have hind_real := congrArg ENNReal.toReal hind_set
      rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def] at hind_real
      have hset_eq : (fun ω ↦ edgeState ω e) ⁻¹' {true} ∩
          (fun ω ↦ edgeCostFn r_pos ω e.1) ⁻¹' Ioi T =
          {ω | edgeState ω e = true ∧ T < edgeCostFn r_pos ω e.1} := rfl
      rw [← hset_eq, hind_real]
      have hp_eq : P.real ((fun ω ↦ edgeState ω e) ⁻¹' {true}) = p := by
        rw [measureReal_def, ← Measure.map_apply (measurable_edgeState e) hm1,
          (hasLaw_edgeState μX μW hpIcc e).map_eq, ← measureReal_def,
          bernoulliBoolMeasure_real_singleton_true (Ioo_subset_Icc_self hp)]
      have hc_eq : P.real ((fun ω ↦ edgeCostFn r_pos ω e.1) ⁻¹' Ioi T) = ccdf μ_c T := by
        dsimp [P, r_pos, μ_c]
        rw [measureReal_def, ← Measure.map_apply (measurable_edgeCostFn hrp_meas e.1) hm2,
          (hasLaw_edgeCostFn μX μW hpIcc hrp_meas hrp_symm e).map_eq, ← measureReal_def, ← ccdf_def]
      rw [hp_eq, hc_eq]
      exact mul_le_mul_of_nonneg_left (hmc_tail T hT_pos) hp.1.le
    refine (Finset.sum_le_sum fun e _ ↦ hterm_e e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edge]
    have hcard_r : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow n 2
    have h_nn : 0 ≤ p * (C_pt / T ^ s) :=
      mul_nonneg hp.1.le (div_nonneg hCpt_pos.le (Real.rpow_nonneg hT_pos.le _))
    refine (mul_le_mul_of_nonneg_right hcard_r h_nn).trans_eq ?_
    dsimp [T]; rw [Real.mul_rpow hn_pos.le hy_pos.le, div_eq_mul_inv, mul_inv,
      ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hy_pos.le]
    calc (n : ℝ) ^ 2 * (p * (C_pt * ((n : ℝ) ^ (-s) * y ^ (-s))))
        = C_pt * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-s) * (p * y ^ (-s))) := by ring
      _ = C_pt * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-s) * (1 / (n : ℝ))) := by rw [hpy_eq]
      _ = C_pt * ((n : ℝ) ^ (1 - s)) := by
          congr 1; rw [← Real.rpow_two, ← Real.rpow_add hn_pos, one_div, ← Real.rpow_neg_one,
            ← Real.rpow_add hn_pos]; congr 1; ring
  have hS_dev : P.real {ω | 2 * C_E * T < S_trunc ω} ≤
      ((3 * K_diag + C₁ ^ 2) / C_E ^ 2) * err_n := by
    have hsub : {ω | 2 * C_E * T < S_trunc ω} ⊆
        {ω | C_E * T ≤ |S_trunc ω - ∫ ω', S_trunc ω' ∂P|} := fun ω hω ↦ by
      rw [mem_ofPred_eq] at hω ⊢
      exact le_trans (by linarith [hS_exp]) (le_abs_self _)
    have hcheb : P {ω | 2 * C_E * T < S_trunc ω} ≤
        ENNReal.ofReal (variance S_trunc P / (C_E * T) ^ 2) :=
      (measure_mono hsub).trans (meas_ge_le_variance_div_sq hS_lp (mul_pos hC₁_pos hT_pos))
    have hreal : P.real {ω | 2 * C_E * T < S_trunc ω} ≤ variance S_trunc P / (C_E * T) ^ 2 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    refine hreal.trans ((div_le_div_of_nonneg_right hvar_S (sq_nonneg _)).trans_eq ?_)
    field_simp [hC₁_pos.ne', hT_pos.ne']
  have hae_w : ∀ᵐ ω ∂P, ∀ e : Edge n, 0 ≤ edgeWeight ω e := by
    rw [eventually_all]; intro e
    have h0 : P ((fun ω ↦ edgeWeight ω e) ⁻¹' Iic 0) = 0 := by
      rwa [← (hasLaw_edgeWeight μX μW hpIcc e).map_eq,
        Measure.map_apply (measurable_edgeWeight e) measurableSet_Iic] at hW_pos
    exact ae_iff.mpr (measure_mono_null (fun _ hω ↦ (not_le.mp hω).le) h0)
  let A_bad : Set (GraphConfig n Pt) :=
    {ω | mastCost r_pos ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p) ^ (1 / s)}ᶜ
  have hsub_ae : ∀ᵐ ω ∂P, ω ∈ A_bad → ω ∈ E_big ∪ {ω | 2 * C_E * T < S_trunc ω} := by
    filter_upwards [hae_w] with ω hW hbad
    rw [mem_compl_iff, mem_ofPred_eq, not_le] at hbad
    by_contra hnot; rw [mem_union, not_or] at hnot
    have hno_big : ∀ e : Edge n, ¬ (edgeState ω e = true ∧ T < edgeCostFn r_pos ω e.1) :=
      fun e he ↦ hnot.1 ⟨e, he⟩
    have hS_le : S_trunc ω ≤ 2 * C_E * T := not_lt.mp hnot.2
    have hmast :=
      mastCost_le_two_mul_add_trunc (by omega) (fun x y ↦ (hrp_pos x y).le) hW hy_pos hno_big
    have hm_le : mastCost r_pos ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p) ^ (1 / s) := by
      change mastCost r_pos ω ≤ D₂ * (n : ℝ) * y
      calc mastCost r_pos ω ≤ 2 * (n : ℝ) * y + S_trunc ω := hmast
        _ ≤ 2 * T + 2 * C_E * T := by dsimp [T]; linarith
        _ = D₂ * (n : ℝ) * y := by dsimp [D₂, T]; ring
    exact absurd hm_le hbad.not_ge
  have hbad_le : P.real A_bad ≤ C_err * err_n := by
    have h1 : P A_bad ≤ P (E_big ∪ {ω | 2 * C_E * T < S_trunc ω}) := measure_mono_ae hsub_ae
    refine ((ENNReal.toReal_mono (measure_ne_top _ _) h1).trans (measureReal_union_le _ _)).trans
      ((add_le_add hEbig_le hS_dev).trans ?_)
    have h_le : C_pt * (n : ℝ) ^ (1 - s) + ((3 * K_diag + C₁ ^ 2) / C_E ^ 2) * err_n ≤
        C_pt * err_n + ((3 * K_diag + C₁ ^ 2) / C_E ^ 2) * err_n := by
      gcongr; exact le_add_of_nonneg_right (by positivity)
    exact h_le.trans_eq (by dsimp [C_err]; ring)
  have hsum := measureReal_add_measureReal_compl
    (s := {ω : GraphConfig n Pt | mastCost r_pos ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p) ^ (1 / s)})
    (measurableSet_le (measurable_mastCost hrp_meas) measurable_const) (μ := P)
  rw [probReal_univ] at hsum; dsimp [A_bad, err_n] at hbad_le; linarith

end Papers.arxiv_2609_26162
end
