module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2609_26162.Distributions
public import Papers.arxiv_2609_26162.GraphConnectivity
public import Papers.arxiv_2609_26162.RandomMarkedGraph
public import Papers.arxiv_2609_26162.SpatialGeometry
public import Papers.arxiv_2609_26162.SpatialMastUpper

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_26162.MastLower
import Papers.arxiv_2609_26162.MastUpper
import Papers.arxiv_2609_26162.SpatialMast
import Papers.arxiv_2609_26162.SpatialMastHeavyTail
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Spatial MAST Phase Transition (`cor_example_two`)

Formalization of Corollary 2 (eq. `(2.20)` and Section 7) of
Ghurumuruhan Ganesan, *"Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights"* (`arXiv:2609.26162v1`), establishing the transition between the edge-weight-dominated
regime `0 < α < 2 / (s + 1)` and the geometry-dominated regime `2 / (s - 1) < α < 1` (or
exponential edge weights).

## Main declarations

- `cor_example_two_a`: for `2 < s` and `0 < α < 2 / (s + 1)`, high-probability connectivity and
  `Θ(n * (n * p n) ^ (1 / s))` bounds, eventual two-sided expectation bounds, `MemLp 2`, and `L^2`
  convergence `mastCost / E[mastCost] → 1` (Corollary 2(a), repaired `s > 2`).
- `cor_example_two_a_expectation`: for `1 < s` and `0 < α < 2 / (s + 1)`, high-probability
  connectivity and two-sided `Θ(n * (n * p n) ^ (1 / s))` bounds together with eventual
  two-sided expectation bounds `Θ(n * (n * p n) ^ (1 / s))`.
- `cor_example_two_a_not_memLp_two`: explicit Pareto(`s`) counterexample for `1 < s ≤ 2`
  (`ccdf μW x = 1 / x ^ s` for `x ≥ 1`) showing `mastCost` has infinite second moment and fails
  `MemLp · 2` for every `n ≥ 2`.
- `cor_example_two_b`: for `1 < s` and `2 / (s - 1) < α < 1`, high-probability connectivity and
  `C₁ * n * (n * p n) ^ (α / 2) ≤ mastCost ≤ C₂ * n * spatialMastNu α n * (n * p n) ^ (α / 2)`
  bounds, eventual `Θ(n * (n * p n) ^ (α / 2))` expectation bounds, and conditional `L^2`
  convergence when `α < 2 / 3` (Corollary 2(b)).
- `cor_example_two_b_exp`: exponential-weight counterpart of `cor_example_two_b` for
  `ProbabilityTheory.expMeasure r_exp` (`0 < r_exp`) and `0 < α < 1`.

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`):
  - Section 2, Corollary 2 (eq. `(2.20)`, lines 357–371):
    `cor_example_two_a`, `cor_example_two_a_expectation`, `cor_example_two_b`,
    `cor_example_two_b_exp`.
  - Section 7 (lines 1346–1398): proof of Corollary 2(a) and Corollary 2(b).

## Formalization notes

1. In `arXiv:2609.26162v1`, Corollary 2(a) (lines 361–365) states `s > 1` while asserting both
   two-sided high-probability `1 - o(1)` bounds and `L^2` convergence `χ_n / E[χ_n] → 1`. For
   `1 < s ≤ 2`, edge weights need not have finite second moment (`E[W^2] = ∞`), so `χ_n ∉ L^2`
   and `L^2` convergence is undefined (`cor_example_two_a_not_memLp_two`); the Section 7 proof
   also invokes Theorem 2.2 (`s > 3`). `cor_example_two_a` repairs the `L^2` convergence claim
   to `2 < s`, while `cor_example_two_a_expectation` retains `1 < s` for both the two-sided
   high-probability bounds and the two-sided expectation bounds.
2. In Corollary 2(b) (line 368), the displayed expectation inequality omits `\mathbb{E}` and writes
   `C_1 n (np)^{\alpha/2} \leq \chi_n \leq C_2 n (np)^{\alpha/2}` instead of `\mathbb{E}\chi_n`
   (as confirmed by line 367 having `\nu_n`, Theorem 2.3(b) eq. `(2.19)`, and Section 7 line 1395;
   lines 1395 and 1397 also miswrite `\tau_n` for `\chi_n`).
3. Section 7 (line 1347) states that `F_c` is continuous for all large `x` "by Corollary
   statement", although `(2.20)` does not assume continuity of `ccdf μW`; `cor_example_two_a` and
   `cor_example_two_a_expectation` avoid assuming continuity by constructing the lower-tail witness
   for `thm_max_cst_low_of_witness` directly from `(2.20)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set Filter Function SimpleGraph
open scoped ENNReal NNReal

local notation "Pt" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Shared Asymptotic, Positive-Factor, Dyadic-Tail, and Moment Helpers -/

private lemma ae_edgeWeight_nonneg {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂(graphMeasure μX μW pEdge), ∀ e : Edge n, 0 ≤ edgeWeight ω e := by
  rw [eventually_all]
  intro e
  have h0 : (graphMeasure μX μW pEdge) ((fun ω ↦ edgeWeight ω e) ⁻¹' Iic 0) = 0 := by
    rwa [← (hasLaw_edgeWeight μX μW hp e).map_eq,
      Measure.map_apply (measurable_edgeWeight e) measurableSet_Iic] at hW_pos
  exact ae_iff.mpr (measure_mono_null (fun _ hω ↦ (not_le.mp hω).le) h0)

private lemma tendsto_eLpNorm_div_mean_sub_one_of_var_div_sq {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ}
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (hlp : ∀ᶠ n in atTop, MemLp (X n) 2 (P n))
    (hmean_pos : ∀ᶠ n in atTop, 0 < ∫ ω, X n ω ∂(P n))
    (hvar : Tendsto (fun n ↦ variance (X n) (P n) / (∫ ω, X n ω ∂(P n)) ^ 2) atTop (nhds 0)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ X n ω / (∫ ω', X n ω' ∂(P n)) - 1) 2 (P n))
      atTop (nhds 0) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 : ℝ)⁻¹)) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by norm_num)))
  have hlim0 := hcont.tendsto.comp hvar
  rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at hlim0
  refine hlim0.congr' ?_
  filter_upwards [hprob, hlp, hmean_pos] with n _ hXn hm_pos
  let m : ℝ := ∫ ω, X n ω ∂(P n)
  have hfn : (fun ω ↦ X n ω / m - 1) = fun ω ↦ m⁻¹ * (X n ω - m) := by
    ext ω; rw [mul_sub, mul_comm m⁻¹ m, mul_inv_cancel₀ hm_pos.ne', inv_mul_eq_div]
  have hY_lp : MemLp (fun ω ↦ m⁻¹ * (X n ω - m)) 2 (P n) :=
    (hXn.sub (memLp_const m)).const_mul m⁻¹
  change ENNReal.ofReal ((variance (X n) (P n) / m ^ 2) ^ (2 : ℝ)⁻¹) =
    eLpNorm (fun ω ↦ X n ω / m - 1) 2 (P n)
  rw [hfn, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hY_lp]
  simp only [ENNReal.toReal_ofNat]
  congr 2
  have hint_eq : (fun ω ↦ ‖m⁻¹ * (X n ω - m)‖ ^ (2 : ℝ)) =
      fun ω ↦ m⁻¹ ^ 2 * (X n ω - m) ^ 2 := by
    ext ω; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [hint_eq, integral_const_mul, ← variance_eq_integral hXn.aestronglyMeasurable.aemeasurable,
    div_eq_inv_mul, inv_pow]

private lemma expectation_ge_half_of_prob_ge_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_int : Integrable X P) (hX_nn : 0 ≤ᵐ[P] X) {B : ℝ} (hB : 0 ≤ B)
    (hprob : 1 / 2 ≤ P.real {ω | B ≤ X ω}) :
    B / 2 ≤ ∫ ω, X ω ∂P := by
  let A : Set Ω := {ω | B ≤ X ω}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hX_meas
  have h1 : B / 2 ≤ P.real A * B := by nlinarith
  have h2 : P.real A * B = ∫ _ in A, B ∂P := by rw [setIntegral_const, smul_eq_mul]
  have h3 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P A))
    hX_int.integrableOn hA_meas fun _ hω ↦ hω
  linarith [setIntegral_le_integral hX_int hX_nn (s := A)]

private lemma integrable_mastCost_of_id {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (uncurry r))
    (hr_nn : ∀ x y, 0 ≤ r x y) (hr_symm : ∀ x y, r x y = r y x)
    (hc_int1 : Integrable id (edgeCostMeasure μX μW r)) :
    Integrable (mastCost r) (graphMeasure μX μW pEdge) := by
  have := isProbabilityMeasure_graphMeasure μX μW hp
  have he_int : ∀ e : Edge n,
      Integrable (fun ω ↦ edgeCostFn r ω e.1) (graphMeasure μX μW pEdge) := fun e ↦
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_edgeCostFn hr_meas e.1).aemeasurable).mp
      (by rwa [(hasLaw_edgeCostFn μX μW hp hr_meas hr_symm e).map_eq])
  have hStop_int : Integrable (fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1)
      (graphMeasure μX μW pEdge) :=
    integrable_finsetSum Finset.univ fun e _ ↦ he_int e
  refine hStop_int.mono' (measurable_mastCost hr_meas).aestronglyMeasurable ?_
  filter_upwards [ae_edgeWeight_nonneg μX hW_pos hp] with ω hW
  rw [Real.norm_of_nonneg (mastCost_nonneg hr_nn hW)]
  exact mastCost_le_sum_edgeCostFn hr_nn hW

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
  filter_upwards [ae_edgeWeight_nonneg μX hW_pos hp] with ω hW
  rw [Real.norm_of_nonneg (mastCost_nonneg hr_nn hW)]
  exact mastCost_le_sum_edgeCostFn hr_nn hW

private lemma eventually_log_div_rpow_le {c M : ℝ} (hc : 0 < c) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, M * Real.log n ≤ (n : ℝ) ^ c := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ c) atTop (nhds 0) :=
    ((isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (inv_pos.mpr hM)),
      eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos c)).mp hn) hM
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at h1
  exact h1.le

private lemma tendsto_nat_mul_exp_neg_rpow {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-θ * (n : ℝ) ^ c)) atTop (nhds 0) := by
  have hy : Tendsto (fun n : ℕ ↦ θ * (n : ℝ) ^ c) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hθ ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)
  have hbase : Tendsto (fun y : ℝ ↦ y ^ (1 / c) * Real.exp (-y)) atTop (nhds 0) := by
    simpa [neg_one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / c) 1 zero_lt_one
  have hcomp : Tendsto (fun n : ℕ ↦ θ ^ (-(1 / c)) *
      ((θ * (n : ℝ) ^ c) ^ (1 / c) * Real.exp (-(θ * (n : ℝ) ^ c)))) atTop (nhds 0) := by
    simpa using (hbase.comp hy).const_mul (θ ^ (-(1 / c)))
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hn_nn : (0 : ℝ) ≤ n := by positivity
  rw [Real.mul_rpow hθ.le (Real.rpow_nonneg hn_nn c), ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add hθ, neg_add_cancel, Real.rpow_zero, one_mul,
    ← Real.rpow_mul hn_nn, mul_one_div_cancel hc.ne', Real.rpow_one, neg_mul]

private lemma rpow_prob_mem_Ioo {β : ℝ} (hβ0 : 0 < β) {n : ℕ} (hn2 : 2 ≤ n) :
    1 / (n : ℝ) ^ β ∈ Ioo (0 : ℝ) 1 :=
  ⟨by positivity, (div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) β)).mpr
    (Real.one_lt_rpow (Nat.one_lt_cast.mpr (by omega)) hβ0)⟩

private lemma rpow_prob_mul_eq {β : ℝ} {n : ℕ} (hn1 : 1 ≤ n) :
    (n : ℝ) * (1 / (n : ℝ) ^ β) = (n : ℝ) ^ (1 - β) := by
  rw [mul_one_div, Real.rpow_sub (by exact_mod_cast hn1), Real.rpow_one]

private lemma tendsto_rpow_prob_zero {β : ℝ} (hβ0 : 0 < β) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ β) atTop (nhds 0) :=
  ((tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
    dsimp; rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]

private lemma eventually_isProbabilityMeasure_rpow_graphMeasure (μX : Measure Pt)
    [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {β : ℝ} (hβ0 : 0 < β) :
    ∀ᶠ n : ℕ in atTop,
      IsProbabilityMeasure (graphMeasure μX μW (fun _ : Edge n ↦ 1 / (n : ℝ) ^ β)) :=
  (eventually_ge_atTop 2).mono fun _ hn2 ↦
    isProbabilityMeasure_graphMeasure μX μW fun _ ↦ Ioo_subset_Icc_self (rpow_prob_mem_Ioo hβ0 hn2)

private lemma tendsto_prob_ge_one_sub_to_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {A : ∀ n, Set (Ω n)} {ε : ℕ → ℝ}
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (hlo : ∀ᶠ n in atTop, 1 - ε n ≤ (P n).real (A n)) (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n ↦ (P n).real (A n)) atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hε) tendsto_const_nhds hlo
    (hprob.mono fun _ _ ↦ measureReal_le_one)

private lemma measureReal_inter_ge_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E₁ E₂ : Set Ω}
    (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂) {a b : ℝ}
    (ha : 1 - a ≤ P.real E₁) (hb : P.real E₂ᶜ ≤ b) :
    1 - (a + b) ≤ P.real (E₁ ∩ E₂) := by
  have hc1 := measureReal_add_measureReal_compl h₁ (μ := P)
  have hc12 := measureReal_add_measureReal_compl (h₁.inter h₂) (μ := P)
  rw [probReal_univ] at hc1 hc12
  have hcu : P.real (E₁ ∩ E₂)ᶜ ≤ P.real E₁ᶜ + P.real E₂ᶜ := by
    rw [compl_inter]; exact measureReal_union_le _ _
  linarith only [ha, hb, hc1, hc12, hcu]

private lemma mean_sq_pos_of_ccdf_pos {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) (hW_id : Integrable id μW) {x c : ℝ}
    (hx : 0 < x) (hc : c ≤ ccdf μW x) (hc_pos : 0 < c) :
    0 < (∫ w, w ∂μW) ^ 2 := by
  have hae_nn : (0 : ℝ → ℝ) ≤ᵐ[μW] id :=
    ae_iff.mpr (measure_mono_null (fun _ hw ↦ (not_le.mp hw).le) hW_pos)
  rw [ccdf_def] at hc
  have hm1 : x * c ≤ x * μW.real (Ioi x) := mul_le_mul_of_nonneg_left hc hx.le
  have hm2 : x * μW.real (Ioi x) = ∫ _ in Ioi x, x ∂μW := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hm3 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μW (Ioi x)))
    hW_id.integrableOn measurableSet_Ioi fun w hw ↦ (hw : x < w).le
  exact sq_pos_of_pos ((mul_pos hx hc_pos).trans_le
    ((hm1.trans hm2.le).trans (hm3.trans (setIntegral_le_integral hW_id hae_nn (s := Ioi x)))))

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
  exact Measure.map_congr (hae.mono fun q hq ↦ by simp [posSpatialMastFactor, hq.ne'])

private lemma ae_mastCost_posSpatialMastFactor_eq {n : ℕ} {ε₁ ε₂ : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] {pEdge : Edge n → ℝ}
    (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) (α : ℝ) :
    mastCost (posSpatialMastFactor α) =ᵐ[graphMeasure μX μW pEdge]
      mastCost (spatialMastFactor α) := by
  filter_upwards [ae_distinct_marks_dist_pos μX hμX μW hp] with ω hdist
  rw [mastCost_def, mastCost_def]; congr 1; ext e; refine Sym2.ind (fun u v ↦ ?_) e
  by_cases huv : u = v
  · subst huv; simp
  · rw [edgeCostFn_mk (posSpatialMastFactor_symm α) ω huv,
      edgeCostFn_mk (spatialMastFactor_symm α) ω huv]
    simp [posSpatialMastFactor, (hdist u v huv).ne']

private lemma eventually_memLp_two_spatialMast {ε₁ ε₂ α β : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0) (hβ0 : 0 < β)
    (hc_int2 : Integrable (fun x : ℝ ↦ x ^ 2) (edgeCostMeasure μX μW (posSpatialMastFactor α))) :
    ∀ᶠ n : ℕ in atTop, MemLp (mastCost (spatialMastFactor α)) 2
      (graphMeasure μX μW (fun _ : Edge n ↦ 1 / (n : ℝ) ^ β)) := by
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hp : ∀ _ : Edge n, 1 / (n : ℝ) ^ β ∈ Icc (0 : ℝ) 1 :=
    fun _ ↦ Ioo_subset_Icc_self (rpow_prob_mem_Ioo hβ0 hn2)
  exact (memLp_two_mastCost_of_sq μX μW hW_pos hp (measurable_posSpatialMastFactor α)
    (fun x y ↦ (posSpatialMastFactor_pos α x y).le) (posSpatialMastFactor_symm α)
    hc_int2).ae_eq (ae_mastCost_posSpatialMastFactor_eq μX hμX μW hp α)

private lemma edgeCostMeasure_Iic_zero_eq_zero {S : Type} [MeasurableSpace S]
    (μX : Measure S) {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {r : S → S → ℝ}
    (hr_meas : Measurable (uncurry r)) (hr_pos : ∀ x y, 0 < r x y) :
    (edgeCostMeasure μX μW r) (Iic 0) = 0 := by
  rw [edgeCostMeasure_def]
  have hf : Measurable (fun q : (S × S) × ℝ ↦ r q.1.1 q.1.2 * q.2) :=
    (hr_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))).mul measurable_snd
  rw [Measure.map_apply hf measurableSet_Iic,
    show (fun q : (S × S) × ℝ ↦ r q.1.1 q.1.2 * q.2) ⁻¹' Iic 0 = univ ×ˢ Iic 0 by
      ext ⟨⟨x, y⟩, w⟩
      simp only [mem_preimage, mem_Iic, mem_prod, mem_univ, true_and]
      exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h (hr_pos x y),
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos (hr_pos x y).le h⟩,
    Measure.prod_prod, hW_pos, mul_zero]

private lemma posSpatialMastFactor_moments {ε₁ ε₂ α : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (hα0 : 0 < α) (hα1 : α < 1) :
    let r_pos := posSpatialMastFactor α
    Integrable (fun q : Pt × Pt ↦ (r_pos q.1 q.2) ^ 2) (μX.prod μX) ∧
      0 < (Real.sqrt 2 ^ (-α)) ^ 2 ∧
      (Real.sqrt 2 ^ (-α)) ^ 2 ≤ (∫ q, r_pos q.1 q.2 ∂(μX.prod μX)) ^ 2 := by
  intro r_pos
  have hnull_sq : (μX.prod μX) {p : Pt × Pt | ¬ (p.1 ∈ unitSquare ∧ p.2 ∈ unitSquare)} = 0 := by
    have h1 : (μX.prod μX) (unitSquareᶜ ×ˢ univ) = 0 := by
      rw [Measure.prod_prod, measure_compl_unitSquare_eq_zero hμX, zero_mul]
    have h2 : (μX.prod μX) (univ ×ˢ unitSquareᶜ) = 0 := by
      rw [Measure.prod_prod, measure_compl_unitSquare_eq_zero hμX, mul_zero]
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null h1 h2)
    rcases not_and_or.mp hp with h | h <;> [exact Or.inl ⟨h, trivial⟩; exact Or.inr ⟨trivial, h⟩]
  have hae_pos : ∀ᵐ q : Pt × Pt ∂(μX.prod μX), 0 < dist q.1 q.2 := ae_dist_pos hμX
  have hrp_int2 : Integrable (fun q : Pt × Pt ↦ (r_pos q.1 q.2) ^ 2) (μX.prod μX) :=
    (integrable_sq_spatialMastFactor hμX hα0 hα1).congr
      (hae_pos.mono fun q hq ↦ by simp [r_pos, posSpatialMastFactor, hq.ne'])
  have hrp_int1 : Integrable (fun q : Pt × Pt ↦ r_pos q.1 q.2) (μX.prod μX) :=
    ((memLp_two_iff_integrable_sq
      (measurable_posSpatialMastFactor α).aestronglyMeasurable).mpr hrp_int2).integrable one_le_two
  have hc_pos : 0 < Real.sqrt 2 ^ (-α) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by norm_num)) (-α)
  have hae_ge : ∀ᵐ q : Pt × Pt ∂(μX.prod μX), Real.sqrt 2 ^ (-α) ≤ r_pos q.1 q.2 := by
    filter_upwards [ae_iff.mpr hnull_sq, hae_pos] with q hsq hpos
    have h1 := Real.rpow_le_rpow_of_nonpos hpos (dist_le_sqrt_two_of_mem_unitSquare hsq.1 hsq.2)
      (by linarith : -α ≤ 0)
    simpa [r_pos, posSpatialMastFactor, hpos.ne', spatialMastFactor_def] using h1
  have hmean_ge : Real.sqrt 2 ^ (-α) ≤ ∫ q, r_pos q.1 q.2 ∂(μX.prod μX) := by
    simpa using integral_mono_ae (integrable_const (Real.sqrt 2 ^ (-α))) hrp_int1 hae_ge
  exact ⟨hrp_int2, sq_pos_of_pos hc_pos, pow_le_pow_left₀ hc_pos.le hmean_ge 2⟩

private lemma dyad_tail_of_scale_dom {C₀ x₀ s c₁ c₂ u : ℝ} (hC₀ : 0 < C₀) (hx₀ : 0 < x₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu : 3 ≤ u)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν_pos : ν (Iic 0) = 0) (μ_c : Measure ℝ)
    (hscale : ∀ a > 1, ∀ x > x₀, ccdf ν (a * x) ≤ (C₀ / a ^ s) * ccdf ν x)
    (hdom : ∀ x > 0, c₁ * ccdf μ_c (c₂ * x) ≤ ccdf ν x) :
    let K := 1 + x₀ / invCcdf ν 2
    let y := c₂ * K * invCcdf ν u
    c₂ * invCcdf ν 2 ≤ y ∧ ∀ j : ℕ, ccdf μ_c ((2 : ℝ) ^ (j + 1) * y) ≤
      ((1 + C₀) / c₁) / (((2 : ℝ) ^ j) ^ s * u) := by
  intro K y
  have hw₀_pos : 0 < invCcdf ν 2 := invCcdf_pos ν hν_pos one_lt_two
  have hu0 : 0 < u := by linarith
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [div_pos hx₀ hw₀_pos]
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hH_ge : invCcdf ν 2 ≤ invCcdf ν u :=
    invCcdf_mono ν one_lt_two (by linarith : 1 < u) (by linarith : (2 : ℝ) ≤ u)
  have hH_pos : 0 < invCcdf ν u := hw₀_pos.trans_le hH_ge
  have hy_ge : c₂ * invCcdf ν 2 ≤ y := by
    rw [show y = c₂ * (K * invCcdf ν u) by dsimp [y]; ring]
    exact mul_le_mul_of_nonneg_left
      ((one_mul _).symm.trans_le (mul_le_mul hK_ge1 hH_ge hw₀_pos.le hK_pos.le)) hc₂.le
  have h2KH_gt : x₀ < 2 * (K * invCcdf ν u) := by
    have hx_le := mul_le_mul (by dsimp [K]; linarith : x₀ / invCcdf ν 2 ≤ K) hH_ge hw₀_pos.le
      hK_pos.le
    rw [div_mul_cancel₀ _ hw₀_pos.ne'] at hx_le
    linarith
  have hccdf_2KH : ccdf ν (2 * (K * invCcdf ν u)) ≤ 1 / u := by
    rw [← mul_assoc]
    exact (ccdf_antitone ν ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * K) hH_pos.le))).trans
      (ccdf_invCcdf_le ν (by linarith : 1 < u))
  refine ⟨hy_ge, fun j ↦ ?_⟩
  have hdom_j : ccdf μ_c ((2 : ℝ) ^ (j + 1) * y) ≤
      c₁⁻¹ * ccdf ν ((2 : ℝ) ^ (j + 1) * (K * invCcdf ν u)) := by
    have hd := hdom ((2 : ℝ) ^ (j + 1) * (K * invCcdf ν u)) (by positivity)
    rw [show c₂ * ((2 : ℝ) ^ (j + 1) * (K * invCcdf ν u)) = (2 : ℝ) ^ (j + 1) * y by
      dsimp [y]; ring] at hd
    exact (le_inv_mul_iff₀ hc₁).mpr hd
  refine hdom_j.trans ?_
  rcases j with _ | j
  · simp only [zero_add, pow_one, pow_zero, Real.one_rpow, one_mul]
    exact (mul_le_mul_of_nonneg_left hccdf_2KH (inv_nonneg.mpr hc₁.le)).trans
      ((by field_simp [hc₁.ne', hu0.ne'] : c₁⁻¹ * (1 / u) = (1 / c₁) / u).trans_le
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hc₁.le) hu0.le))
  · rw [show (2 : ℝ) ^ (j + 1 + 1) * (K * invCcdf ν u) =
        (2 : ℝ) ^ (j + 1) * (2 * (K * invCcdf ν u)) by rw [pow_succ]; ring]
    have hpos_rpow : 0 < ((2 : ℝ) ^ (j + 1)) ^ s := Real.rpow_pos_of_pos (by positivity) _
    refine (mul_le_mul_of_nonneg_left ((hscale ((2 : ℝ) ^ (j + 1))
      (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero j)) (2 * (K * invCcdf ν u)) h2KH_gt).trans
      (mul_le_mul_of_nonneg_left hccdf_2KH (by positivity))) (inv_nonneg.mpr hc₁.le)).trans ?_
    rw [show c₁⁻¹ * (C₀ / ((2 : ℝ) ^ (j + 1)) ^ s * (1 / u)) =
        (C₀ / c₁) / (((2 : ℝ) ^ (j + 1)) ^ s * u) by field_simp [hc₁.ne', hpos_rpow.ne', hu0.ne']]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hc₁.le)
      (mul_pos hpos_rpow hu0).le

/-! ### 2. Corollary 2(a): Weight-Dominated Regime and `1 < s ≤ 2` `L^2` Counterexample -/

private lemma heavy_tail_witness_and_scale (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {s : ℝ} (hs : 1 < s)
    (htail : ∃ A₁ A₂ x₀, 0 < A₁ ∧ 0 < A₂ ∧ 0 < x₀ ∧
      ∀ x ≥ x₀, A₁ / x ^ s ≤ ccdf μW x ∧ ccdf μW x ≤ A₂ / x ^ s) :
    ∃ γ₁ γ₂ z₀ C₀ x₀ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ 0 < x₀ ∧ 0 < C₀ ∧
      (∀ z ≥ z₀, γ₁ * z ^ (1 / s) ≤ invCcdf μW z ∧ invCcdf μW z ≤ γ₂ * z ^ (1 / s)) ∧
      (∀ a > 1, ∀ x > x₀, ccdf μW (a * x) ≤ (C₀ / a ^ s) * ccdf μW x) ∧
      (∃ c_t > 0, ∃ M_t > 0,
        ∀ u : ℝ, M_t ≤ u → ∃ t ≥ 0, c_t * invCcdf μW u ≤ t ∧ 1 / u ≤ ccdf μW t) := by
  rcases htail with ⟨A₁, A₂, x₀, hA₁, hA₂, hx₀, hW_bds⟩
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨⟨γ₁, γ₂, z₀, hγ₁, hγ₂, hinv⟩, ⟨C₀, hC₀, hscale⟩⟩ :=
    invCcdf_heavy_tail_bounds μW hA₁ hA₂ hx₀ hs hW_bds
  refine ⟨γ₁, γ₂, z₀, C₀, x₀, hγ₁, hγ₂, hx₀, hC₀, hinv, hscale,
    A₁ ^ (1 / s) / γ₂, by positivity, max z₀ (max 1 (x₀ ^ s / A₁)), by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u :=
    zero_lt_one.trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans hu))
  have huz₀ : z₀ ≤ u := (le_max_left _ _).trans hu
  have huA₁ : x₀ ^ s ≤ A₁ * u :=
    (div_le_iff₀' hA₁).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hu)
  let t : ℝ := (A₁ * u) ^ (1 / s)
  have ht_ge_x₀ : x₀ ≤ t := by
    have hx₀_eq : x₀ = (x₀ ^ s) ^ (1 / s) := by
      rw [← Real.rpow_mul hx₀.le, mul_one_div_cancel hs0.ne', Real.rpow_one]
    rw [hx₀_eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le s) huA₁ (one_div_nonneg.mpr hs0.le)
  have ht_pow : t ^ s = A₁ * u := by
    dsimp [t]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hccdf_t : 1 / u ≤ ccdf μW t := by
    have hbd := (hW_bds t ht_ge_x₀).1
    rwa [ht_pow, div_mul_eq_div_div, div_self hA₁.ne'] at hbd
  have hinv_le : (A₁ ^ (1 / s) / γ₂) * invCcdf μW u ≤ t := by
    have h1 := mul_le_mul_of_nonneg_left (hinv u huz₀).2
      (div_nonneg (Real.rpow_nonneg hA₁.le (1 / s)) hγ₂.le)
    refine h1.trans_eq ?_
    rw [div_mul_eq_mul_div, mul_comm γ₂ (u ^ (1 / s)), ← mul_assoc,
      mul_div_cancel_right₀ _ hγ₂.ne', ← Real.mul_rpow hA₁.le hu_pos.le]
  exact ⟨t, Real.rpow_nonneg (by positivity) _, hinv_le, hccdf_t⟩

private lemma cor_example_two_a_core
    {μX : Measure Pt} [IsProbabilityMeasure μX] {f : Pt → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    {α β s : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 1 < s)
    (hα_lt : α < 2 / (s + 1))
    (htail : ∃ A₁ A₂ x₀, 0 < A₁ ∧ 0 < A₂ ∧ 0 < x₀ ∧
      ∀ x ≥ x₀, A₁ / x ^ s ≤ ccdf μW x ∧ ccdf μW x ≤ A₂ / x ^ s) :
    let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ β
    let P : ∀ n, Measure (GraphConfig n Pt) := fun n ↦ graphMeasure μX μW (fun _ : Edge n ↦ p n)
    let r := spatialMastFactor α
    let r_pos := posSpatialMastFactor α
    let μ_c := edgeCostMeasure μX μW r_pos
    ∃ lam > 0, ∃ D₁ > 0, ∃ M_e > 0, ∃ C_tail > 0, ∃ y₀ > 0, ∃ K_up > 0, ∃ γ₂ > 0,
      Integrable id μ_c ∧
      (∀ {A₂ x₀ : ℝ}, 0 < A₂ → 0 < x₀ → (∀ x ≥ x₀, ccdf μW x ≤ A₂ / x ^ s) →
        ∃ D_c > 0, ∃ x_c > 0, ∀ x ≥ x_c, ccdf μ_c x ≤ D_c / x ^ s) ∧
      (∀ n : ℕ, 2 ≤ n → Integrable (mastCost r) (P n)) ∧
      (∀ᶠ n : ℕ in atTop,
        (P n).real (eventConn ∅ ∩
          {ω | (2 * D₁) * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω}) ≥
          1 - lam / (n : ℝ) ∧
        D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ ∫ ω, mastCost r ω ∂(P n) ∧
        ∫ ω, mastCost r ω ∂(P n) ≤ M_e * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ∧
        (let y_n := K_up * invCcdf μW ((n : ℝ) * p n)
         y₀ ≤ y_n ∧ y_n ≤ K_up * γ₂ * ((n : ℝ) * p n) ^ (1 / s) ∧
         ∀ j : ℕ, ccdf μ_c ((2 : ℝ) ^ (j + 1) * y_n) ≤
           C_tail / (((2 : ℝ) ^ j) ^ s * ((n : ℝ) * p n)))) := by
  intro p P r r_pos μ_c
  have hα1 : α < 1 := hα_lt.trans ((div_lt_one (by linarith)).mpr (by linarith))
  have hrp_meas := measurable_posSpatialMastFactor α
  have hrp_pos := posSpatialMastFactor_pos α
  have hrp_symm := posSpatialMastFactor_symm α
  have := isProbabilityMeasure_edgeCostMeasure μX μW hrp_meas
  obtain ⟨hr_int2, hδ_low_pos, hδ_low⟩ := posSpatialMastFactor_moments μX hμX hα0 hα1
  let δ_low : ℝ := (Real.sqrt 2 ^ (-α)) ^ 2
  let δ_up : ℝ := max (∫ q, (r_pos q.1 q.2) ^ 2 ∂(μX.prod μX)) 1
  have hδ_up_pos : 0 < δ_up := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨γ₁, γ₂, z₀, C₀, x₀, hγ₁, hγ₂, hx₀, hC₀, hinv, hscale, hwit⟩ :=
    heavy_tail_witness_and_scale μW hs htail
  obtain ⟨lam, hlam_pos, hlow⟩ := thm_max_cst_low_of_witness (a₀ := 1 / 6) (b₀ := 1)
    (γ₀ := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ_low_pos hδ_up_pos
    μW hW_pos hwit
  have htail_real : ∃ A₁ A₂ x₀, 0 < A₁ ∧ 0 < A₂ ∧ 0 < x₀ ∧
      ∀ x ≥ x₀, A₁ / x ^ s ≤ μW.real (Ioi x) ∧ μW.real (Ioi x) ≤ A₂ / x ^ s := by
    simpa only [ccdf_def] using htail
  obtain ⟨c₁, c₂, hc₁, hc₂, hdom_raw⟩ :=
    spatialMast_dom_cond_of_heavy_tail hμX hα0 hα_lt hs htail_real
  have hμc_eq := edgeCostMeasure_posSpatialMastFactor_eq μX hμX μW α
  have hdom : ∀ x > 0, c₁ * ccdf μ_c (c₂ * x) ≤ ccdf μW x := fun x hx ↦ by
    have h1 := hdom_raw x hx
    have hf : Measurable (fun q : (Pt × Pt) × ℝ ↦ spatialMastFactor α q.1.1 q.1.2 * q.2) :=
      ((measurable_spatialMastFactor α).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))).mul measurable_snd
    rw [ccdf_def, ccdf_def]
    dsimp [μ_c]
    rw [hμc_eq, edgeCostMeasure_def, measureReal_def, Measure.map_apply hf measurableSet_Ioi]
    exact h1
  have hμc_Iic : μ_c (Iic 0) = 0 := edgeCostMeasure_Iic_zero_eq_zero μX hW_pos hrp_meas hrp_pos
  have hμc_Iio : μ_c (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hμc_Iic
  have htail_mc : ∀ {A₂ x₀ : ℝ}, 0 < A₂ → 0 < x₀ → (∀ x ≥ x₀, ccdf μW x ≤ A₂ / x ^ s) →
      ∃ D_c > 0, ∃ x_c > 0, ∀ x ≥ x_c, ccdf μ_c x ≤ D_c / x ^ s := by
    intro A₂' x₀' hA₂' hx₀' hbd
    refine ⟨A₂' * c₂ ^ s / c₁, by positivity, c₂ * x₀', by positivity, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := (by positivity : 0 < c₂ * x₀').trans_le hx
    have hxc : x₀' ≤ x / c₂ := (le_div_iff₀ hc₂).mpr (by linarith)
    have h1 : ccdf μ_c (c₂ * (x / c₂)) ≤ c₁⁻¹ * ccdf μW (x / c₂) :=
      (le_inv_mul_iff₀ hc₁).mpr (hdom (x / c₂) (by positivity))
    rw [mul_div_cancel₀ x hc₂.ne'] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (hbd _ hxc) (inv_nonneg.mpr hc₁.le)).trans_eq ?_)
    rw [Real.div_rpow hx_pos.le hc₂.le]
    field_simp [hc₁.ne', hc₂.ne', (Real.rpow_pos_of_pos hx_pos s).ne']
  have hc_int1 : Integrable id μ_c := by
    rcases htail with ⟨_, A₂, x₀', _, hA₂, hx₀', hbd⟩
    obtain ⟨D_c, hDc, x_c, hxc, hmc⟩ := htail_mc hA₂ hx₀' fun x hx ↦ (hbd x hx).2
    exact (integrable_rpow_of_ccdf_le_rpow μ_c hμc_Iio zero_lt_one hs
      ⟨D_c, hDc, x_c, hxc, hmc⟩).congr (ae_of_all _ fun x ↦ Real.rpow_one x)
  have hint_mast : ∀ n : ℕ, 2 ≤ n → Integrable (mastCost r) (P n) := fun n hn2 ↦ by
    have hpE : ∀ _ : Edge n, p n ∈ Icc (0 : ℝ) 1 :=
      fun _ ↦ Ioo_subset_Icc_self (rpow_prob_mem_Ioo hβ0 hn2)
    have hint_rp := integrable_mastCost_of_id μX μW hW_pos hpE hrp_meas
      (fun x y ↦ (hrp_pos x y).le) hrp_symm hc_int1
    exact hint_rp.congr (ae_mastCost_posSpatialMastFactor_eq μX hμX μW hpE α)
  let B_mom1 : ℝ := max (∫ x, x ∂μ_c) 1
  have hBmom1_pos : 0 < B_mom1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw₀_pos : 0 < invCcdf μW 2 := invCcdf_pos μW hW_pos one_lt_two
  let K_W : ℝ := 1 + x₀ / invCcdf μW 2
  let K_up : ℝ := c₂ * K_W
  have hKup_pos : 0 < K_up := by dsimp [K_up, K_W]; positivity
  let y₀ : ℝ := c₂ * invCcdf μW 2
  have hy₀_pos : 0 < y₀ := mul_pos hc₂ hw₀_pos
  let C_tail : ℝ := (1 + C₀) / c₁
  have hCtail_pos : 0 < C_tail := by positivity
  obtain ⟨M_exp, hM_exp, γ_exp, hγ_exp, hexp_bd⟩ :=
    mastCost_expectation_le_of_tail (A₀ := 1 / 6) (B₀ := 2 * 1)
      (by norm_num) (by norm_num) hs hCtail_pos hy₀_pos hBmom1_pos
  let D₁ : ℝ := lam⁻¹ * γ₁ / 2
  let M_e : ℝ := γ_exp * K_up * γ₂
  refine ⟨lam, hlam_pos, D₁, by positivity, M_e, by positivity, C_tail, hCtail_pos,
    y₀, hy₀_pos, K_up, hKup_pos, γ₂, hγ₂, hc_int1, htail_mc, hint_mast, ?_⟩
  have hnp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hβ1)).comp tendsto_natCast_atTop_atTop).congr'
      (eventually_ge_atTop 1 |>.mono fun _ hn1 ↦ (rpow_prob_mul_eq hn1).symm)
  have hev_lam := eventually_log_div_rpow_le (sub_pos.mpr hβ1) hlam_pos
  have hev_Mexp := eventually_log_div_rpow_le (sub_pos.mpr hβ1) hM_exp
  filter_upwards [eventually_ge_atTop (max (Nat.ceil (2 * lam)) 4),
    hnp_lim.eventually_ge_atTop (max 3 z₀), hev_lam, hev_Mexp] with
    n hn hnp_ge hlog_lam hlog_Mexp
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp_Ioo : p n ∈ Ioo (0 : ℝ) 1 := rpow_prob_mem_Ioo hβ0 hn2
  have hp_Icc : ∀ _ : Edge n, p n ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp_Ioo
  have := isProbabilityMeasure_graphMeasure μX μW hp_Icc
  have hunif := uniformEdgeProb_const hn4 hp_Ioo
  have hdeg := lemma_deg_b_degCond hn2 hunif
  have hnp_eq : (n : ℝ) * p n = (n : ℝ) ^ (1 - β) := rpow_prob_mul_eq hn1
  have hp_lam : lam * Real.log n / n ≤ p n :=
    (div_le_iff₀ hn_pos).mpr ((hlog_lam.trans_eq hnp_eq.symm).trans_eq (mul_comm _ _))
  have hp_Mexp : M_exp * Real.log n / n ≤ p n :=
    (div_le_iff₀ hn_pos).mpr ((hlog_Mexp.trans_eq hnp_eq.symm).trans_eq (mul_comm _ _))
  have hnp_ge3 : 3 ≤ (n : ℝ) * p n := (le_max_left _ _).trans hnp_ge
  have hnp_gez₀ : z₀ ≤ (n : ℝ) * p n := (le_max_right _ _).trans hnp_ge
  have hinv_bds := hinv ((n : ℝ) * p n) hnp_gez₀
  have hlow_rp := hlow hn1 hunif hp_lam μX hrp_meas hrp_pos hrp_symm hr_int2 hδ_low
    (le_max_left _ _)
  have hae_eq := ae_mastCost_posSpatialMastFactor_eq μX hμX μW hp_Icc α
  have hcongr_low : (P n).real (eventConn ∅ ∩
      {ω | (2 * D₁) * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω}) ≥
      1 - lam / (n : ℝ) := by
    have hsub : eventConn (n := n) (S := Pt) ∅ ∩
          {ω | lam⁻¹ * (n : ℝ) * invCcdf μW ((n : ℝ) * p n) ≤ mastCost r_pos ω} ⊆
        eventConn (n := n) (S := Pt) ∅ ∩
          {ω | (2 * D₁) * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r_pos ω} := by
      rintro ω ⟨hc, hm⟩
      have h1 : (2 * D₁) * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) =
          lam⁻¹ * (n : ℝ) * (γ₁ * ((n : ℝ) * p n) ^ (1 / s)) := by dsimp [D₁]; ring
      exact ⟨hc, (h1.trans_le (mul_le_mul_of_nonneg_left hinv_bds.1 (by positivity))).trans hm⟩
    have hcongr_set : (P n).real (eventConn ∅ ∩
          {ω | (2 * D₁) * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r_pos ω}) =
        (P n).real (eventConn ∅ ∩
          {ω | (2 * D₁) * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω}) :=
      measureReal_congr (hae_eq.mono fun ω hω ↦ by dsimp [r, r_pos]; simp [hω])
    exact hcongr_set ▸ hlow_rp.trans (measureReal_mono hsub)
  have hexp_lo : D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ ∫ ω, mastCost r ω ∂(P n) := by
    have hlam_half : lam / (n : ℝ) ≤ 1 / 2 := by
      have : 2 * lam ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hn)
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    have hprob_half : 1 / 2 ≤ (P n).real
        {ω | (2 * D₁) * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω} := by
      have hmono := measureReal_mono
        (inter_subset_right : eventConn ∅ ∩
          {ω | (2 * D₁) * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω} ⊆ _)
        (μ := P n)
      linarith [hcongr_low]
    have hae_nn : 0 ≤ᵐ[P n] mastCost r :=
      (ae_edgeWeight_nonneg μX hW_pos hp_Icc).mono fun _ hW ↦
        mastCost_nonneg (spatialMastFactor_nn α) hW
    have hge := expectation_ge_half_of_prob_ge_half
      (measurable_mastCost (measurable_spatialMastFactor α)) (hint_mast n hn2) hae_nn
      (by positivity) hprob_half
    linarith
  obtain ⟨hy_ge, hdyad⟩ :=
    dyad_tail_of_scale_dom hC₀ hx₀ hc₁ hc₂ hnp_ge3 μW hW_pos μ_c hscale hdom
  let y_n : ℝ := K_up * invCcdf μW ((n : ℝ) * p n)
  have hy_ge' : y₀ ≤ y_n := by simpa [y_n, y₀, K_up, K_W, mul_assoc] using hy_ge
  have hdyad' : ∀ j : ℕ, ccdf μ_c ((2 : ℝ) ^ (j + 1) * y_n) ≤
      C_tail / (((2 : ℝ) ^ j) ^ s * ((n : ℝ) * p n)) := by
    simpa [y_n, K_up, K_W, C_tail, mul_assoc] using hdyad
  have hy_ub : y_n ≤ K_up * γ₂ * ((n : ℝ) * p n) ^ (1 / s) := by
    dsimp [y_n]
    exact (mul_le_mul_of_nonneg_left hinv_bds.2 hKup_pos.le).trans_eq (by ring)
  have hexp_up_rp := hexp_bd hn1 hp_Ioo hp_Mexp hdeg μX μW hW_pos hrp_meas hrp_pos hrp_symm
    hc_int1 (le_max_left _ _) hy_ge' hdyad'
  have hexp_up : ∫ ω, mastCost r ω ∂(P n) ≤ M_e * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) := by
    rw [← integral_congr_ae hae_eq]
    refine hexp_up_rp.trans ((mul_le_mul_of_nonneg_left hy_ub (by positivity)).trans_eq ?_)
    dsimp [M_e]
    ring
  exact ⟨hcongr_low, hexp_lo, hexp_up, hy_ge', hy_ub, hdyad'⟩

/-- Spatial MAST heavy-tailed two-sided asymptotic and expectation regime (`1 < s`): on `[0, 1]^2`
with bounded positive vertex density, heavy-tailed edge weights (`1 < s`,
`A₁ / x ^ s ≤ ccdf μW x ≤ A₂ / x ^ s` for large `x`), edge probability `p n = 1 / n ^ β`
(`0 < β < 1`), and `0 < α < 2 / (s + 1)`, there exist constants `D₁, D₂ > 0` such that
`randomGraph` is connected and
`D₁ * n * (n * p n) ^ (1 / s) ≤ mastCost ≤ D₂ * n * (n * p n) ^ (1 / s)` with probability tending
to `1`, and `D₁ * n * (n * p n) ^ (1 / s) ≤ E[mastCost] ≤ D₂ * n * (n * p n) ^ (1 / s)`
eventually. -/
theorem cor_example_two_a_expectation
    {μX : Measure Pt} [IsProbabilityMeasure μX] {f : Pt → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hW_pos : μW (Set.Iic 0) = 0)
    {α β s : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 1 < s)
    (hα_lt : α < 2 / (s + 1))
    (htail : ∃ A₁ A₂ x₀, 0 < A₁ ∧ 0 < A₂ ∧ 0 < x₀ ∧
      ∀ x ≥ x₀, A₁ / x ^ s ≤ ccdf μW x ∧ ccdf μW x ≤ A₂ / x ^ s) :
    let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ β
    let P : ∀ n, Measure (GraphConfig n Pt) := fun n ↦ graphMeasure μX μW (fun _ : Edge n ↦ p n)
    let r := spatialMastFactor α
    ∃ D₁ > 0, ∃ D₂ > 0,
      Filter.Tendsto (fun n : ℕ ↦ (P n).real (eventConn ∅ ∩
        {ω | D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω ∧
          mastCost r ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s)}))
        Filter.atTop (nhds 1) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ ∫ ω, mastCost r ω ∂(P n) ∧
          ∫ ω, mastCost r ω ∂(P n) ≤ D₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s)) := by
  intro p P r
  obtain ⟨lam, hlam_pos, D₁, hD₁, M_e, hMe, _, _, _, _, _, _, _, _, _, _, _, hcore⟩ :=
    cor_example_two_a_core hμX hW_pos hα0 hβ0 hβ1 hs hα_lt htail
  rcases htail with ⟨_, A₂, x₀, _, hA₂, hx₀, hbd⟩
  obtain ⟨D₂_up, hD₂_up, C_err, hCerr, N₀, hwhp_up⟩ :=
    spatialMast_whp_upper_of_heavy_tail hμX hW_pos hα0 hs hα_lt
      ⟨A₂, x₀, hA₂, hx₀, fun x hx ↦ (hbd x hx).2⟩
  let D₂ : ℝ := max M_e D₂_up
  refine ⟨D₁, hD₁, D₂, lt_of_lt_of_le hMe (le_max_left _ _), ?_, hcore.mono fun n hn ↦
    ⟨hn.2.1, hn.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Nat.cast_nonneg n)) (by positivity))⟩⟩
  have hprob_ev := eventually_isProbabilityMeasure_rpow_graphMeasure μX μW hβ0
  let err : ℕ → ℝ := fun n ↦
    lam / (n : ℝ) + C_err * ((n : ℝ) ^ (1 - s) + (Nat.log 2 n + 1 : ℝ) / (n : ℝ))
  have hm_r (n : ℕ) := measurable_mastCost (measurable_spatialMastFactor α) (n := n)
  have hlo : ∀ᶠ n : ℕ in atTop, 1 - err n ≤ (P n).real (eventConn ∅ ∩
      {ω | D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω ∧
        mastCost r ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s)}) := by
    filter_upwards [eventually_ge_atTop (max N₀ 2), hprob_ev, hcore] with n hn _ hcn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := by omega
    have hp_Ioo : p n ∈ Ioo (0 : ℝ) 1 := rpow_prob_mem_Ioo hβ0 hn2
    have hnp1 : 1 ≤ (n : ℝ) * p n := (rpow_prob_mul_eq hn1).symm ▸
      Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (sub_pos.mpr hβ1).le
    let E₁ : Set (GraphConfig n Pt) :=
      eventConn ∅ ∩ {ω | D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω}
    let E₂ : Set (GraphConfig n Pt) :=
      {ω | mastCost r ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s)}
    have hE₁ : 1 - lam / (n : ℝ) ≤ (P n).real E₁ := hcn.1.trans (measureReal_mono fun ω ⟨hc, hm⟩ ↦
      ⟨hc, (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : D₁ ≤ 2 * D₁)
        (Nat.cast_nonneg n)) (by positivity)).trans hm⟩)
    have hE₂ : 1 - C_err * ((n : ℝ) ^ (1 - s) + (Nat.log 2 n + 1 : ℝ) / (n : ℝ)) ≤
        (P n).real E₂ := (hwhp_up ((le_max_left _ _).trans hn) hp_Ioo hnp1).trans
      (measureReal_mono fun ω hω ↦ hω.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right M_e D₂_up) (Nat.cast_nonneg n)) (by positivity)))
    have hE₂_m : MeasurableSet E₂ := measurableSet_le (hm_r n) measurable_const
    have hE₂c : (P n).real E₂ᶜ ≤
        C_err * ((n : ℝ) ^ (1 - s) + (Nat.log 2 n + 1 : ℝ) / (n : ℝ)) := by
      have hc := measureReal_add_measureReal_compl hE₂_m (μ := P n)
      rw [probReal_univ] at hc; linarith
    have heq : eventConn (n := n) (S := Pt) ∅ ∩
        {ω | D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω ∧
          mastCost r ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s)} = E₁ ∩ E₂ := by
      ext ω; simp only [E₁, E₂, mem_inter_iff, mem_ofPred_eq]; tauto
    exact heq ▸ measureReal_inter_ge_of_compl_le
      ((measurableSet_eventConn ∅).inter (measurableSet_le measurable_const (hm_r n)))
      hE₂_m hE₁ hE₂c
  have hlog_div : Tendsto (fun n : ℕ ↦ (Nat.log 2 n + 1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hl : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.rpow_one] using
        ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ (Real.log 2)⁻¹ * (Real.log n / n) + 1 / (n : ℝ))
        atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using (hl.const_mul (Real.log 2)⁻¹).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hbd : ∀ᶠ n : ℕ in atTop,
        (Nat.log 2 n + 1 : ℝ) / n ≤ (Real.log 2)⁻¹ * (Real.log n / n) + 1 / (n : ℝ) :=
      (eventually_ge_atTop 2).mono fun n hn2 ↦ by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h1 := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at h1
        have hlog2 : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 :=
          (le_div_iff₀ (Real.log_pos one_lt_two)).mpr h1
        have h_rhs : (Real.log n / Real.log 2 + 1) / n =
            (Real.log 2)⁻¹ * (Real.log n / n) + 1 / (n : ℝ) := by ring
        exact (div_le_div_of_nonneg_right (add_le_add hlog2 le_rfl) hn_pos.le).trans_eq h_rhs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ by positivity) hbd
  have herr : Tendsto err atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := lam)).div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - s)) atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
    simpa [err] using h1.add ((h2.add hlog_div).const_mul C_err)
  exact tendsto_prob_ge_one_sub_to_one hprob_ev hlo herr

/-- Spatial MAST heavy-tailed two-sided asymptotic regime (`2 < s`): on `[0, 1]^2` with bounded
positive vertex density, heavy-tailed edge weights (`2 < s`,
`A₁ / x ^ s ≤ ccdf μW x ≤ A₂ / x ^ s` for large `x`), edge probability `p n = 1 / n ^ β`
(`0 < β < 1`), and `0 < α < 2 / (s + 1)`, there exist constants `D₁, D₂ > 0` such that
`randomGraph` is connected and
`D₁ * n * (n * p n) ^ (1 / s) ≤ mastCost ≤ D₂ * n * (n * p n) ^ (1 / s)` with probability tending
to `1`, the expectation satisfies
`D₁ * n * (n * p n) ^ (1 / s) ≤ E[mastCost] ≤ D₂ * n * (n * p n) ^ (1 / s)` eventually,
`mastCost ∈ L^2` eventually, and `mastCost / E[mastCost] → 1` in `L^2` as `n → ∞`. -/
theorem cor_example_two_a
    {μX : Measure Pt} [IsProbabilityMeasure μX] {f : Pt → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hW_pos : μW (Set.Iic 0) = 0)
    {α β s : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 2 < s)
    (hα_lt : α < 2 / (s + 1))
    (htail : ∃ A₁ A₂ x₀, 0 < A₁ ∧ 0 < A₂ ∧ 0 < x₀ ∧
      ∀ x ≥ x₀, A₁ / x ^ s ≤ ccdf μW x ∧ ccdf μW x ≤ A₂ / x ^ s) :
    let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ β
    let P : ∀ n, Measure (GraphConfig n Pt) := fun n ↦ graphMeasure μX μW (fun _ : Edge n ↦ p n)
    let r := spatialMastFactor α
    ∃ D₁ > 0, ∃ D₂ > 0,
      Filter.Tendsto (fun n : ℕ ↦ (P n).real (eventConn ∅ ∩
        {ω | D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω ∧
          mastCost r ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s)}))
        Filter.atTop (nhds 1) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ ∫ ω, mastCost r ω ∂(P n) ∧
          ∫ ω, mastCost r ω ∂(P n) ≤ D₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s)) ∧
      (∀ᶠ n : ℕ in Filter.atTop, MemLp (mastCost r) 2 (P n)) ∧
      Filter.Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
        mastCost r ω / (∫ ω', mastCost r ω' ∂(P n)) - 1) 2 (P n))
        Filter.atTop (nhds 0) := by
  intro p P r
  let r_pos := posSpatialMastFactor α
  let μ_c := edgeCostMeasure μX μW r_pos
  have hrp_meas := measurable_posSpatialMastFactor α
  have hrp_pos := posSpatialMastFactor_pos α
  have hrp_symm := posSpatialMastFactor_symm α
  have := isProbabilityMeasure_edgeCostMeasure μX μW hrp_meas
  have hμc_Iio : μ_c (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self
      (edgeCostMeasure_Iic_zero_eq_zero μX hW_pos hrp_meas hrp_pos)
  obtain ⟨lam, hlam_pos, D₁, hD₁, M_e, hMe, C_tail, hCtail, y₀, hy₀, K_up, hKup, γ₂, hγ₂,
      _, htail_mc, _, hcore⟩ :=
    cor_example_two_a_core hμX hW_pos hα0 hβ0 hβ1 (by linarith) hα_lt htail
  have hc_int2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_c := by
    rcases htail with ⟨_, A₂, x₀, _, hA₂, hx₀, hbd⟩
    obtain ⟨D_c, hDc, x_c, hxc, hmc⟩ := htail_mc hA₂ hx₀ fun x hx ↦ (hbd x hx).2
    exact (integrable_rpow_of_ccdf_le_rpow μ_c hμc_Iio zero_lt_two hs
      ⟨D_c, hDc, x_c, hxc, hmc⟩).congr (ae_of_all _ fun x ↦ Real.rpow_two x)
  let B_mom2 : ℝ := max (∫ x, x ^ 2 ∂μ_c) 1
  have hBmom2_pos : 0 < B_mom2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨M_var, hM_var, γ_var, hγ_var, hvar_bd⟩ :=
    mastCost_variance_le_of_tail (a₀ := 1 / 6) (b₀ := 1) (γ₀ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hCtail hy₀ hBmom2_pos
  let D₂ : ℝ := 2 * M_e
  have hD₂ : 0 < D₂ := by positivity
  refine ⟨D₁, hD₁, D₂, hD₂, ?_⟩
  have hlp_ev := eventually_memLp_two_spatialMast μX hμX μW hW_pos hβ0 hc_int2
  let C_v : ℝ := γ_var * (K_up * γ₂) ^ 2
  have hCv_pos : 0 < C_v := by positivity
  have hev_Mvar := eventually_log_div_rpow_le (sub_pos.mpr hβ1) hM_var
  have hvar_and_probs : ∀ᶠ n : ℕ in atTop,
      (P n).real (eventConn ∅ ∩
        {ω | D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω ∧
          mastCost r ω ≤ D₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s)}) ≥
        1 - (lam / (n : ℝ) + (C_v / M_e ^ 2) * p n) ∧
      D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ ∫ ω, mastCost r ω ∂(P n) ∧
      ∫ ω, mastCost r ω ∂(P n) ≤ D₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ∧
      variance (mastCost r) (P n) / (∫ ω, mastCost r ω ∂(P n)) ^ 2 ≤
        (C_v / D₁ ^ 2) * p n := by
    filter_upwards [eventually_ge_atTop 4, hcore, hlp_ev, hev_Mvar] with
      n hn4 hc hlp_n hlog_Mvar
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp_Ioo : p n ∈ Ioo (0 : ℝ) 1 := rpow_prob_mem_Ioo hβ0 hn2
    have hp_Icc : ∀ _ : Edge n, p n ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp_Ioo
    have := isProbabilityMeasure_graphMeasure μX μW hp_Icc
    have hunif := uniformEdgeProb_const hn4 hp_Ioo
    have hnp_eq : (n : ℝ) * p n = (n : ℝ) ^ (1 - β) := rpow_prob_mul_eq hn1
    have hp_Mvar : M_var * Real.log n / n ≤ p n :=
      (div_le_iff₀ hn_pos).mpr ((hlog_Mvar.trans_eq hnp_eq.symm).trans_eq (mul_comm _ _))
    rcases hc with ⟨hlow_c, hexp_lo, hexp_me, hy_ge, hy_ub, hdyad⟩
    have hae_eq := ae_mastCost_posSpatialMastFactor_eq μX hμX μW hp_Icc α
    have hvar_rp := hvar_bd hn1 hunif hp_Mvar μX μW hW_pos hrp_meas hrp_pos hrp_symm hc_int2
      (le_max_left _ _) hy_ge hdyad
    have hvar_r : variance (mastCost r) (P n) ≤
        C_v * (n : ℝ) ^ 2 * p n * (((n : ℝ) * p n) ^ (1 / s)) ^ 2 := by
      rw [← variance_congr hae_eq]
      have hsq : (K_up * invCcdf μW ((n : ℝ) * p n)) ^ 2 ≤
          (K_up * γ₂ * ((n : ℝ) * p n) ^ (1 / s)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hKup.le (invCcdf_nonneg _ _)) hy_ub 2
      refine hvar_rp.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_)
      dsimp [C_v]
      ring
    let B_n : ℝ := (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s)
    have hBn_pos : 0 < B_n := mul_pos hn_pos (Real.rpow_pos_of_pos (mul_pos hn_pos hp_Ioo.1) _)
    have hexp_d2 : ∫ ω, mastCost r ω ∂(P n) ≤ D₂ * B_n :=
      hexp_me.trans (by dsimp [D₂, B_n]; linarith [mul_nonneg hMe.le hBn_pos.le])
    let E₁ : Set (GraphConfig n Pt) := eventConn ∅ ∩ {ω | D₁ * B_n ≤ mastCost r ω}
    let E₂ : Set (GraphConfig n Pt) := {ω | mastCost r ω ≤ D₂ * B_n}
    have hm_r := measurable_mastCost (measurable_spatialMastFactor α) (n := n)
    have hE₁_m : MeasurableSet E₁ := (measurableSet_eventConn ∅).inter
      (measurableSet_le measurable_const hm_r)
    have hE₂_m : MeasurableSet E₂ := measurableSet_le hm_r measurable_const
    have hE₁_prob : 1 - lam / (n : ℝ) ≤ (P n).real E₁ := by
      have hsub : eventConn (n := n) (S := Pt) ∅ ∩
          {ω | (2 * D₁) * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s) ≤ mastCost r ω} ⊆ E₁ := by
        rintro ω ⟨hc, hm⟩
        refine ⟨hc, (mul_le_mul_of_nonneg_right (by linarith : D₁ ≤ 2 * D₁) hBn_pos.le).trans ?_⟩
        dsimp only [B_n]; rwa [← mul_assoc]
      exact hlow_c.trans (measureReal_mono hsub)
    have hrp_ne : (((n : ℝ) * p n) ^ (1 / s)) ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos hn_pos hp_Ioo.1) _).ne'
    have hE₂_compl : (P n).real E₂ᶜ ≤ (C_v / M_e ^ 2) * p n := by
      have hsub : E₂ᶜ ⊆ {ω | M_e * B_n ≤ |mastCost r ω - ∫ ω', mastCost r ω' ∂(P n)|} :=
        fun ω hω ↦ by
          have hgt : D₂ * B_n < mastCost r ω := not_le.mp hω
          dsimp [D₂] at hgt
          have hme : ∫ ω', mastCost r ω' ∂(P n) ≤ M_e * B_n := by dsimp [B_n]; linarith [hexp_me]
          change M_e * B_n ≤ |mastCost r ω - ∫ ω', mastCost r ω' ∂(P n)|
          exact le_trans (by linarith) (le_abs_self _)
      have hcheb : (P n) E₂ᶜ ≤ ENNReal.ofReal (variance (mastCost r) (P n) / (M_e * B_n) ^ 2) :=
        (measure_mono hsub).trans (meas_ge_le_variance_div_sq hlp_n (mul_pos hMe hBn_pos))
      have hreal : (P n).real E₂ᶜ ≤ variance (mastCost r) (P n) / (M_e * B_n) ^ 2 := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
          (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
      refine hreal.trans ((div_le_div_of_nonneg_right hvar_r (sq_nonneg _)).trans_eq ?_)
      dsimp [B_n]; field_simp [hMe.ne', hn_pos.ne', hrp_ne]
    have hwhp_both : (P n).real (eventConn ∅ ∩
        {ω | D₁ * B_n ≤ mastCost r ω ∧ mastCost r ω ≤ D₂ * B_n}) ≥
        1 - (lam / (n : ℝ) + (C_v / M_e ^ 2) * p n) := by
      have heq : eventConn (n := n) (S := Pt) ∅ ∩
          {ω | D₁ * B_n ≤ mastCost r ω ∧ mastCost r ω ≤ D₂ * B_n} = E₁ ∩ E₂ := by
        ext ω; simp only [E₁, E₂, mem_inter_iff, mem_ofPred_eq]; tauto
      exact heq ▸ measureReal_inter_ge_of_compl_le hE₁_m hE₂_m hE₁_prob hE₂_compl
    have hvar_div : variance (mastCost r) (P n) / (∫ ω, mastCost r ω ∂(P n)) ^ 2 ≤
        (C_v / D₁ ^ 2) * p n := by
      have hm_sq : (D₁ * B_n) ^ 2 ≤ (∫ ω, mastCost r ω ∂(P n)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hD₁.le hBn_pos.le) (by dsimp [B_n]; linarith) 2
      refine (div_le_div₀ (by positivity) hvar_r (sq_pos_of_pos (mul_pos hD₁ hBn_pos))
        hm_sq).trans_eq ?_
      dsimp [B_n]; field_simp [hD₁.ne', hn_pos.ne', hrp_ne]
    dsimp only [B_n] at hwhp_both hexp_d2; simp_rw [← mul_assoc] at hwhp_both hexp_d2
    exact ⟨hwhp_both, hexp_lo, hexp_d2, hvar_div⟩
  have hprob_ev := eventually_isProbabilityMeasure_rpow_graphMeasure μX μW hβ0
  have hp_lim : Tendsto p atTop (nhds 0) := tendsto_rpow_prob_zero hβ0
  have herr_lim : Tendsto (fun n : ℕ ↦ lam / (n : ℝ) + (C_v / M_e ^ 2) * p n)
      atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := lam)).div_atTop tendsto_natCast_atTop_atTop).add
      (by simpa using hp_lim.const_mul (C_v / M_e ^ 2))
  have hmean_pos : ∀ᶠ n : ℕ in atTop, 0 < ∫ ω, mastCost r ω ∂(P n) := by
    filter_upwards [eventually_ge_atTop 2, hvar_and_probs] with n hn2 hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp_pos : 0 < p n := (rpow_prob_mem_Ioo hβ0 hn2).1
    exact (by positivity : 0 < D₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (1 / s)).trans_le hn.2.1
  have hvar_lim : Tendsto (fun n : ℕ ↦ variance (mastCost r) (P n) /
      (∫ ω, mastCost r ω ∂(P n)) ^ 2) atTop (nhds 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ (C_v / D₁ ^ 2) * p n) atTop (nhds 0) := by
      simpa using hp_lim.const_mul (C_v / D₁ ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (hvar_and_probs.mono fun _ hn ↦ hn.2.2.2)
  exact ⟨tendsto_prob_ge_one_sub_to_one hprob_ev (hvar_and_probs.mono fun _ hn ↦ hn.1) herr_lim,
    hvar_and_probs.mono fun _ hn ↦ ⟨hn.2.1, hn.2.2.1⟩, hlp_ev,
    tendsto_eLpNorm_div_mean_sub_one_of_var_div_sq hprob_ev hlp_ev hmean_pos hvar_lim⟩

/-- **Counterexample for the `1 < s ≤ 2` `L^2` failure in spatial MASTs**: for any `1 < s ≤ 2`
and `0 < α < 2 / (s + 1)`, there exists a probability measure `μW` supported on `(0, ∞)` with
exact heavy tail `ccdf μW x = 1 / x ^ s` for all `x ≥ 1` such that, for uniform vertex marks on
`unitSquare` and `p n = 1 / n ^ (1 / 2)`, `mastCost (spatialMastFactor α)` has infinite second
moment and does not belong to `L^2` for any `n ≥ 2`. -/
theorem cor_example_two_a_not_memLp_two {α s : ℝ}
    (hα0 : 0 < α) (hs1 : 1 < s) (hs2 : s ≤ 2) (hα_lt : α < 2 / (s + 1)) :
    ∃ μW : Measure ℝ, IsProbabilityMeasure μW ∧ μW (Set.Iic 0) = 0 ∧
      (∀ x ≥ 1, ccdf μW x = 1 / x ^ s) ∧
      let μX : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict unitSquare
      let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ (1 / 2 : ℝ)
      (∀ n : ℕ, 2 ≤ n →
        ∫⁻ ω, ENNReal.ofReal (mastCost (spatialMastFactor α) ω ^ 2)
          ∂(graphMeasure μX μW (fun _ : Edge n ↦ p n)) = ⊤ ∧
        ¬ MemLp (mastCost (spatialMastFactor α)) 2
          (graphMeasure μX μW (fun _ : Edge n ↦ p n))) ∧
      HasBoundedUnitSquareDensity μX (fun _ ↦ 1) 1 1 ∧
      Integrable (fun q ↦ (spatialMastFactor α q.1 q.2) ^ 2) (μX.prod μX) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have := isProbabilityMeasure_uniformUnit
  let g : ℝ → ℝ := fun u ↦ if 0 < u ∧ u < 1 then u ^ (-(1 / s)) else 1
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioo (measurable_id.pow_const (-(1 / s))) measurable_const
  let μW : Measure ℝ := μ₀.map g
  have hW_prob : IsProbabilityMeasure μW :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr isProbabilityMeasure_uniformUnit
  have hW_pos : μW (Set.Iic 0) = 0 := by
    have hempty : g ⁻¹' Set.Iic 0 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun u (hu : g u ≤ 0) ↦ ?_
      dsimp [g] at hu
      split_ifs at hu with h
      · exact not_le.mpr (Real.rpow_pos_of_pos h.1 _) hu
      · linarith
    rw [Measure.map_apply hg_meas measurableSet_Iic, hempty, measure_empty]
  have hW_ccdf : ∀ x ≥ 1, ccdf μW x = 1 / x ^ s := fun x hx1 ↦ by
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hxs_pos : 0 < x ^ (-s) := Real.rpow_pos_of_pos hx_pos (-s)
    have hxs_le1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have hpre : g ⁻¹' Set.Ioi x = Set.Ioo (0 : ℝ) (x ^ (-s)) := by
      ext u
      simp only [mem_preimage, mem_Ioi, mem_Ioo, g]
      constructor
      · intro hgt
        split_ifs at hgt with hu
        · refine ⟨hu.1, ?_⟩
          rw [Real.rpow_neg hu.1.le] at hgt
          have h1 : u ^ (1 / s) < x⁻¹ :=
            (lt_inv_comm₀ hx_pos (Real.rpow_pos_of_pos hu.1 _)).mp hgt
          have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hu.1.le _) h1 hs0
          rwa [← Real.rpow_mul hu.1.le, one_div_mul_cancel hs0.ne', Real.rpow_one,
            Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le] at h2
        · linarith
      · intro ⟨hu0, hux⟩
        have hu1 : u < 1 := hux.trans_le hxs_le1
        simp only [hu0, hu1, and_self, ↓reduceIte, Real.rpow_neg hu0.le]
        have h1 := Real.rpow_lt_rpow hu0.le hux (by positivity : 0 < 1 / s)
        rw [← Real.rpow_mul hx_pos.le, neg_mul, mul_one_div_cancel hs0.ne',
          Real.rpow_neg_one] at h1
        exact (lt_inv_comm₀ (Real.rpow_pos_of_pos hu0 _) hx_pos).mp h1
    rw [ccdf_def, measureReal_def, Measure.map_apply hg_meas measurableSet_Ioi, hpre]
    dsimp [μ₀]
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hxs_le1)),
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hxs_pos.le, Real.rpow_neg hx_pos.le,
      one_div]
  have hW_sq_top : ∫⁻ w, ENNReal.ofReal (w ^ 2) ∂μW = ⊤ := by
    by_contra hne
    have hlt : ∫⁻ w, ENNReal.ofReal (w ^ (2 : ℝ)) ∂μW < ⊤ := by
      simpa only [Real.rpow_two] using lt_top_iff_ne_top.mpr hne
    have hW_Iio : μW (Set.Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hW_pos
    rw [lintegral_rpow_eq_lintegral_ccdf μW hW_Iio zero_lt_two] at hlt
    have htail_lt : ∫⁻ t in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) * μW (Set.Ioi t) < ⊤ := by
      have hsub := lintegral_mono_set (μ := volume)
        (f := fun t ↦ ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) * μW (Set.Ioi t))
        (Ioi_subset_Ioi zero_le_one)
      have h0_lt : ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) * μW (Set.Ioi t) < ⊤ :=
        (ENNReal.mul_lt_top_iff.mp hlt).elim And.right fun h ↦
          h.elim (by simp) (· ▸ ENNReal.zero_lt_top)
      exact hsub.trans_lt h0_lt
    have hint_on : IntegrableOn (fun t : ℝ ↦ t ^ (1 - s)) (Set.Ioi 1) := by
      refine ⟨(measurable_id.pow_const (1 - s)).aestronglyMeasurable.restrict, ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioi
        (ae_of_all _ fun t (ht : 1 < t) ↦ ?_)) htail_lt
      have ht1 : (1 : ℝ) ≤ t := ht.le
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        ← ENNReal.ofReal_toReal (measure_ne_top μW (Set.Ioi t)), ← measureReal_def,
        ← ccdf_def, hW_ccdf t ht1, one_div, ← Real.rpow_neg ht_pos.le,
        ← ENNReal.ofReal_mul ht_pos.le, ← Real.rpow_one_add' ht_pos.le (by linarith),
        show (1 : ℝ) + -s = 1 - s by ring]
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (by linarith) hint_on
  let μX : Measure Pt := volume.restrict unitSquare
  let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ (1 / 2 : ℝ)
  have hα1 : α < 1 := hα_lt.trans ((div_lt_one (by linarith)).mpr (by linarith))
  refine ⟨μW, hW_prob, hW_pos, hW_ccdf, ?_, hasBoundedUnitSquareDensity_uniform,
    integrable_sq_spatialMastFactor hasBoundedUnitSquareDensity_uniform hα0 hα1⟩
  intro n hn2
  have hp_Ioo : p n ∈ Ioo (0 : ℝ) 1 := rpow_prob_mem_Ioo (by norm_num) hn2
  have hp_Icc : ∀ _ : Edge n, p n ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp_Ioo
  let P := graphMeasure μX μW (fun _ : Edge n ↦ p n)
  have := isProbabilityMeasure_graphMeasure μX μW hp_Icc
  have := isProbabilityMeasure_bernoulliBoolMeasure (Ioo_subset_Icc_self hp_Ioo)
  let πB : Measure (Edge n → Bool) := Measure.pi fun _ : Edge n ↦ bernoulliBoolMeasure (p n)
  let πX : Measure (Fin n → Pt) := Measure.pi fun _ : Fin n ↦ μX
  let πW : Measure (Edge n → ℝ) := Measure.pi fun _ : Edge n ↦ μW
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have h01 : v₀ ≠ v₁ := Fin.ne_of_val_ne (by norm_num)
  let e₀ : Edge n := mkEdge v₀ v₁ h01
  let c₀ : ℝ := Real.sqrt 2 ^ (-α)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by norm_num)) (-α)
  let S_B : Set (Edge n → Bool) := {s | ∀ e : Edge n, s e = true}
  let S_X : Set (Fin n → Pt) :=
    (⋂ v : Fin n, (fun x : Fin n → Pt ↦ x v) ⁻¹' unitSquare) ∩
      ((fun x : Fin n → Pt ↦ (x v₀, x v₁)) ⁻¹' {q : Pt × Pt | 0 < dist q.1 q.2})
  have hSB_meas : MeasurableSet S_B := MeasurableSet.of_discrete
  have hSX_meas : MeasurableSet S_X :=
    (MeasurableSet.iInter fun v ↦ unitSquare_measurableSet.preimage
      (measurable_pi_apply v)).inter
      ((measurableSet_lt measurable_const continuous_dist.measurable).preimage
        ((measurable_pi_apply v₀).prodMk (measurable_pi_apply v₁)))
  have hπB_pos : πB S_B ≠ 0 := by
    have hbox : S_B = Set.univ.pi fun _ : Edge n ↦ {true} := by ext s; simp [S_B]
    rw [hbox, Measure.pi_pi]
    simp only [bernoulliBoolMeasure_singleton_true, Finset.prod_const, Finset.card_univ, card_edge]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hp_Ioo.1).ne'
  have hπX_one : πX S_X = 1 := by
    have h1 : ∀ v : Fin n, πX ((fun x : Fin n → Pt ↦ x v) ⁻¹' unitSquareᶜ) = 0 := fun v ↦ by
      rw [← Measure.map_apply (measurable_pi_apply v) unitSquare_measurableSet.compl,
        (measurePreserving_eval (fun _ : Fin n ↦ μX) v).map_eq]
      exact measure_compl_unitSquare_eq_zero hasBoundedUnitSquareDensity_uniform
    have h2 : πX ((fun x : Fin n → Pt ↦ (x v₀, x v₁)) ⁻¹'
        {q : Pt × Pt | ¬ 0 < dist q.1 q.2}) = 0 := by
      rw [← Measure.map_apply ((measurable_pi_apply v₀).prodMk (measurable_pi_apply v₁))
          (measurableSet_lt measurable_const continuous_dist.measurable).compl,
        (TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μX) h01).map_eq]
      exact ae_iff.mp (ae_dist_pos hasBoundedUnitSquareDensity_uniform)
    have hcompl_zero : πX S_Xᶜ = 0 := by
      dsimp [S_X]
      rw [compl_inter, compl_iInter]
      exact measure_union_null (measure_iUnion_null h1) h2
    rw [← prob_compl_eq_zero_iff hSX_meas]
    exact hcompl_zero
  have hπW_top : ∫⁻ w, ENNReal.ofReal ((c₀ * w e₀) ^ 2) ∂πW = ⊤ := by
    have hm_e : Measurable (fun w₀ : ℝ ↦ ENNReal.ofReal ((c₀ * w₀) ^ 2)) :=
      ((continuous_const.mul continuous_id).pow 2).measurable.ennreal_ofReal
    rw [(measurePreserving_eval (fun _ : Edge n ↦ μW) e₀).lintegral_comp hm_e]
    have hmul : (fun w₀ : ℝ ↦ ENNReal.ofReal ((c₀ * w₀) ^ 2)) =
        fun w₀ : ℝ ↦ ENNReal.ofReal (c₀ ^ 2) * ENNReal.ofReal (w₀ ^ 2) := by
      ext w₀; rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg c₀)]
    rw [hmul, lintegral_const_mul _ ((continuous_pow 2).measurable.ennreal_ofReal), hW_sq_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc₀_pos)).ne']
  have hl_top : ∫⁻ ω, ENNReal.ofReal (mastCost (spatialMastFactor α) ω ^ 2) ∂P = ⊤ := by
    have hmp := (measurePreserving_splitConfig (S := Pt) μX μW hp_Icc).symm
    have hm_f : Measurable (fun ω : GraphConfig n Pt ↦
        ENNReal.ofReal (mastCost (spatialMastFactor α) ω ^ 2)) :=
      ((measurable_mastCost (measurable_spatialMastFactor α)).pow_const 2).ennreal_ofReal
    rw [← hmp.lintegral_comp hm_f]
    have hae_w : ∀ᵐ z ∂(πB.prod (πX.prod πW)), ∀ e : Edge n, 0 ≤ z.2.2 e := by
      have hae_πW : ∀ᵐ w ∂πW, ∀ e : Edge n, 0 ≤ w e := by
        rw [eventually_all]
        intro e
        have h0 : πW ((fun w : Edge n → ℝ ↦ w e) ⁻¹' Set.Iic 0) = 0 := by
          rwa [← Measure.map_apply (measurable_pi_apply e) measurableSet_Iic,
            (measurePreserving_eval (fun _ : Edge n ↦ μW) e).map_eq]
        exact ae_iff.mpr (measure_mono_null (fun _ hw ↦ (not_le.mp hw).le) h0)
      exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hae_πW)
    let g_low : (Edge n → Bool) × ((Fin n → Pt) × (Edge n → ℝ)) → ℝ≥0∞ := fun z ↦
      S_B.indicator (fun _ ↦ 1) z.1 *
        (S_X.indicator (fun _ ↦ 1) z.2.1 * ENNReal.ofReal ((c₀ * z.2.2 e₀) ^ 2))
    have hae_le : g_low ≤ᵐ[πB.prod (πX.prod πW)] fun z ↦
        ENNReal.ofReal (mastCost (spatialMastFactor α) ((splitConfig n Pt).symm z) ^ 2) := by
      filter_upwards [hae_w] with z hw
      rcases z with ⟨s, x, w⟩
      by_cases hs : s ∈ S_B
      · by_cases hx : x ∈ S_X
        · simp only [g_low, Set.indicator_of_mem hs, Set.indicator_of_mem hx, one_mul]
          let ω := (splitConfig n Pt).symm (s, (x, w))
          have hst : edgeState ω = s := rfl
          have hmk : vertexMark ω = x := rfl
          have hwt : edgeWeight ω = w := rfl
          have htop : randomGraph ω = ⊤ := by
            ext u v; simp only [randomGraph_adj, ne_eq, top_adj]
            exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by rw [hst]; exact hs _⟩⟩
          have hconn : (randomGraph ω).Connected := by
            rw [htop]
            exact (connected_iff_exists_forall_reachable ⊤).mpr ⟨v₀, fun u ↦ by
              by_cases hu : u = v₀
              · subst hu; exact Reachable.refl _
              · exact ((SimpleGraph.top_adj _ _).mpr (Ne.symm hu)).reachable⟩
          have hM : IsMatching (randomGraph ω) {s(v₀, v₁)} := by
            rw [isMatching_def]
            refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
            · rw [Finset.mem_singleton] at he; subst he; rw [htop]
              exact (SimpleGraph.top_adj _ _).mpr h01
            · simp only [Finset.coe_singleton, mem_singleton_iff] at he₁ he₂
              exact absurd (he₁.trans he₂.symm) hne
          have hmast_ge := sum_le_maxSpanningTreeCost_of_isMatching hconn hM
            (edgeCostFn_nonneg (spatialMastFactor_nn α) fun e ↦ by rw [hwt]; exact hw e)
          rw [Finset.sum_singleton, ← mastCost_def,
            edgeCostFn_mk (spatialMastFactor_symm α) ω h01, hmk, hwt] at hmast_ge
          have hc₀_le : c₀ ≤ spatialMastFactor α (x v₀) (x v₁) := by
            have hdist_le : dist (x v₀) (x v₁) ≤ Real.sqrt 2 :=
              dist_le_sqrt_two_of_mem_unitSquare ((mem_iInter.mp hx.1) v₀) ((mem_iInter.mp hx.1) v₁)
            rw [spatialMastFactor_def]
            exact Real.rpow_le_rpow_of_nonpos hx.2 hdist_le (by linarith)
          have hcost_ge : c₀ * w e₀ ≤ mastCost (spatialMastFactor α) ω :=
            (mul_le_mul_of_nonneg_right hc₀_le (hw e₀)).trans hmast_ge
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (mul_nonneg hc₀_pos.le (hw e₀)) hcost_ge 2)
        · simp [g_low, hx]
      · simp [g_low, hs]
    have hm_w' : Measurable (fun w : Edge n → ℝ ↦ ENNReal.ofReal ((c₀ * w e₀) ^ 2)) :=
      ((measurable_const.mul (measurable_pi_apply e₀)).pow_const 2).ennreal_ofReal
    have hm_xw : Measurable (fun xw : (Fin n → Pt) × (Edge n → ℝ) ↦
        S_X.indicator (fun _ ↦ (1 : ℝ≥0∞)) xw.1 * ENNReal.ofReal ((c₀ * xw.2 e₀) ^ 2)) :=
      ((measurable_const.indicator hSX_meas).comp measurable_fst).mul (hm_w'.comp measurable_snd)
    have hm_g : Measurable g_low :=
      ((measurable_const.indicator hSB_meas).comp measurable_fst).mul (hm_xw.comp measurable_snd)
    have hprod_eval : ∫⁻ z, g_low z ∂(πB.prod (πX.prod πW)) = ⊤ := by
      rw [lintegral_prod _ hm_g.aemeasurable]
      have hinner : ∀ s : Edge n → Bool,
          (∫⁻ xw, g_low (s, xw) ∂(πX.prod πW)) = S_B.indicator (fun _ ↦ 1) s * ⊤ := fun s ↦ by
        dsimp [g_low]
        rw [lintegral_const_mul _ hm_xw, lintegral_prod _ hm_xw.aemeasurable]
        have hinner2 : ∀ x : Fin n → Pt,
            (∫⁻ w, S_X.indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
              ENNReal.ofReal ((c₀ * w e₀) ^ 2) ∂πW) =
            S_X.indicator (fun _ ↦ 1) x * ⊤ := fun x ↦ by
          rw [lintegral_const_mul _ hm_w', hπW_top]
        simp_rw [hinner2, lintegral_mul_const _ (measurable_const.indicator hSX_meas),
          lintegral_indicator hSX_meas, setLIntegral_const, one_mul, hπX_one, one_mul]
      simp_rw [hinner, lintegral_mul_const _ (measurable_const.indicator hSB_meas),
        lintegral_indicator hSB_meas, setLIntegral_const, one_mul, ENNReal.mul_top hπB_pos]
    exact eq_top_iff.mpr (hprod_eval.symm.trans_le (lintegral_mono_ae hae_le))
  refine ⟨hl_top, fun hlp ↦ ?_⟩
  have hlt : ∫⁻ ω, ENNReal.ofReal (mastCost (spatialMastFactor α) ω ^ 2) ∂P < ⊤ := by
    have heq : (fun ω : GraphConfig n Pt ↦ ENNReal.ofReal (mastCost (spatialMastFactor α) ω ^ 2)) =
        fun ω : GraphConfig n Pt ↦ ‖mastCost (spatialMastFactor α) ω ^ 2‖ₑ := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    exact heq ▸ hlp.integrable_sq.2
  exact lt_irrefl ⊤ (hl_top ▸ hlt)

/-! ### 3. Corollary 2(b): Geometry-Dominated Regime (`cor_example_two_b` / `_exp`) -/

private lemma spatialMast_cor_two_b_of_moments
    {μX : Measure Pt} [IsProbabilityMeasure μX] {f : Pt → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    {α β s' : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs' : 2 / α + 1 ≤ s') (hW_mom : Integrable (fun w : ℝ ↦ w ^ s') μW)
    (hW_sq : Integrable (fun w : ℝ ↦ w ^ 2) μW) (hW_mean_pos : 0 < (∫ w, w ∂μW) ^ 2) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      Tendsto (fun n : ℕ ↦ (graphMeasure μX μW (fun _ : Edge n ↦ 1 / (n : ℝ) ^ β)).real
          (eventConn ∅ ∩
            {ω | C₁ * (n : ℝ) * ((n : ℝ) * (1 / (n : ℝ) ^ β)) ^ (α / 2) ≤
                mastCost (spatialMastFactor α) ω ∧
              mastCost (spatialMastFactor α) ω ≤ C₂ * (n : ℝ) * spatialMastNu α n *
                ((n : ℝ) * (1 / (n : ℝ) ^ β)) ^ (α / 2)}))
        atTop (nhds 1) ∧
      (∀ᶠ n : ℕ in atTop,
        C₁ * (n : ℝ) * ((n : ℝ) * (1 / (n : ℝ) ^ β)) ^ (α / 2) ≤
            ∫ ω, mastCost (spatialMastFactor α) ω
              ∂(graphMeasure μX μW (fun _ : Edge n ↦ 1 / (n : ℝ) ^ β)) ∧
          ∫ ω, mastCost (spatialMastFactor α) ω
              ∂(graphMeasure μX μW (fun _ : Edge n ↦ 1 / (n : ℝ) ^ β)) ≤
            C₂ * (n : ℝ) * ((n : ℝ) * (1 / (n : ℝ) ^ β)) ^ (α / 2)) ∧
      (α < 2 / 3 →
        (∀ᶠ n : ℕ in atTop, MemLp (mastCost (spatialMastFactor α)) 2
          (graphMeasure μX μW (fun _ : Edge n ↦ 1 / (n : ℝ) ^ β))) ∧
        Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
          mastCost (spatialMastFactor α) ω /
            (∫ ω', mastCost (spatialMastFactor α) ω'
              ∂(graphMeasure μX μW (fun _ : Edge n ↦ 1 / (n : ℝ) ^ β))) - 1)
          2 (graphMeasure μX μW (fun _ : Edge n ↦ 1 / (n : ℝ) ^ β))) atTop (nhds 0)) := by
  let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ β
  let P : ∀ n, Measure (GraphConfig n Pt) := fun n ↦ graphMeasure μX μW (fun _ : Edge n ↦ p n)
  let r := spatialMastFactor α
  let δ₁ : ℝ := max (∫ w, w ^ 2 ∂μW) 1
  have hδ₁_pos : 0 < δ₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨⟨M, hM_pos, θ, hθ_pos, N₀, hlow⟩, hup_fn, _⟩ :=
    thm_spat_mast μX hμX μW hW_pos hα0.le hW_mean_pos hδ₁_pos hW_sq le_rfl (le_max_left _ _)
  obtain ⟨γ, hγ_pos, γ₀, hγ₀_pos, N₁, hup⟩ := hup_fn hα0 hα1 hs' hW_mom
  let C₁ : ℝ := θ / 2
  have hC₁ : 0 < C₁ := half_pos hθ_pos
  let C₂ : ℝ := γ
  refine ⟨C₁, hC₁, C₂, hγ_pos, ?_⟩
  have hrp_int2 : Integrable (fun x : ℝ ↦ x ^ 2)
      (edgeCostMeasure μX μW (posSpatialMastFactor α)) := by
    rw [edgeCostMeasure_posSpatialMastFactor_eq μX hμX μW α, edgeCostMeasure_def]
    have hf : Measurable (fun q : (Pt × Pt) × ℝ ↦ spatialMastFactor α q.1.1 q.1.2 * q.2) :=
      ((measurable_spatialMastFactor α).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))).mul measurable_snd
    rw [integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable hf.aemeasurable]
    have hfn : (fun x : ℝ ↦ x ^ 2) ∘
        (fun q : (Pt × Pt) × ℝ ↦ spatialMastFactor α q.1.1 q.1.2 * q.2) =
        fun q : (Pt × Pt) × ℝ ↦ (spatialMastFactor α q.1.1 q.1.2) ^ 2 * q.2 ^ 2 := by
      ext q; simp [mul_pow]
    rw [hfn]
    exact (integrable_sq_spatialMastFactor hμX hα0 hα1).mul_prod hW_sq
  have hlp_ev := eventually_memLp_two_spatialMast μX hμX μW hW_pos hβ0 hrp_int2
  have hprob_ev := eventually_isProbabilityMeasure_rpow_graphMeasure μX μW hβ0
  have hp_lim : Tendsto p atTop (nhds 0) := tendsto_rpow_prob_zero hβ0
  have hlog_lim : Tendsto (fun n : ℕ ↦ γ / Real.log n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hexp_np_lim : Tendsto (fun n : ℕ ↦ Real.exp (-θ * (n : ℝ) * p n)) atTop (nhds 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(θ * (n : ℝ) ^ (1 - β)))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (((tendsto_rpow_atTop (sub_pos.mpr hβ1)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          hθ_pos))
    refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
    dsimp only; rw [← neg_mul, mul_assoc, rpow_prob_mul_eq hn1]
  have hexp_n_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-θ / p n)) atTop (nhds 0) := by
    refine (tendsto_nat_mul_exp_neg_rpow hθ_pos hβ0).congr fun n ↦ ?_
    dsimp [p]; rw [div_div_eq_mul_div, div_one]
  have herr_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-θ * (n : ℝ) * p n) + (n : ℝ) * Real.exp (-θ / p n) +
        (γ / Real.log n + γ * p n)) atTop (nhds 0) := by
    simpa using (hexp_np_lim.add hexp_n_lim).add
      (hlog_lim.add (by simpa using hp_lim.const_mul γ))
  have hcore : ∀ᶠ n : ℕ in atTop,
      (P n).real (eventConn ∅ ∩
        {ω | C₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2) ≤ mastCost r ω ∧
          mastCost r ω ≤ C₂ * (n : ℝ) * spatialMastNu α n * ((n : ℝ) * p n) ^ (α / 2)}) ≥
        1 - (Real.exp (-θ * (n : ℝ) * p n) + (n : ℝ) * Real.exp (-θ / p n) +
          (γ / Real.log n + γ * p n)) ∧
      (C₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2) ≤ ∫ ω, mastCost r ω ∂(P n) ∧
        ∫ ω, mastCost r ω ∂(P n) ≤ C₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2)) ∧
      (α < 2 / 3 → variance (mastCost r) (P n) ≤
        γ₀ * (n : ℝ) ^ 2 * p n * ((n : ℝ) * p n) ^ α) := by
    filter_upwards [eventually_ge_atTop (max (max N₀ N₁) 2),
      eventually_log_div_rpow_le (sub_pos.mpr hβ1) hM_pos,
      eventually_log_div_rpow_le (sub_pos.mpr hβ1) hγ_pos,
      (by simpa only [add_zero] using hexp_np_lim.add hexp_n_lim :
        Tendsto (fun n : ℕ ↦ Real.exp (-θ * (n : ℝ) * p n) + (n : ℝ) * Real.exp (-θ / p n))
          atTop (nhds 0)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlp_ev] with n hn hlog_M hlog_γ hhalf hlp_n
    have hnN₀ : N₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hnN₁ : N₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp_Ioo : p n ∈ Ioo (0 : ℝ) 1 := rpow_prob_mem_Ioo hβ0 hn2
    have hp_Icc : ∀ _ : Edge n, p n ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp_Ioo
    have := isProbabilityMeasure_graphMeasure μX μW hp_Icc
    have hnp_eq : (n : ℝ) * p n = (n : ℝ) ^ (1 - β) := rpow_prob_mul_eq hn1
    have hp_M : M * Real.log n / n ≤ p n :=
      (div_le_iff₀ hn_pos).mpr ((hlog_M.trans_eq hnp_eq.symm).trans_eq (mul_comm _ _))
    have hp_γ : γ * Real.log n / n ≤ p n :=
      (div_le_iff₀ hn_pos).mpr ((hlog_γ.trans_eq hnp_eq.symm).trans_eq (mul_comm _ _))
    have hlow_n := hlow hnN₀ hp_Ioo hp_M
    obtain ⟨hexp_up_n, hwhp_up_n, hvar_n⟩ := hup hnN₁ hp_Ioo hp_γ
    let B_n : ℝ := (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2)
    have hBn_pos : 0 < B_n := mul_pos hn_pos (Real.rpow_pos_of_pos (mul_pos hn_pos hp_Ioo.1) _)
    let E₁ : Set (GraphConfig n Pt) := eventConn ∅ ∩ {ω | C₁ * B_n ≤ mastCost r ω}
    let E₂ : Set (GraphConfig n Pt) :=
      {ω | mastCost r ω ≤ C₂ * (n : ℝ) * spatialMastNu α n * ((n : ℝ) * p n) ^ (α / 2)}
    have hm_r := measurable_mastCost (measurable_spatialMastFactor α) (n := n)
    have hE₁_m : MeasurableSet E₁ := (measurableSet_eventConn ∅).inter
      (measurableSet_le measurable_const hm_r)
    have hE₂_m : MeasurableSet E₂ := measurableSet_le hm_r measurable_const
    have hE₁_prob : (P n).real E₁ ≥
        1 - Real.exp (-θ * (n : ℝ) * p n) - (n : ℝ) * Real.exp (-θ / p n) := by
      have hsub : eventConn (n := n) (S := Pt) ∅ ∩
          {ω | θ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2) ≤ mastCost r ω} ⊆ E₁ := by
        rintro ω ⟨hc, hm⟩
        refine ⟨hc, (mul_le_mul_of_nonneg_right
          (by dsimp [C₁]; linarith : C₁ ≤ θ) hBn_pos.le).trans ?_⟩
        dsimp only [B_n]; rwa [← mul_assoc]
      exact hlow_n.trans (measureReal_mono hsub)
    have hwhp_both : (P n).real (eventConn ∅ ∩
        {ω | C₁ * B_n ≤ mastCost r ω ∧
          mastCost r ω ≤ C₂ * (n : ℝ) * spatialMastNu α n * ((n : ℝ) * p n) ^ (α / 2)}) ≥
        1 - (Real.exp (-θ * (n : ℝ) * p n) + (n : ℝ) * Real.exp (-θ / p n) +
          (γ / Real.log n + γ * p n)) := by
      have heq : eventConn (n := n) (S := Pt) ∅ ∩ {ω | C₁ * B_n ≤ mastCost r ω ∧
            mastCost r ω ≤ C₂ * (n : ℝ) * spatialMastNu α n * ((n : ℝ) * p n) ^ (α / 2)} =
          E₁ ∩ E₂ := by
        ext ω; simp only [E₁, E₂, mem_inter_iff, mem_ofPred_eq]; tauto
      have hE₂_compl : (P n).real E₂ᶜ ≤ γ / Real.log n + γ * p n := by
        have hc2 := measureReal_add_measureReal_compl hE₂_m (μ := P n)
        rw [probReal_univ] at hc2; linarith only [hwhp_up_n, hc2]
      exact heq ▸ measureReal_inter_ge_of_compl_le hE₁_m hE₂_m
        (by linarith only [hE₁_prob]) hE₂_compl
    have hexp_lo : C₁ * B_n ≤ ∫ ω, mastCost r ω ∂(P n) := by
      have hprob_half :
          1 / 2 ≤ (P n).real {ω | θ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2) ≤ mastCost r ω} := by
        have hmono := measureReal_mono (inter_subset_right :
          eventConn ∅ ∩ {ω | θ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2) ≤ mastCost r ω} ⊆ _)
          (μ := P n)
        linarith only [hlow_n, hmono, hhalf]
      have hae_nn : 0 ≤ᵐ[P n] mastCost r :=
        (ae_edgeWeight_nonneg μX hW_pos hp_Icc).mono fun _ hW ↦
          mastCost_nonneg (spatialMastFactor_nn α) hW
      have hge := expectation_ge_half_of_prob_ge_half hm_r (hlp_n.integrable one_le_two) hae_nn
        (mul_nonneg (mul_nonneg hθ_pos.le hn_pos.le) (by positivity)) hprob_half
      have hC₁_eq : C₁ * B_n = θ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2) / 2 := by
        dsimp [C₁, B_n]; ring
      exact hC₁_eq.trans_le hge
    dsimp only [B_n] at hwhp_both hexp_lo; simp_rw [← mul_assoc] at hwhp_both hexp_lo
    exact ⟨hwhp_both, ⟨hexp_lo, hexp_up_n⟩, hvar_n⟩
  refine ⟨tendsto_prob_ge_one_sub_to_one hprob_ev (hcore.mono fun _ hn ↦ hn.1) herr_lim,
    hcore.mono fun _ hn ↦ hn.2.1, fun hα23 ↦ ⟨hlp_ev, ?_⟩⟩
  have hmean_pos : ∀ᶠ n : ℕ in atTop, 0 < ∫ ω, mastCost r ω ∂(P n) := by
    filter_upwards [eventually_ge_atTop 2, hcore] with n hn2 hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp_pos : 0 < p n := (rpow_prob_mem_Ioo hβ0 hn2).1
    exact (by positivity : 0 < C₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2)).trans_le hn.2.1.1
  have hvar_lim : Tendsto (fun n : ℕ ↦ variance (mastCost r) (P n) /
      (∫ ω, mastCost r ω ∂(P n)) ^ 2) atTop (nhds 0) := by
    have hvar_bd : ∀ᶠ n : ℕ in atTop, variance (mastCost r) (P n) /
        (∫ ω, mastCost r ω ∂(P n)) ^ 2 ≤ (γ₀ / C₁ ^ 2) * p n := by
      filter_upwards [eventually_ge_atTop 2, hcore] with n hn2 hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hp_pos : 0 < p n := (rpow_prob_mem_Ioo hβ0 hn2).1
      have hm_sq : (C₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2)) ^ 2 ≤
          (∫ ω, mastCost r ω ∂(P n)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hn.2.1.1 2
      refine (div_le_div₀ (by positivity) (hn.2.2 hα23) (by positivity) hm_sq).trans_eq ?_
      have hsq : (((n : ℝ) * p n) ^ (α / 2)) ^ 2 = ((n : ℝ) * p n) ^ α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero]
      have hrp_ne : ((n : ℝ) * p n) ^ α ≠ 0 :=
        (Real.rpow_pos_of_pos (mul_pos hn_pos hp_pos) _).ne'
      rw [mul_pow, mul_pow, hsq]
      field_simp [hC₁.ne', hn_pos.ne', hrp_ne]
    have hlim : Tendsto (fun n : ℕ ↦ (γ₀ / C₁ ^ 2) * p n) atTop (nhds 0) := by
      simpa using hp_lim.const_mul (γ₀ / C₁ ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hvar_bd
  exact tendsto_eLpNorm_div_mean_sub_one_of_var_div_sq hprob_ev hlp_ev hmean_pos hvar_lim

/-- Spatial MAST geometry-dominated asymptotic regime with heavy-tailed weights: on `[0, 1]^2`
with bounded positive vertex density, heavy-tailed edge weights (`1 < s`,
`A₁ / x ^ s ≤ ccdf μW x ≤ A₂ / x ^ s` for large `x`), edge probability `p n = 1 / n ^ β`
(`0 < β < 1`), and `2 / (s - 1) < α < 1`, there exist constants `C₁, C₂ > 0` such that
`randomGraph` is connected and
`C₁ * n * (n * p n) ^ (α / 2) ≤ mastCost ≤ C₂ * n * spatialMastNu α n * (n * p n) ^ (α / 2)`
with probability tending to `1`,
`C₁ * n * (n * p n) ^ (α / 2) ≤ E[mastCost] ≤ C₂ * n * (n * p n) ^ (α / 2)` eventually, and if
`α < 2 / 3`, then `mastCost ∈ L^2` eventually and `mastCost / E[mastCost] → 1` in `L^2` as
`n → ∞`. -/
theorem cor_example_two_b
    {μX : Measure Pt} [IsProbabilityMeasure μX] {f : Pt → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hW_pos : μW (Set.Iic 0) = 0)
    {α β s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs : 1 < s) (hα_gt : 2 / (s - 1) < α)
    (htail : ∃ A₁ A₂ x₀, 0 < A₁ ∧ 0 < A₂ ∧ 0 < x₀ ∧
      ∀ x ≥ x₀, A₁ / x ^ s ≤ ccdf μW x ∧ ccdf μW x ≤ A₂ / x ^ s) :
    let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ β
    let P : ∀ n, Measure (GraphConfig n Pt) := fun n ↦ graphMeasure μX μW (fun _ : Edge n ↦ p n)
    let r := spatialMastFactor α
    ∃ C₁ > 0, ∃ C₂ > 0,
      Filter.Tendsto (fun n : ℕ ↦ (P n).real (eventConn ∅ ∩
        {ω | C₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2) ≤ mastCost r ω ∧
          mastCost r ω ≤ C₂ * (n : ℝ) * spatialMastNu α n * ((n : ℝ) * p n) ^ (α / 2)}))
        Filter.atTop (nhds 1) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        C₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2) ≤ ∫ ω, mastCost r ω ∂(P n) ∧
          ∫ ω, mastCost r ω ∂(P n) ≤ C₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2)) ∧
      (α < 2 / 3 →
        (∀ᶠ n : ℕ in Filter.atTop, MemLp (mastCost r) 2 (P n)) ∧
        Filter.Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
          mastCost r ω / (∫ ω', mastCost r ω' ∂(P n)) - 1) 2 (P n))
          Filter.atTop (nhds 0)) := by
  rcases htail with ⟨A₁, A₂, x₀, hA₁, hA₂, hx₀, hbd⟩
  have hW_Iio : μW (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hW_pos
  have h2α : 2 < 2 / α := (lt_div_iff₀ hα0).mpr (by linarith)
  have hs_gt : 2 / α + 1 < s := by
    have h1 : 2 < α * (s - 1) := (div_lt_iff₀ (sub_pos.mpr hs)).mp hα_gt
    have h2 : 2 / α < s - 1 := (div_lt_iff₀' hα0).mpr h1
    linarith
  have hW_mom : Integrable (fun w : ℝ ↦ w ^ (2 / α + 1)) μW :=
    integrable_rpow_of_ccdf_le_rpow μW hW_Iio (by positivity) hs_gt
      ⟨A₂, hA₂, x₀, hx₀, fun x hx ↦ (hbd x hx).2⟩
  have hW_sq : Integrable (fun w : ℝ ↦ w ^ 2) μW :=
    (integrable_rpow_of_ccdf_le_rpow μW hW_Iio zero_lt_two (by linarith : (2 : ℝ) < s)
      ⟨A₂, hA₂, x₀, hx₀, fun x hx ↦ (hbd x hx).2⟩).congr (ae_of_all _ fun w ↦ Real.rpow_two w)
  have hW_id : Integrable id μW :=
    (integrable_rpow_of_ccdf_le_rpow μW hW_Iio zero_lt_one hs
      ⟨A₂, hA₂, x₀, hx₀, fun x hx ↦ (hbd x hx).2⟩).congr (ae_of_all _ fun w ↦ Real.rpow_one w)
  have hmean_pos := mean_sq_pos_of_ccdf_pos hW_pos hW_id hx₀ (hbd x₀ le_rfl).1 (by positivity)
  exact spatialMast_cor_two_b_of_moments hμX hW_pos hα0 hα1 hβ0 hβ1 le_rfl hW_mom hW_sq hmean_pos

/-- Spatial MAST geometry-dominated asymptotic regime with exponential weights: on `[0, 1]^2`
with bounded positive vertex density, exponentially distributed edge weights `expMeasure r_exp`
(`0 < r_exp`), edge probability `p n = 1 / n ^ β` (`0 < β < 1`), and `0 < α < 1`, there exist
constants `C₁, C₂ > 0` such that `randomGraph` is connected and
`C₁ * n * (n * p n) ^ (α / 2) ≤ mastCost ≤ C₂ * n * spatialMastNu α n * (n * p n) ^ (α / 2)`
with probability tending to `1`,
`C₁ * n * (n * p n) ^ (α / 2) ≤ E[mastCost] ≤ C₂ * n * (n * p n) ^ (α / 2)` eventually, and if
`α < 2 / 3`, then `mastCost ∈ L^2` eventually and `mastCost / E[mastCost] → 1` in `L^2` as
`n → ∞`. -/
theorem cor_example_two_b_exp
    {μX : Measure Pt} [IsProbabilityMeasure μX] {f : Pt → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {r_exp : ℝ} (hr_exp : 0 < r_exp)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let μW : Measure ℝ := ProbabilityTheory.expMeasure r_exp
    let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ β
    let P : ∀ n, Measure (GraphConfig n Pt) := fun n ↦ graphMeasure μX μW (fun _ : Edge n ↦ p n)
    let r := spatialMastFactor α
    ∃ C₁ > 0, ∃ C₂ > 0,
      Filter.Tendsto (fun n : ℕ ↦ (P n).real (eventConn ∅ ∩
        {ω | C₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2) ≤ mastCost r ω ∧
          mastCost r ω ≤ C₂ * (n : ℝ) * spatialMastNu α n * ((n : ℝ) * p n) ^ (α / 2)}))
        Filter.atTop (nhds 1) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        C₁ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2) ≤ ∫ ω, mastCost r ω ∂(P n) ∧
          ∫ ω, mastCost r ω ∂(P n) ≤ C₂ * (n : ℝ) * ((n : ℝ) * p n) ^ (α / 2)) ∧
      (α < 2 / 3 →
        (∀ᶠ n : ℕ in Filter.atTop, MemLp (mastCost r) 2 (P n)) ∧
        Filter.Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
          mastCost r ω / (∫ ω', mastCost r ω' ∂(P n)) - 1) 2 (P n))
          Filter.atTop (nhds 0)) := by
  intro μW p P r
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr_exp
  have hW_pos : μW (Iic 0) = 0 := by
    have hcdf := ProbabilityTheory.cdf_expMeasure_eq hr_exp 0
    rw [cdf_eq_real, mul_zero, neg_zero, Real.exp_zero, sub_self, ite_self] at hcdf
    exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hcdf
  have hW_Iio : μW (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hW_pos
  have hccdf_exp : ∀ x ≥ 0, ccdf μW x = Real.exp (-r_exp * x) := fun x hx ↦ by
    rw [ccdf_eq_one_sub_cdf, ProbabilityTheory.cdf_expMeasure_eq hr_exp x, ite_eq_left hx]
    ring_nf
  have hexp_poly : ∀ q : ℝ, 0 < q → ∃ D > 0, ∀ x ≥ 1, ccdf μW x ≤ D / x ^ q := fun q hq ↦ by
    refine ⟨(q / r_exp) ^ q, by positivity, fun x hx1 ↦ ?_⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have h2 : (r_exp * x / q) ^ q ≤ Real.exp (r_exp * x) :=
      (Real.rpow_le_rpow (by positivity)
        (by linarith [Real.add_one_le_exp (r_exp * x / q)] :
          r_exp * x / q ≤ Real.exp (r_exp * x / q))
        hq.le).trans_eq (by rw [← Real.exp_mul, div_mul_cancel₀ _ hq.ne'])
    rw [hccdf_exp x hx_pos.le, neg_mul, Real.exp_neg, ← one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    calc x ^ q = (q / r_exp) ^ q * (r_exp * x / q) ^ q := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1
          field_simp [hq.ne', hr_exp.ne']
      _ ≤ (q / r_exp) ^ q * Real.exp (r_exp * x) := mul_le_mul_of_nonneg_left h2 (by positivity)
  let s' : ℝ := 2 / α + 1
  obtain ⟨D_s, hDs, htail_s⟩ := hexp_poly (s' + 1) (by positivity)
  obtain ⟨D_2, hD2, htail_2⟩ := hexp_poly 3 (by norm_num)
  have hW_mom : Integrable (fun w : ℝ ↦ w ^ s') μW := integrable_rpow_of_ccdf_le_rpow μW hW_Iio
    (by positivity) (by linarith) ⟨D_s, hDs, 1, one_pos, htail_s⟩
  have hW_sq : Integrable (fun w : ℝ ↦ w ^ 2) μW := (integrable_rpow_of_ccdf_le_rpow μW hW_Iio
    zero_lt_two (by norm_num : (2 : ℝ) < 3) ⟨D_2, hD2, 1, one_pos, htail_2⟩).congr
    (ae_of_all _ fun w ↦ Real.rpow_two w)
  have hW_id : Integrable id μW := (integrable_rpow_of_ccdf_le_rpow μW hW_Iio zero_lt_one
    (by norm_num : (1 : ℝ) < 3) ⟨D_2, hD2, 1, one_pos, htail_2⟩).congr
    (ae_of_all _ fun w ↦ Real.rpow_one w)
  exact spatialMast_cor_two_b_of_moments hμX hW_pos hα0 hα1 hβ0 hβ1 le_rfl hW_mom hW_sq
    (mean_sq_pos_of_ccdf_pos hW_pos hW_id one_pos
      (by rw [hccdf_exp 1 zero_le_one, mul_one]) (Real.exp_pos _))

end Papers.arxiv_2609_26162
end
