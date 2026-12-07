module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Moments.SubGaussian

/-!
# Concentration Inequalities, Distribution Inverses, and Tail Scaling

Formalization of concentration lemmas (`lemmax`), generalized inverse CDF/CCDF properties and
moment bounds (`lemma_hz`), minimum-order-statistic expectation bounds (`lemma_z`), and explicit
distribution examples from Sections 2, 3, and 9 of Ganesan (`arXiv:2609.26162` (`v1`)).

## Main declarations

- Concentration (`lemmax`): `sum_Icc_ge_one_add_mul_le`, `sum_Icc_le_one_sub_mul_le`, `lemmax_a`,
  `lemmax_a_fin`, `lemmax_a_bernoulli`, `hoeffding_sum_mul_Icc`, `lemmax_b`, `lemmax_b_fin`.
- CCDF, inverse CCDF/CDF, and `lemma_hz`: `ccdf`, `ccdf_eq_one_sub_cdf`, `invCcdf`,
  `ccdf_invCcdf_le`, `lemma_hz_a`, `lemma_hz_b`, `lintegral_rpow_eq_lintegral_ccdf`,
  `integrable_rpow_of_ccdf_le_rpow`, `lemma_hz_c`, `invCdf`, `cdf_half_invCdf_le`,
  `le_cdf_two_mul_invCdf`, `invCdf_dom_le`, `invCcdf_dom_le`.
- Minimum conditional expectation (`lemma_z`): `CdfLogScaling`, `summable_exp_neg_mul_log_rpow`,
  `lemma_z`, `lemma_z_min`.
- Explicit distributions: `ccdf_expMeasure_one`, `invCcdf_expMeasure_one`,
  `ccdf_expMeasure_one_scaling`, `isProbabilityMeasure_uniformUnit`, `cdf_uniformUnit`,
  `invCdf_uniformUnit`, `invCdf_power_law`, `cdfLogScaling_power_law`,
  `invCcdf_heavy_tail_bounds`, `ccdf_heavy_tail_scaling`.

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162`, `v1`):
  - Section 2: `ccdf`, `invCcdf`, `invCdf`, `CdfLogScaling`.
  - Section 3 (Lemma 1 and Lemma 2): `lemmax_a`, `lemmax_b`, `lemma_hz_a`, `lemma_hz_b`,
    `lemma_hz_c`.
  - Section 9 (Lemma 6): `lemma_z`, `lemma_z_min`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_26162

section Lemmax

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

private lemma integral_sum_eq_sum_integral_Icc {W : ι → Ω → ℝ} [IsProbabilityMeasure μ]
    (hW : ∀ j, AEMeasurable (W j) μ) (h01 : ∀ j, ∀ᵐ ω ∂μ, W j ω ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, ∑ j, W j ω ∂μ) = ∑ j, ∫ ω, W j ω ∂μ :=
  integral_finsetSum Finset.univ fun j _ ↦ Integrable.of_mem_Icc 0 1 (hW j) (h01 j)

/-- One-sided upper multiplicative Chernoff bound for independent `[0, 1]`-valued sums. -/
theorem sum_Icc_ge_one_add_mul_le {W : ι → Ω → ℝ} (h_indep : iIndepFun W μ)
    (hW : ∀ j, AEMeasurable (W j) μ) (h01 : ∀ j, ∀ᵐ ω ∂μ, W j ω ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | (1 + δ) * (∫ ω', ∑ j, W j ω' ∂μ) ≤ ∑ j, W j ω} ≤
      Real.exp (-(∫ ω', ∑ j, W j ω' ∂μ) * δ ^ 2 / 3) := by
  have := h_indep.isProbabilityMeasure; rw [integral_sum_eq_sum_integral_Icc hW h01]
  exact h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three
    (fun j _ ↦ hW j) (fun j _ ↦ h01 j) hδ0 hδ1

/-- One-sided lower multiplicative Chernoff bound for independent `[0, 1]`-valued sums. -/
theorem sum_Icc_le_one_sub_mul_le {W : ι → Ω → ℝ} (h_indep : iIndepFun W μ)
    (hW : ∀ j, AEMeasurable (W j) μ) (h01 : ∀ j, ∀ᵐ ω ∂μ, W j ω ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    μ.real {ω | ∑ j, W j ω ≤ (1 - δ) * (∫ ω', ∑ j, W j ω' ∂μ)} ≤
      Real.exp (-(∫ ω', ∑ j, W j ω' ∂μ) * δ ^ 2 / 2) := by
  have := h_indep.isProbabilityMeasure; rw [integral_sum_eq_sum_integral_Icc hW h01]
  exact h_indep.measureReal_sum_le_one_sub_mul_le_exp (fun j _ ↦ hW j) (fun j _ ↦ h01 j) hδ0

/-- Two-sided multiplicative Chernoff bound: for `0 < ε ≤ 1 / 2` and
independent `[0, 1]`-valued variables `W` with sum `S` and mean `m = ∫ ω, S ω ∂μ`,
`μ.real {ω | ε * m ≤ |S ω - m|} ≤ 2 * Real.exp (-(ε ^ 2 / 4) * m)`. -/
theorem lemmax_a {W : ι → Ω → ℝ} (h_indep : iIndepFun W μ)
    (hW : ∀ j, AEMeasurable (W j) μ) (h01 : ∀ j, ∀ᵐ ω ∂μ, W j ω ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    μ.real {ω | ε * (∫ ω', ∑ j, W j ω' ∂μ) ≤ |(∑ j, W j ω) - ∫ ω', ∑ j, W j ω' ∂μ|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * ∫ ω', ∑ j, W j ω' ∂μ) := by
  have := h_indep.isProbabilityMeasure
  let m : ℝ := ∫ ω', ∑ j, W j ω' ∂μ
  have hm : 0 ≤ m := integral_nonneg_of_ae <| by
    filter_upwards [(Filter.eventually_all_finset Finset.univ).2 fun j _ ↦ h01 j] with ω hω
    exact Finset.sum_nonneg fun j _ ↦ (hω j (Finset.mem_univ j)).1
  have hsub : {ω | ε * m ≤ |(∑ j, W j ω) - m|} ⊆
      {ω | (1 + ε) * m ≤ ∑ j, W j ω} ∪ {ω | ∑ j, W j ω ≤ (1 - ε) * m} := fun ω hω ↦ by
    change ε * m ≤ |(∑ j, W j ω) - m| at hω
    exact (le_abs.mp hω).imp (fun _ ↦ show (1 + ε) * m ≤ ∑ j, W j ω by linarith)
      (fun _ ↦ show ∑ j, W j ω ≤ (1 - ε) * m by linarith)
  have hup := (sum_Icc_ge_one_add_mul_le h_indep hW h01 hε0.le (hε1.trans (by norm_num))).trans
    (Real.exp_le_exp.mpr (by change -m * ε ^ 2 / 3 ≤ -(ε ^ 2 / 4) * m; nlinarith [sq_nonneg ε]))
  have hlo := (sum_Icc_le_one_sub_mul_le h_indep hW h01 hε0.le).trans
    (Real.exp_le_exp.mpr (by change -m * ε ^ 2 / 2 ≤ -(ε ^ 2 / 4) * m; nlinarith [sq_nonneg ε]))
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Specialization of `lemmax_a` to `Fin r`. -/
theorem lemmax_a_fin {r : ℕ} {W : Fin r → Ω → ℝ} (h_indep : iIndepFun W μ)
    (hW : ∀ j, AEMeasurable (W j) μ) (h01 : ∀ j, ∀ᵐ ω ∂μ, W j ω ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    μ.real {ω | ε * (∫ ω', ∑ j, W j ω' ∂μ) ≤ |(∑ j, W j ω) - ∫ ω', ∑ j, W j ω' ∂μ|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * ∫ ω', ∑ j, W j ω' ∂μ) := lemmax_a h_indep hW h01 hε0 hε1

/-- Specialization of `lemmax_a` to `{0, 1}`-valued Bernoulli random variables. -/
theorem lemmax_a_bernoulli {W : ι → Ω → ℝ} (h_indep : iIndepFun W μ)
    (hW : ∀ j, AEMeasurable (W j) μ) (h01 : ∀ j, ∀ᵐ ω ∂μ, W j ω = 0 ∨ W j ω = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    μ.real {ω | ε * (∫ ω', ∑ j, W j ω' ∂μ) ≤ |(∑ j, W j ω) - ∫ ω', ∑ j, W j ω' ∂μ|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * ∫ ω', ∑ j, W j ω' ∂μ) :=
  lemmax_a h_indep hW
    (fun j ↦ (h01 j).mono fun _ hω ↦ hω.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])) hε0 hε1

/-- General Hoeffding concentration inequality for weighted sums of independent `[0, 1]` variables.
-/
theorem hoeffding_sum_mul_Icc {U : ι → Ω → ℝ} (h_indep : iIndepFun U μ)
    (hU : ∀ j, AEMeasurable (U j) μ) (h01 : ∀ j, ∀ᵐ ω ∂μ, U j ω ∈ Set.Icc (0 : ℝ) 1)
    (lam : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ j, lam j * U j ω) - ∫ ω', (∑ j, lam j * U j ω') ∂μ|} ≤
      2 * Real.exp (-(2 * t ^ 2) / ∑ j, (lam j) ^ 2) := by
  have := h_indep.isProbabilityMeasure
  let X : ι → Ω → ℝ := fun j ω ↦ U j ω - ∫ ω', U j ω' ∂μ
  let c₀ : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hc₀ : (c₀ : ℝ) = 1 / 4 := by dsimp [c₀]; norm_num
  have hX_indep : iIndepFun X μ :=
    h_indep.comp (fun j x ↦ x - ∫ ω', U j ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  have hX_sub : ∀ j, HasSubgaussianMGF (X j) c₀ μ :=
    fun j ↦ hasSubgaussianMGF_of_mem_Icc (hU j) (h01 j)
  have hsum_eq : ∀ ω, (∑ j, lam j * X j ω) =
      (∑ j, lam j * U j ω) - ∫ ω', (∑ j, lam j * U j ω') ∂μ := fun ω ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (Integrable.of_mem_Icc 0 1 (hU j) (h01 j)).const_mul (lam j)]
    simp_rw [X, integral_const_mul, mul_sub, Finset.sum_sub_distrib]
  have hbound := hX_indep.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const hX_sub lam ht
  simp_rw [hsum_eq, hc₀] at hbound
  refine hbound.trans_eq (congrArg (2 * Real.exp ·) ?_)
  rw [show (2 : ℝ) * ((1 / 4 : ℝ) * ∑ i, lam i ^ 2) = (∑ i, lam i ^ 2) / 2 by ring,
    div_div_eq_mul_div]; ring

/-- Two-sided Hoeffding concentration bound in relative-deviation form. -/
theorem lemmax_b {U : ι → Ω → ℝ} (h_indep : iIndepFun U μ)
    (hU : ∀ j, AEMeasurable (U j) μ) (h01 : ∀ j, ∀ᵐ ω ∂μ, U j ω ∈ Set.Icc (0 : ℝ) 1)
    (lam : ι → ℝ) (hlam : ∀ j, 0 < lam j) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε * (∫ ω', ∑ j, lam j * U j ω' ∂μ) ≤
        |(∑ j, lam j * U j ω) - ∫ ω', ∑ j, lam j * U j ω' ∂μ|} ≤
      2 * Real.exp (-(ε ^ 2 * (∫ ω', ∑ j, lam j * U j ω' ∂μ) ^ 2) / ∑ j, (lam j) ^ 2) := by
  have := h_indep.isProbabilityMeasure
  let m : ℝ := ∫ ω', ∑ j, lam j * U j ω' ∂μ
  have hm : 0 ≤ m := integral_nonneg_of_ae <| by
    filter_upwards [(Filter.eventually_all_finset Finset.univ).2 fun j _ ↦ h01 j] with ω hω
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j).le (hω j (Finset.mem_univ j)).1
  exact (hoeffding_sum_mul_Icc h_indep hU h01 lam (mul_nonneg hε.le hm)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg (ε * m)]) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (lam j))))
      (by norm_num))

/-- Specialization of `lemmax_b` to `Fin r`. -/
theorem lemmax_b_fin {r : ℕ} {U : Fin r → Ω → ℝ} (h_indep : iIndepFun U μ)
    (hU : ∀ j, AEMeasurable (U j) μ) (h01 : ∀ j, ∀ᵐ ω ∂μ, U j ω ∈ Set.Icc (0 : ℝ) 1)
    (lam : Fin r → ℝ) (hlam : ∀ j, 0 < lam j) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε * (∫ ω', ∑ j, lam j * U j ω' ∂μ) ≤
        |(∑ j, lam j * U j ω) - ∫ ω', ∑ j, lam j * U j ω' ∂μ|} ≤
      2 * Real.exp (-(ε ^ 2 * (∫ ω', ∑ j, lam j * U j ω' ∂μ) ^ 2) / ∑ j, (lam j) ^ 2) :=
  lemmax_b h_indep hU h01 lam hlam hε

end Lemmax

section DistributionInverses

/-- Complementary cumulative distribution function of a real measure: `ν.real (Ioi x)`. -/
def ccdf (ν : Measure ℝ) (x : ℝ) : ℝ := ν.real (Set.Ioi x)

/-- Unfolding lemma for `ccdf`. -/
theorem ccdf_def (ν : Measure ℝ) (x : ℝ) : ccdf ν x = ν.real (Set.Ioi x) := by rfl

/-- For a probability measure on `ℝ`, `ccdf ν x = 1 - cdf ν x`. -/
@[simp] theorem ccdf_eq_one_sub_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    ccdf ν x = 1 - ProbabilityTheory.cdf ν x := Measure.measureReal_Ioi_eq_one_sub_cdf ν x

/-- The complementary CDF of a finite measure is antitone. -/
theorem ccdf_antitone (ν : Measure ℝ) [IsFiniteMeasure ν] : Antitone (ccdf ν) :=
  fun _ _ h ↦ measureReal_mono (Set.Ioi_subset_Ioi h)

/-- The complementary CDF is everywhere nonnegative. -/
theorem ccdf_nonneg (ν : Measure ℝ) (x : ℝ) : 0 ≤ ccdf ν x := measureReal_nonneg

/-- For a probability measure, the complementary CDF is at most `1`. -/
theorem ccdf_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) : ccdf ν x ≤ 1 :=
  measureReal_le_one

/-- For a probability measure on `ℝ`, `ccdf ν x → 0` as `x → +∞`. -/
theorem tendsto_ccdf_atTop (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Tendsto (ccdf ν) atTop (𝓝 0) := by
  rw [funext (ccdf_eq_one_sub_cdf ν), show (0 : ℝ) = 1 - 1 by norm_num]
  exact tendsto_const_nhds.sub (tendsto_cdf_atTop ν)

/-- For a probability measure on `ℝ`, `ccdf ν` is right-continuous at every point. -/
theorem continuousWithinAt_Ici_ccdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    ContinuousWithinAt (ccdf ν) (Set.Ici x) x := by
  rw [funext (ccdf_eq_one_sub_cdf ν)]
  exact continuousWithinAt_const.sub ((ProbabilityTheory.cdf ν).right_continuous x)

/-- Generalized inverse complementary CDF (`J_c` / `H_c`): `sSup {x > 0 | 1 / y ≤ ccdf ν x}`. -/
def invCcdf (ν : Measure ℝ) (y : ℝ) : ℝ := sSup {x : ℝ | 0 < x ∧ 1 / y ≤ ccdf ν x}

/-- Unfolding lemma for `invCcdf`. -/
theorem invCcdf_def (ν : Measure ℝ) (y : ℝ) :
    invCcdf ν y = sSup {x : ℝ | 0 < x ∧ 1 / y ≤ ccdf ν x} := by rfl

/-- `invCcdf` is everywhere nonnegative. -/
theorem invCcdf_nonneg (ν : Measure ℝ) (y : ℝ) : 0 ≤ invCcdf ν y := by
  rw [invCcdf_def]; exact Real.sSup_nonneg fun _ hx ↦ hx.1.le

/-- For `y > 0`, the defining set of `invCcdf ν y` is bounded above. -/
theorem bddAbove_setOf_invCcdf (ν : Measure ℝ) [IsProbabilityMeasure ν] {y : ℝ} (hy : 0 < y) :
    BddAbove {x : ℝ | 0 < x ∧ 1 / y ≤ ccdf ν x} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_ccdf_atTop ν).eventually (eventually_lt_nhds (one_div_pos.mpr hy)))
  exact ⟨M, fun x hx ↦ le_of_not_gt fun hxM ↦ (hM x hxM.le).not_ge hx.2⟩

/-- `invCcdf ν` is monotone on `Set.Ioi 0`. -/
theorem invCcdf_mono_Ioi_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MonotoneOn (invCcdf ν) (Set.Ioi 0) := fun y₁ hy₁ y₂ hy₂ hy ↦ by
  by_cases hS₁ : ({x : ℝ | 0 < x ∧ 1 / y₁ ≤ ccdf ν x} : Set ℝ).Nonempty
  · exact csSup_le_csSup (bddAbove_setOf_invCcdf ν hy₂) hS₁
      fun x hx ↦ ⟨hx.1, (one_div_le_one_div_of_le hy₁ hy).trans hx.2⟩
  · rw [invCcdf_def, Set.not_nonempty_iff_eq_empty.mp hS₁, Real.sSup_empty]
    exact invCcdf_nonneg ν y₂

/-- `invCcdf ν` is monotone on `Set.Ioi 1`. -/
theorem invCcdf_mono (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MonotoneOn (invCcdf ν) (Set.Ioi 1) :=
  (invCcdf_mono_Ioi_zero ν).mono (Set.Ioi_subset_Ioi zero_le_one)

/-- For `y > 1`, `ccdf ν (invCcdf ν y) ≤ 1 / y`, by right-continuity of `ccdf`. -/
theorem ccdf_invCcdf_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {y : ℝ} (hy : 1 < y) :
    ccdf ν (invCcdf ν y) ≤ 1 / y := by
  by_cases hS : ({x : ℝ | 0 < x ∧ 1 / y ≤ ccdf ν x} : Set ℝ).Nonempty
  · refine le_of_tendsto ((continuousWithinAt_Ici_ccdf ν (invCcdf ν y)).mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change invCcdf ν y < x at hx; by_contra! hlt
    exact hx.not_ge (le_csSup (bddAbove_setOf_invCcdf ν (zero_lt_one.trans hy))
      ⟨(invCcdf_nonneg ν y).trans_lt hx, hlt.le⟩)
  · rw [invCcdf_def, Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]; by_contra! hlt
    have htend := (continuousWithinAt_Ici_ccdf ν 0).mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    obtain ⟨x, hxc, hx0⟩ :=
      ((htend.eventually (eventually_gt_nhds hlt)).and self_mem_nhdsWithin).exists
    exact hS ⟨x, hx0, hxc.le⟩

/-- For `y > 0` and `x > invCcdf ν y`, `ccdf ν x < 1 / y`. -/
theorem ccdf_lt_of_gt_invCcdf (ν : Measure ℝ) [IsProbabilityMeasure ν] {y x : ℝ}
    (hy : 0 < y) (hx : invCcdf ν y < x) : ccdf ν x < 1 / y := by
  by_contra! hle
  exact hx.not_ge (le_csSup (bddAbove_setOf_invCcdf ν hy) ⟨(invCcdf_nonneg ν y).trans_lt hx, hle⟩)

/-- For `x > 0`, `y > 0`, and `1 / y ≤ ccdf ν x`, `x ≤ invCcdf ν y`. -/
theorem le_invCcdf_of_le_ccdf (ν : Measure ℝ) [IsProbabilityMeasure ν] {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hccdf : 1 / y ≤ ccdf ν x) : x ≤ invCcdf ν y :=
  le_csSup (bddAbove_setOf_invCcdf ν hy) ⟨hx, hccdf⟩

/-- If `ν (Set.Iic 0) = 0`, then `0 < invCcdf ν y` for all `y > 1`. -/
theorem invCcdf_pos (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Iic 0) = 0)
    {y : ℝ} (hy : 1 < y) : 0 < invCcdf ν y := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have h1y : 1 / y < 1 := (div_lt_one hy0).mpr hy
  have hccdf0 : ccdf ν 0 = 1 := by
    rw [ccdf_eq_one_sub_cdf, cdf_eq_real, measureReal_def, hν, ENNReal.toReal_zero, sub_zero]
  have htend := (continuousWithinAt_Ici_ccdf ν 0).mono_left
    (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  rw [hccdf0] at htend
  obtain ⟨x, hxy, hx0⟩ :=
    ((htend.eventually (eventually_gt_nhds h1y)).and self_mem_nhdsWithin).exists
  exact hx0.trans_le (le_invCcdf_of_le_ccdf ν hx0 hy0 hxy.le)

/-- If `ν (Set.Iic 0) = 0` and `y > 1`, then `1 / y ≤ ccdf ν (invCcdf ν y / 2)`. -/
theorem le_ccdf_half_invCcdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Iic 0) = 0)
    {y : ℝ} (hy : 1 < y) : 1 / y ≤ ccdf ν (invCcdf ν y / 2) := by
  have hpos := invCcdf_pos ν hν hy
  have hne : ({x : ℝ | 0 < x ∧ 1 / y ≤ ccdf ν x} : Set ℝ).Nonempty := by
    by_contra hempty
    rw [invCcdf_def, Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hpos; linarith
  obtain ⟨x, hx, hlt_x⟩ := exists_lt_of_lt_csSup hne (by linarith : invCcdf ν y / 2 < invCcdf ν y)
  exact hx.2.trans (ccdf_antitone ν hlt_x.le)

/-- If `invCcdf ν` is strictly monotone on `Set.Ioi z₀` with `0 < z₀`, then `1 ≤ z₀`. -/
theorem one_le_of_strictMonoOn_invCcdf (ν : Measure ℝ) [IsProbabilityMeasure ν] {z₀ : ℝ}
    (hz₀ : 0 < z₀) (hmono : StrictMonoOn (invCcdf ν) (Set.Ioi z₀)) : 1 ≤ z₀ := by
  by_contra! hz_lt
  let y₁ : ℝ := (z₀ + 1) / 2; let y₂ : ℝ := (y₁ + 1) / 2
  have h01 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, invCcdf ν y = 0 := fun y hy ↦ by
    have hempty : {x : ℝ | 0 < x ∧ 1 / y ≤ ccdf ν x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun _ ↦ (ccdf_le_one ν x).trans_lt ((one_lt_div hy.1).mpr hy.2)
    rw [invCcdf_def, hempty, Real.sSup_empty]
  have hlt := hmono (by dsimp [y₁]; linarith : z₀ < y₁) (by dsimp [y₁, y₂]; linarith : z₀ < y₂)
    (by dsimp [y₁, y₂]; linarith)
  rw [h01 y₁ ⟨by dsimp [y₁]; linarith, by dsimp [y₁]; linarith⟩,
    h01 y₂ ⟨by dsimp [y₁, y₂]; linarith, by dsimp [y₁, y₂]; linarith⟩] at hlt
  exact lt_irrefl 0 hlt

/-- Inverse-CCDF equality: if `invCcdf ν` is strictly monotone on `Set.Ioi z₀` for some
`z₀ > 0`, then `ccdf ν (invCcdf ν z) = 1 / z` for all `z > z₀`. -/
theorem lemma_hz_a (ν : Measure ℝ) [IsProbabilityMeasure ν] {z₀ : ℝ}
    (hz₀ : 0 < z₀) (hmono : StrictMonoOn (invCcdf ν) (Set.Ioi z₀))
    {z : ℝ} (hz : z₀ < z) : ccdf ν (invCcdf ν z) = 1 / z := by
  have hz_one : 1 < z := (one_le_of_strictMonoOn_invCcdf ν hz₀ hmono).trans_lt hz
  refine le_antisymm (ccdf_invCcdf_le ν hz_one) ?_; by_contra! hlt
  let r : ℝ := (ccdf ν (invCcdf ν z) + 1 / z) / 2
  have hr_pos : 0 < r := by
    have := ccdf_nonneg ν (invCcdf ν z); have := one_div_pos.mpr (zero_lt_one.trans hz_one)
    dsimp [r]; linarith
  have hzw : z < 1 / r := (lt_div_iff₀ hr_pos).mpr
    (by rw [← lt_div_iff₀' (zero_lt_one.trans hz_one)]; dsimp [r]; linarith)
  refine (hmono hz (hz.trans hzw) hzw).not_ge ?_
  by_cases hS : ({x : ℝ | 0 < x ∧ 1 / (1 / r) ≤ ccdf ν x} : Set ℝ).Nonempty
  · refine csSup_le hS fun x hx ↦ le_of_not_gt fun hxz ↦ ?_
    have h1w : 1 / (1 / r) = r := one_div_one_div r
    linarith [ccdf_antitone ν hxz.le, hx.2, show ccdf ν (invCcdf ν z) < r by dsimp [r]; linarith]
  · rw [invCcdf_def, Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]; exact invCcdf_nonneg ν z

/-- Strict monotonicity and inverse identity for `invCcdf ν`: if `0 < x₀`, `0 < ccdf ν x₀`, and
`ccdf ν` is continuous on `Set.Ici x₀`, then `invCcdf ν` is strictly monotone on
`Set.Ioi (1 / ccdf ν x₀)`, and for every `z > 1 / ccdf ν x₀`, `x₀ < invCcdf ν z` and
`ccdf ν (invCcdf ν z) = 1 / z`. -/
theorem lemma_hz_b (ν : Measure ℝ) [IsProbabilityMeasure ν] {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hpos : 0 < ccdf ν x₀) (hcont : ContinuousOn (ccdf ν) (Set.Ici x₀)) :
    StrictMonoOn (invCcdf ν) (Set.Ioi (1 / ccdf ν x₀)) ∧
      ∀ z > 1 / ccdf ν x₀, x₀ < invCcdf ν z ∧ ccdf ν (invCcdf ν z) = 1 / z := by
  have hz₀_ge : 1 ≤ 1 / ccdf ν x₀ := one_le_one_div hpos (ccdf_le_one ν x₀)
  have hz₀_pos : 0 < 1 / ccdf ν x₀ := zero_lt_one.trans_le hz₀_ge
  have hx_lt : ∀ z > 1 / ccdf ν x₀, x₀ < invCcdf ν z := fun z hz ↦ by
    have hz_pos : 0 < z := hz₀_pos.trans hz
    have h1z : 1 / z < ccdf ν x₀ := by rwa [div_lt_iff₀ hz_pos, ← div_lt_iff₀' hpos]
    have htend := (hcont x₀ self_mem_Ici).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    obtain ⟨x, hxc, hx_gt⟩ :=
      ((htend.eventually (eventually_gt_nhds h1z)).and self_mem_nhdsWithin).exists
    exact hx_gt.trans_le (le_invCcdf_of_le_ccdf ν (hx₀.trans hx_gt) hz_pos hxc.le)
  have hstrict : StrictMonoOn (invCcdf ν) (Set.Ioi (1 / ccdf ν x₀)) := fun z hz u hu hzu ↦ by
    refine (invCcdf_mono_Ioi_zero ν (hz₀_pos.trans hz) (hz₀_pos.trans hu) hzu.le).lt_of_ne
      fun heq ↦ ?_
    have hz_gt : x₀ < invCcdf ν z := hx_lt z hz
    have hccdf_lt : ccdf ν (invCcdf ν z) < 1 / z := (heq ▸ ccdf_invCcdf_le ν
      (hz₀_ge.trans_lt hu)).trans_lt (one_div_lt_one_div_of_lt (hz₀_pos.trans hz) hzu)
    have hca := (hcont (invCcdf ν z) hz_gt.le).continuousAt (Ici_mem_nhds hz_gt)
    have h1 : ∀ᶠ y in 𝓝[<] (invCcdf ν z), x₀ < y := nhdsWithin_le_nhds (Ioi_mem_nhds hz_gt)
    have h2 : ∀ᶠ y in 𝓝[<] (invCcdf ν z), ccdf ν y < 1 / z :=
      hca.continuousWithinAt.eventually (eventually_lt_nhds hccdf_lt)
    obtain ⟨y, ⟨_, hy_ccdf⟩, hy_lt⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hS_ne : ({x : ℝ | 0 < x ∧ 1 / z ≤ ccdf ν x} : Set ℝ).Nonempty := by
      by_contra hne
      rw [invCcdf_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty] at hz_gt; linarith
    exact hy_lt.not_ge (csSup_le hS_ne fun t ht ↦ le_of_not_gt fun hyt ↦
      ((ccdf_antitone ν hyt.le).trans_lt hy_ccdf).not_ge ht.2)
  exact ⟨hstrict, fun z hz ↦ ⟨hx_lt z hz, lemma_hz_a ν hz₀_pos hstrict hz⟩⟩

/-- Layer-cake moment identity for a measure supported on `[0, ∞)`:
`∫⁻ x, ofReal (x ^ p) ∂ν = ofReal p * ∫⁻ t > 0, ofReal (t ^ (p - 1)) * ν (Ioi t)`. -/
theorem lintegral_rpow_eq_lintegral_ccdf (ν : Measure ℝ)
    (hν : ν (Set.Iio 0) = 0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (x ^ p) ∂ν =
      ENNReal.ofReal p * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * ν (Set.Ioi t) := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[ν] id := ae_iff.2 (by simpa [Set.Iio_def] using hν)
  refine (lintegral_rpow_eq_lintegral_meas_lt_mul ν hnn aemeasurable_id hp).trans ?_
  congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; rw [mul_comm]; rfl

/-- General `r`-th moment integrability for a nonnegative-supported law whose CCDF decays at least
as fast as `D / x ^ s` with `s > r > 0`. -/
theorem integrable_rpow_of_ccdf_le_rpow (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Iio 0) = 0) {r s : ℝ} (hr : 0 < r) (hs : r < s)
    (htail : ∃ D > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ccdf ν x ≤ D / x ^ s) :
    Integrable (fun x : ℝ ↦ x ^ r) ν := by
  obtain ⟨D, hD, x₀, hx₀, hbd⟩ := htail
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[ν] id := ae_iff.2 (by simpa [Set.Iio_def] using hν)
  change Integrable (fun x : ℝ ↦ (id x) ^ r) ν
  rw [TauCeti.integrable_rpow_iff_integrableAtFilter_weighted_tail aemeasurable_id hnn hr]
  refine ⟨Set.Ioi x₀, Ioi_mem_atTop x₀,
    ((integrableOn_Ioi_rpow_of_lt (a := r - 1 - s) (by linarith) hx₀).const_mul D).mono'
      (TauCeti.measurable_weighted_tail id r).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := hx₀.trans ht
  have hccdf : ν.real {x : ℝ | t < id x} = ccdf ν t := rfl
  rw [hccdf, Real.norm_of_nonneg (mul_nonneg (ccdf_nonneg ν t) (Real.rpow_nonneg ht_pos.le _))]
  exact (mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht_pos.le _)).trans_eq (by
    rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]; ring_nf)

/-- Second-moment integrability and explicit bound: if `ν (Set.Iio 0) = 0` and
`ccdf ν (a * x) ≤ (C₀ / a ^ s) * ccdf ν x` for `a > 1`, `x > x₀` with `C₀, x₀ > 0` and `s > 2`,
then `x ↦ x ^ 2` is `ν`-integrable and
`∫ x, x ^ 2 ∂ν ≤ 4 * x₀ ^ 2 + 2 * C₀ * x₀ ^ 2 / ((s - 2) * (2 : ℝ) ^ (s - 2))`. -/
theorem lemma_hz_c (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Iio 0) = 0)
    {C₀ x₀ s : ℝ} (hC₀ : 0 < C₀) (hx₀ : 0 < x₀) (hs : 2 < s)
    (hscale : ∀ a > 1, ∀ x > x₀, ccdf ν (a * x) ≤ (C₀ / a ^ s) * ccdf ν x) :
    Integrable (fun x : ℝ ↦ x ^ 2) ν ∧
      ∫ x, x ^ 2 ∂ν ≤ 4 * x₀ ^ 2 + 2 * C₀ * x₀ ^ 2 / ((s - 2) * (2 : ℝ) ^ (s - 2)) := by
  have hy_tail : ∀ y > 2 * x₀, ccdf ν y ≤ C₀ * x₀ ^ s / y ^ s := fun y hy ↦ by
    have hy_pos : 0 < y := (by positivity : 0 < 2 * x₀).trans hy
    have hpt : ∀ x ∈ Set.Ioo x₀ (2 * x₀), ccdf ν y ≤ C₀ * (x / y) ^ s := fun x hx ↦ by
      have hx_pos : 0 < x := hx₀.trans hx.1
      have h1 := hscale (y / x) ((one_lt_div hx_pos).mpr (hx.2.trans hy)) x hx.1
      rw [div_mul_cancel₀ y hx_pos.ne'] at h1
      refine (h1.trans (mul_le_of_le_one_right (by positivity) (ccdf_le_one ν x))).trans_eq ?_
      rw [Real.div_rpow hy_pos.le hx_pos.le, Real.div_rpow hx_pos.le hy_pos.le]
      field_simp [(Real.rpow_pos_of_pos hx_pos s).ne', (Real.rpow_pos_of_pos hy_pos s).ne']
    have hcont : ContinuousAt (fun x : ℝ ↦ C₀ * (x / y) ^ s) x₀ := continuousAt_const.mul
      ((continuousAt_id.div_const y).rpow continuousAt_const (Or.inl (div_pos hx₀ hy_pos).ne'))
    have hlim := ge_of_tendsto hcont.continuousWithinAt
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : x₀ < 2 * x₀)) hpt)
    dsimp only at hlim; rwa [Real.div_rpow hx₀.le hy_pos.le, mul_div_assoc'] at hlim
  have hint_rpow : Integrable (fun x : ℝ ↦ x ^ (2 : ℝ)) ν :=
    integrable_rpow_of_ccdf_le_rpow ν hν zero_lt_two hs
      ⟨C₀ * x₀ ^ s, mul_pos hC₀ (Real.rpow_pos_of_pos hx₀ s), 3 * x₀, by positivity,
        fun y hy ↦ hy_tail y (by linarith)⟩
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[ν] id := ae_iff.2 (by simpa [Set.Iio_def] using hν)
  have hae_sq : (fun x : ℝ ↦ x ^ (2 : ℝ)) =ᵐ[ν] (fun x : ℝ ↦ x ^ (2 : ℕ)) :=
    ae_of_all ν Real.rpow_two
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ (2 : ℕ)) ν := hint_rpow.congr hae_sq
  refine ⟨hint_sq, ?_⟩
  have hint_tail : IntegrableOn (fun t : ℝ ↦ t * ccdf ν t) (Set.Ioi 0) := by
    refine ((TauCeti.integrable_rpow_iff_integrableOn_weighted_tail
      aemeasurable_id hnn zero_lt_two).mp hint_rpow).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    change ν.real {x : ℝ | t < id x} * t ^ ((2 : ℝ) - 1) = t * ccdf ν t
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]; rfl
  have heq : ∫ x, x ^ (2 : ℕ) ∂ν = 2 * ∫ t in Set.Ioi 0, t * ccdf ν t := by
    have h1 : ENNReal.ofReal (∫ x, x ^ (2 : ℕ) ∂ν) = ∫⁻ x, ENNReal.ofReal (x ^ (2 : ℝ)) ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun x ↦ sq_nonneg x)]
      exact lintegral_congr_ae (hae_sq.symm.mono fun x hx ↦ congrArg ENNReal.ofReal hx)
    have h2 : ENNReal.ofReal (2 * ∫ t in Set.Ioi 0, t * ccdf ν t) = ENNReal.ofReal 2 *
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) * ν (Set.Ioi t) := by
      rw [ENNReal.ofReal_mul zero_le_two, ofReal_integral_eq_lintegral_ofReal hint_tail
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ mul_nonneg ht.le (ccdf_nonneg ν _))]
      congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ENNReal.ofReal_mul ht.le]
      congr 1; rw [ccdf_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ sq_nonneg x)
      (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg ht.le (ccdf_nonneg ν t)))).mp
      (h1.trans ((lintegral_rpow_eq_lintegral_ccdf ν hν zero_lt_two).trans h2.symm))
  have hI₁ := hint_tail.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc 0 (2 * x₀) ⊆ Set.Ioi 0)
  have hI₂ := hint_tail.mono_set (Set.Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ 2 * x₀))
  have hb₁ : ∫ t in Set.Ioc 0 (2 * x₀), t * ccdf ν t ≤ 2 * x₀ ^ 2 := by
    have hid : IntegrableOn (fun t : ℝ ↦ t) (Set.Ioc 0 (2 * x₀)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
        (continuous_id.intervalIntegrable 0 (2 * x₀))
    refine (setIntegral_mono_on hI₁ hid measurableSet_Ioc
      fun t ht ↦ mul_le_of_le_one_right ht.1.le (ccdf_le_one ν t)).trans_eq ?_
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * x₀), integral_id]; ring
  have hb₂ : ∫ t in Set.Ioi (2 * x₀), t * ccdf ν t ≤
      C₀ * x₀ ^ 2 / ((s - 2) * (2 : ℝ) ^ (s - 2)) := by
    refine (setIntegral_mono_on hI₂ ((integrableOn_Ioi_rpow_of_lt (a := 1 - s) (by linarith)
      (by positivity)).const_mul (C₀ * x₀ ^ s)) measurableSet_Ioi fun t ht ↦ ?_).trans_eq ?_
    · have ht_pos : 0 < t := (by positivity : 0 < 2 * x₀).trans ht
      exact (mul_le_mul_of_nonneg_left (hy_tail t ht) ht_pos.le).trans_eq (by
        rw [mul_div_assoc', mul_comm t (C₀ * x₀ ^ s), mul_div_assoc,
          Real.rpow_sub ht_pos 1 s, Real.rpow_one])
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by positivity),
        show (1 - s + 1 : ℝ) = -(s - 2) by ring, div_neg, neg_div, neg_neg,
        show -(s - 2) = 2 - s by ring, Real.mul_rpow (by positivity) hx₀.le]
      have hx2 : x₀ ^ s * x₀ ^ (2 - s) = x₀ ^ 2 := by
        rw [← Real.rpow_add hx₀, show s + (2 - s) = (2 : ℝ) by ring, Real.rpow_two]
      have h2s : (2 : ℝ) ^ (2 - s) = ((2 : ℝ) ^ (s - 2))⁻¹ := by
        rw [← Real.rpow_neg zero_le_two, neg_sub]
      rw [show C₀ * x₀ ^ s * ((2 : ℝ) ^ (2 - s) * x₀ ^ (2 - s) / (s - 2)) =
        C₀ * (x₀ ^ s * x₀ ^ (2 - s)) * ((2 : ℝ) ^ (2 - s) / (s - 2)) by ring,
        hx2, h2s, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  calc
    ∫ x, x ^ (2 : ℕ) ∂ν = 2 * ((∫ t in Set.Ioc 0 (2 * x₀), t * ccdf ν t) +
        ∫ t in Set.Ioi (2 * x₀), t * ccdf ν t) := by
      rw [heq, (Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 2 * x₀) (by positivity)).symm,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI₁ hI₂]
    _ ≤ 2 * (2 * x₀ ^ 2 + C₀ * x₀ ^ 2 / ((s - 2) * (2 : ℝ) ^ (s - 2))) := by gcongr
    _ = 4 * x₀ ^ 2 + 2 * C₀ * x₀ ^ 2 / ((s - 2) * (2 : ℝ) ^ (s - 2)) := by ring

/-- Generalized inverse CDF (`J` / `H` in the paper): `sSup {x > 0 | cdf ν x ≤ z}`. -/
def invCdf (ν : Measure ℝ) (z : ℝ) : ℝ := sSup {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ z}

/-- Unfolding lemma for `invCdf`. -/
theorem invCdf_def (ν : Measure ℝ) (z : ℝ) :
    invCdf ν z = sSup {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ z} := by rfl

/-- `invCdf` is everywhere nonnegative. -/
theorem invCdf_nonneg (ν : Measure ℝ) (z : ℝ) : 0 ≤ invCdf ν z := by
  rw [invCdf_def]; exact Real.sSup_nonneg fun _ hx ↦ hx.1.le

/-- For `z < 1`, the defining set of `invCdf ν z` is bounded above. -/
theorem bddAbove_setOf_invCdf (ν : Measure ℝ) {z : ℝ} (hz : z < 1) :
    BddAbove {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ z} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_cdf_atTop ν).eventually (eventually_gt_nhds hz))
  exact ⟨M, fun x hx ↦ le_of_not_gt fun hxM ↦ (hM x hxM.le).not_ge hx.2⟩

/-- `invCdf ν` is monotone on `Set.Iio 1`. -/
theorem invCdf_mono_Iio_one (ν : Measure ℝ) :
    MonotoneOn (invCdf ν) (Set.Iio 1) := fun z₁ _ z₂ hz₂ hz ↦ by
  by_cases hS₁ : ({x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ z₁} : Set ℝ).Nonempty
  · exact csSup_le_csSup (bddAbove_setOf_invCdf ν hz₂) hS₁ fun x hx ↦ ⟨hx.1, hx.2.trans hz⟩
  · rw [invCdf_def, Set.not_nonempty_iff_eq_empty.mp hS₁, Real.sSup_empty]
    exact invCdf_nonneg ν z₂

/-- `invCdf ν` is monotone on `Set.Ioo 0 1`. -/
theorem invCdf_mono (ν : Measure ℝ) :
    MonotoneOn (invCdf ν) (Set.Ioo 0 1) := (invCdf_mono_Iio_one ν).mono fun _ hz ↦ hz.2

/-- If `ν (Set.Iic 0) = 0`, then `0 < invCdf ν z` for all `z ∈ (0, 1)`. -/
theorem invCdf_pos (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Iic 0) = 0)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < invCdf ν z := by
  have hcdf0 : ProbabilityTheory.cdf ν 0 = 0 := by
    rw [cdf_eq_real, measureReal_def, hν, ENNReal.toReal_zero]
  have htend := ((ProbabilityTheory.cdf ν).right_continuous 0).mono_left
    (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  rw [hcdf0] at htend
  obtain ⟨x, hxz, hx0⟩ :=
    ((htend.eventually (eventually_lt_nhds hz0)).and self_mem_nhdsWithin).exists
  exact hx0.trans_le (le_csSup (bddAbove_setOf_invCdf ν hz1) ⟨hx0, hxz.le⟩)

/-- If `ν (Set.Iic 0) = 0` and `0 < z < 1`, then `cdf ν (invCdf ν z / 2) ≤ z`. -/
theorem cdf_half_invCdf_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Iic 0) = 0)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ProbabilityTheory.cdf ν (invCdf ν z / 2) ≤ z := by
  have hpos := invCdf_pos ν hν hz0 hz1
  have hne : ({x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ z} : Set ℝ).Nonempty := by
    by_contra hempty
    rw [invCdf_def, Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hpos; linarith
  obtain ⟨x, hx, hlt_x⟩ := exists_lt_of_lt_csSup hne (by linarith : invCdf ν z / 2 < invCdf ν z)
  exact (monotone_cdf ν hlt_x.le).trans hx.2

/-- If `ν (Set.Iic 0) = 0` and `0 < z < 1`, then `z ≤ cdf ν (2 * invCdf ν z)`. -/
theorem le_cdf_two_mul_invCdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Iic 0) = 0)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    z ≤ ProbabilityTheory.cdf ν (2 * invCdf ν z) := by
  have hpos := invCdf_pos ν hν hz0 hz1; by_contra! hlt
  have hle : 2 * invCdf ν z ≤ invCdf ν z :=
    le_csSup (bddAbove_setOf_invCdf ν hz1) ⟨by linarith, hlt.le⟩
  linarith

/-- Stochastic domination transfer for `invCdf`: if `cdf ν₁ x ≥ c₁ * cdf ν₂ (c₂ * x)` for `x > 0`
with `c₁, c₂ > 0` and `ν₁ (Set.Iic 0) = 0`, then `(c₂ / 2) * invCdf ν₁ (c₁ * z / 2) ≤ invCdf ν₂ z`
for `0 < z < 1` with `c₁ * z / 2 < 1`. -/
theorem invCdf_dom_le (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁]
    (hν₁ : ν₁ (Set.Iic 0) = 0) {c₁ c₂ z : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hdom : ∀ x > 0, c₁ * ProbabilityTheory.cdf ν₂ (c₂ * x) ≤ ProbabilityTheory.cdf ν₁ x)
    (hz0 : 0 < z) (hz1 : z < 1) (hcz : c₁ * z / 2 < 1) :
    (c₂ / 2) * invCdf ν₁ (c₁ * z / 2) ≤ invCdf ν₂ z := by
  have hcz_pos : 0 < c₁ * z / 2 := by positivity
  have hx₁_pos := invCdf_pos ν₁ hν₁ hcz_pos hcz
  have h1 := hdom (invCdf ν₁ (c₁ * z / 2) / 2) (by positivity)
  have h2 := cdf_half_invCdf_le ν₁ hν₁ hcz_pos hcz
  have hmul : c₁ * ProbabilityTheory.cdf ν₂ (c₂ * (invCdf ν₁ (c₁ * z / 2) / 2)) ≤ c₁ * z := by
    linarith
  exact le_csSup (bddAbove_setOf_invCdf ν₂ hz1) ⟨by positivity, by
    simpa [mul_div_assoc', mul_assoc, div_mul_eq_mul_div] using le_of_mul_le_mul_left hmul hc₁⟩

/-- Stochastic domination transfer for `invCcdf`: if `ccdf ν₁ x ≥ c₁ * ccdf ν₂ (c₂ * x)` for `x > 0`
with `c₁, c₂ > 0`, then `invCcdf ν₂ y ≤ c₂ * invCcdf ν₁ (y / c₁)` for all `y > 0`. -/
theorem invCcdf_dom_le (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁]
    {c₁ c₂ y : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hdom : ∀ x > 0, c₁ * ccdf ν₂ (c₂ * x) ≤ ccdf ν₁ x) (hy : 0 < y) :
    invCcdf ν₂ y ≤ c₂ * invCcdf ν₁ (y / c₁) := by
  by_cases hS₂ : ({x : ℝ | 0 < x ∧ 1 / y ≤ ccdf ν₂ x} : Set ℝ).Nonempty
  · refine csSup_le hS₂ fun x hx ↦ ?_
    have hxc : 0 < x / c₂ := div_pos hx.1 hc₂
    have h1 : c₁ / y ≤ c₁ * ccdf ν₂ (c₂ * (x / c₂)) := by
      rw [mul_div_cancel₀ x hc₂.ne', div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hx.2 hc₁.le
    have h2 : 1 / (y / c₁) ≤ ccdf ν₁ (x / c₂) := by rw [one_div_div]; exact h1.trans (hdom _ hxc)
    exact (div_le_iff₀' hc₂).mp (le_invCcdf_of_le_ccdf ν₁ hxc (div_pos hy hc₁) h2)
  · rw [invCcdf_def, Set.not_nonempty_iff_eq_empty.mp hS₂, Real.sSup_empty]
    exact mul_nonneg hc₂.le (invCcdf_nonneg ν₁ (y / c₁))

end DistributionInverses

section LemmaZ

/-- Small-argument CDF scaling condition: `F` is strictly increasing in a neighborhood of
`x₀ / 2` and `F(k * x) ≥ D * (log k) ^ (1 + θ) * F(x)` for integers `k ≥ 2` and `0 < x < x₀ / k`. -/
@[expose]
def CdfLogScaling (ν : Measure ℝ) (D x₀ θ : ℝ) : Prop :=
  0 < D ∧ 0 < x₀ ∧ 0 < θ ∧
    (∃ δ > 0, StrictMonoOn (ProbabilityTheory.cdf ν) (Set.Ioo (x₀ / 2 - δ) (x₀ / 2 + δ))) ∧
    ∀ k : ℕ, 2 ≤ k → ∀ x : ℝ, 0 < x → x < x₀ / k →
      D * (Real.log k) ^ (1 + θ) * ProbabilityTheory.cdf ν x ≤ ProbabilityTheory.cdf ν (k * x)

/-- Unfolding characterization of `CdfLogScaling`. -/
theorem cdfLogScaling_iff {ν : Measure ℝ} {D x₀ θ : ℝ} :
    CdfLogScaling ν D x₀ θ ↔
      0 < D ∧ 0 < x₀ ∧ 0 < θ ∧
        (∃ δ > 0, StrictMonoOn (ProbabilityTheory.cdf ν) (Set.Ioo (x₀ / 2 - δ) (x₀ / 2 + δ))) ∧
        ∀ k : ℕ, 2 ≤ k → ∀ x : ℝ, 0 < x → x < x₀ / k →
          D * (Real.log k) ^ (1 + θ) * ProbabilityTheory.cdf ν x ≤
            ProbabilityTheory.cdf ν (k * x) := Iff.rfl

/-- Summability of `k ↦ Real.exp (-D * (Real.log (k + 2)) ^ (1 + θ))` for `D, θ > 0`. -/
theorem summable_exp_neg_mul_log_rpow {D θ : ℝ} (hD : 0 < D) (hθ : 0 < θ) :
    Summable fun k : ℕ ↦ Real.exp (-D * (Real.log ((k : ℝ) + 2)) ^ (1 + θ)) := by
  have htend : Tendsto (fun k : ℕ ↦ D * (Real.log ((k : ℝ) + 2)) ^ θ) atTop atTop :=
    ((tendsto_rpow_atTop hθ).comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))).const_mul_atTop
        hD
  have hev : ∀ᶠ k : ℕ in atTop,
      Real.exp (-D * (Real.log ((k : ℝ) + 2)) ^ (1 + θ)) ≤ 1 / ((k : ℝ) + 2) ^ 2 := by
    filter_upwards [htend.eventually_ge_atTop (2 : ℝ)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog_pos := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) < k + 2)
    have hmul : 2 * Real.log ((k : ℝ) + 2) ≤ D * (Real.log ((k : ℝ) + 2)) ^ (1 + θ) := by
      rw [Real.rpow_add hlog_pos, Real.rpow_one, mul_comm (Real.log _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk hlog_pos.le
    refine (Real.exp_le_exp.mpr (by linarith :
      -D * (Real.log ((k : ℝ) + 2)) ^ (1 + θ) ≤ -(2 * Real.log ((k : ℝ) + 2)))).trans_eq ?_
    rw [Real.exp_neg, show (2 : ℝ) * Real.log ((k : ℝ) + 2) =
      ((2 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2) by norm_num, Real.exp_nat_mul,
      Real.exp_log hk_pos, one_div]
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev; rw [← summable_nat_add_iff K]
  exact Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (fun m ↦ hK (m + K) (Nat.le_add_left K m))
    (((summable_nat_add_iff (K + 2)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun m ↦ by push_cast; ring_nf)

private lemma one_sub_inv_pow_ge_exp_neg_two {l : ℕ} (hl : 2 ≤ l) :
    Real.exp (-2) ≤ (1 - 1 / (l : ℝ)) ^ l := by
  have hl1 : (1 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 1 < l)
  have hpos : 0 < 1 - 1 / (l : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hl1)
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at hlog
  have hinv : 1 - (1 - 1 / (l : ℝ))⁻¹ = -1 / ((l : ℝ) - 1) := by
    field_simp [(by linarith : (l : ℝ) ≠ 0), (by linarith : (l : ℝ) - 1 ≠ 0)]; ring
  have hlog_ge : -1 / ((l : ℝ) - 1) ≤ Real.log (1 - 1 / (l : ℝ)) := by linarith
  have hl2 : (l : ℝ) ≤ 2 * ((l : ℝ) - 1) := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hdiv : -2 ≤ (l : ℝ) * (-1 / ((l : ℝ) - 1)) := by
    rw [mul_div_assoc', mul_neg_one, neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]; exact hl2
  exact (Real.exp_le_exp.mpr (hdiv.trans (mul_le_mul_of_nonneg_left hlog_ge
    (Nat.cast_nonneg l)))).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log hpos])

private lemma integrableOn_survival_pow (ν : Measure ℝ) (l : ℕ) (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 - ProbabilityTheory.cdf ν t) ^ l) (Set.Ioc a b) :=
  (integrable_const (1 : ℝ)).mono'
    (((monotone_cdf ν).measurable.const_sub 1).pow_const l).aestronglyMeasurable.restrict
    (ae_of_all _ fun t ↦ by
      have h01 : 1 - ProbabilityTheory.cdf ν t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (cdf_le_one ν t), sub_le_self 1 (cdf_nonneg ν t)⟩
      rw [Real.norm_of_nonneg (pow_nonneg h01.1 l)]; exact pow_le_one₀ h01.1 h01.2)

private lemma truncated_layer_cake_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZm : AEMeasurable Z P) (hZnn : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    {M : ℝ} (hM : 0 ≤ M) {l : ℕ} {ν : Measure ℝ}
    (hZtail : ∀ x ≥ 0, P.real {ω | x < Z ω} = (1 - ProbabilityTheory.cdf ν x) ^ l) :
    ∫ ω in {ω | Z ω ≤ M}, Z ω ∂P =
      ∫ t in Set.Ioc 0 M,
        ((1 - ProbabilityTheory.cdf ν t) ^ l - (1 - ProbabilityTheory.cdf ν M) ^ l) := by
  let A : Set Ω := {ω | Z ω ≤ M}
  have hA_null : NullMeasurableSet A P := hZm.nullMeasurableSet_preimage measurableSet_Iic
  have hZ_bdd : Z ≤ᵐ[P.restrict A] fun _ ↦ M := ae_restrict_mem₀ hA_null
  have hZ_nn_A : 0 ≤ᵐ[P.restrict A] Z := ae_restrict_of_ae hZnn
  have hZ_int_A : IntegrableOn Z A P := (integrable_const M).mono' hZm.restrict.aestronglyMeasurable
    (by filter_upwards [hZ_nn_A, hZ_bdd] with ω h1 h2; rw [Real.norm_of_nonneg h1]; exact h2)
  have hlayer_lt : ∫ ω in A, Z ω ∂P = ∫ t in Set.Ioc 0 M, (P.restrict A).real {ω | t < Z ω} := by
    rw [hZ_int_A.integral_eq_integral_Ioc_meas_le hZ_nn_A hZ_bdd]
    exact setIntegral_congr_ae measurableSet_Ioc
      ((meas_le_ae_eq_meas_lt (P.restrict A) volume Z).mono fun t ht _ ↦ congrArg ENNReal.toReal ht)
  refine hlayer_lt.trans (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_)
  have hinter : {ω | t < Z ω} ∩ A = {ω | t < Z ω} \ {ω | M < Z ω} := by
    ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
  have hsub : {ω | M < Z ω} ⊆ {ω | t < Z ω} := fun _ hω ↦ ht.2.trans_lt hω
  rw [measureReal_def, Measure.restrict_apply₀' hA_null, hinter,
    measure_sdiff hsub (hZm.nullMeasurableSet_preimage measurableSet_Ioi) (measure_ne_top P _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top P _),
    ← measureReal_def, ← measureReal_def, hZtail t ht.1.le, hZtail M hM]

private lemma lemma_z_upper_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {D x₀ θ : ℝ} (hD : 0 < D) (hθ : 0 < θ)
    (hscale_rel : ∀ k : ℕ, 2 ≤ k → ∀ x : ℝ, 0 < x → x < x₀ / k →
      D * (Real.log k) ^ (1 + θ) * ProbabilityTheory.cdf ν x ≤ ProbabilityTheory.cdf ν (k * x))
    {l : ℕ} (hl_pos : (0 : ℝ) < l) (h1l_pos : 0 < 1 / (l : ℝ)) (h1l_lt : 1 / (l : ℝ) < 1)
    {s_l : ℝ} (hs_pos : 0 < s_l) (h2s_lt : 2 * s_l < x₀) :
    ∫ t in Set.Ioc 0 (2 * s_l), (1 - ProbabilityTheory.cdf ν t) ^ l ≤
      (4 + 2 * ∑' k : ℕ, Real.exp (-D * (Real.log ((k : ℝ) + 2)) ^ (1 + θ))) *
        invCdf ν (1 / l) := by
  set t_l : ℝ := invCdf ν (1 / (l : ℝ)); have ht_pos : 0 < t_l := invCdf_pos ν hν0 h1l_pos h1l_lt
  let K : ℕ := Nat.floor (s_l / t_l)
  have h2s_le : 2 * s_l ≤ 2 * ((K : ℝ) + 1) * t_l := by
    have := (div_lt_iff₀ ht_pos).mp (Nat.lt_floor_add_one (s_l / t_l)); linarith
  have hle_surv := setIntegral_mono_set (integrableOn_survival_pow ν l 0 _)
    (ae_of_all _ fun _ ↦ pow_nonneg (sub_nonneg.mpr (cdf_le_one ν _)) l)
    (ae_of_all _ (Set.Ioc_subset_Ioc_right h2s_le))
  let a : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) * t_l
  have hsum_adj : ∫ t in Set.Ioc 0 (2 * ((K : ℝ) + 1) * t_l),
      (1 - ProbabilityTheory.cdf ν t) ^ l = ∑ k ∈ Finset.range (K + 1),
        ∫ t in (a k)..(a (k + 1)), (1 - ProbabilityTheory.cdf ν t) ^ l := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * ((K : ℝ) + 1) * t_l),
      show (0 : ℝ) = a 0 by simp [a],
      show 2 * ((K : ℝ) + 1) * t_l = a (K + 1) by simp [a, Nat.cast_add]]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ by
      have hak : a k ≤ a (k + 1) := by dsimp [a]; push_cast; nlinarith [ht_pos.le]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hak).mpr
        (integrableOn_survival_pow ν l _ _)).symm
  have hterm_bd : ∀ k ∈ Finset.range (K + 1),
      ∫ t in (a k)..(a (k + 1)), (1 - ProbabilityTheory.cdf ν t) ^ l ≤
        if k < 2 then 2 * t_l else 2 * t_l * Real.exp (-D * (Real.log (k : ℝ)) ^ (1 + θ)) := by
    intro k hk
    have hak : a k ≤ a (k + 1) := by dsimp [a]; push_cast; nlinarith [ht_pos.le]
    have hlen : a (k + 1) - a k = 2 * t_l := by dsimp [a]; push_cast; ring
    rw [intervalIntegral.integral_of_le hak]; split_ifs with hk2
    · exact (setIntegral_mono_on (integrableOn_survival_pow ν l _ _)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ ↦
          pow_le_one₀ (sub_nonneg.mpr (cdf_le_one ν t)) (sub_le_self 1 (cdf_nonneg ν t))).trans_eq
        (by simp [Real.volume_real_Ioc_of_le hak, hlen])
    · have hk_ge2 : 2 ≤ k := not_lt.mp hk2
      have hkt_le_s : (k : ℝ) * t_l ≤ s_l :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk) :
          (k : ℝ) ≤ K) ht_pos.le).trans
          ((le_div_iff₀ ht_pos).mp (Nat.floor_le (div_nonneg hs_pos.le ht_pos.le)))
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have h1 := hscale_rel k hk_ge2 (2 * t_l) (by positivity)
        ((lt_div_iff₀ hk_pos).mpr (by linarith))
      have h2 := mul_le_mul_of_nonneg_left (le_cdf_two_mul_invCdf ν hν0 h1l_pos h1l_lt)
        (mul_nonneg hD.le (Real.rpow_nonneg (Real.log_nonneg
          (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ k)) (1 + θ)))
      have hscale_k : D * (Real.log (k : ℝ)) ^ (1 + θ) * (1 / (l : ℝ)) ≤
          ProbabilityTheory.cdf ν (a k) :=
        h2.trans ((show (k : ℝ) * (2 * t_l) = a k by dsimp [a]; ring) ▸ h1)
      refine (setIntegral_mono_on (integrableOn_survival_pow ν l _ _)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) : IntegrableOn
          (fun _ : ℝ ↦ Real.exp (-D * (Real.log (k : ℝ)) ^ (1 + θ)))
          (Set.Ioc (a k) (a (k + 1)))) measurableSet_Ioc fun t ht ↦ ?_).trans_eq
        (by simp [Real.volume_real_Ioc_of_le hak, hlen])
      have hcdf_t := hscale_k.trans (monotone_cdf ν ht.1.le)
      have h1m : 1 - ProbabilityTheory.cdf ν t ≤
          Real.exp (-(D * (Real.log (k : ℝ)) ^ (1 + θ) * (1 / (l : ℝ)))) := by
        linarith [Real.add_one_le_exp (-(D * (Real.log (k : ℝ)) ^ (1 + θ) * (1 / (l : ℝ))))]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr (cdf_le_one ν t)) h1m l).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; field_simp [hl_pos.ne'])
  have hsum_tail : ∑ k ∈ Finset.Ico 2 (K + 1),
      2 * t_l * Real.exp (-D * Real.log (k : ℝ) ^ (1 + θ)) ≤
      2 * (∑' k : ℕ, Real.exp (-D * Real.log ((k : ℝ) + 2) ^ (1 + θ))) * t_l := by
    rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range, mul_assoc, mul_comm t_l]
    have hshift : (∑ m ∈ Finset.range (K + 1 - 2),
        Real.exp (-D * Real.log ((2 + m : ℕ) : ℝ) ^ (1 + θ))) =
        ∑ m ∈ Finset.range (K + 1 - 2), Real.exp (-D * Real.log ((m : ℝ) + 2) ^ (1 + θ)) :=
      Finset.sum_congr rfl fun m _ ↦ by simp [Nat.cast_add, add_comm]
    have hts := hshift ▸ (summable_exp_neg_mul_log_rpow hD hθ).sum_le_tsum _
      fun _ _ ↦ (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hts ht_pos.le)
      zero_le_two).trans_eq (mul_assoc _ _ _).symm
  refine (hle_surv.trans (hsum_adj ▸ Finset.sum_le_sum hterm_bd)).trans ?_
  calc
    ∑ k ∈ Finset.range (K + 1),
        (if k < 2 then 2 * t_l else 2 * t_l * Real.exp (-D * Real.log (k : ℝ) ^ (1 + θ)))
      ≤ (∑ _ ∈ Finset.range 2, (2 * t_l)) +
          ∑ k ∈ Finset.Ico 2 (K + 1), 2 * t_l * Real.exp (-D * Real.log (k : ℝ) ^ (1 + θ)) := by
        rcases le_or_gt (K + 1) 2 with hK2 | hK2
        · rw [Finset.Ico_eq_empty_of_le hK2, Finset.sum_empty, add_zero]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK2)
            fun _ _ _ ↦ by positivity
        · rw [Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le 2) hK2.le,
            Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 2 (K + 1)),
            ← Finset.range_eq_Ico]
          exact add_le_add (Finset.sum_le_sum fun k hk ↦ by simp [Finset.mem_range.mp hk])
            (Finset.sum_le_sum fun k hk ↦ by
              simp [show ¬ k < 2 by have := (Finset.mem_Ico.mp hk).1; omega])
    _ ≤ 4 * t_l + 2 * (∑' k : ℕ, Real.exp (-D * Real.log ((k : ℝ) + 2) ^ (1 + θ))) * t_l := by
        rw [show (∑ _ ∈ Finset.range 2, (2 * t_l)) = 4 * t_l by norm_num; ring]; gcongr
    _ = (4 + 2 * ∑' k : ℕ, Real.exp (-D * (Real.log ((k : ℝ) + 2)) ^ (1 + θ))) * t_l := by ring

/-- Conditional expectation and upper-tail bounds for order-statistic laws: under
`CdfLogScaling ν D x₀ θ` and `ν (Iic 0) = 0`, for any `lam > 0`, there exist `γ > 0` and `N₀ : ℕ`
such that for all `n ≥ N₀`, all `l ≥ γ * log n`, and any nonnegative `Z` with survival
`(1 - cdf ν x) ^ l`, the truncated tail is at most `exp (-lam * log n)` and
`E[Z | Z ≤ 2 * s_l] ∈ [γ⁻¹ * t_l, γ * t_l]`, where `t_l = invCdf ν (1 / l)` and
`s_l = invCdf ν (lam * Real.log n / l)`. -/
theorem lemma_z (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν0 : ν (Set.Iic 0) = 0)
    {D x₀ θ lam : ℝ} (hscale : CdfLogScaling ν D x₀ θ) (hlam : 0 < lam) :
    ∃ γ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l : ℕ, (l : ℝ) ≥ γ * Real.log n →
      (1 - ProbabilityTheory.cdf ν (2 * invCdf ν (lam * Real.log n / l))) ^ l ≤
        Real.exp (-lam * Real.log n) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ},
        AEMeasurable Z P → (∀ᵐ ω ∂P, 0 ≤ Z ω) →
        (∀ x ≥ 0, P.real {ω | x < Z ω} = (1 - ProbabilityTheory.cdf ν x) ^ l) →
        let t_l := invCdf ν (1 / l)
        let s_l := invCdf ν (lam * Real.log n / l)
        γ⁻¹ * t_l ≤ (∫ ω in {ω | Z ω ≤ 2 * s_l}, Z ω ∂P) / P.real {ω | Z ω ≤ 2 * s_l} ∧
          (∫ ω in {ω | Z ω ≤ 2 * s_l}, Z ω ∂P) / P.real {ω | Z ω ≤ 2 * s_l} ≤ γ * t_l := by
  obtain ⟨hD, hx₀, hθ, ⟨δ, hδ, hmono⟩, hscale_rel⟩ := hscale
  let eps : ℝ := min (δ / 4) (x₀ / 8)
  have heps_pos : 0 < eps := lt_min (by linarith) (by linarith)
  have heps_δ : 4 * eps ≤ δ := by linarith [min_le_left (δ / 4) (x₀ / 8)]
  have heps_x : 8 * eps ≤ x₀ := by linarith [min_le_right (δ / 4) (x₀ / 8)]
  let x₂ : ℝ := x₀ / 2 - 2 * eps; let x₁ : ℝ := x₀ / 2 - eps
  have hcdf_x₁_pos : 0 < ProbabilityTheory.cdf ν x₁ :=
    (cdf_nonneg ν x₂).trans_lt (hmono ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
      ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩ (by dsimp [x₂, x₁]; linarith))
  let z₁ : ℝ := ProbabilityTheory.cdf ν x₁ / 2
  have hz₁_pos : 0 < z₁ := div_pos hcdf_x₁_pos zero_lt_two
  have hz₁_lt : z₁ < ProbabilityTheory.cdf ν x₁ := by dsimp [z₁]; linarith
  have hinv_le_x₁ : ∀ z, z < ProbabilityTheory.cdf ν x₁ → invCdf ν z ≤ x₁ := fun z hz ↦ by
    by_cases hS : ({x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ z} : Set ℝ).Nonempty
    · exact csSup_le hS fun x hx ↦ le_of_not_gt fun hxx₁ ↦
        by linarith [hx.2, monotone_cdf ν hxx₁.le]
    · rw [invCdf_def, Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]; dsimp [x₁]; linarith
  let S_ser : ℝ := ∑' k : ℕ, Real.exp (-D * (Real.log ((k : ℝ) + 2)) ^ (1 + θ))
  let γ : ℝ := max 2 (max (lam / z₁) (max (4 * Real.exp 2) (4 * (2 + S_ser))))
  have hγ2 : 2 ≤ γ := le_max_left _ _; have hγ_pos : 0 < γ := by linarith
  refine ⟨γ, hγ_pos, max (Nat.ceil (Real.exp (3 / lam))) (Nat.ceil (Real.exp 1)) + 3,
    fun n hn l hl ↦ ?_⟩
  have hlog_n_gt_one : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
      ((Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) < n)))
  have hlam_log_ge_three : 3 ≤ lam * Real.log (n : ℝ) := (div_le_iff₀' hlam).mp
    ((Real.log_exp (3 / lam)) ▸ Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (3 / lam)) ≤ n))))
  have hl_ge_two : 2 ≤ l := by
    exact_mod_cast (by nlinarith : (2 : ℝ) ≤ γ * Real.log (n : ℝ)).trans hl
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have h1l_pos : 0 < 1 / (l : ℝ) := one_div_pos.mpr hl_pos
  have h1l_lt_one : 1 / (l : ℝ) < 1 :=
    (div_lt_one hl_pos).mpr (by exact_mod_cast (by omega : 1 < l))
  have hzl_pos : 0 < lam * Real.log (n : ℝ) / l := by positivity
  have hγ_z₁ : lam / z₁ ≤ γ := (le_max_left _ _).trans (le_max_right _ _)
  have hzl_le_z₁ : lam * Real.log (n : ℝ) / l ≤ z₁ := calc
    lam * Real.log (n : ℝ) / l ≤ lam * Real.log (n : ℝ) / (γ * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hl
    _ = lam / γ := by field_simp [(by linarith : Real.log (n : ℝ) ≠ 0)]
    _ ≤ z₁ := by rw [div_le_iff₀ hγ_pos, mul_comm]; exact (div_le_iff₀ hz₁_pos).mp hγ_z₁
  have hzl_lt_one : lam * Real.log (n : ℝ) / l < 1 :=
    hzl_le_z₁.trans_lt (hz₁_lt.trans_le (cdf_le_one ν x₁))
  set t_l : ℝ := invCdf ν (1 / (l : ℝ)); set s_l : ℝ := invCdf ν (lam * Real.log (n : ℝ) / l)
  have ht_pos : 0 < t_l := invCdf_pos ν hν0 h1l_pos h1l_lt_one
  have hs_pos : 0 < s_l := invCdf_pos ν hν0 hzl_pos hzl_lt_one
  have h2s_lt_x₀ : 2 * s_l < x₀ := by
    have := hinv_le_x₁ _ (hzl_le_z₁.trans_lt hz₁_lt); dsimp [x₁] at this; linarith
  have htail_bd : (1 - ProbabilityTheory.cdf ν (2 * s_l)) ^ l ≤
      Real.exp (-lam * Real.log (n : ℝ)) := by
    have hcdf_ge := le_cdf_two_mul_invCdf ν hν0 hzl_pos hzl_lt_one
    have h2 : 1 - ProbabilityTheory.cdf ν (2 * s_l) ≤
        Real.exp (-(lam * Real.log (n : ℝ) / l)) := by
      linarith [Real.add_one_le_exp (-(lam * Real.log (n : ℝ) / l))]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr (cdf_le_one ν _)) h2 l).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; field_simp [hl_pos.ne'])
  refine ⟨htail_bd, fun {Ω} _ P _ Z hZm hZnn hZtail ↦ ?_⟩
  have hexp_n_le : Real.exp (-lam * Real.log (n : ℝ)) ≤ Real.exp (-2) / 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h3 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp1.le
    calc
      Real.exp (-lam * Real.log (n : ℝ)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-2) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp (-2) / 2 := by nlinarith [Real.exp_pos (-2 : ℝ)]
  let A : Set Ω := {ω | Z ω ≤ 2 * s_l}
  have hA_null : NullMeasurableSet A P := hZm.nullMeasurableSet_preimage measurableSet_Iic
  have hPA_eq : P.real A = 1 - (1 - ProbabilityTheory.cdf ν (2 * s_l)) ^ l := by
    have hcompl := measureReal_compl₀ hA_null (μ := P)
    rw [probReal_univ, show Aᶜ = {ω | 2 * s_l < Z ω} by ext ω; simp [A],
      hZtail (2 * s_l) (by positivity)] at hcompl; linarith
  have hPA_ge : 1 / 2 ≤ P.real A := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0), htail_bd, hexp_n_le, hPA_eq]
  have hPA_pos : 0 < P.real A := by linarith
  have hlayer_exact := truncated_layer_cake_eq hZm hZnn (by positivity : 0 ≤ 2 * s_l) hZtail
  have hsurv_int := integrableOn_survival_pow ν l 0 (2 * s_l)
  have hsub_int : IntegrableOn (fun t : ℝ ↦
      (1 - ProbabilityTheory.cdf ν t) ^ l - (1 - ProbabilityTheory.cdf ν (2 * s_l)) ^ l)
      (Set.Ioc 0 (2 * s_l)) := hsurv_int.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hlow_int : γ⁻¹ * t_l ≤ ∫ ω in A, Z ω ∂P := by
    have hts : t_l ≤ s_l := invCdf_mono ν ⟨h1l_pos, h1l_lt_one⟩ ⟨hzl_pos, hzl_lt_one⟩
      (div_le_div_of_nonneg_right (by linarith) hl_pos.le)
    have hsplit : Set.Ioc 0 (2 * s_l) = Set.Ioc 0 (t_l / 2) ∪ Set.Ioc (t_l / 2) (2 * s_l) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by positivity) (by linarith)).symm
    have hI1 := hsub_int.mono_set (Set.Ioc_subset_Ioc_right (by linarith : t_l / 2 ≤ 2 * s_l))
    have hI2 := hsub_int.mono_set (Set.Ioc_subset_Ioc_left (by positivity : (0 : ℝ) ≤ t_l / 2))
    have hI2_nn : 0 ≤ ∫ t in Set.Ioc (t_l / 2) (2 * s_l),
        ((1 - ProbabilityTheory.cdf ν t) ^ l - (1 - ProbabilityTheory.cdf ν (2 * s_l)) ^ l) :=
      setIntegral_nonneg measurableSet_Ioc fun t ht ↦ sub_nonneg.mpr
        (pow_le_pow_left₀ (sub_nonneg.mpr (cdf_le_one ν _)) (by linarith [monotone_cdf ν ht.2]) l)
    have hI1_ge : Real.exp (-2) / 4 * t_l ≤ ∫ t in Set.Ioc 0 (t_l / 2),
        ((1 - ProbabilityTheory.cdf ν t) ^ l - (1 - ProbabilityTheory.cdf ν (2 * s_l)) ^ l) := by
      have hge := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
          IntegrableOn (fun _ : ℝ ↦ Real.exp (-2) / 2) (Set.Ioc 0 (t_l / 2)))
        hI1 measurableSet_Ioc fun t ht ↦ by
          have hcdf_le := (monotone_cdf ν ht.2).trans (cdf_half_invCdf_le ν hν0 h1l_pos h1l_lt_one)
          have hpow_ge := (one_sub_inv_pow_ge_exp_neg_two hl_ge_two).trans
            (pow_le_pow_left₀ (sub_nonneg.mpr h1l_lt_one.le)
              (by linarith : 1 - 1 / (l : ℝ) ≤ 1 - ProbabilityTheory.cdf ν t) l)
          linarith [htail_bd.trans hexp_n_le]
      simp only [setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le (by positivity : (0 : ℝ) ≤ t_l / 2), sub_zero] at hge
      linarith
    have hγ_inv : γ⁻¹ ≤ Real.exp (-2) / 4 := by
      have hγ_exp : 4 * Real.exp 2 ≤ γ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hexp2 : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [Real.exp_pos (-2 : ℝ)]
    rw [hlayer_exact, hsplit,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI1 hI2]
    exact (mul_le_mul_of_nonneg_right hγ_inv ht_pos.le).trans (by linarith)
  have hup_int : ∫ ω in A, Z ω ∂P ≤ (4 + 2 * S_ser) * t_l := by
    rw [hlayer_exact]
    exact (setIntegral_mono_on hsub_int hsurv_int measurableSet_Ioc fun t _ ↦
      sub_le_self _ (pow_nonneg (sub_nonneg.mpr (cdf_le_one ν _)) l)).trans
      (lemma_z_upper_integral ν hν0 hD hθ hscale_rel hl_pos h1l_pos h1l_lt_one hs_pos h2s_lt_x₀)
  have hγ_ser : 4 * (2 + S_ser) ≤ γ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨(le_div_iff₀ hPA_pos).mpr
    ((mul_le_of_le_one_right (by positivity) measureReal_le_one).trans hlow_int), ?_⟩
  rw [div_le_iff₀ hPA_pos]
  exact (hup_int.trans (mul_le_mul_of_nonneg_right (by linarith [hγ_ser] : 4 + 2 * S_ser ≤ γ / 2)
    ht_pos.le)).trans (by
      rw [mul_assoc, mul_comm t_l (P.real A), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hPA_ge, hγ_pos]) ht_pos.le)

/-- Specialization of `lemma_z` to the law `μ_min` of the minimum of `l` i.i.d. draws from `ν`. -/
theorem lemma_z_min (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν0 : ν (Set.Iic 0) = 0)
    {D x₀ θ lam : ℝ} (hscale : CdfLogScaling ν D x₀ θ) (hlam : 0 < lam) :
    ∃ γ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l : ℕ, (l : ℝ) ≥ γ * Real.log n →
      1 ≤ l ∧ ∀ [Nonempty (Fin l)],
        let μ_min : Measure ℝ := Measure.map
          (fun y : Fin l → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty y)
          (Measure.pi fun _ : Fin l ↦ ν)
        let t_l := invCdf ν (1 / l)
        let s_l := invCdf ν (lam * Real.log n / l)
        (1 - ProbabilityTheory.cdf ν (2 * s_l)) ^ l ≤ Real.exp (-lam * Real.log n) ∧
        γ⁻¹ * t_l ≤ (∫ x in {x | x ≤ 2 * s_l}, x ∂μ_min) / μ_min.real {x | x ≤ 2 * s_l} ∧
        (∫ x in {x | x ≤ 2 * s_l}, x ∂μ_min) / μ_min.real {x | x ≤ 2 * s_l} ≤ γ * t_l := by
  obtain ⟨γ, hγ, N₀, hmain⟩ := lemma_z ν hν0 hscale hlam
  refine ⟨max γ 1, lt_max_of_lt_left hγ, max N₀ (Nat.ceil (Real.exp 1) + 1), fun n hn l hl ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ n)))
  have hl1 : 1 ≤ l := by
    exact_mod_cast (by nlinarith [le_max_right γ 1] : (1 : ℝ) ≤ max γ 1 * Real.log n).trans hl
  refine ⟨hl1, fun {_} ↦ ?_⟩
  have hmain' := hmain n ((le_max_left _ _).trans hn) l
    ((mul_le_mul_of_nonneg_right (le_max_left γ 1) (by linarith : 0 ≤ Real.log n)).trans hl)
  let fmin : (Fin l → ℝ) → ℝ := fun y ↦ Finset.univ.inf' Finset.univ_nonempty y
  have hfmin_meas : Measurable fmin := by
    simp_rw [fmin, Finset.inf'_univ_eq_ciInf]; exact Measurable.iInf fun i ↦ measurable_pi_apply i
  let Ppi : Measure (Fin l → ℝ) := Measure.pi fun _ : Fin l ↦ ν
  have : IsProbabilityMeasure (Ppi.map fmin) :=
    (Measure.isProbabilityMeasure_map_iff (f := fmin) hfmin_meas.aemeasurable).mpr inferInstance
  have hae_nn : ∀ᵐ x ∂(Ppi.map fmin), 0 ≤ x := by
    have hpi_nn : ∀ᵐ y ∂Ppi, ∀ i : Fin l, 0 ≤ y i := by
      rw [ae_all_iff]; intro i; rw [ae_iff]
      have hpre : {a : Fin l → ℝ | ¬ 0 ≤ a i} = (fun y : Fin l → ℝ ↦ y i) ⁻¹' Set.Iio 0 := by
        ext; simp
      rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iio,
        (measurePreserving_eval (fun _ : Fin l ↦ ν) i).map_eq]
      exact measure_mono_null Set.Iio_subset_Iic_self hν0
    rw [ae_iff, show {a : ℝ | ¬ 0 ≤ a} = (Set.Ici 0)ᶜ from rfl,
      Measure.map_apply hfmin_meas measurableSet_Ici.compl]
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hpi_nn)
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ici, not_le, fmin,
      Finset.inf'_lt_iff] at hy
    obtain ⟨i, _, hi⟩ := hy; exact fun h ↦ hi.not_ge (h i)
  have htail : ∀ x ≥ 0, (Ppi.map fmin).real {y | x < y} = (1 - ProbabilityTheory.cdf ν x) ^ l := by
    intro x _
    rw [show {y : ℝ | x < y} = Set.Ioi x from rfl, measureReal_def,
      Measure.map_apply hfmin_meas measurableSet_Ioi]
    have hpre : fmin ⁻¹' Set.Ioi x =
        {y : Fin l → ℝ | x < Finset.univ.inf' Finset.univ_nonempty fun i ↦ id (y i)} := rfl
    rw [hpre, ← measureReal_def, TauCeti.Probability.measureReal_setOf_lt_min_iid
      (iIndepFun_pi fun _ ↦ aemeasurable_id)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin l ↦ ν) i).hasLaw) x, Fintype.card_fin]
  obtain ⟨htail_bd, hcond⟩ := hmain'
  obtain ⟨hlow, hup⟩ := hcond aemeasurable_id hae_nn htail
  have hγ_le := le_max_left γ 1; have ht_nn := invCdf_nonneg ν (1 / (l : ℝ))
  exact ⟨htail_bd, (mul_le_mul_of_nonneg_right (inv_anti₀ hγ hγ_le) ht_nn).trans hlow,
    hup.trans (mul_le_mul_of_nonneg_right hγ_le ht_nn)⟩

end LemmaZ

section ExplicitDistributions

/-- For `x ≥ 0`, the unit-rate exponential law satisfies `ccdf (expMeasure 1) x = Real.exp (-x)`. -/
theorem ccdf_expMeasure_one {x : ℝ} (hx : 0 ≤ x) :
    ccdf (ProbabilityTheory.expMeasure 1) x = Real.exp (-x) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [ccdf_eq_one_sub_cdf, ProbabilityTheory.cdf_expMeasure_eq zero_lt_one x, ite_eq_left hx]
  ring_nf

/-- For `y > 1`, the inverse CCDF of the unit-rate exponential law is `Real.log y`. -/
theorem invCcdf_expMeasure_one {y : ℝ} (hy : 1 < y) :
    invCcdf (ProbabilityTheory.expMeasure 1) y = Real.log y := by
  have hset : {x : ℝ | 0 < x ∧ 1 / y ≤ ccdf (ProbabilityTheory.expMeasure 1) x} =
      Set.Ioc 0 (Real.log y) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    refine ⟨fun ⟨hx, hccdf⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hlog⟩ ↦ ⟨hx, ?_⟩⟩
    · rw [ccdf_expMeasure_one hx.le] at hccdf
      have hlog := Real.log_le_log (one_div_pos.mpr (zero_lt_one.trans hy)) hccdf
      rw [one_div, Real.log_inv, Real.log_exp] at hlog; linarith
    · rw [ccdf_expMeasure_one hx.le, show (1 : ℝ) / y = Real.exp (-Real.log y) by
        rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hy), one_div]]
      exact Real.exp_le_exp.mpr (by linarith)
  rw [invCcdf_def, hset, csSup_Ioc (Real.log_pos hy)]

/-- The unit-rate exponential law satisfies CCDF scaling `(f_scale)` with `x₀ = 1` for `s > 0`. -/
theorem ccdf_expMeasure_one_scaling {s : ℝ} (hs : 0 < s) :
    ∃ C₀ > 0, ∀ a > 1, ∀ x > 1,
      ccdf (ProbabilityTheory.expMeasure 1) (a * x) ≤
        (C₀ / a ^ s) * ccdf (ProbabilityTheory.expMeasure 1) x := by
  refine ⟨Real.exp 1 * s ^ s, mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hs s),
    fun a ha x hx ↦ ?_⟩
  have ha_pos : 0 < a := zero_lt_one.trans ha; have hx_pos : 0 < x := zero_lt_one.trans hx
  rw [ccdf_expMeasure_one (mul_nonneg ha_pos.le hx_pos.le), ccdf_expMeasure_one hx_pos.le]
  have has_le : a ^ s * Real.exp (-a) ≤ s ^ s := by
    have hexp_as : a / s ≤ Real.exp (a / s) := by have := Real.add_one_le_exp (a / s); linarith
    have h2 : (a / s) ^ s ≤ Real.exp a := (Real.rpow_le_rpow (by positivity) hexp_as hs.le).trans_eq
      (by rw [← Real.exp_mul, div_mul_cancel₀ a hs.ne'])
    rw [Real.div_rpow ha_pos.le hs.le, div_le_iff₀ (Real.rpow_pos_of_pos hs s)] at h2
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos a)).mpr (by simpa [mul_comm] using h2)
  have htail_a : Real.exp (-(a - 1)) ≤ Real.exp 1 * s ^ s / a ^ s :=
    (le_div_iff₀ (Real.rpow_pos_of_pos ha_pos s)).mpr <| by
      rw [show Real.exp (-(a - 1)) * a ^ s = Real.exp 1 * (a ^ s * Real.exp (-a)) by
        rw [show -(a - 1) = 1 + -a by ring, Real.exp_add]; ring]
      exact mul_le_mul_of_nonneg_left has_le (Real.exp_pos 1).le
  rw [show -(a * x) = -(a - 1) * x + -x by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr (by nlinarith)).trans htail_a) (Real.exp_pos _).le

/-- Lebesgue measure restricted to `[0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_uniformUnit :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- The CDF of `volume.restrict (Set.Icc (0 : ℝ) 1)` equals `x` on `[0, 1]`. -/
theorem cdf_uniformUnit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) x = x := by
  have := isProbabilityMeasure_uniformUnit
  have hinter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hyx, hy0, _⟩ ↦ ⟨hy0, hyx⟩, fun ⟨hy0, hyx⟩ ↦ ⟨hyx, hy0, hyx.trans hx1⟩⟩
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic, hinter,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx0]

/-- The inverse CDF of `volume.restrict (Set.Icc (0 : ℝ) 1)` equals `z` on `(0, 1)`. -/
theorem invCdf_uniformUnit {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    invCdf (volume.restrict (Set.Icc (0 : ℝ) 1)) z = z := by
  have := isProbabilityMeasure_uniformUnit
  have hcdf_one : ∀ x ≥ (1 : ℝ),
      ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) x = 1 := fun x hx ↦
    le_antisymm (cdf_le_one _ x)
      ((cdf_uniformUnit zero_le_one le_rfl).symm.trans_le (monotone_cdf _ hx))
  have hset : {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) x ≤ z} =
      Set.Ioc 0 z := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    refine ⟨fun ⟨hx0, hle⟩ ↦ ?_, fun ⟨hx0, hxz⟩ ↦
      ⟨hx0, by rw [cdf_uniformUnit hx0.le (hxz.trans hz1.le)]; exact hxz⟩⟩
    by_cases hx1 : x ≤ 1
    · exact ⟨hx0, by rwa [cdf_uniformUnit hx0.le hx1] at hle⟩
    · exfalso; linarith [hcdf_one x (le_of_not_ge hx1)]
  rw [invCdf_def, hset, csSup_Ioc hz0]

/-- Inverse CDF for a power-law distribution `cdf ν x = x ^ (1 / δ)` on `(0, 1)` (`0 < δ`). -/
theorem invCdf_power_law (ν : Measure ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hcdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ProbabilityTheory.cdf ν x = x ^ (1 / δ))
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : invCdf ν z = z ^ δ := by
  have hy_mem : ((1 + z) / 2) ^ δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos (by linarith) δ, Real.rpow_lt_one (by linarith) (by linarith) hδ0⟩
  have hcdf_y : z < ProbabilityTheory.cdf ν (((1 + z) / 2) ^ δ) := by
    rw [hcdf _ hy_mem, ← Real.rpow_mul (by linarith), mul_one_div_cancel hδ0.ne', Real.rpow_one]
    linarith
  have hset : {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ z} = Set.Ioc 0 (z ^ δ) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    refine ⟨fun ⟨hx0, hle⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hxz⟩ ↦ ⟨hx0, ?_⟩⟩
    · have hx1 : x < 1 := by by_contra! hge; linarith [monotone_cdf ν (hy_mem.2.le.trans hge)]
      rw [hcdf x ⟨hx0, hx1⟩] at hle
      exact (le_of_eq (by rw [← Real.rpow_mul hx0.le, one_div_mul_cancel hδ0.ne',
        Real.rpow_one])).trans (Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hle hδ0.le)
    · rw [hcdf x ⟨hx0, hxz.trans_lt (Real.rpow_lt_one hz0.le hz1 hδ0)⟩]
      exact (Real.rpow_le_rpow hx0.le hxz (one_div_nonneg.mpr hδ0.le)).trans_eq
        (by rw [← Real.rpow_mul hz0.le, mul_one_div_cancel hδ0.ne', Real.rpow_one])
  rw [invCdf_def, hset, csSup_Ioc (Real.rpow_pos_of_pos hz0 δ)]

/-- Power-law CDF `x ^ (1 / δ)` on `(0, 1)` (`0 < δ < 1`) satisfies `CdfLogScaling`. -/
theorem cdfLogScaling_power_law (ν : Measure ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ProbabilityTheory.cdf ν x = x ^ (1 / δ)) :
    CdfLogScaling ν 1 1 (1 / δ - 1) := by
  have hθ : 0 < 1 / δ - 1 := sub_pos.mpr ((one_lt_div hδ0).mpr hδ1)
  have h1θ : 1 + (1 / δ - 1) = 1 / δ := by ring
  refine ⟨zero_lt_one, zero_lt_one, hθ, ⟨1 / 4, by norm_num, fun a ha b hb hab ↦ ?_⟩,
    fun k hk x hx0 hxk ↦ ?_⟩
  · have ha' : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb' : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rw [hcdf a ha', hcdf b hb']; exact Real.rpow_lt_rpow ha'.1.le hab (one_div_pos.mpr hδ0)
  · have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [hcdf x ⟨hx0, hxk.trans_le (div_le_self zero_le_one hk_ge1)⟩,
      hcdf ((k : ℝ) * x) ⟨mul_pos hk_pos hx0, (lt_div_iff₀' hk_pos).mp hxk⟩,
      Real.mul_rpow hk_pos.le hx0.le, one_mul, h1θ]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Real.log_nonneg hk_ge1)
      ((Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)) (one_div_nonneg.mpr hδ0.le))
      (Real.rpow_nonneg hx0.le _)

/-- Asymptotic power-law upper/lower bounds for `invCcdf` and CCDF scaling `(f_scale)`. -/
theorem invCcdf_heavy_tail_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A₁ A₂ x₀ s : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hx₀ : 0 < x₀) (hs : 1 < s)
    (htail : ∀ x ≥ x₀, A₁ / x ^ s ≤ ccdf ν x ∧ ccdf ν x ≤ A₂ / x ^ s) :
    (∃ γ₁ γ₂ z₀ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧
      ∀ z ≥ z₀, γ₁ * z ^ (1 / s) ≤ invCcdf ν z ∧ invCcdf ν z ≤ γ₂ * z ^ (1 / s)) ∧
    (∃ C₀ > 0, ∀ a > 1, ∀ x > x₀, ccdf ν (a * x) ≤ (C₀ / a ^ s) * ccdf ν x) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  refine ⟨⟨A₁ ^ (1 / s), A₂ ^ (1 / s), max 1 (max (x₀ ^ s / A₁) (x₀ ^ s / A₂)),
    Real.rpow_pos_of_pos hA₁ _, Real.rpow_pos_of_pos hA₂ _, fun z hz ↦ ?_⟩,
    ⟨A₂ / A₁, div_pos hA₂ hA₁, fun a ha x hx ↦ ?_⟩⟩
  · have hz_pos : 0 < z := zero_lt_one.trans_le ((le_max_left _ _).trans hz)
    have hzA₁ : x₀ ^ s ≤ A₁ * z :=
      (div_le_iff₀' hA₁).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hz)
    have hzA₂ : x₀ ^ s ≤ A₂ * z :=
      (div_le_iff₀' hA₂).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hz)
    have hx0_eq : x₀ = (x₀ ^ s) ^ (1 / s) := by
      rw [← Real.rpow_mul hx₀.le, mul_one_div_cancel hs0.ne', Real.rpow_one]
    let x₁ : ℝ := A₁ ^ (1 / s) * z ^ (1 / s)
    have hx₁_ge : x₀ ≤ x₁ := by
      rw [hx0_eq, show x₁ = (A₁ * z) ^ (1 / s) from (Real.mul_rpow hA₁.le hz_pos.le).symm]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le s) hzA₁ (one_div_nonneg.mpr hs0.le)
    have hx₁_mem : 1 / z ≤ ccdf ν x₁ := by
      have hx₁_pow : x₁ ^ s = A₁ * z := by
        rw [show x₁ = (A₁ * z) ^ (1 / s) from (Real.mul_rpow hA₁.le hz_pos.le).symm,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
      have hbd := (htail x₁ hx₁_ge).1; rwa [hx₁_pow, div_mul_eq_div_div, div_self hA₁.ne'] at hbd
    refine ⟨le_invCcdf_of_le_ccdf ν (hx₀.trans_le hx₁_ge) hz_pos hx₁_mem,
      csSup_le ⟨x₁, hx₀.trans_le hx₁_ge, hx₁_mem⟩ fun x hx ↦ le_of_not_gt fun hgt ↦ ?_⟩
    have hx₂_eq : A₂ ^ (1 / s) * z ^ (1 / s) = (A₂ * z) ^ (1 / s) :=
      (Real.mul_rpow hA₂.le hz_pos.le).symm
    have hx₂_ge : x₀ ≤ (A₂ * z) ^ (1 / s) := by
      rw [hx0_eq]; exact Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le s) hzA₂
        (one_div_nonneg.mpr hs0.le)
    have hx_ge : x₀ ≤ x := hx₂_ge.trans (hx₂_eq ▸ hgt.le)
    have hpow_gt : A₂ * z < x ^ s := by
      have h1 : ((A₂ * z) ^ (1 / s)) ^ s = A₂ * z := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
      exact h1 ▸ Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) (hx₂_eq ▸ hgt) hs0
    exact ((htail x hx_ge).2.trans_lt (by
      rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos (hx₀.trans_le hx_ge) s) hz_pos, one_mul]
      exact hpow_gt)).not_ge hx.2
  · have h1 := (htail (a * x) (by nlinarith)).2
    have h2 := (htail x hx.le).1
    rw [Real.mul_rpow (zero_lt_one.trans ha).le (hx₀.trans hx).le] at h1
    have hdiv : A₂ / (a ^ s * x ^ s) = ((A₂ / A₁) / a ^ s) * (A₁ / x ^ s) := by
      field_simp [hA₁.ne', (Real.rpow_pos_of_pos (zero_lt_one.trans ha) s).ne',
        (Real.rpow_pos_of_pos (hx₀.trans hx) s).ne']
    exact h1.trans (hdiv ▸ mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Heavy-tailed CCDF scaling wrapper (`f_scale`) for convenience. -/
theorem ccdf_heavy_tail_scaling (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A₁ A₂ x₀ s : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hx₀ : 0 < x₀) (hs : 1 < s)
    (htail : ∀ x ≥ x₀, A₁ / x ^ s ≤ ccdf ν x ∧ ccdf ν x ≤ A₂ / x ^ s) :
    ∃ C₀ > 0, ∀ a > 1, ∀ x > x₀, ccdf ν (a * x) ≤ (C₀ / a ^ s) * ccdf ν x :=
  (invCcdf_heavy_tail_bounds ν hA₁ hA₂ hx₀ hs htail).2

end ExplicitDistributions

end Papers.arxiv_2609_26162
