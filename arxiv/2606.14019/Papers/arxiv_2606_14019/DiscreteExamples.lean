module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Cecilia
   Castro, "Tail representations for absolute, signed-power, inverse, and logarithmic moments",
   arXiv:2606.14019 (v2), https://arxiv.org/abs/2606.14019. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14019.DiscreteTail
public import TauCeti.Probability.Distributions.Skellam.Basic
public import TauCeti.Probability.Distributions.Skellam.Cdf
public import TauCeti.Probability.Distributions.Skellam.Transforms
public import TauCeti.Probability.Distributions.Zipf.Basic
public import TauCeti.Probability.Distributions.Zipf.Cdf
public import TauCeti.Probability.Distributions.Zipf.Moments
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Discrete Tail-Sum Examples: Four-Point, Zeta, and Skellam Laws

This module formalizes Sections 3.4, 3.5, and 3.6 (Examples 3.4, 3.5, and 3.6, together with
Table 1, `\label{tab:skellam}`) of Roberto Vila, Eduardo Nakano, and Cecilia Castro, *Tail
representations for absolute, signed-power, inverse, and logarithmic moments*
(`arXiv:2606.14019v2`).

## Main definitions and results

* `fourPointMeasure`, `fourPointMeasure_masses`, `fourPointUpperTails`, `fourPointLowerTails`,
  `posMoment_fourPointMeasure`, `negMoment_fourPointMeasure`,
  `integral_id_fourPointMeasure`, `absMoment_fourPointMeasure`: exact evaluation of the upper and
  lower discrete tail probabilities, one-sided first moments $M_1^+(X) = 1.60$ and
  $M_1^-(X) = 0.85$, mean $\mathbb{E}[X] = 0.75$, and absolute first moment
  $\mathbb{E}[|X|] = 2.45$ for the four-point distribution on $\{-3, -1, 2, 4\}$ (Example 3.4).
* `integrable_rpow_zipfMeasure_iff`, `integral_rpow_zipfMeasure`,
  `lintegral_rpow_zipfMeasure_of_ge`, `zipfMeasure_real_Ioi_eq_tsum`,
  `tendsto_zipfMeasure_real_Ioi_div_rpow`,
  `integrable_rpow_zipfMeasure_iff_summable_tail`: real-order moment existence threshold
  $p < \alpha - 1$, closed form $\zeta(\alpha - p) / \zeta(\alpha)$, divergence at
  $p \ge \alpha - 1$, tail-series formula and asymptotic
  $\mathbb{P}(Y > k) \sim k^{1-\alpha} / ((\alpha - 1)\zeta(\alpha))$, and agreement with
  Corollary 3.3 for the zeta distribution (Example 3.5).
* `tsum_tail_sub_skellamMeasure`, `tsum_tail_sub_poisson_diff`,
  `posMoment_skellamMeasure_eq_tsum_tail`, `negMoment_skellamMeasure_eq_tsum_tail`,
  `posMoment_skellamMeasure_symm`, `posMoment_skellamMeasure_three_three_eq_negMoment`,
  `integral_skellamMeasure_three_three`, `posMoment_sub_negMoment_skellamMeasure_one_two`,
  `integral_skellamMeasure_one_two`: exact Skellam tail-sum identity
  $\sum_{k=0}^\infty \mathbb{P}(X > k) - \sum_{k=1}^\infty \mathbb{P}(X \le -k) =
  \lambda_1 - \lambda_2$, its independent-Poisson difference specialization, and the exact
  one-sided tail-sum representations, symmetry, and mean relations of Table 1 for
  $(\lambda_1, \lambda_2) = (3, 3)$ and $(1, 2)$ (Example 3.6 and Table 1).

All proofs are complete under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_14019

/-! ### Section 3.4: A four-point distribution (Example 3.4, `ex:four-point`) -/

/-- The four-point integer-supported probability distribution on $\mathbb{R}$ from Example 3.4:
$\mathbb{P}(X = -3) = 0.20$, $\mathbb{P}(X = -1) = 0.25$, $\mathbb{P}(X = 2) = 0.30$, and
$\mathbb{P}(X = 4) = 0.25$. -/
def fourPointMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 5) • Measure.dirac (-3 : ℝ) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal (3 / 10) • Measure.dirac (2 : ℝ) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (4 : ℝ)

theorem fourPointMeasure_def :
    fourPointMeasure =
      ENNReal.ofReal (1 / 5) • Measure.dirac (-3 : ℝ) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (-1 : ℝ) +
        ENNReal.ofReal (3 / 10) • Measure.dirac (2 : ℝ) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (4 : ℝ) := by rfl

private lemma fourPointMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    fourPointMeasure s =
      ENNReal.ofReal (1 / 5) * s.indicator 1 (-3 : ℝ) +
        ENNReal.ofReal (1 / 4) * s.indicator 1 (-1 : ℝ) +
        ENNReal.ofReal (3 / 10) * s.indicator 1 (2 : ℝ) +
        ENNReal.ofReal (1 / 4) * s.indicator 1 (4 : ℝ) := by
  rw [fourPointMeasure_def]
  simp [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

private lemma fourPointMeasure_real_apply {s : Set ℝ} (hs : MeasurableSet s) :
    fourPointMeasure.real s =
      (1 / 5 : ℝ) * s.indicator 1 (-3 : ℝ) +
        (1 / 4 : ℝ) * s.indicator 1 (-1 : ℝ) +
        (3 / 10 : ℝ) * s.indicator 1 (2 : ℝ) +
        (1 / 4 : ℝ) * s.indicator 1 (4 : ℝ) := by
  rw [measureReal_def, fourPointMeasure_apply hs]
  have hind (x : ℝ) : (s.indicator (1 : ℝ → ℝ≥0∞) x).toReal = s.indicator (1 : ℝ → ℝ) x := by
    by_cases hx : x ∈ s <;> simp [hx]
  have hfin (c : ℝ) (x : ℝ) : ENNReal.ofReal c * s.indicator 1 x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases hx : x ∈ s <;> simp [hx])
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin _ _, hfin _ _⟩,
      hfin _ _⟩) (hfin _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin _ _, hfin _ _⟩) (hfin _ _),
    ENNReal.toReal_add (hfin _ _) (hfin _ _)]
  simp only [ENNReal.toReal_mul, hind,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 5),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 10)]

instance instIsProbabilityMeasureFourPointMeasure : IsProbabilityMeasure fourPointMeasure := by
  constructor
  rw [fourPointMeasure_apply MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Point masses of `fourPointMeasure` matching the table in Example 3.4:
$(0.20, 0.25, 0.30, 0.25)$ at $(-3, -1, 2, 4)$. -/
theorem fourPointMeasure_masses :
    fourPointMeasure.real {(-3 : ℝ)} = 1 / 5 ∧
      fourPointMeasure.real {(-1 : ℝ)} = 1 / 4 ∧
      fourPointMeasure.real {(2 : ℝ)} = 3 / 10 ∧
      fourPointMeasure.real {(4 : ℝ)} = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [fourPointMeasure_real_apply (measurableSet_singleton _)]
    norm_num

/-- Nonzero upper-tail probabilities $(\mathbb{P}(X > 0), \mathbb{P}(X > 1), \mathbb{P}(X > 2),
\mathbb{P}(X > 3)) = (0.55, 0.55, 0.25, 0.25)$ in Example 3.4, with $\mathbb{P}(X > k) = 0$ for
all $k \ge 4$. -/
theorem fourPointUpperTails :
    fourPointMeasure.real (Ioi 0) = 11 / 20 ∧
      fourPointMeasure.real (Ioi 1) = 11 / 20 ∧
      fourPointMeasure.real (Ioi 2) = 1 / 4 ∧
      fourPointMeasure.real (Ioi 3) = 1 / 4 ∧
      ∀ k : ℕ, 4 ≤ k → fourPointMeasure.real (Ioi (k : ℝ)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fourPointMeasure_real_apply measurableSet_Ioi]
    norm_num [Set.indicator_of_mem, Set.indicator_of_notMem]
  · rw [fourPointMeasure_real_apply measurableSet_Ioi]
    norm_num [Set.indicator_of_mem, Set.indicator_of_notMem]
  · rw [fourPointMeasure_real_apply measurableSet_Ioi]
    norm_num [Set.indicator_of_mem, Set.indicator_of_notMem]
  · rw [fourPointMeasure_real_apply measurableSet_Ioi]
    norm_num [Set.indicator_of_mem, Set.indicator_of_notMem]
  · intro k hk
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    rw [fourPointMeasure_real_apply measurableSet_Ioi]
    have h1 : (-3 : ℝ) ∉ Ioi (k : ℝ) := not_lt.mpr (by linarith)
    have h2 : (-1 : ℝ) ∉ Ioi (k : ℝ) := not_lt.mpr (by linarith)
    have h3 : (2 : ℝ) ∉ Ioi (k : ℝ) := not_lt.mpr (by linarith)
    have h4 : (4 : ℝ) ∉ Ioi (k : ℝ) := not_lt.mpr hk4
    simp [h1, h2, h3, h4]

/-- Nonzero lower-tail CDF values $(F_X(-1), F_X(-2), F_X(-3)) = (0.45, 0.20, 0.20)$ in
Example 3.4, with $F_X(-k) = 0$ for all $k \ge 4$. -/
theorem fourPointLowerTails :
    cdf fourPointMeasure (-1) = 9 / 20 ∧
      cdf fourPointMeasure (-2) = 1 / 5 ∧
      cdf fourPointMeasure (-3) = 1 / 5 ∧
      ∀ k : ℕ, 4 ≤ k → cdf fourPointMeasure (-(k : ℝ)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cdf_eq_real, fourPointMeasure_real_apply measurableSet_Iic]
    norm_num [Set.indicator_of_mem, Set.indicator_of_notMem]
  · rw [cdf_eq_real, fourPointMeasure_real_apply measurableSet_Iic]
    norm_num [Set.indicator_of_mem, Set.indicator_of_notMem]
  · rw [cdf_eq_real, fourPointMeasure_real_apply measurableSet_Iic]
    norm_num [Set.indicator_of_mem, Set.indicator_of_notMem]
  · intro k hk
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    rw [cdf_eq_real, fourPointMeasure_real_apply measurableSet_Iic]
    have h1 : (-3 : ℝ) ∉ Iic (-(k : ℝ)) := not_le.mpr (by linarith)
    have h2 : (-1 : ℝ) ∉ Iic (-(k : ℝ)) := not_le.mpr (by linarith)
    have h3 : (2 : ℝ) ∉ Iic (-(k : ℝ)) := not_le.mpr (by linarith)
    have h4 : (4 : ℝ) ∉ Iic (-(k : ℝ)) := not_le.mpr (by linarith)
    simp [h1, h2, h3, h4]

private lemma ae_int_fourPointMeasure : ∀ᵐ x ∂fourPointMeasure, ∃ n : ℤ, x = (n : ℝ) := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ ∃ n : ℤ, x = (n : ℝ)} ⊆ ({(-3 : ℝ), -1, 2, 4} : Set ℝ)ᶜ := by
    intro x hx hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hx ⟨-3, by norm_num⟩
    · exact hx ⟨-1, by norm_num⟩
    · exact hx ⟨2, by norm_num⟩
    · exact hx ⟨4, by norm_num⟩
  refine measure_mono_null hsub ?_
  have hmeas : MeasurableSet (({(-3 : ℝ), -1, 2, 4} : Set ℝ)ᶜ) :=
    ((measurableSet_singleton _).union
      ((measurableSet_singleton _).union
        ((measurableSet_singleton _).union (measurableSet_singleton _)))).compl
  rw [fourPointMeasure_apply hmeas]
  simp [Set.indicator_of_notMem]

private lemma integrable_of_continuous_fourPointMeasure {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f fourPointMeasure := by
  refine Integrable.of_bound hf.aestronglyMeasurable
    (max (max ‖f (-3)‖ ‖f (-1)‖) (max ‖f 2‖ ‖f 4‖)) ?_
  rw [eventually_iff, mem_ae_iff]
  have hsub : {x : ℝ | ¬ ‖f x‖ ≤ max (max ‖f (-3)‖ ‖f (-1)‖) (max ‖f 2‖ ‖f 4‖)} ⊆
      ({(-3 : ℝ), -1, 2, 4} : Set ℝ)ᶜ := by
    intro x hx hmem
    apply hx
    rcases hmem with rfl | rfl | rfl | rfl
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine measure_mono_null hsub ?_
  have hmeas : MeasurableSet (({(-3 : ℝ), -1, 2, 4} : Set ℝ)ᶜ) :=
    ((measurableSet_singleton _).union
      ((measurableSet_singleton _).union
        ((measurableSet_singleton _).union (measurableSet_singleton _)))).compl
  rw [fourPointMeasure_apply hmeas]
  simp [Set.indicator_of_notMem]

/-- **Example 3.4 (`ex:four-point`, positive first moment $M_1^+(X) = 1.60$).** -/
theorem posMoment_fourPointMeasure :
    posMoment fourPointMeasure id 1 = 8 / 5 := by
  have hint : Integrable (fun x : ℝ ↦ (id x)⁺ ^ (1 : ℝ)) fourPointMeasure := by
    simp only [id_eq, Real.rpow_one, posPart_def]
    exact integrable_of_continuous_fourPointMeasure (continuous_id.sup continuous_const)
  rw [posMoment_eq_tsum_cdf_of_int aemeasurable_id ae_int_fourPointMeasure zero_lt_one hint]
  simp only [Measure.map_id, deltaPow_one, one_mul, ← Measure.measureReal_Ioi_eq_one_sub_cdf]
  rw [tsum_eq_sum (s := Finset.range 4) fun k hk ↦
    fourPointUpperTails.2.2.2.2 k (by simpa [Finset.mem_range] using hk)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  rw [fourPointUpperTails.1, fourPointUpperTails.2.1, fourPointUpperTails.2.2.1,
    fourPointUpperTails.2.2.2.1]
  norm_num

/-- **Example 3.4 (`ex:four-point`, negative first moment $M_1^-(X) = 0.85$).** -/
theorem negMoment_fourPointMeasure :
    negMoment fourPointMeasure id 1 = 17 / 20 := by
  have hint : Integrable (fun x : ℝ ↦ (id x)⁻ ^ (1 : ℝ)) fourPointMeasure := by
    simp only [id_eq, Real.rpow_one, negPart_def]
    exact integrable_of_continuous_fourPointMeasure (continuous_neg.sup continuous_const)
  rw [negMoment_eq_tsum_cdf_of_int aemeasurable_id ae_int_fourPointMeasure zero_lt_one hint,
    ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  simp only [Measure.map_id, Equiv.pnatEquivNat, Equiv.coe_fn_symm_mk, deltaPow_one, one_mul]
  rw [tsum_eq_sum (s := Finset.range 3) fun k hk ↦ by
    have hk3 : 3 ≤ k := by simpa [Finset.mem_range] using hk
    simpa [Nat.cast_add, Nat.cast_one] using fourPointLowerTails.2.2.2 (k + 1) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [fourPointLowerTails.1, fourPointLowerTails.2.1, fourPointLowerTails.2.2.1]

/-- **Example 3.4 (`ex:four-point`, mean $\mathbb{E}[X] = 1.60 - 0.85 = 0.75$).** -/
theorem integral_id_fourPointMeasure :
    (∫ x, x ∂fourPointMeasure) = 3 / 4 := by
  have hAbs : Integrable (fun x : ℝ ↦ |id x| ^ (1 : ℝ)) fourPointMeasure := by
    simp only [id_eq, Real.rpow_one]
    exact integrable_of_continuous_fourPointMeasure continuous_abs
  have hs := signedMoment_eq_sub aemeasurable_id zero_lt_one hAbs
  rw [posMoment_fourPointMeasure, negMoment_fourPointMeasure] at hs
  simp only [signedMoment_def, signedPower_one, id_eq] at hs
  linarith

/-- **Example 3.4 (`ex:four-point`, absolute first moment
$\mathbb{E}[|X|] = 1.60 + 0.85 = 2.45$).** -/
theorem absMoment_fourPointMeasure :
    absMoment fourPointMeasure id 1 = 49 / 20 := by
  have hAbs : Integrable (fun x : ℝ ↦ |id x| ^ (1 : ℝ)) fourPointMeasure := by
    simp only [id_eq, Real.rpow_one]
    exact integrable_of_continuous_fourPointMeasure continuous_abs
  rw [absMoment_eq_add aemeasurable_id zero_lt_one hAbs, posMoment_fourPointMeasure,
    negMoment_fourPointMeasure]
  norm_num

/-! ### Section 3.5: Zeta distribution (Example 3.5, `ex:zeta`) -/

private lemma zipfWeightReal_succ_mul_rpow (α p : ℝ) (n : ℕ) :
    zipfWeightReal α (n + 1) * ((n + 1 : ℕ) : ℝ) ^ p =
      ((n + 1 : ℕ) : ℝ) ^ (p - α) / (riemannZeta α).re := by
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [zipfWeightReal_def, sub_eq_neg_add, Real.rpow_add hn]
  ring

/-- **Example 3.5 (`ex:zeta`, exact real-order moment existence criterion).**
For the zeta distribution `zipfMeasure α` with $\alpha > 1$ and any real exponent $p$,
$\mathbb{E}[Y^p] < \infty$ if and only if $p < \alpha - 1$. -/
theorem integrable_rpow_zipfMeasure_iff {α p : ℝ} (hα : 1 < α) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (zipfMeasure α) ↔ p < α - 1 := by
  rw [zipfMeasure_eq_sum_dirac hα, integrable_sum_dirac_iff (zipfWeight_ne_top α),
    ← summable_nat_add_iff 1]
  have hcongr : (fun n : ℕ ↦ (zipfWeight α (n + 1)).toReal * ‖((n + 1 : ℕ) : ℝ) ^ p‖) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (p - α) / (riemannZeta α).re := by
    ext n
    rw [zipfWeight_toReal hα, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) p),
      zipfWeightReal_succ_mul_rpow]
  rw [hcongr, summable_div_const_iff (riemannZeta_re_pos_of_one_lt hα).ne',
    summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (p - α)) 1, Real.summable_nat_rpow]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Example 3.5 (`ex:zeta`, closed-form real-order moment $\zeta(\alpha - p) / \zeta(\alpha)$).**
When $\alpha > 1$, $p > 0$, and $p < \alpha - 1$,
$$\mathbb{E}[Y^p] = \frac{\zeta(\alpha - p)}{\zeta(\alpha)}.$$ -/
theorem integral_rpow_zipfMeasure {α p : ℝ} (hp : 0 < p) (hpα : p < α - 1) :
    (∫ k : ℕ, (k : ℝ) ^ p ∂zipfMeasure α) =
      (riemannZeta (α - p : ℝ)).re / (riemannZeta α).re := by
  have hα : 1 < α := by linarith
  have hterm (k : ℕ) : zipfWeightReal α k * (k : ℝ) ^ p =
      (k : ℝ) ^ (-(α - p)) / (riemannZeta α).re := by
    rcases k with _ | n
    · rw [Nat.cast_zero, zipfWeightReal_zero (by linarith : α ≠ 0), zero_mul,
        Real.zero_rpow (by linarith : -(α - p) ≠ 0), zero_div]
    · rw [zipfWeightReal_succ_mul_rpow, neg_sub]
  rw [zipfMeasure_eq_sum_dirac hα, integral_sum_dirac (zipfWeight_ne_top α)]
  simp_rw [smul_eq_mul, zipfWeight_toReal hα, hterm]
  rw [tsum_div_const, (hasSum_nat_rpow_neg_riemannZeta_re (by linarith : 1 < α - p)).tsum_eq]

/-- **Example 3.5 (`ex:zeta`, divergence when $p \ge \alpha - 1$).**
When $\alpha > 1$ and $\alpha - 1 \le p$, the extended-valued moment equals $\infty$. -/
theorem lintegral_rpow_zipfMeasure_of_ge {α p : ℝ} (hα : 1 < α) (hpα : α - 1 ≤ p) :
    (∫⁻ k : ℕ, ENNReal.ofReal ((k : ℝ) ^ p) ∂zipfMeasure α) = ⊤ := by
  by_contra hne
  have hlt : (∫⁻ k : ℕ, ENNReal.ofReal ((k : ℝ) ^ p) ∂zipfMeasure α) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (zipfMeasure α) := by
    refine ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) p)]
    exact hlt
  have hlt' := (integrable_rpow_zipfMeasure_iff hα).mp hint
  linarith

/-- **Example 3.5 (`ex:zeta`, tail-probability series formula).**
For $\alpha > 1$ and $k \in \mathbb{N}$,
$$\mathbb{P}(Y > k) = \frac{1}{\zeta(\alpha)} \sum_{j=0}^\infty (j + k + 1)^{-\alpha}.$$ -/
theorem zipfMeasure_real_Ioi_eq_tsum {α : ℝ} (hα : 1 < α) (k : ℕ) :
    (zipfMeasure α).real (Ioi k) =
      (1 / (riemannZeta α).re) * ∑' j : ℕ, ((j + k + 1 : ℕ) : ℝ) ^ (-α) := by
  have : IsProbabilityMeasure (zipfMeasure α) := isProbabilityMeasure_zipfMeasure hα
  have hsum : HasSum (fun n : ℕ ↦ (n : ℝ) ^ (-α) / (riemannZeta α).re) 1 :=
    (hasSum_zipfWeightReal hα).congr_fun fun n ↦ (zipfWeightReal_def α n).symm
  have hcompl : (zipfMeasure α).real (Ioi k) = 1 - (zipfMeasure α).real (Iic k) := by
    have hset : (Ioi k : Set ℕ) = (Iic k)ᶜ := by ext n; simp
    rw [hset, measureReal_compl measurableSet_Iic, probReal_univ]
  have hIic : Finset.Iic k = Finset.range (k + 1) := by ext n; simp
  have htsum_eq : 1 - ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ (-α) / (riemannZeta α).re =
      ∑' j : ℕ, ((j + k + 1 : ℕ) : ℝ) ^ (-α) / (riemannZeta α).re := by
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add (k + 1), add_sub_cancel_left]
    exact tsum_congr fun j ↦ by rw [Nat.add_assoc]
  rw [hcompl, zipfMeasure_real_Iic hα k, hIic, htsum_eq, tsum_div_const, div_eq_inv_mul, one_div]

private lemma integral_Ioi_rpow_neg {α a : ℝ} (hα : 1 < α) (ha : 0 < a) :
    ∫ t in Ioi a, t ^ (-α) = a ^ (1 - α) / (α - 1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -α < -1) ha]
  have h1 : -α + 1 = 1 - α := by ring
  have hne1 : 1 - α ≠ 0 := by linarith
  have hne2 : α - 1 ≠ 0 := by linarith
  rw [h1]
  field_simp [hne1, hne2]
  ring

private lemma tsum_shift_rpow_neg_bounds {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (1 - α) / (α - 1) ≤ ∑' j : ℕ, ((j + k + 1 : ℕ) : ℝ) ^ (-α) ∧
      (∑' j : ℕ, ((j + k + 1 : ℕ) : ℝ) ^ (-α)) ≤ (k : ℝ) ^ (1 - α) / (α - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hanti_k : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Ici (k : ℝ)) := fun x hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (hk_pos.trans_le hx) hxy (by linarith)
  have hanti_k1 : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Ici ((k + 1 : ℕ) : ℝ)) :=
    hanti_k.mono (Ici_subset_Ici.mpr (by exact_mod_cast Nat.le_succ k))
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-α)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Ioi (k : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) hk_pos
  have hlow := AntitoneOn.integral_le_tsum_comp_add (k + 1) hanti_k1 hsum
    (fun t ht ↦ Real.rpow_nonneg (hk1_pos.trans ht).le _)
  have hhigh := AntitoneOn.tsum_comp_add_le_integral k hanti_k hint
    (fun t ht ↦ Real.rpow_nonneg (hk_pos.trans ht).le _)
  rw [integral_Ioi_rpow_neg hα hk1_pos] at hlow
  rw [integral_Ioi_rpow_neg hα hk_pos] at hhigh
  exact ⟨by simpa only [Nat.add_assoc] using hlow, hhigh⟩

/-- **Example 3.5 (`ex:zeta`, tail-probability asymptotic).**
For $\alpha > 1$, as $k \to \infty$,
$$\mathbb{P}(Y > k) \sim \frac{k^{1-\alpha}}{(\alpha - 1)\zeta(\alpha)}.$$ -/
theorem tendsto_zipfMeasure_real_Ioi_div_rpow {α : ℝ} (hα : 1 < α) :
    Tendsto (fun k : ℕ ↦ (zipfMeasure α).real (Ioi k) /
      ((k : ℝ) ^ (1 - α) / ((α - 1) * (riemannZeta α).re))) atTop (𝓝 1) := by
  have hζ : 0 < (riemannZeta α).re := riemannZeta_re_pos_of_one_lt hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hinv0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (k : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv0
  have hlow_lim : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹) ^ (1 - α)) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 - α)) 1 :=
      ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)
    have hcomp := hc.tendsto.comp hinv
    rw [Real.one_rpow] at hcomp
    exact hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hpow_pos : 0 < (k : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hk_pos _
    have hb := (tsum_shift_rpow_neg_bounds hα hk).1
    have hratio : ((k + 1 : ℕ) : ℝ) ^ (1 - α) / (k : ℝ) ^ (1 - α) =
        (1 + (k : ℝ)⁻¹) ^ (1 - α) := by
      rw [← Real.div_rpow (by positivity) hk_pos.le]
      congr 1
      push_cast
      field_simp [hk_pos.ne']
    rw [zipfMeasure_real_Ioi_eq_tsum hα k]
    have hden_pos : 0 < (k : ℝ) ^ (1 - α) / ((α - 1) * (riemannZeta α).re) := by positivity
    rw [le_div_iff₀ hden_pos]
    calc (1 + (k : ℝ)⁻¹) ^ (1 - α) * ((k : ℝ) ^ (1 - α) / ((α - 1) * (riemannZeta α).re))
        = (1 / (riemannZeta α).re) * (((k + 1 : ℕ) : ℝ) ^ (1 - α) / (α - 1)) := by
            rw [← hratio]
            field_simp [hpow_pos.ne', hα1.ne', hζ.ne']
      _ ≤ (1 / (riemannZeta α).re) * ∑' j : ℕ, ((j + k + 1 : ℕ) : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hb := (tsum_shift_rpow_neg_bounds hα hk).2
    rw [zipfMeasure_real_Ioi_eq_tsum hα k]
    have hden_pos : 0 < (k : ℝ) ^ (1 - α) / ((α - 1) * (riemannZeta α).re) := by positivity
    rw [div_le_iff₀ hden_pos, one_mul]
    calc (1 / (riemannZeta α).re) * ∑' j : ℕ, ((j + k + 1 : ℕ) : ℝ) ^ (-α)
        ≤ (1 / (riemannZeta α).re) * ((k : ℝ) ^ (1 - α) / (α - 1)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (k : ℝ) ^ (1 - α) / ((α - 1) * (riemannZeta α).re) := by
            field_simp [hα1.ne', hζ.ne']

/-- **Example 3.5 (`ex:zeta`, agreement with Corollary 3.3).**
Applying Corollary 3.3 (`integrable_rpow_iff_summable_tail_of_nat`) to `zipfMeasure α` confirms
that both the weighted tail series $\sum_{k=1}^\infty k^{p-1} \mathbb{P}(Y > k)$ and the moment
$\mathbb{E}[Y^p]$ converge if and only if $p < \alpha - 1$. -/
theorem integrable_rpow_zipfMeasure_iff_summable_tail {α p : ℝ} (hα : 1 < α) (hp : 0 < p) :
    (Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (zipfMeasure α) ↔
        Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (p - 1) * (zipfMeasure α).real (Ioi (k : ℕ)))) ∧
      (Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (p - 1) * (zipfMeasure α).real (Ioi (k : ℕ))) ↔
        p < α - 1) := by
  have : IsProbabilityMeasure (zipfMeasure α) := isProbabilityMeasure_zipfMeasure hα
  have hcor := integrable_rpow_iff_summable_tail_of_nat (P := zipfMeasure α)
    (Y := fun n : ℕ ↦ (n : ℝ)) (measurable_of_countable _).aemeasurable
    (ae_of_all _ fun n ↦ ⟨n, rfl⟩) hp
  have hset (k : ℕ+) : {n : ℕ | (k : ℝ) < (n : ℝ)} = Ioi (k : ℕ) := by
    ext n; simp
  simp_rw [hset] at hcor
  exact ⟨hcor, hcor.symm.trans (integrable_rpow_zipfMeasure_iff hα)⟩

/-! ### Section 3.6: Skellam distribution (Example 3.6, `ex:skellam`, and Table 1, `tab:skellam`) -/

private lemma integrable_intCast_skellamMeasure (r₁ r₂ : ℝ≥0) :
    Integrable (fun k : ℤ ↦ (k : ℝ)) (skellamMeasure r₁ r₂) := by
  simpa using integrable_pow_intCast_skellamMeasure r₁ r₂ 1

/-- **Example 3.6 (`ex:skellam`, discrete tail-sum identity for the Skellam mean).**
For $X \sim \mathrm{Skellam}(\lambda_1, \lambda_2)$, $\mathbb{E}[|X|] < \infty$ and Theorem 3.2
gives
$$\sum_{k=0}^\infty \mathbb{P}(X > k) - \sum_{k=1}^\infty \mathbb{P}(X \le -k)
  = \lambda_1 - \lambda_2.$$ -/
theorem tsum_tail_sub_skellamMeasure (r₁ r₂ : ℝ≥0) :
    (∑' k : ℕ, (skellamMeasure r₁ r₂).real (Ioi (k : ℤ))) -
      (∑' k : ℕ+, (skellamMeasure r₁ r₂).real (Iic (-(k : ℤ)))) =
        (r₁ : ℝ) - r₂ := by
  have h := integral_eq_tsum_tail_of_int (P := skellamMeasure r₁ r₂) (X := fun n : ℤ ↦ (n : ℝ))
    (ae_of_all _ fun n ↦ ⟨n, rfl⟩) (integrable_intCast_skellamMeasure r₁ r₂)
  rw [integral_intCast_skellamMeasure] at h
  have h1 (k : ℕ) : {n : ℤ | (k : ℝ) < (n : ℝ)} = Ioi (k : ℤ) := by
    ext n
    simp only [Set.mem_ofPred_eq, mem_Ioi]
    exact ⟨fun hlt ↦ by exact_mod_cast hlt, fun hlt ↦ by exact_mod_cast hlt⟩
  have h2 (k : ℕ+) : {n : ℤ | (n : ℝ) ≤ -(k : ℝ)} = Iic (-(k : ℤ)) := by
    ext n
    simp only [Set.mem_ofPred_eq, mem_Iic]
    exact ⟨fun hle ↦ by exact_mod_cast hle, fun hle ↦ by exact_mod_cast hle⟩
  simp_rw [h1, h2] at h
  exact h.symm

/-- **Example 3.6 (`ex:skellam`, independent Poisson difference formulation).**
If $N_1 \sim \mathrm{Poisson}(\lambda_1)$ and $N_2 \sim \mathrm{Poisson}(\lambda_2)$ are
independent on $(\Omega, P)$ and $X = N_1 - N_2$, then
$$\sum_{k=0}^\infty \mathbb{P}(X > k) - \sum_{k=1}^\infty \mathbb{P}(X \le -k)
  = \lambda_1 - \lambda_2.$$ -/
theorem tsum_tail_sub_poisson_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ N₂ : Ω → ℕ} {r₁ r₂ : ℝ≥0}
    (hIndep : IndepFun N₁ N₂ P)
    (hN₁ : HasLaw N₁ (poissonMeasure r₁) P) (hN₂ : HasLaw N₂ (poissonMeasure r₂) P) :
    (∑' k : ℕ, P.real {ω | (k : ℝ) < (N₁ ω : ℝ) - N₂ ω}) -
      (∑' k : ℕ+, P.real {ω | (N₁ ω : ℝ) - N₂ ω ≤ -(k : ℝ)}) =
        (r₁ : ℝ) - r₂ := by
  have hLaw : HasLaw (fun ω ↦ (N₁ ω : ℤ) - (N₂ ω : ℤ)) (skellamMeasure r₁ r₂) P :=
    hIndep.hasLaw_sub_skellamMeasure hN₁ hN₂
  have hupper (k : ℕ) : P.real {ω | (k : ℝ) < (N₁ ω : ℝ) - N₂ ω} =
      (skellamMeasure r₁ r₂).real (Ioi (k : ℤ)) := by
    rw [← hLaw.map_eq, map_measureReal_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Ioi]
    congr 1
    ext ω
    simp only [mem_preimage, mem_Ioi, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  have hlower (k : ℕ+) : P.real {ω | (N₁ ω : ℝ) - N₂ ω ≤ -(k : ℝ)} =
      (skellamMeasure r₁ r₂).real (Iic (-(k : ℤ))) := by
    rw [← hLaw.map_eq, map_measureReal_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Iic]
    congr 1
    ext ω
    simp only [mem_preimage, mem_Iic, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  simp_rw [hupper, hlower]
  exact tsum_tail_sub_skellamMeasure r₁ r₂

/-- **Example 3.6 and Table 1 (`tab:skellam`, positive first moment as upper tail sum).**
For $X \sim \mathrm{Skellam}(\lambda_1, \lambda_2)$, the upper tail series is summable and
$M_1^+(X) = \sum_{k=0}^\infty \mathbb{P}(X > k)$. -/
theorem posMoment_skellamMeasure_eq_tsum_tail (r₁ r₂ : ℝ≥0) :
    Summable (fun k : ℕ ↦ (skellamMeasure r₁ r₂).real (Ioi (k : ℤ))) ∧
      posMoment (skellamMeasure r₁ r₂) (Int.cast : ℤ → ℝ) 1 =
        ∑' k : ℕ, (skellamMeasure r₁ r₂).real (Ioi (k : ℤ)) := by
  have hX : AEMeasurable (Int.cast : ℤ → ℝ) (skellamMeasure r₁ r₂) :=
    (measurable_of_countable _).aemeasurable
  have hInt : ∀ᵐ (n : ℤ) ∂skellamMeasure r₁ r₂, ∃ m : ℤ, (n : ℝ) = m :=
    ae_of_all _ fun n ↦ ⟨n, rfl⟩
  have hAbs : Integrable (fun n : ℤ ↦ |(n : ℝ)| ^ (1 : ℝ)) (skellamMeasure r₁ r₂) := by
    simpa only [Real.rpow_one] using (integrable_intCast_skellamMeasure r₁ r₂).abs
  have hpos := integrable_posPart_rpow hX zero_lt_one hAbs
  have : IsProbabilityMeasure ((skellamMeasure r₁ r₂).map (Int.cast : ℤ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have htail (k : ℕ) :
      1 - cdf ((skellamMeasure r₁ r₂).map (Int.cast : ℤ → ℝ)) k =
        (skellamMeasure r₁ r₂).real (Ioi (k : ℤ)) := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi]
    congr 1
    ext n
    simp only [mem_preimage, mem_Ioi]
    exact ⟨fun hlt ↦ by exact_mod_cast hlt, fun hlt ↦ by exact_mod_cast hlt⟩
  have hsum := summable_deltaPow_mul_one_sub_cdf_of_int hX hInt zero_lt_one hpos
  simp only [deltaPow_one, one_mul, htail] at hsum
  refine ⟨hsum, ?_⟩
  rw [posMoment_eq_tsum_cdf_of_int hX hInt zero_lt_one hpos]
  simp_rw [deltaPow_one, one_mul, htail]

/-- **Example 3.6 and Table 1 (`tab:skellam`, negative first moment as lower tail sum).**
For $X \sim \mathrm{Skellam}(\lambda_1, \lambda_2)$, the lower tail series is summable and
$M_1^-(X) = \sum_{k=1}^\infty \mathbb{P}(X \le -k)$. -/
theorem negMoment_skellamMeasure_eq_tsum_tail (r₁ r₂ : ℝ≥0) :
    Summable (fun k : ℕ+ ↦ (skellamMeasure r₁ r₂).real (Iic (-(k : ℤ)))) ∧
      negMoment (skellamMeasure r₁ r₂) (Int.cast : ℤ → ℝ) 1 =
        ∑' k : ℕ+, (skellamMeasure r₁ r₂).real (Iic (-(k : ℤ))) := by
  have hX : AEMeasurable (Int.cast : ℤ → ℝ) (skellamMeasure r₁ r₂) :=
    (measurable_of_countable _).aemeasurable
  have hInt : ∀ᵐ (n : ℤ) ∂skellamMeasure r₁ r₂, ∃ m : ℤ, (n : ℝ) = m :=
    ae_of_all _ fun n ↦ ⟨n, rfl⟩
  have hAbs : Integrable (fun n : ℤ ↦ |(n : ℝ)| ^ (1 : ℝ)) (skellamMeasure r₁ r₂) := by
    simpa only [Real.rpow_one] using (integrable_intCast_skellamMeasure r₁ r₂).abs
  have hneg := integrable_negPart_rpow hX zero_lt_one hAbs
  have htail (k : ℕ+) :
      cdf ((skellamMeasure r₁ r₂).map (Int.cast : ℤ → ℝ)) (-(k : ℝ)) =
        (skellamMeasure r₁ r₂).real (Iic (-(k : ℤ))) := by
    rw [Measure.cdf_map (skellamMeasure r₁ r₂) (Int.cast : ℤ → ℝ) hX (-(k : ℝ))]
    congr 1
    ext n
    simp only [mem_preimage, mem_Iic]
    exact ⟨fun hle ↦ by exact_mod_cast hle, fun hle ↦ by exact_mod_cast hle⟩
  have hsum := summable_deltaPow_mul_cdf_neg_of_int hX hInt zero_lt_one hneg
  simp only [deltaPow_one, one_mul, htail] at hsum
  refine ⟨hsum, ?_⟩
  rw [negMoment_eq_tsum_cdf_of_int hX hInt zero_lt_one hneg]
  simp_rw [deltaPow_one, one_mul, htail]

/-- Swapping the Skellam rates interchanges the positive and negative first moments:
$M_1^+(\mathrm{Skellam}(\lambda_1, \lambda_2)) = M_1^-(\mathrm{Skellam}(\lambda_2, \lambda_1))$. -/
theorem posMoment_skellamMeasure_symm (r₁ r₂ : ℝ≥0) :
    posMoment (skellamMeasure r₁ r₂) (Int.cast : ℤ → ℝ) 1 =
      negMoment (skellamMeasure r₂ r₁) (Int.cast : ℤ → ℝ) 1 := by
  rw [posMoment_def, negMoment_def, ← map_neg_skellamMeasure r₂ r₁,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun k : ℤ ↦ ?_)
  simp

/-- **Table 1 (`tab:skellam`, row 1: $\lambda_1 = \lambda_2 = 3$).**
For $X \sim \mathrm{Skellam}(3, 3)$, the two one-sided first moments are equal
($M_1^+(X) = M_1^-(X) \approx 0.956127$) and the mean is $\mathbb{E}[X] = 0$. -/
theorem posMoment_skellamMeasure_three_three_eq_negMoment :
    posMoment (skellamMeasure 3 3) (Int.cast : ℤ → ℝ) 1 =
      negMoment (skellamMeasure 3 3) (Int.cast : ℤ → ℝ) 1 :=
  posMoment_skellamMeasure_symm 3 3

/-- **Table 1 (`tab:skellam`, row 1 mean): $\mathbb{E}[X] = 0$ for $\mathrm{Skellam}(3, 3)$.** -/
theorem integral_skellamMeasure_three_three :
    (∫ k : ℤ, (k : ℝ) ∂skellamMeasure 3 3) = 0 := by
  simp [integral_intCast_skellamMeasure]

/-- **Table 1 (`tab:skellam`, row 2: $\lambda_1 = 1, \lambda_2 = 2$).**
For $X \sim \mathrm{Skellam}(1, 2)$, the difference of the two nonnegative tail sums
($M_1^+(X) \approx 0.267591$ and $M_1^-(X) \approx 1.267591$) equals $-1$. -/
theorem posMoment_sub_negMoment_skellamMeasure_one_two :
    posMoment (skellamMeasure 1 2) (Int.cast : ℤ → ℝ) 1 -
      negMoment (skellamMeasure 1 2) (Int.cast : ℤ → ℝ) 1 = -1 := by
  have hAbs : Integrable (fun k : ℤ ↦ |(k : ℝ)| ^ (1 : ℝ)) (skellamMeasure 1 2) := by
    simpa only [Real.rpow_one] using (integrable_intCast_skellamMeasure 1 2).abs
  rw [← signedMoment_eq_sub (measurable_of_countable _).aemeasurable zero_lt_one hAbs]
  simp only [signedMoment_def, signedPower_one, integral_intCast_skellamMeasure]
  norm_num

/-- **Table 1 (`tab:skellam`, row 2 mean): $\mathbb{E}[X] = -1$ for $\mathrm{Skellam}(1, 2)$.** -/
theorem integral_skellamMeasure_one_two :
    (∫ k : ℤ, (k : ℝ) ∂skellamMeasure 1 2) = -1 := by
  rw [integral_intCast_skellamMeasure]
  norm_num

end Papers.arxiv_2606_14019

end
