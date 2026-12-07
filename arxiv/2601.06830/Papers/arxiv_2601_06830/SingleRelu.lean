module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Esteban G. Tabak, "Constrained
   Density Estimation via Optimal Transport", arXiv:2601.06830 (v2),
   https://arxiv.org/abs/2601.06830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2601_06830.Formulation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single ReLU Constraint: Optimal Transport and KL Comparison

Formalization of the single-ReLU optimal transport and Kullback–Leibler density estimation theory
from *Constrained Density Estimation via Optimal Transport* (`arXiv:2601.06830v2`), including the
complete sharp classification for all nonnegative targets `0 ≤ fBar`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06830.reluPayoff`,
  `Papers.arxiv_2601_06830.priorReluExpectation`,
  `Papers.arxiv_2601_06830.not_isConsistentConstraints_reluPayoff_of_neg`: ReLU payoff
  functional, prior expectation, and infeasibility for negative target values.
* `Papers.arxiv_2601_06830.claim1_monotone_threshold`,
  `Papers.arxiv_2601_06830.claim2_relu_change_of_vars`,
  `Papers.arxiv_2601_06830.claim3_zero_shift_below`: monotone threshold separation, pushforward
  change of variables, and zero-shift optimality below the threshold.
* `Papers.arxiv_2601_06830.stepShiftMap`, `Papers.arxiv_2601_06830.singleReluUpMap`,
  `Papers.arxiv_2601_06830.singleReluDownMap`,
  `Papers.arxiv_2601_06830.singleReluUpMap_optimal`,
  `Papers.arxiv_2601_06830.singleReluDownMap_optimal`,
  `Papers.arxiv_2601_06830.min_optimal_of_fBar_zero`,
  `Papers.arxiv_2601_06830.id_optimal_of_fBar_eq_prior`: pointwise Lagrangian optimality across
  upward, downward, zero-target, and prior-target regimes.
* `Papers.arxiv_2601_06830.candOneVal`, `Papers.arxiv_2601_06830.candTwoVal`,
  `Papers.arxiv_2601_06830.existsUnique_candOneSol`,
  `Papers.arxiv_2601_06830.existsUnique_candTwoSol`,
  `Papers.arxiv_2601_06830.candTwo_cost_lt_candOne_cost`,
  `Papers.arxiv_2601_06830.prop2_singleRelu_upward`,
  `Papers.arxiv_2601_06830.prop2_singleRelu_complete`: candidate system analysis, upward
  optimality, and complete sharp four-regime classification.
* `Papers.arxiv_2601_06830.klSingleRelu_minimizer`,
  `Papers.arxiv_2601_06830.klSingleRelu_normalization_and_constraint`: KL exponential-tilting
  optimality and normalization identities for a single ReLU constraint.

## Source correspondence

* `Paper_Yinan.tex` (`arXiv:2601.06830v2`):
  * Section 3.2, `func:relu_1` (lines 270–279): `reluPayoff`, `priorReluExpectation`.
  * Section 3.2, eqs. (10)–(12) (`sol:mu_kl_divergence_relu`, `eq:normalization`, `sol:lambda`,
    lines 281–303): `klSingleRelu_minimizer`, `klSingleRelu_normalization_and_constraint`.
  * Section 3.2 and Appendix B, Proposition 2 (`prop: relu_single_constraint`, lines 304–329,
    848–1075): `claim1_monotone_threshold` (`Claim 1`, `claim:monotone_map`),
    `claim2_relu_change_of_vars` (`Claim 2`, `eq:target_prior_transform`),
    `claim3_zero_shift_below` (`Claim 3`, `sol:relu_no_shift`), `existsUnique_candOneSol`,
    `existsUnique_candTwoSol`, `candTwo_cost_lt_candOne_cost`, `prop2_singleRelu_upward`, and the
    complete sharp four-regime repair `prop2_singleRelu_complete`.

## Formalization Notes

* Proposition 2 (`prop: relu_single_constraint`, lines 850–883) proposes the two-piece map
  `stepShiftMap xStar lam` across all `fBar ≥ 0`; in the downward regime `0 ≤ fBar < prior`,
  Candidate 2 is infeasible and Candidate 1 yields `lam < 0` for which `stepShiftMap` fails
  monotonicity and feasibility (counterexample in `Counterexamples.lean`), repaired sharply here
  by `min x ω` at `fBar = 0` and the three-piece `singleReluDownMap` for `0 < fBar < prior`.
* Eq. (6) (`opt:KL_multiple_constraint`, line 222) writes `KL(ρ ∥ μ)` whereas eqs. (10)–(12)
  minimize `KL(μ ∥ ρ)` (`InformationTheory.klDiv μ ρ`).
-/

public section
noncomputable section
namespace Papers.arxiv_2601_06830

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

/-! ### 1. ReLU payoff, half-squared cost, and basic integrability -/

/-- ReLU payoff function `max (x - ω) 0` for strike `ω`. -/
def reluPayoff (ω x : ℝ) : ℝ := max (x - ω) 0
/-- Defining identity for `reluPayoff`. -/
theorem reluPayoff_def (ω x : ℝ) : reluPayoff ω x = max (x - ω) 0 := by rfl
private lemma reluPayoff_of_le {ω y : ℝ} (hy : y ≤ ω) : reluPayoff ω y = 0 :=
  max_eq_right (sub_nonpos.mpr hy)
private lemma reluPayoff_of_ge {ω y : ℝ} (hy : ω ≤ y) : reluPayoff ω y = y - ω :=
  max_eq_left (sub_nonneg.mpr hy)
/-- `reluPayoff ω` is measurable. -/
theorem measurable_reluPayoff (ω : ℝ) : Measurable (reluPayoff ω) :=
  ((continuous_id.sub continuous_const).max continuous_const).measurable
/-- `reluPayoff` is always nonnegative. -/
theorem reluPayoff_nonneg (ω x : ℝ) : 0 ≤ reluPayoff ω x := le_max_right _ _
/-- No probability measure can attain a negative expected value for `reluPayoff ω`. -/
theorem not_isConsistentConstraints_reluPayoff_of_neg (ω : ℝ) {fBar : ℝ} (hf : fBar < 0) :
    ¬ IsConsistentConstraints (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar) := by
  intro h
  rw [isConsistentConstraints_iff] at h
  obtain ⟨μ, hμ⟩ := h
  have hnn : 0 ≤ ∫ y, reluPayoff ω y ∂μ := integral_nonneg (reluPayoff_nonneg ω)
  linarith [hμ.integral_eq 0]
/-- `reluPayoff ω x` is bounded above by `|x - ω|`. -/
theorem reluPayoff_le_abs_sub (ω x : ℝ) : reluPayoff ω x ≤ |x - ω| :=
  max_le (le_abs_self _) (abs_nonneg _)
private lemma reluPayoff_eq_indicator (ω : ℝ) :
    reluPayoff ω = (Ici ω).indicator (fun x ↦ x - ω) := by
  ext x; by_cases hx : ω ≤ x <;> simp [hx, reluPayoff_of_ge, reluPayoff_of_le, le_of_not_ge]
private lemma integrable_id_of_hasFiniteMoment {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) : Integrable id ρ :=
  hρ.memLp_id.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
/-- If `ρ` is finite with finite second moment, `reluPayoff ω` is integrable. -/
theorem integrable_reluPayoff {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω : ℝ) : Integrable (reluPayoff ω) ρ :=
  ((integrable_id_of_hasFiniteMoment hρ).norm.add (integrable_const |ω|)).mono'
    (measurable_reluPayoff ω).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (reluPayoff_nonneg ω x)]
      exact (reluPayoff_le_abs_sub ω x).trans (abs_sub x ω))
/-- Prior expectation of the ReLU payoff at strike `ω`. -/
def priorReluExpectation (ρ : Measure ℝ) (ω : ℝ) : ℝ := ∫ x in Ici ω, (x - ω) ∂ρ
/-- Defining identity for `priorReluExpectation`. -/
theorem priorReluExpectation_def (ρ : Measure ℝ) (ω : ℝ) :
    priorReluExpectation ρ ω = ∫ x in Ici ω, (x - ω) ∂ρ := by rfl
/-- `priorReluExpectation ρ ω` equals the full-line integral of `reluPayoff ω`. -/
theorem priorReluExpectation_eq_integral (ρ : Measure ℝ) (ω : ℝ) :
    priorReluExpectation ρ ω = ∫ x, reluPayoff ω x ∂ρ := by
  rw [priorReluExpectation_def, reluPayoff_eq_indicator, integral_indicator measurableSet_Ici]
/-- Half-squared Euclidean transport cost `c(x, y) = (x - y)^2 / 2` on `ℝ × ℝ`. -/
def halfSqCost (z : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2)
/-- Defining identity for `halfSqCost`. -/
theorem halfSqCost_def (z : ℝ × ℝ) : halfSqCost z = ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2) := by rfl

/-! ### 2. Threshold splitting, change of variables, and zero-shift lemma -/

/-- Monotone `T` on `S` crossing `ω` splits at `xStar = sSup {x ∈ S | T x ≤ ω}`. -/
theorem claim1_monotone_threshold {S : Set ℝ} {T : ℝ → ℝ} (hT : MonotoneOn T S) (ω : ℝ)
    (h₀ : ∃ x₀ ∈ S, T x₀ ≤ ω) (h₁ : ∃ x₁ ∈ S, ω < T x₁) : let xStar := sSup {x ∈ S | T x ≤ ω}
    (∀ x ∈ S, x < xStar → T x ≤ ω) ∧ (∀ x ∈ S, xStar < x → ω < T x) := by
  obtain ⟨x₀, hx₀⟩ := h₀; obtain ⟨x₁, hx₁⟩ := h₁
  have hb : BddAbove {x ∈ S | T x ≤ ω} := ⟨x₁, fun y hy ↦
    not_lt.mp fun h ↦ not_le_of_gt hx₁.2 ((hT hx₁.1 hy.1 h.le).trans hy.2)⟩
  exact ⟨fun x hxS hlt ↦ let ⟨_, hb', hxb⟩ := (lt_csSup_iff hb ⟨x₀, hx₀⟩).mp hlt
      (hT hxS hb'.1 hxb.le).trans hb'.2,
    fun x hxS hgt ↦ not_le.mp fun h ↦ not_le_of_gt hgt (le_csSup hb ⟨hxS, h⟩)⟩
/-- For atomless `ρ`, pushforward ReLU integral equals `∫_{xStar}^∞ (T x - ω)`. -/
theorem claim2_relu_change_of_vars {ρ : Measure ℝ} [NullSingletonClass ρ] {T : ℝ → ℝ}
    (hTm : AEMeasurable T ρ) (ω xStar : ℝ)
    (hthresh : ∀ᵐ x ∂ρ, (x < xStar → T x ≤ ω) ∧ (xStar < x → ω ≤ T x))
    (hInt : Integrable (fun x ↦ reluPayoff ω (T x)) ρ) :
    IntegrableOn (fun x ↦ T x - ω) (Ici xStar) ρ ∧
      ∫ y, reluPayoff ω y ∂(ρ.map T) = ∫ x in Ici xStar, (T x - ω) ∂ρ := by
  have hae : (fun x ↦ reluPayoff ω (T x)) =ᵐ[ρ] (Ici xStar).indicator (fun x ↦ T x - ω) := by
    filter_upwards [hthresh, (ae_iff.mpr (by simp [measure_singleton]) :
      ∀ᵐ x ∂ρ, x ≠ xStar)] with x ⟨hlo, hhi⟩ hxne
    by_cases hx : xStar ≤ x <;> [simp [reluPayoff_of_ge (hhi (lt_of_le_of_ne hx hxne.symm)), hx];
      simp [reluPayoff_of_le (hlo (lt_of_not_ge hx)), notMem_Ici.mpr (lt_of_not_ge hx)]]
  refine ⟨(integrable_indicator_iff measurableSet_Ici).mp (hInt.congr hae), ?_⟩
  rw [integral_map hTm (measurable_reluPayoff ω).aestronglyMeasurable, integral_congr_ae hae,
    integral_indicator measurableSet_Ici]
/-- For `xStar ≤ ω`, clamping `T' x = x` on `(-∞, xStar]` preserves the ReLU integral and lowers
`(T x - x)^2` pointwise. -/
theorem claim3_zero_shift_below (ρ : Measure ℝ) {T : ℝ → ℝ} (ω xStar : ℝ) (hx : xStar ≤ ω)
    (hbelow : ∀ x ≤ xStar, T x ≤ ω) : let T' : ℝ → ℝ := fun x ↦ if x ≤ xStar then x else T x
    (∀ x ≤ xStar, T' x ≤ ω) ∧ (∫ x, reluPayoff ω (T' x) ∂ρ = ∫ x, reluPayoff ω (T x) ∂ρ) ∧
      (∀ x, (T' x - x) ^ 2 ≤ (T x - x) ^ 2) ∧
      (∀ x ≤ xStar, T x ≠ x → (T' x - x) ^ 2 < (T x - x) ^ 2) := by
  intro T'
  have hrelu : (fun x ↦ reluPayoff ω (T' x)) = fun x ↦ reluPayoff ω (T x) := funext fun x ↦ by
    dsimp only [T']; split_ifs with hle <;>
      [rw [reluPayoff_of_le (hle.trans hx), reluPayoff_of_le (hbelow x hle)]; rfl]
  exact ⟨fun x hle ↦ by simp [T', hle, hle.trans hx], by rw [hrelu],
    fun x ↦ by by_cases hle : x ≤ xStar <;> simp [T', hle, sq_nonneg],
    fun x hle hne ↦ by simpa [T', hle] using sq_pos_iff.mpr (sub_ne_zero.mpr hne)⟩

/-! ### 3. Shift maps, pointwise Lagrangian bounds, and global optimality -/

/-- Piecewise constant shift map `T(x) = x + lam * 1_{[xStar, ∞)}(x)`. -/
def stepShiftMap (xStar lam x : ℝ) : ℝ := if xStar ≤ x then x + lam else x
/-- Defining identity for `stepShiftMap`. -/
theorem stepShiftMap_def (xStar lam x : ℝ) :
    stepShiftMap xStar lam x = if xStar ≤ x then x + lam else x := by rfl
/-- Upward ReLU optimal transport map (`0 ≤ lam`), corresponding to Candidate 2. -/
def singleReluUpMap (ω lam x : ℝ) : ℝ := stepShiftMap (ω - lam / 2) lam x
/-- Defining identity for `singleReluUpMap`. -/
theorem singleReluUpMap_def (ω lam x : ℝ) :
    singleReluUpMap ω lam x = stepShiftMap (ω - lam / 2) lam x := by rfl
/-- Repaired three-piece optimal transport map for the downward regime (`lam ≤ 0`). -/
def singleReluDownMap (ω lam x : ℝ) : ℝ := if x < ω then x else if x ≤ ω - lam then ω else x + lam
/-- Defining identity for `singleReluDownMap`. -/
theorem singleReluDownMap_def (ω lam x : ℝ) :
    singleReluDownMap ω lam x = if x < ω then x else if x ≤ ω - lam then ω else x + lam := by rfl
private lemma measurable_stepShiftMap (xStar lam : ℝ) : Measurable (stepShiftMap xStar lam) :=
  Measurable.ite measurableSet_Ici (measurable_id.add_const lam) measurable_id
private lemma abs_stepShiftMap_sub_le (xStar lam x : ℝ) :
    |stepShiftMap xStar lam x - x| ≤ |lam| := by
  by_cases hx : xStar ≤ x <;> simp [stepShiftMap, hx, abs_nonneg]
private lemma abs_singleReluDownMap_sub_le {ω lam x : ℝ} (hlam : lam ≤ 0) :
    |singleReluDownMap ω lam x - x| ≤ |lam| := by
  dsimp only [singleReluDownMap]; split_ifs with h1 h2 <;> try simp [abs_nonneg]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h1)), abs_of_nonpos hlam]; linarith
private lemma sq_sub_pos {a b : ℝ} (h : a ≠ b) : 0 < (a - b) ^ 2 :=
  sq_pos_iff.mpr (sub_ne_zero.mpr h)
private lemma bounded_shift_integrables (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω C : ℝ) {T : ℝ → ℝ} (hTm : Measurable T)
    (hbd : ∀ x, |T x - x| ≤ C) :
    Integrable (fun x ↦ (T x - x) ^ 2 / 2) ρ ∧ Integrable (fun x ↦ reluPayoff ω (T x)) ρ := by
  refine ⟨(integrable_const (C ^ 2 / 2)).mono'
      (((hTm.sub measurable_id).pow_const 2).div_const 2).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity), ← sq_abs (T x - x)]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2) two_pos.le),
    ((integrable_reluPayoff hρ ω).add (integrable_const C)).mono'
      ((measurable_reluPayoff ω).comp hTm).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (reluPayoff_nonneg ω (T x))]
        have h1 : x - ω ≤ reluPayoff ω x := le_max_left _ _
        exact (max_le (by linarith [h1, le_abs_self (T x - x)])
          (add_nonneg (reluPayoff_nonneg ω x) (abs_nonneg _))).trans (add_le_add_right (hbd x) _))⟩
private lemma transportMapCost_halfSq (ρ : Measure ℝ) {T : ℝ → ℝ}
    (hc : Integrable (fun x ↦ (T x - x) ^ 2 / 2) ρ) :
    TauCeti.transportMapCost halfSqCost ρ T = ENNReal.ofReal (∫ x, (T x - x) ^ 2 / 2 ∂ρ) := by
  rw [TauCeti.transportMapCost_def, ofReal_integral_eq_lintegral_ofReal hc (.of_forall fun _ ↦
    by positivity)]; exact lintegral_congr fun x ↦ by simp only [halfSqCost_def]; congr 1; ring

/-- Strict pointwise Lagrangian lower bound for `0 ≤ lam` away from `x = ω - lam / 2`. -/
theorem pointwise_lagrangian_singleRelu_nonneg_strict (ω lam x y : ℝ) (hlam : 0 ≤ lam)
    (hxne : x ≠ ω - lam / 2) (hyne : y ≠ singleReluUpMap ω lam x) :
    (singleReluUpMap ω lam x - x) ^ 2 / 2 - lam * reluPayoff ω (singleReluUpMap ω lam x) <
      (y - x) ^ 2 / 2 - lam * reluPayoff ω y := by
  rcases eq_or_lt_of_le hlam with rfl | hp
  · simp only [singleReluUpMap, stepShiftMap, add_zero, ite_self, sub_self, zero_pow two_ne_zero,
      zero_div, zero_mul, sub_zero] at hyne ⊢; exact div_pos (sq_sub_pos hyne) two_pos
  · dsimp only [singleReluUpMap, stepShiftMap] at hyne ⊢
    split_ifs at hyne ⊢ with hx <;> by_cases hy : ω ≤ y
    · rw [reluPayoff_of_ge (by linarith), reluPayoff_of_ge hy]; nlinarith [sq_sub_pos hyne]
    · rw [reluPayoff_of_ge (by linarith), reluPayoff_of_le (le_of_not_ge hy)]
      nlinarith [sq_nonneg (y - x),
        mul_pos hp (by linarith [lt_of_le_of_ne hx hxne.symm] : 0 < x - ω + lam / 2)]
    · rw [reluPayoff_of_le (by linarith), reluPayoff_of_ge hy]
      nlinarith [sq_nonneg (y - (x + lam)), mul_pos hp (by linarith : 0 < ω - x - lam / 2)]
    · rw [reluPayoff_of_le (by linarith), reluPayoff_of_le (le_of_not_ge hy)]
      nlinarith [sq_sub_pos hyne]
/-- Combined pointwise Lagrangian lower bound for single ReLU constraints across all `lam : ℝ`. -/
theorem pointwise_lagrangian_singleRelu (ω lam x y : ℝ) :
    (0 ≤ lam → (singleReluUpMap ω lam x - x) ^ 2 / 2 -
      lam * reluPayoff ω (singleReluUpMap ω lam x) ≤ (y - x) ^ 2 / 2 - lam * reluPayoff ω y) ∧
    (lam ≤ 0 → (singleReluDownMap ω lam x - x) ^ 2 / 2 -
      lam * reluPayoff ω (singleReluDownMap ω lam x) ≤
        (y - x) ^ 2 / 2 - lam * reluPayoff ω y) := by
  refine ⟨fun hlam ↦ ?_, fun hlam ↦ ?_⟩
  · rcases eq_or_ne x (ω - lam / 2) with rfl | hxne
    · rw [show singleReluUpMap ω lam (ω - lam / 2) = ω + lam / 2 by
        simp [singleReluUpMap, stepShiftMap]; ring, reluPayoff_of_ge (by linarith)]
      rcases le_or_gt ω y with h | h <;> [rw [reluPayoff_of_ge h]; rw [reluPayoff_of_le h.le]] <;>
        nlinarith [sq_nonneg (y - (ω + lam / 2)), sq_nonneg (y - (ω - lam / 2))]
    · exact (eq_or_ne y (singleReluUpMap ω lam x)).elim (fun h ↦ by rw [h]) fun h ↦
        (pointwise_lagrangian_singleRelu_nonneg_strict ω lam x y hlam hxne h).le
  · dsimp only [singleReluDownMap]; split_ifs with h1 h2
    · rw [reluPayoff_of_le h1.le]
      nlinarith [sq_nonneg (y - x), mul_nonneg (neg_nonneg.mpr hlam) (reluPayoff_nonneg ω y)]
    · rw [reluPayoff_of_le le_rfl]; by_cases hy : ω ≤ y
      · rw [reluPayoff_of_ge hy]
        nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y - ω + 2 * (ω - lam - x) by linarith)]
      · rw [reluPayoff_of_le (le_of_not_ge hy)]; nlinarith [not_lt.mp h1, lt_of_not_ge hy]
    · rw [reluPayoff_of_ge (by linarith)]; by_cases hy : ω ≤ y
      · rw [reluPayoff_of_ge hy]; nlinarith [sq_nonneg (y - (x + lam))]
      · rw [reluPayoff_of_le (le_of_not_ge hy)]
        nlinarith [not_lt.mp h1, lt_of_not_ge hy, sq_nonneg (x - ω + lam)]

private lemma integral_comp_map {α : Type*} [MeasurableSpace α] {π : Measure α} {μ : Measure ℝ}
    {f : α → ℝ} (hf : Measurable f) (hmap : π.map f = μ) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g μ) : ∫ a, g (f a) ∂π = ∫ x, g x ∂μ := by
  subst hmap; exact (integral_map hf.aemeasurable hg).symm
private lemma optimal_of_bounded_shift_lagrangian {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar lam C : ℝ} {T : ℝ → ℝ} (hTm : Measurable T)
    (hbd : ∀ x, |T x - x| ≤ C) (hcon : ∫ x, reluPayoff ω (T x) ∂ρ = fBar) (hlag : ∀ x y : ℝ,
      (T x - x) ^ 2 / 2 - lam * reluPayoff ω (T x) ≤ (y - x) ^ 2 / 2 - lam * reluPayoff ω y) :
    IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar) T ∧
      IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω)
        (fun _ ↦ fBar) (ρ.map T) := by
  obtain ⟨hcost, hTf⟩ := bounded_shift_integrables ρ hρ ω C hTm hbd
  refine isConstrainedMinimizers_of_coupling_lower_bound hTm.aemeasurable
    ((expectationConstrained_map_iff hTm.aemeasurable (fun _ ↦ measurable_reluPayoff ω)).mpr
      fun _ ↦ ⟨hTf, hcon⟩) fun ν π hν hπ ↦ ?_
  by_cases htop : ∫⁻ z, halfSqCost z ∂π = ⊤
  · simp [htop]
  have hπ_cost : Integrable (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 2 / 2) π :=
    ⟨(((measurable_snd.sub measurable_fst).pow_const 2).div_const 2).aestronglyMeasurable,
      (lt_top_iff_ne_top.mpr htop).trans_le' (le_of_eq <| lintegral_congr fun z ↦ by
        rw [Real.eNorm_eq_ofReal (by positivity), halfSqCost_def]; congr 1; ring)⟩
  have hfc : Integrable (fun z : ℝ × ℝ ↦ (T z.1 - z.1) ^ 2 / 2) π :=
    (hπ.fst_eq.symm ▸ hcost).comp_measurable measurable_fst
  have hfr : Integrable (fun z : ℝ × ℝ ↦ lam * reluPayoff ω (T z.1)) π :=
    (hπ.fst_eq.symm ▸ (hTf.const_mul lam)).comp_measurable measurable_fst
  have hsr : Integrable (fun z : ℝ × ℝ ↦ lam * reluPayoff ω z.2) π :=
    (hπ.snd_eq.symm ▸ ((hν.integrable 0).const_mul lam)).comp_measurable measurable_snd
  have hmono : ∫ z : ℝ × ℝ, ((T z.1 - z.1) ^ 2 / 2 - lam * reluPayoff ω (T z.1)) ∂π ≤
      ∫ z : ℝ × ℝ, ((z.2 - z.1) ^ 2 / 2 - lam * reluPayoff ω z.2) ∂π :=
    integral_mono (hfc.sub hfr) (hπ_cost.sub hsr) fun z ↦ hlag z.1 z.2
  rw [integral_sub hfc hfr, integral_sub hπ_cost hsr,
    integral_comp_map measurable_fst hπ.fst_eq (g := fun x ↦ (T x - x) ^ 2 / 2) hcost.1,
    integral_comp_map measurable_fst hπ.fst_eq (g := fun x ↦ lam * reluPayoff ω (T x))
      (hTf.const_mul lam).1, integral_comp_map measurable_snd hπ.snd_eq
      (g := fun y ↦ lam * reluPayoff ω y) ((hν.integrable 0).const_mul lam).1,
    integral_const_mul, integral_const_mul, hcon, hν.integral_eq 0] at hmono
  rw [transportMapCost_halfSq ρ hcost]; exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq <|
    (ofReal_integral_eq_lintegral_ofReal hπ_cost (.of_forall fun _ ↦ by positivity)).trans
      (lintegral_congr fun z ↦ by simp only [halfSqCost_def]; congr 1; ring)
/-- Any feasible upward map `singleReluUpMap ω lam` (`0 ≤ lam`) is globally optimal. -/
theorem singleReluUpMap_optimal {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar lam : ℝ} (hlam : 0 ≤ lam)
    (hcon : ∫ x, reluPayoff ω (singleReluUpMap ω lam x) ∂ρ = fBar) :
    IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
        (singleReluUpMap ω lam) ∧
      IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
        (ρ.map (singleReluUpMap ω lam)) :=
  optimal_of_bounded_shift_lagrangian hρ (measurable_stepShiftMap _ _)
    (abs_stepShiftMap_sub_le _ _) hcon fun x y ↦ (pointwise_lagrangian_singleRelu ω lam x y).1 hlam
/-- Any feasible downward 3-piece map `singleReluDownMap ω lam` (`lam ≤ 0`) is globally optimal. -/
theorem singleReluDownMap_optimal {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar lam : ℝ} (hlam : lam ≤ 0)
    (hcon : ∫ x, reluPayoff ω (singleReluDownMap ω lam x) ∂ρ = fBar) :
    IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
        (singleReluDownMap ω lam) ∧
      IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
        (ρ.map (singleReluDownMap ω lam)) :=
  optimal_of_bounded_shift_lagrangian hρ (Measurable.ite measurableSet_Iio measurable_id
    (Measurable.ite measurableSet_Iic measurable_const (measurable_id.add_const lam)))
    (fun _ ↦ abs_singleReluDownMap_sub_le hlam) hcon fun x y ↦
    (pointwise_lagrangian_singleRelu ω lam x y).2 hlam
/-- When `fBar = 0`, clamping `T*(x) = min x ω` is globally optimal. -/
theorem min_optimal_of_fBar_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (ω : ℝ) :
    IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ 0)
        (fun x ↦ min x ω) ∧
      IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ 0)
        (ρ.map (fun x ↦ min x ω)) := by
  have hm : Measurable (fun x : ℝ ↦ min x ω) := measurable_id.min measurable_const
  refine isConstrainedMinimizers_of_coupling_lower_bound hm.aemeasurable
    ((expectationConstrained_map_iff hm.aemeasurable (fun _ ↦ measurable_reluPayoff ω)).mpr
      fun _ ↦ by simp [fun x ↦ reluPayoff_of_le (min_le_right x ω)]) fun ν π hν hπ ↦ ?_
  have hπ_ae : ∀ᵐ z : ℝ × ℝ ∂π, z.2 ≤ ω := (hπ.measurePreserving_snd.quasiMeasurePreserving.ae
    ((integral_eq_zero_iff_of_nonneg_ae (.of_forall (reluPayoff_nonneg ω))
      (hν.integrable 0)).mp (hν.integral_eq 0))).mono fun z hz ↦ not_lt.mp fun hlt ↦ by
        have hz' : reluPayoff ω z.2 = 0 := hz; rw [reluPayoff_of_ge hlt.le] at hz'; linarith
  have hm_cost : Measurable (fun x : ℝ ↦ halfSqCost (x, min x ω)) :=
    ENNReal.continuous_ofReal.measurable.comp (((measurable_id.sub hm).pow_const 2).div_const 2)
  have hfst : π.map Prod.fst = ρ := hπ.fst_eq
  rw [TauCeti.transportMapCost_def, ← hfst, lintegral_map hm_cost measurable_fst]
  refine lintegral_mono_ae (hπ_ae.mono fun z hz ↦ ENNReal.ofReal_le_ofReal ?_)
  by_cases hx : z.1 ≤ ω
  · rw [min_eq_left hx, sub_self, zero_pow two_ne_zero, zero_div]; positivity
  · rw [min_eq_right (le_of_not_ge hx)]
    nlinarith [lt_of_not_ge hx, hz, sq_nonneg (z.1 - ω), sq_nonneg (z.1 - z.2)]
/-- When `fBar = priorReluExpectation ρ ω`, the identity map is globally optimal. -/
theorem id_optimal_of_fBar_eq_prior {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω : ℝ) :
    IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω)
        (fun _ ↦ priorReluExpectation ρ ω) id ∧
      IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω)
        (fun _ ↦ priorReluExpectation ρ ω) ρ := by
  simpa [Measure.map_id] using isConstrainedMinimizers_of_coupling_lower_bound aemeasurable_id
    (by rw [Measure.map_id]; exact ⟨inferInstance, fun _ ↦ integrable_reluPayoff hρ ω,
      fun _ ↦ (priorReluExpectation_eq_integral ρ ω).symm⟩)
    fun ν π _ _ ↦ by simp [TauCeti.transportMapCost_def, halfSqCost]

/-! ### 4. Candidate equations, existence, uniqueness, comparison, and Proposition 2 -/

/-- Candidate 1 expectation function `∫_{ω - lam}^∞ (x - ω + lam) dρ`. -/
def candOneVal (ρ : Measure ℝ) (ω lam : ℝ) : ℝ := ∫ x in Ici (ω - lam), (x - ω + lam) ∂ρ
/-- Defining identity for `candOneVal`. -/
theorem candOneVal_def (ρ : Measure ℝ) (ω lam : ℝ) :
    candOneVal ρ ω lam = ∫ x in Ici (ω - lam), (x - ω + lam) ∂ρ := by rfl
/-- Candidate 2 expectation function `∫_{ω - lam / 2}^∞ (x - ω + lam) dρ`. -/
def candTwoVal (ρ : Measure ℝ) (ω lam : ℝ) : ℝ := ∫ x in Ici (ω - lam / 2), (x - ω + lam) ∂ρ
/-- Defining identity for `candTwoVal`. -/
theorem candTwoVal_def (ρ : Measure ℝ) (ω lam : ℝ) :
    candTwoVal ρ ω lam = ∫ x in Ici (ω - lam / 2), (x - ω + lam) ∂ρ := by rfl
/-- Candidate 1 parameter predicate `xStar = ω - lam ∧ candOneVal ρ ω lam = fBar`. -/
def IsCandOneSol (ρ : Measure ℝ) (ω fBar xStar lam : ℝ) : Prop :=
  xStar = ω - lam ∧ candOneVal ρ ω lam = fBar
/-- Defining identity for `IsCandOneSol`. -/
theorem isCandOneSol_def (ρ : Measure ℝ) (ω fBar xStar lam : ℝ) :
    IsCandOneSol ρ ω fBar xStar lam = (xStar = ω - lam ∧ candOneVal ρ ω lam = fBar) := by rfl
/-- Candidate 2 parameter predicate. -/
def IsCandTwoSol (ρ : Measure ℝ) (ω fBar xStar lam : ℝ) : Prop :=
  xStar = ω - lam / 2 ∧ candTwoVal ρ ω lam = fBar ∧ priorReluExpectation ρ ω < fBar
/-- Defining identity for `IsCandTwoSol`. -/
theorem isCandTwoSol_def (ρ : Measure ℝ) (ω fBar xStar lam : ℝ) :
    IsCandTwoSol ρ ω fBar xStar lam = (xStar = ω - lam / 2 ∧
      candTwoVal ρ ω lam = fBar ∧ priorReluExpectation ρ ω < fBar) := by rfl
private lemma candOneVal_eq_integral_reluPayoff (ρ : Measure ℝ) (ω lam : ℝ) :
    candOneVal ρ ω lam = ∫ x, reluPayoff (ω - lam) x ∂ρ := by
  rw [candOneVal_def, reluPayoff_eq_indicator, integral_indicator measurableSet_Ici]
  congr 1; ext x; ring
/-- `candOneVal ρ ω 0` equals `priorReluExpectation ρ ω`. -/
@[simp] theorem candOneVal_zero (ρ : Measure ℝ) (ω : ℝ) :
    candOneVal ρ ω 0 = priorReluExpectation ρ ω := by simp [candOneVal, priorReluExpectation]
/-- `candTwoVal ρ ω 0` equals `priorReluExpectation ρ ω`. -/
@[simp] theorem candTwoVal_zero (ρ : Measure ℝ) (ω : ℝ) :
    candTwoVal ρ ω 0 = priorReluExpectation ρ ω := by simp [candTwoVal, priorReluExpectation]

private lemma integral_reluPayoff_stepShiftMap (ρ : Measure ℝ) {ω xStar lam : ℝ}
    (h1 : ω - lam ≤ xStar) (h2 : xStar ≤ ω) :
    ∫ x, reluPayoff ω (stepShiftMap xStar lam x) ∂ρ = ∫ x in Ici xStar, (x - ω + lam) ∂ρ := by
  rw [← integral_indicator measurableSet_Ici]; congr 1; ext x; by_cases hx : xStar ≤ x
  · simp [stepShiftMap, hx, reluPayoff_of_ge (by linarith : ω ≤ x + lam)]; ring
  · simp [stepShiftMap, hx, reluPayoff_of_le (by linarith : x ≤ ω)]
private lemma integral_reluPayoff_upMap (ρ : Measure ℝ) {ω lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, reluPayoff ω (singleReluUpMap ω lam x) ∂ρ = candTwoVal ρ ω lam :=
  (integral_reluPayoff_stepShiftMap ρ (by linarith) (by linarith)).trans
    (candTwoVal_def _ _ _).symm
private lemma integral_reluPayoff_singleReluDownMap (ρ : Measure ℝ) {ω lam : ℝ} (hlam : lam ≤ 0) :
    ∫ x, reluPayoff ω (singleReluDownMap ω lam x) ∂ρ = candOneVal ρ ω lam := by
  rw [candOneVal_def, ← integral_indicator measurableSet_Ici]; congr 1; ext x
  dsimp only [singleReluDownMap]; split_ifs with h1 h2
  · simp [reluPayoff_of_le h1.le, notMem_Ici.mpr (by linarith : x < ω - lam)]
  · simp only [reluPayoff_of_le le_rfl, indicator_apply, mem_Ici]; split_ifs <;> [linarith; rfl]
  · rw [reluPayoff_of_ge (by linarith), indicator_of_mem (mem_Ici.mpr (le_of_not_ge h2))]; ring
private lemma integrable_Ici_shift {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω a lam : ℝ) :
    Integrable ((Ici a).indicator (fun x ↦ x - ω + lam)) ρ :=
  (((integrable_id_of_hasFiniteMoment hρ).sub (integrable_const (ω - lam))).congr
    (.of_forall fun x ↦ by dsimp; ring)).indicator measurableSet_Ici
private lemma candTwoSol_pos {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar lam : ℝ}
    (hf : priorReluExpectation ρ ω < fBar) (h2 : candTwoVal ρ ω lam = fBar) : 0 < lam := by
  refine not_le.mp fun hlam ↦ absurd (h2 ▸ hf) (not_lt.mpr ?_)
  rw [candTwoVal_def, ← integral_indicator measurableSet_Ici, priorReluExpectation_eq_integral]
  refine integral_mono
    (integrable_Ici_shift hρ ω (ω - lam / 2) lam) (integrable_reluPayoff hρ ω) ?_
  intro x; by_cases hx : ω - lam / 2 ≤ x
  · rw [indicator_of_mem (mem_Ici.mpr hx), reluPayoff_of_ge (by linarith)]; linarith
  · rw [indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge hx))]; exact reluPayoff_nonneg _ x
/-- Full support on `ℝ` yields positive measure on every nonempty open interval `(a, b)`. -/
theorem measure_Ioo_pos_of_support_eq_univ {ρ : Measure ℝ} (hsupp : ρ.support = Set.univ)
    {a b : ℝ} (hab : a < b) : 0 < ρ (Ioo a b) :=
  (Measure.mem_support_iff_forall _).mp (hsupp ▸ Set.mem_univ ((a + b) / 2)) (Ioo a b)
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
private lemma integral_lt_of_le_of_lt_on_Ioo {ρ : Measure ℝ} (hsupp : ρ.support = Set.univ)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁ ρ) (hg₂ : Integrable g₂ ρ)
    (hle : ∀ x, g₁ x ≤ g₂ x) {a b : ℝ} (hab : a < b) (hlt : ∀ x ∈ Ioo a b, g₁ x < g₂ x) :
    ∫ x, g₁ x ∂ρ < ∫ x, g₂ x ∂ρ := by
  have hdiff := hg₂.sub hg₁; have hnn : ∀ x, 0 ≤ g₂ x - g₁ x := fun x ↦ sub_nonneg.mpr (hle x)
  have hposU : 0 < ∫ x in Ioo a b, (g₂ x - g₁ x) ∂ρ := (setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall hnn) hdiff.integrableOn).mpr <| (measure_Ioo_pos_of_support_eq_univ hsupp hab)
    |>.trans_le (measure_mono fun x hx ↦ ⟨ne_of_gt (sub_pos.mpr (hlt x hx)), hx⟩)
  linarith [hposU.trans_le (setIntegral_le_integral hdiff (.of_forall hnn)), integral_sub hg₂ hg₁]
private lemma tendsto_candShift_atTop {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ) {ω c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun lam ↦ ∫ x in Ici (ω - c * lam), (x - ω + lam) ∂ρ) atTop atTop := by
  have hpos : 0 < ρ.real (Ici ω) := ENNReal.toReal_pos (lt_of_lt_of_le
    (measure_Ioo_pos_of_support_eq_univ hsupp (a := ω) (b := ω + 1) (by linarith))
    (measure_mono fun _ hx ↦ hx.1.le)).ne' (measure_ne_top ρ _)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hpos)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
  rw [← integral_indicator measurableSet_Ici]
  have hint := integrable_Ici_shift hρ ω (ω - c * lam) lam
  refine le_trans ?_ (setIntegral_le_integral (s := Ici ω) hint (.of_forall fun x ↦ by
    dsimp; rw [indicator_apply]; split_ifs with h <;> [nlinarith [mem_Ici.mp h]; exact le_rfl]))
  rw [id_eq, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ρ _)) hint.integrableOn
    measurableSet_Ici fun x hx ↦ by
      rw [indicator_of_mem (mem_Ici.mpr (by nlinarith [mem_Ici.mp hx]))]; linarith [mem_Ici.mp hx]
private lemma continuous_candShift {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω c : ℝ) (hae : ∀ lam₀ : ℝ, ∀ᵐ x ∂ρ, ContinuousAt
      (fun lam ↦ (Ici (ω - c * lam)).indicator (fun y ↦ y - ω + lam) x) lam₀) :
    Continuous (fun lam ↦ ∫ x in Ici (ω - c * lam), (x - ω + lam) ∂ρ) := by
  simp_rw [← integral_indicator measurableSet_Ici, continuous_iff_continuousAt]; intro lam₀
  refine continuousAt_of_dominated (bound := fun x ↦ |x - ω| + (|lam₀| + 1))
    (.of_forall fun lam ↦ ((measurable_id.sub_const ω |>.add_const lam).indicator
      measurableSet_Ici).aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.ball_mem_nhds lam₀ one_pos) fun lam hlam ↦
      .of_forall fun x ↦ by
        rw [Real.dist_eq] at hlam; rw [indicator_apply]; split_ifs with hx
        · rw [Real.norm_eq_abs]
          linarith [abs_add_le (x - ω) lam, abs_sub_abs_le_abs_sub lam lam₀]
        · rw [norm_zero]; positivity)
    (by simpa [Pi.add_apply] using ((integrable_id_of_hasFiniteMoment hρ).sub
      (integrable_const ω)).norm.add (integrable_const (|lam₀| + 1))) (hae lam₀)

/-- `candOneVal ρ ω` is continuous in `lam`. -/
theorem continuous_candOneVal {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω : ℝ) : Continuous (candOneVal ρ ω) :=
  (continuous_candShift hρ ω 1 fun _ ↦ .of_forall fun x ↦
    ((by fun_prop : Continuous fun lam : ℝ ↦ max (x - ω + lam) 0).continuousAt.congr
      (Eventually.of_forall fun lam ↦ by
        dsimp only; simp only [indicator_apply, mem_Ici]; split_ifs with hx <;>
          [rw [max_eq_left (by linarith)]; rw [max_eq_right (by linarith)]]))).congr
    fun lam ↦ by simp [candOneVal_def]
/-- `candOneVal ρ ω` is strictly monotone in `lam`. -/
theorem strictMono_candOneVal {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ) (ω : ℝ) :
    StrictMono (candOneVal ρ ω) := fun lam₁ lam₂ hlt ↦ by
  simp only [candOneVal_eq_integral_reluPayoff]
  exact integral_lt_of_le_of_lt_on_Ioo hsupp (integrable_reluPayoff hρ (ω - lam₁))
    (integrable_reluPayoff hρ (ω - lam₂)) (fun x ↦ max_le_max_right 0 (by linarith))
    (a := ω - lam₂) (b := ω - lam₁) (by linarith) fun x ⟨hx1, hx2⟩ ↦ by
      rw [reluPayoff_of_le (by linarith), reluPayoff_of_ge (by linarith)]; linarith
/-- `candOneVal ρ ω lam → 0` as `lam → -∞`. -/
theorem tendsto_candOneVal_atBot {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω : ℝ) : Tendsto (candOneVal ρ ω) atBot (𝓝 0) := by
  rw [show candOneVal ρ ω = fun lam ↦ ∫ x, reluPayoff (ω - lam) x ∂ρ from
    funext (candOneVal_eq_integral_reluPayoff ρ ω), show (0 : ℝ) = ∫ _ : ℝ, 0 ∂ρ from by simp]
  exact tendsto_integral_filter_of_dominated_convergence (reluPayoff ω)
    (.of_forall fun lam ↦ (measurable_reluPayoff (ω - lam)).aestronglyMeasurable)
    ((eventually_le_atBot (0 : ℝ)).mono fun lam hlam ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (reluPayoff_nonneg _ _)]; exact max_le_max_right 0 (by linarith))
    (integrable_reluPayoff hρ ω) (.of_forall fun x ↦ tendsto_const_nhds.congr'
      ((eventually_le_atBot (ω - x)).mono fun lam hlam ↦ (reluPayoff_of_le (by linarith)).symm))
/-- `candOneVal ρ ω lam → +∞` as `lam → +∞`. -/
theorem tendsto_candOneVal_atTop {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ) (ω : ℝ) :
    Tendsto (candOneVal ρ ω) atTop atTop :=
  (tendsto_candShift_atTop hρ hsupp (ω := ω) zero_le_one le_rfl).congr fun lam ↦ by
    simp [candOneVal_def]
/-- Unique existence of a Candidate 1 solution `(xStar, lam)` for every `0 < fBar`. -/
theorem existsUnique_candOneSol {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ) {ω fBar : ℝ}
    (hfBar : 0 < fBar) : ∃! p : ℝ × ℝ, IsCandOneSol ρ ω fBar p.1 p.2 := by
  obtain ⟨a, ha⟩ := ((tendsto_candOneVal_atBot hρ ω).eventually (gt_mem_nhds hfBar)).exists
  obtain ⟨b, hb⟩ :=
    ((tendsto_candOneVal_atTop hρ hsupp ω).eventually (eventually_ge_atTop fBar)).exists
  obtain ⟨lam, _, hlam⟩ := intermediate_value_Icc (le_max_left a b)
    (continuous_candOneVal hρ ω).continuousOn
    ⟨ha.le, hb.trans ((strictMono_candOneVal hρ hsupp ω).monotone (le_max_right a b))⟩
  refine ⟨(ω - lam, lam), ⟨rfl, hlam⟩, fun ⟨x', lam'⟩ ⟨hx', hlam'⟩ ↦ ?_⟩
  have heq := (strictMono_candOneVal hρ hsupp ω).injective (hlam'.trans hlam.symm)
  exact Prod.ext (hx'.trans (by rw [heq])) heq

/-- `candTwoVal ρ ω` is continuous in `lam` for atomless `ρ` with finite second moment. -/
theorem continuous_candTwoVal {ρ : Measure ℝ} [IsFiniteMeasure ρ] [NullSingletonClass ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω : ℝ) : Continuous (candTwoVal ρ ω) :=
  (continuous_candShift hρ ω 2⁻¹ fun lam₀ ↦
    (ae_iff.mpr (by simp [measure_singleton]) : ∀ᵐ x ∂ρ, x ≠ ω - 2⁻¹ * lam₀).mono fun x hxne ↦ by
      have hc : Continuous (fun lam : ℝ ↦ ω - 2⁻¹ * lam) := by fun_prop
      rcases lt_or_gt_of_ne hxne with h | h
      · exact (continuousAt_const (y := (0 : ℝ))).congr ((hc.continuousAt.eventually
          (isOpen_Ioi.mem_nhds h)).mono fun lam hl ↦ by simp [notMem_Ici.mpr hl])
      · exact ((continuousAt_const (y := x - ω)).add continuousAt_id).congr
          ((hc.continuousAt.eventually (isOpen_Iio.mem_nhds h)).mono fun lam hl ↦ by
            simp [mem_Ici.mpr hl.le])).congr fun lam ↦ by simp [candTwoVal_def, div_eq_inv_mul]
/-- `candTwoVal ρ ω` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_candTwoVal_nonneg {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ) (ω : ℝ) :
    StrictMonoOn (candTwoVal ρ ω) (Ici 0) := fun lam₁ h1 lam₂ h2 hlt ↦ by
  simp_rw [candTwoVal_def, ← integral_indicator measurableSet_Ici]
  refine integral_lt_of_le_of_lt_on_Ioo hsupp (integrable_Ici_shift hρ ω (ω - lam₁ / 2) lam₁)
    (integrable_Ici_shift hρ ω (ω - lam₂ / 2) lam₂) (fun x ↦ ?_) (a := ω - lam₂ / 2)
    (b := ω - lam₂ / 2 + 1) (by linarith) fun x ⟨hx1, _⟩ ↦ by
      by_cases hx1' : ω - lam₁ / 2 ≤ x <;> simp [hx1', hx1.le] <;> linarith [mem_Ici.mp h1]
  simp only [indicator_apply, mem_Ici]; split_ifs <;> linarith [mem_Ici.mp h2]
/-- `candTwoVal ρ ω lam → +∞` as `lam → +∞`. -/
theorem tendsto_candTwoVal_atTop {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ) (ω : ℝ) :
    Tendsto (candTwoVal ρ ω) atTop atTop :=
  (tendsto_candShift_atTop hρ hsupp (ω := ω) (c := 2⁻¹) (by norm_num) (by norm_num)).congr
    fun lam ↦ by simp [candTwoVal_def, div_eq_inv_mul]
/-- Unique existence of a Candidate 2 solution for `priorReluExpectation ρ ω < fBar`. -/
theorem existsUnique_candTwoSol {ρ : Measure ℝ} [IsProbabilityMeasure ρ] [NullSingletonClass ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ) {ω fBar : ℝ}
    (hfBar : priorReluExpectation ρ ω < fBar) : ∃! p : ℝ × ℝ, IsCandTwoSol ρ ω fBar p.1 p.2 := by
  obtain ⟨b, hb0, hb⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_candTwoVal_atTop hρ hsupp ω).eventually (eventually_ge_atTop fBar))).exists
  obtain ⟨lam, hm, hlam⟩ := intermediate_value_Icc hb0
    (continuous_candTwoVal hρ ω).continuousOn ⟨candTwoVal_zero ρ ω ▸ hfBar.le, hb⟩
  refine ⟨(ω - lam / 2, lam), ⟨rfl, hlam, hfBar⟩, fun ⟨x', lam'⟩ ⟨hx', hlam', _⟩ ↦ ?_⟩
  obtain rfl : lam' = lam := (strictMonoOn_candTwoVal_nonneg hρ hsupp ω).injOn
    (candTwoSol_pos hρ hfBar hlam').le hm.1 (hlam'.trans hlam.symm); exact Prod.ext hx' rfl

private lemma candTwoVal_lt_candOneVal_of_pos {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ) {ω lam : ℝ}
    (hlam : 0 < lam) : candTwoVal ρ ω lam < candOneVal ρ ω lam := by
  rw [candTwoVal_def, ← integral_indicator measurableSet_Ici, candOneVal_eq_integral_reluPayoff]
  refine integral_lt_of_le_of_lt_on_Ioo hsupp (integrable_Ici_shift hρ ω (ω - lam / 2) lam)
    (integrable_reluPayoff hρ (ω - lam)) (fun x ↦ ?_) (a := ω - lam) (b := ω - lam / 2)
    (by linarith) fun x ⟨_, hx2⟩ ↦ by
      simp only [indicator_of_notMem (notMem_Ici.mpr hx2), reluPayoff, lt_max_iff]; left; linarith
  simp only [indicator_apply, mem_Ici, reluPayoff]; split_ifs
  exacts [le_max_of_le_left (by linarith), le_max_right _ _]
/-- When `priorReluExpectation ρ ω < fBar`, Candidate 2 has strictly lower cost than
Candidate 1. -/
theorem candTwo_cost_lt_candOne_cost {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ)
    {ω fBar xStar₁ lam₁ xStar₂ lam₂ : ℝ} (hfBar : priorReluExpectation ρ ω < fBar)
    (h1 : IsCandOneSol ρ ω fBar xStar₁ lam₁) (h2 : IsCandTwoSol ρ ω fBar xStar₂ lam₂) :
    TauCeti.transportMapCost halfSqCost ρ (stepShiftMap xStar₂ lam₂) <
      TauCeti.transportMapCost halfSqCost ρ (stepShiftMap xStar₁ lam₁) := by
  rcases h1 with ⟨rfl, h1val⟩; rcases h2 with ⟨rfl, h2val, _⟩
  have hlam₂_pos := candTwoSol_pos hρ hfBar h2val
  have hlam₁_pos : 0 < lam₁ := not_le.mp fun h ↦ by
    linarith [(strictMono_candOneVal hρ hsupp ω).monotone h, candOneVal_zero ρ ω]
  have hlam₁_lt_lam₂ : lam₁ < lam₂ := not_le.mp fun h ↦ by
    linarith [(strictMono_candOneVal hρ hsupp ω).monotone h,
      candTwoVal_lt_candOneVal_of_pos (ω := ω) hρ hsupp hlam₂_pos]
  let T₁ := stepShiftMap (ω - lam₁) lam₁; let T₂ := stepShiftMap (ω - lam₂ / 2) lam₂
  obtain ⟨hc1, hr1⟩ := bounded_shift_integrables ρ hρ ω |lam₁|
    (measurable_stepShiftMap _ _) (abs_stepShiftMap_sub_le _ _)
  obtain ⟨hc2, hr2⟩ := bounded_shift_integrables ρ hρ ω |lam₂|
    (measurable_stepShiftMap _ _) (abs_stepShiftMap_sub_le _ _)
  have hL_lt : ∫ x, ((T₂ x - x) ^ 2 / 2 - lam₂ * reluPayoff ω (T₂ x)) ∂ρ <
      ∫ x, ((T₁ x - x) ^ 2 / 2 - lam₂ * reluPayoff ω (T₁ x)) ∂ρ :=
    integral_lt_of_le_of_lt_on_Ioo hsupp (hc2.sub (hr2.const_mul lam₂))
      (hc1.sub (hr1.const_mul lam₂))
      (fun x ↦ (pointwise_lagrangian_singleRelu ω lam₂ x (T₁ x)).1 hlam₂_pos.le)
      (a := ω - lam₂ / 2) (b := ω - lam₂ / 2 + 1) (by linarith) fun x ⟨hx1, _⟩ ↦
      pointwise_lagrangian_singleRelu_nonneg_strict ω lam₂ x (T₁ x) hlam₂_pos.le hx1.ne' <| by
        simp only [singleReluUpMap, T₁, stepShiftMap, hx1.le, ite_true]
        by_cases hx : ω - lam₁ ≤ x <;> simp [hx] <;> linarith
  rw [integral_sub hc2 (hr2.const_mul lam₂), integral_sub hc1 (hr1.const_mul lam₂),
    integral_const_mul, integral_const_mul,
    (integral_reluPayoff_stepShiftMap ρ (by linarith) (by linarith)).trans h2val,
    (integral_reluPayoff_stepShiftMap ρ le_rfl (by linarith)).trans h1val] at hL_lt
  have hreal_lt : ∫ x, (T₂ x - x) ^ 2 / 2 ∂ρ < ∫ x, (T₁ x - x) ^ 2 / 2 ∂ρ := by linarith
  rw [transportMapCost_halfSq ρ hc2, transportMapCost_halfSq ρ hc1, ENNReal.ofReal_lt_ofReal_iff
    ((integral_nonneg fun _ ↦ by positivity).trans_lt hreal_lt)]; exact hreal_lt

/-- In the upward single-ReLU regime `priorReluExpectation ρ ω ≤ fBar`, the lower-cost candidate
shift map is globally Monge and Kantorovich optimal. -/
theorem prop2_singleRelu_upward {ρ : Measure ℝ} [IsProbabilityMeasure ρ] [NullSingletonClass ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ) {ω fBar : ℝ}
    (hfBar : priorReluExpectation ρ ω ≤ fBar) :
    ∃ xStar lam : ℝ, (IsCandOneSol ρ ω fBar xStar lam ∨ IsCandTwoSol ρ ω fBar xStar lam) ∧
      (∀ xStar' lam', (IsCandOneSol ρ ω fBar xStar' lam' ∨ IsCandTwoSol ρ ω fBar xStar' lam') →
        TauCeti.transportMapCost halfSqCost ρ (stepShiftMap xStar lam) ≤
          TauCeti.transportMapCost halfSqCost ρ (stepShiftMap xStar' lam')) ∧
      IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
        (stepShiftMap xStar lam) ∧
      IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
        (ρ.map (stepShiftMap xStar lam)) := by
  rcases eq_or_lt_of_le hfBar with rfl | hlt
  · have hopt := id_optimal_of_fBar_eq_prior hρ ω
    have hmap : stepShiftMap ω 0 = id := by ext x; simp [stepShiftMap]
    refine ⟨ω, 0, Or.inl ⟨(sub_zero ω).symm, candOneVal_zero ρ ω⟩, fun _ _ _ ↦ ?_,
      hmap ▸ hopt.1, hmap ▸ Measure.map_id ▸ hopt.2⟩
    simp [TauCeti.transportMapCost_def, stepShiftMap, halfSqCost_def]
  · obtain ⟨⟨xStar₂, lam₂⟩, h2, h2u⟩ := existsUnique_candTwoSol hρ hsupp hlt
    have hlam₂_pos := candTwoSol_pos hρ hlt h2.2.1
    have hopt := singleReluUpMap_optimal hρ hlam₂_pos.le
      ((integral_reluPayoff_upMap ρ hlam₂_pos.le).trans h2.2.1)
    have hmap : stepShiftMap xStar₂ lam₂ = singleReluUpMap ω lam₂ := by dsimp at h2; rw [h2.1]; rfl
    refine ⟨xStar₂, lam₂, Or.inr h2, fun xStar' lam' hcand ↦ ?_, hmap ▸ hopt.1, hmap ▸ hopt.2⟩
    refine hcand.elim (fun h1' ↦ (candTwo_cost_lt_candOne_cost hρ hsupp hlt h1' h2).le)
      fun h2' ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (h2u (xStar', lam') h2'); rfl

/-- Complete sharp four-regime classification of optimal transport for a single ReLU constraint
across all nonnegative targets `0 ≤ fBar`. -/
theorem prop2_singleRelu_complete {ρ : Measure ℝ} [IsProbabilityMeasure ρ] [NullSingletonClass ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hsupp : ρ.support = Set.univ) {ω fBar : ℝ}
    (hfBar : 0 ≤ fBar) :
    (fBar = 0 ∧ IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω)
        (fun _ ↦ fBar) (fun x ↦ min x ω) ∧ IsConstrainedKantorovichMinimizer halfSqCost ρ
        (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar) (ρ.map (fun x ↦ min x ω))) ∨
    (0 < fBar ∧ fBar < priorReluExpectation ρ ω ∧
      ∃! p : ℝ × ℝ, IsCandOneSol ρ ω fBar p.1 p.2 ∧ p.2 < 0 ∧
        IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
          (singleReluDownMap ω p.2) ∧ IsConstrainedKantorovichMinimizer halfSqCost ρ
          (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar) (ρ.map (singleReluDownMap ω p.2))) ∨
    (fBar = priorReluExpectation ρ ω ∧ IsConstrainedMongeMinimizer halfSqCost ρ
        (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar) id ∧ IsConstrainedKantorovichMinimizer
        halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar) ρ) ∨
    (priorReluExpectation ρ ω < fBar ∧ ∃! p : ℝ × ℝ, IsCandTwoSol ρ ω fBar p.1 p.2 ∧ 0 < p.2 ∧
        IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
          (singleReluUpMap ω p.2) ∧ IsConstrainedKantorovichMinimizer halfSqCost ρ
          (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar) (ρ.map (singleReluUpMap ω p.2))) := by
  rcases eq_or_lt_of_le hfBar with rfl | hfpos
  · exact Or.inl ⟨rfl, min_optimal_of_fBar_zero ω⟩
  · rcases lt_trichotomy fBar (priorReluExpectation ρ ω) with hlt | heq | hgt
    · obtain ⟨p, hp, hpu⟩ := existsUnique_candOneSol hρ hsupp hfpos
      have hp2 : p.2 < 0 := not_le.mp fun h ↦ by
        linarith [(strictMono_candOneVal hρ hsupp ω).monotone h, candOneVal_zero ρ ω, hp.2]
      exact Or.inr (Or.inl ⟨hfpos, hlt, p, ⟨hp, hp2, singleReluDownMap_optimal hρ hp2.le
        (by rw [integral_reluPayoff_singleReluDownMap ρ hp2.le, hp.2])⟩, fun q hq ↦ hpu q hq.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨heq, heq ▸ id_optimal_of_fBar_eq_prior hρ ω⟩))
    · obtain ⟨p, hp, hpu⟩ := existsUnique_candTwoSol hρ hsupp hgt
      have hp2 := candTwoSol_pos hρ hgt hp.2.1
      exact Or.inr (Or.inr (Or.inr ⟨hgt, p, ⟨hp, hp2, singleReluUpMap_optimal hρ hp2.le
        ((integral_reluPayoff_upMap ρ hp2.le).trans hp.2.1)⟩, fun q hq ↦ hpu q hq.1⟩))

/-! ### 5. KL single-ReLU optimality -/

/-- **KL single-ReLU optimality**: exponential tilting minimizes `klDiv · ρ`. -/
theorem klSingleRelu_minimizer {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (ω fBar γ : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (γ * reluPayoff ω x)) ρ)
    (hfeas : ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
      (ρ.tilted (fun x ↦ γ * reluPayoff ω x))) :
    IsKlMinimizer ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
      (ρ.tilted (fun x ↦ γ * reluPayoff ω x)) := by
  have hsum : (fun x ↦ ∑ _ : Fin 1, γ * reluPayoff ω x) = fun x ↦ γ * reluPayoff ω x :=
    funext fun _ ↦ by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  exact hsum ▸ isKlMinimizer_expTilt (fun _ : Fin 1 ↦ measurable_reluPayoff ω)
    (by simp_rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; exact hexp)
    (by rw [hsum]; exact hfeas)
/-- Normalization constant `Z` and tilted expectation identity for the KL single-ReLU solution. -/
theorem klSingleRelu_normalization_and_constraint {ρ : Measure ℝ}
    (ω γ : ℝ) (hexp : Integrable (fun x ↦ Real.exp (γ * reluPayoff ω x)) ρ) :
    (∫ x, Real.exp (γ * reluPayoff ω x) ∂ρ =
      ∫ x in Ici ω, Real.exp (γ * (x - ω)) ∂ρ + ρ.real (Iio ω)) ∧
    ∫ y, reluPayoff ω y ∂(ρ.tilted (fun x ↦ γ * reluPayoff ω x)) =
      (∫ x in Ici ω, Real.exp (γ * (x - ω)) * (x - ω) ∂ρ) /
        ∫ x, Real.exp (γ * reluPayoff ω x) ∂ρ := by
  refine ⟨?_, ?_⟩
  · rw [← integral_add_compl (s := Ici ω) measurableSet_Ici hexp, compl_Ici]
    refine congrArg₂ (· + ·) (setIntegral_congr_fun measurableSet_Ici fun x hx ↦
      by simp [reluPayoff_of_ge (mem_Ici.mp hx)]) ?_
    rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) measurableSet_Iio fun x hx ↦
      by simp [reluPayoff_of_le (mem_Iio.mp hx).le], setIntegral_const, smul_eq_mul, mul_one]
  · rw [integral_tilted, ← integral_indicator measurableSet_Ici, ← integral_div]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); by_cases hx : ω ≤ x
    · simp [reluPayoff_of_ge hx, indicator_of_mem (mem_Ici.mpr hx),
        smul_eq_mul, div_mul_eq_mul_div]
    · simp [reluPayoff_of_le (le_of_not_ge hx), notMem_Ici.mpr (lt_of_not_ge hx), smul_eq_mul]

end Papers.arxiv_2601_06830
