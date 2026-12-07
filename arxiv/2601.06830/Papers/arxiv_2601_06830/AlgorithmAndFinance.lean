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

public import Papers.arxiv_2601_06830.Formulation
public import Papers.arxiv_2601_06830.SingleRelu
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Finite-Sample Algorithm, Smoothing Barriers, Armijo Line Search, and Option Pricing

Formalization of Section 5 and Section 6 of *Constrained Density Estimation via Optimal Transport*
(`arXiv:2601.06830v2`) on canonical `TauCeti`, `PaperLib`, and `Mathlib` carriers under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06830.integrable_empiricalFiniteMeasure`,
  `Papers.arxiv_2601_06830.map_empiricalFiniteMeasure_eq`,
  `Papers.arxiv_2601_06830.expectationConstrained_empiricalFiniteMeasure_iff`,
  `Papers.arxiv_2601_06830.penaltyObjective`,
  `Papers.arxiv_2601_06830.penaltyObjective_eq_transportMapCost`: empirical-measure bridge over
  `TauCeti.Probability.empiricalFiniteMeasure` and the quadratic penalty objective
  (Eq. (30)).
* `Papers.arxiv_2601_06830.heavisideStep`,
  `Papers.arxiv_2601_06830.deriv_heavisideStep_eq_zero`,
  `Papers.arxiv_2601_06830.hasDerivAt_penaltyObjective_heavisideStep_update`,
  `Papers.arxiv_2601_06830.deriv_penaltyObjective_heavisideStep_update_at_prior_eq_zero`,
  `Papers.arxiv_2601_06830.heavisideMollifier`,
  `Papers.arxiv_2601_06830.hasDerivAt_heavisideMollifier`,
  `Papers.arxiv_2601_06830.deriv_heavisideMollifier_pos`,
  `Papers.arxiv_2601_06830.tendsto_heavisideMollifier_pos`,
  `Papers.arxiv_2601_06830.tendsto_heavisideMollifier_zero`,
  `Papers.arxiv_2601_06830.tendsto_heavisideMollifier_neg`: Heaviside vanishing derivative and
  gradient stalling at the prior vs. the `tanh` mollifier and its `ε → 0⁺` limits.
* `Papers.arxiv_2601_06830.integral_sq_density_eq_integral_density`,
  `Papers.arxiv_2601_06830.setIntegral_inv_density_eq_integral_indicator_div_sq`,
  `Papers.arxiv_2601_06830.isDensityKernel_gaussianPDFReal_zero_one`,
  `Papers.arxiv_2601_06830.parzenRosenblattKDE_gaussian_avg_eq`,
  `Papers.arxiv_2601_06830.invDensityTerm_eq`,
  `Papers.arxiv_2601_06830.densityBarrier`, `Papers.arxiv_2601_06830.invDensityBarrier`,
  `Papers.arxiv_2601_06830.fullBarrierObjective`: Monte-Carlo change-of-measure identities for
  density powers, Gaussian Parzen–Rosenblatt KDE
  (`ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1)`), and log-barrier objective
  (Eq. (31)).
* `Papers.arxiv_2601_06830.satisfiesArmijo_neg_grad_iff`,
  `Papers.arxiv_2601_06830.armijo_step_decreases`,
  `Papers.arxiv_2601_06830.armijo_sufficient_decrease_of_hasGradientAt`: corrected Armijo
  sufficient-decrease condition via `Optimization.SatisfiesArmijo` (`- α η ‖g‖²`, repairing the `+`
  sign in Eq. (32)).
* `Papers.arxiv_2601_06830.vanillaCall`, `Papers.arxiv_2601_06830.downAndOutCall`,
  `Papers.arxiv_2601_06830.cashOrNothing`, `Papers.arxiv_2601_06830.assetOrNothing`,
  `Papers.arxiv_2601_06830.assetOrNothing_eq_vanillaCall_add_cashOrNothing`,
  `Papers.arxiv_2601_06830.downAndOutCall_le_vanillaCall`,
  `Papers.arxiv_2601_06830.downAndOutCall_eq_vanillaCall_of_le`,
  `Papers.arxiv_2601_06830.downAndOutCall_eq_of_lt`,
  `Papers.arxiv_2601_06830.cashOrNothing_callSpread_bounds`,
  `Papers.arxiv_2601_06830.not_integrable_kl_upward_relu_logNormal`: option payoffs, static
  replication, call-spread arbitrage bounds, log-normal integrability, and KL upward-ReLU
  non-normalizability.

## Source correspondence

* `Paper_Yinan.tex` (`arXiv:2601.06830v2`):
  * Section 5, Eq. (30) (lines 487–512): `integrable_empiricalFiniteMeasure`,
    `map_empiricalFiniteMeasure_eq`, `expectationConstrained_empiricalFiniteMeasure_iff`,
    `penaltyObjective`, `penaltyObjective_eq_transportMapCost`.
  * Section 5, Heaviside gradient stalling & `tanh` mollifier (lines 513–527): `heavisideStep`,
    `deriv_heavisideStep_eq_zero`, `hasDerivAt_penaltyObjective_heavisideStep_update`,
    `deriv_penaltyObjective_heavisideStep_update_at_prior_eq_zero`, `heavisideMollifier`,
    `hasDerivAt_heavisideMollifier`, `deriv_heavisideMollifier_pos`,
    `tendsto_heavisideMollifier_pos`, `tendsto_heavisideMollifier_zero`,
    `tendsto_heavisideMollifier_neg`.
  * Section 5, change-of-measure identities & Eq. (31) (lines 529–557):
    `integral_sq_density_eq_integral_density`,
    `setIntegral_inv_density_eq_integral_indicator_div_sq`,
    `isDensityKernel_gaussianPDFReal_zero_one`, `parzenRosenblattKDE_gaussian_avg_eq`,
    `invDensityTerm_eq`, `densityBarrier`, `invDensityBarrier`, `fullBarrierObjective`.
  * Section 5, Eq. (32) and Algorithm 1 (lines 559–589):
    `satisfiesArmijo_neg_grad_iff`, `armijo_step_decreases`,
    `armijo_sufficient_decrease_of_hasGradientAt`.
  * Section 6, Eqs. (36)–(38) (lines 689–789): `vanillaCall`, `downAndOutCall`,
    `cashOrNothing`, `assetOrNothing`, static replication, arbitrage bounds, log-normal
    integrability, and `not_integrable_kl_upward_relu_logNormal` /
    `not_integrable_kl_multiRelu_logNormal`.
-/

public section
noncomputable section

namespace Papers.arxiv_2601_06830

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace

/-! ### 1. Empirical measure and quadratic penalty objective -/

section EmpiricalAndPenalty

/-- Every real-valued function is integrable against `TauCeti.Probability.empiricalFiniteMeasure x`
when singletons are measurable. -/
theorem integrable_empiricalFiniteMeasure {X κ : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype κ] (x : κ → X) (g : X → ℝ) :
    Integrable g (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty, FiniteMeasure.toMeasure_zero]
    exact integrable_zero_measure
  · rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
    exact integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp)

/-- Pushing `TauCeti.Probability.empiricalFiniteMeasure x` forward along `T` with `T (x i) = y i`
gives `TauCeti.Probability.empiricalFiniteMeasure y`. -/
theorem map_empiricalFiniteMeasure_eq {X Y κ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype κ] {x : κ → X} {y : κ → Y} {T : X → Y} (hT : Measurable T)
    (hxy : ∀ i : κ, T (x i) = y i) :
    ((TauCeti.Probability.empiricalFiniteMeasure x : Measure X)).map T =
      (TauCeti.Probability.empiricalFiniteMeasure y : Measure Y) := by
  rw [← FiniteMeasure.toMeasure_map (TauCeti.Probability.empiricalFiniteMeasure x) T,
    TauCeti.Probability.map_empiricalFiniteMeasure hT, show T ∘ x = y from funext hxy]

/-- For `0 < n`, `(TauCeti.Probability.empiricalFiniteMeasure y : Measure X)` satisfies
`ExpectationConstrained f fBar` iff every sample average `(1 / n) ∑ i, f k (y i)` equals
`fBar k`. -/
theorem expectationConstrained_empiricalFiniteMeasure_iff {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {n K : ℕ} (hn : 0 < n) (y : Fin n → X)
    (f : Fin K → X → ℝ) (fBar : Fin K → ℝ) :
    ExpectationConstrained f fBar
        (TauCeti.Probability.empiricalFiniteMeasure y : Measure X) ↔
      ∀ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, f k (y i) = fBar k := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [expectationConstrained_iff]
  refine ⟨fun ⟨_, h⟩ k ↦ ?_, fun h ↦ ⟨inferInstance, fun k ↦
    ⟨integrable_empiricalFiniteMeasure y (f k), ?_⟩⟩⟩
  · have heq := (h k).2
    rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
      Fintype.card_fin, smul_eq_mul] at heq
    exact heq
  · rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
      Fintype.card_fin, smul_eq_mul]
    exact h k

/-- Quadratic-penalty finite-sample objective combining transport cost and constraint residuals. -/
def penaltyObjective {E : Type*} [NormedAddCommGroup E] {n K : ℕ} (x : Fin n → E)
    (f : Fin K → E → ℝ) (fBar lam : Fin K → ℝ) (y : Fin n → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - y i‖ ^ 2 +
    ∑ k : Fin K, lam k * ((n : ℝ)⁻¹ * ∑ i : Fin n, f k (y i) - fBar k) ^ 2
/-- Defining identity for `penaltyObjective`. -/
theorem penaltyObjective_def {E : Type*} [NormedAddCommGroup E] {n K : ℕ} (x : Fin n → E)
    (f : Fin K → E → ℝ) (fBar lam : Fin K → ℝ) (y : Fin n → E) :
    penaltyObjective x f fBar lam y = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - y i‖ ^ 2 +
      ∑ k : Fin K, lam k * ((n : ℝ)⁻¹ * ∑ i : Fin n, f k (y i) - fBar k) ^ 2 := by rfl
/-- For nonnegative penalty weights `0 ≤ lam k`, `penaltyObjective` is nonnegative. -/
theorem penaltyObjective_nonneg {E : Type*} [NormedAddCommGroup E] {n K : ℕ} (x : Fin n → E)
    (f : Fin K → E → ℝ) (fBar lam : Fin K → ℝ) (hlam : ∀ k : Fin K, 0 ≤ lam k)
    (y : Fin n → E) : 0 ≤ penaltyObjective x f fBar lam y := by
  rw [penaltyObjective_def]
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) (sq_nonneg _))
/-- When `TauCeti.Probability.empiricalFiniteMeasure y` satisfies the expectation constraints and
`T` maps `x i` to `y i`, `penaltyObjective` equals the empirical squared-distance
`TauCeti.transportMapCost` along `T`. -/
theorem penaltyObjective_eq_transportMapCost {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {n K : ℕ} {x y : Fin n → E}
    {f : Fin K → E → ℝ} {fBar lam : Fin K → ℝ} {T : E → E}
    (hT : ∀ i : Fin n, T (x i) = y i)
    (hcon : ExpectationConstrained f fBar
      (TauCeti.Probability.empiricalFiniteMeasure y : Measure E)) :
    penaltyObjective x f fBar lam y = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - y i‖ ^ 2 ∧
      ENNReal.ofReal (penaltyObjective x f fBar lam y) =
        TauCeti.transportMapCost (fun z : E × E ↦ edist z.1 z.2 ^ 2)
          (TauCeti.Probability.empiricalFiniteMeasure x : Measure E) T := by
  have hpen : penaltyObjective x f fBar lam y = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - y i‖ ^ 2 := by
    rw [penaltyObjective_def]
    have hzero : ∀ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, f k (y i) - fBar k = 0 := fun k ↦ by
      have hk := hcon.integral_eq k
      rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
        Fintype.card_fin, smul_eq_mul] at hk
      rw [hk, sub_self]
    simp [hzero]
  refine ⟨hpen, ?_⟩
  rw [hpen, TauCeti.transportMapCost_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    lintegral_finsetSum_measure]
  have hdirac : ∀ i : Fin n,
      ∫⁻ a, edist a (T a) ^ 2
          ∂(((Fintype.card (Fin n) : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) =
        (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖x i - y i‖ ^ 2) := fun i ↦ by
    rw [lintegral_smul_measure, lintegral_dirac, hT i, edist_dist, dist_eq_norm,
      ENNReal.ofReal_pow (norm_nonneg _), Fintype.card_fin, smul_eq_mul]
  simp_rw [hdirac, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ENNReal.ofReal_natCast]

end EmpiricalAndPenalty

/-! ### 2. Heaviside step function and `tanh` mollification -/

section HeavisideMollifier

/-- Unmollified Heaviside step function `1_{[0, ∞)}`. -/
def heavisideStep (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0
/-- Defining identity for `heavisideStep`. -/
theorem heavisideStep_def (z : ℝ) : heavisideStep z = if 0 ≤ z then 1 else 0 := by rfl
/-- Away from `0`, `heavisideStep` is locally constant and has derivative `0`. -/
theorem hasDerivAt_heavisideStep_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt heavisideStep 0 z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
    rw [heavisideStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)]
  · refine (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
    rw [heavisideStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hy.le h]
/-- The derivative of `heavisideStep` vanishes at every `z ≠ 0`. -/
theorem deriv_heavisideStep_eq_zero {z : ℝ} (hz : z ≠ 0) : deriv heavisideStep z = 0 :=
  (hasDerivAt_heavisideStep_of_ne_zero hz).deriv

/-- For `y i ≠ 0`, the penalty term using the unmollified `heavisideStep` is locally constant in
the `i`-th coordinate, so the partial derivative of `penaltyObjective` equals the pure transport
derivative `2 * (n : ℝ)⁻¹ * (y i - x i)`. -/
theorem hasDerivAt_penaltyObjective_heavisideStep_update {n : ℕ} (x y : Fin n → ℝ)
    (fBar lam : Fin 1 → ℝ) (i : Fin n) (hyi : y i ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦
        penaltyObjective x (fun _ : Fin 1 ↦ heavisideStep) fBar lam (Function.update y i t))
      (2 * (n : ℝ)⁻¹ * (y i - x i)) (y i) := by
  have hheav : heavisideStep =ᶠ[𝓝 (y i)] fun _ ↦ heavisideStep (y i) := by
    rcases lt_or_gt_of_ne hyi with hlt | hgt
    · filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      rw [heavisideStep_def, heavisideStep_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
    · filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      rw [heavisideStep_def, heavisideStep_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ht.le h,
        ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]
  let cTrans : ℝ := ∑ j ∈ Finset.univ.erase i, (x j - y j) ^ 2
  let cPen : ℝ :=
    ∑ k : Fin 1, lam k * ((n : ℝ)⁻¹ * ∑ j : Fin n, heavisideStep (y j) - fBar k) ^ 2
  have hsub : HasDerivAt (fun t : ℝ ↦ x i - t) (-1) (y i) :=
    (hasDerivAt_id (y i)).const_sub (x i)
  have hbase : HasDerivAt (fun t : ℝ ↦ (n : ℝ)⁻¹ * ((x i - t) ^ 2 + cTrans) + cPen)
      (2 * (n : ℝ)⁻¹ * (y i - x i)) (y i) := by
    have hd := (((hsub.pow 2).add_const cTrans).const_mul (n : ℝ)⁻¹).add_const cPen
    refine hd.congr_deriv ?_
    ring
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [hheav] with t ht
  rw [penaltyObjective_def]
  congr 1
  · congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, Real.norm_eq_abs,
      sq_abs]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    congr 1
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact ht
    · rw [Function.update_of_ne hji]

/-- At the prior sample configuration `y = x` with `x i ≠ 0`, the partial derivative of the
unmollified Heaviside `penaltyObjective` with respect to the `i`-th coordinate vanishes, stalling
gradient descent regardless of the constraint residual. -/
theorem deriv_penaltyObjective_heavisideStep_update_at_prior_eq_zero {n : ℕ} (x : Fin n → ℝ)
    (fBar lam : Fin 1 → ℝ) (i : Fin n) (hxi : x i ≠ 0) :
    deriv
      (fun t : ℝ ↦
        penaltyObjective x (fun _ : Fin 1 ↦ heavisideStep) fBar lam (Function.update x i t))
      (x i) = 0 := by
  rw [(hasDerivAt_penaltyObjective_heavisideStep_update x x fBar lam i hxi).deriv, sub_self,
    mul_zero]

/-- Smooth `tanh` mollification `f^ε(z) = (tanh (z / eps) + 1) / 2` of the Heaviside step. -/
def heavisideMollifier (eps z : ℝ) : ℝ := (Real.tanh (z / eps) + 1) / 2
/-- Defining identity for `heavisideMollifier`. -/
theorem heavisideMollifier_def (eps z : ℝ) :
    heavisideMollifier eps z = (Real.tanh (z / eps) + 1) / 2 := by rfl
/-- `heavisideMollifier` is strictly positive everywhere. -/
theorem heavisideMollifier_pos (eps z : ℝ) : 0 < heavisideMollifier eps z := by
  rw [heavisideMollifier_def]; linarith [Real.neg_one_lt_tanh (z / eps)]
/-- `heavisideMollifier` is strictly less than `1` everywhere. -/
theorem heavisideMollifier_lt_one (eps z : ℝ) : heavisideMollifier eps z < 1 := by
  rw [heavisideMollifier_def]; linarith [Real.tanh_lt_one (z / eps)]
/-- At `z = 0`, `heavisideMollifier eps 0 = 1 / 2` for every `eps`. -/
theorem heavisideMollifier_zero (eps : ℝ) : heavisideMollifier eps 0 = 1 / 2 := by
  rw [heavisideMollifier_def, zero_div, Real.tanh_zero, zero_add, one_div]

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from
    funext fun t ↦ Real.tanh_eq_sinh_div_cosh t]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine hd.congr_deriv ?_
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp; linarith

/-- For `eps ≠ 0`, `heavisideMollifier eps` has derivative `(2 * eps)⁻¹ * (cosh (z / eps))⁻¹ ^ 2`
at every `z : ℝ`. -/
theorem hasDerivAt_heavisideMollifier {eps : ℝ} (heps : eps ≠ 0) (z : ℝ) :
    HasDerivAt (heavisideMollifier eps) ((2 * eps)⁻¹ * (Real.cosh (z / eps))⁻¹ ^ 2) z := by
  have hd_arg : HasDerivAt (fun t : ℝ ↦ t / eps) (1 / eps) z := (hasDerivAt_id z).div_const eps
  have hd := (((hasDerivAt_tanh (z / eps)).comp z hd_arg).add_const (1 : ℝ)).div_const 2
  have hfun : (fun t ↦ ((Real.tanh ∘ fun t ↦ t / eps) t + 1) / 2) = heavisideMollifier eps :=
    funext fun t ↦ (heavisideMollifier_def eps t).symm
  rw [hfun] at hd
  exact hd.congr_deriv (by field_simp)
/-- For `0 < eps`, `deriv (heavisideMollifier eps) z > 0` at every point `z : ℝ`. -/
theorem deriv_heavisideMollifier_pos {eps : ℝ} (heps : 0 < eps) (z : ℝ) :
    0 < deriv (heavisideMollifier eps) z := by
  rw [(hasDerivAt_heavisideMollifier heps.ne' z).deriv]
  exact mul_pos (inv_pos.mpr (by positivity)) (pow_pos (inv_pos.mpr (Real.cosh_pos _)) 2)

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : ∀ u : ℝ, Real.tanh u = (1 - Real.exp (-u) * (Real.exp u)⁻¹) /
      (1 + Real.exp (-u) * (Real.exp u)⁻¹) := fun u ↦ by
    rw [Real.tanh_eq]; have hne : Real.exp u ≠ 0 := Real.exp_ne_zero u; field_simp
  rw [show Real.tanh = fun u : ℝ ↦ (1 - Real.exp (-u) * (Real.exp u)⁻¹) /
      (1 + Real.exp (-u) * (Real.exp u)⁻¹) from funext heq]
  have hzero : Tendsto (fun u : ℝ ↦ Real.exp (-u) * (Real.exp u)⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul
      (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop)
  have hnum : Tendsto (fun u : ℝ ↦ 1 - Real.exp (-u) * (Real.exp u)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  have hden : Tendsto (fun u : ℝ ↦ 1 + Real.exp (-u) * (Real.exp u)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hzero
  simpa [Pi.div_def] using hnum.div hden one_ne_zero

/-- As `eps → 0⁺`, `heavisideMollifier eps z → 1` for every `0 < z`. -/
theorem tendsto_heavisideMollifier_pos {z : ℝ} (hz : 0 < z) :
    Tendsto (fun eps ↦ heavisideMollifier eps z) (𝓝[>] 0) (𝓝 1) := by
  have harg : Tendsto (fun eps : ℝ ↦ z / eps) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop hz (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hlim : Tendsto (fun eps : ℝ ↦ (Real.tanh (z / eps) + 1) / 2) (𝓝[>] 0) (𝓝 ((1 + 1) / 2)) :=
    ((tendsto_tanh_atTop.comp harg).add tendsto_const_nhds).div_const 2
  norm_num at hlim; simpa only [heavisideMollifier_def] using hlim
/-- As `eps → 0⁺`, `heavisideMollifier eps 0 → 1 / 2`. -/
theorem tendsto_heavisideMollifier_zero :
    Tendsto (fun eps ↦ heavisideMollifier eps 0) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  simp_rw [heavisideMollifier_zero]; exact tendsto_const_nhds
/-- As `eps → 0⁺`, `heavisideMollifier eps z → 0` for every `z < 0`. -/
theorem tendsto_heavisideMollifier_neg {z : ℝ} (hz : z < 0) :
    Tendsto (fun eps ↦ heavisideMollifier eps z) (𝓝[>] 0) (𝓝 0) := by
  have hsym : ∀ eps : ℝ, heavisideMollifier eps z = 1 - heavisideMollifier eps (-z) := fun eps ↦ by
    rw [heavisideMollifier_def, heavisideMollifier_def, neg_div, Real.tanh_neg]; ring
  simp_rw [hsym]
  simpa using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_heavisideMollifier_pos (neg_pos.mpr hz))

end HeavisideMollifier

/-! ### 3. Gaussian KDE, smoothing barriers, and Armijo line search -/

section KDEBarriersAndArmijo

/-- Change-of-measure identity rewriting the `L²` density integral `∫ p² ∂ν` as the expectation
`∫ p ∂μ` under `μ ≪ ν`. -/
theorem integral_sq_density_eq_integral_density {X : Type*} [MeasurableSpace X] {ν μ : Measure X}
    [SigmaFinite ν] [IsFiniteMeasure μ] (hμν : μ ≪ ν) :
    ∫ y, (μ.rnDeriv ν y).toReal ^ 2 ∂ν = ∫ y, (μ.rnDeriv ν y).toReal ∂μ := by
  have hsq : (fun y ↦ (μ.rnDeriv ν y).toReal ^ 2) =
      fun y ↦ (μ.rnDeriv ν y).toReal • (μ.rnDeriv ν y).toReal := funext fun y ↦ by
    rw [smul_eq_mul, sq]
  rw [hsq, integral_rnDeriv_smul hμν]

/-- Change-of-measure identity rewriting the set integral `∫ y in D, p(y)⁻¹ ∂ν` as the expectation
`∫ y, 1_D(y) / p(y)² ∂μ` under `μ ≪ ν` when `0 < p < ∞` holds `ν`-a.e. on `D`. -/
theorem setIntegral_inv_density_eq_integral_indicator_div_sq {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [SigmaFinite ν] [IsFiniteMeasure μ] {D : Set X} (hD : MeasurableSet D)
    (hμν : μ ≪ ν) (hpos : ∀ᵐ y ∂(ν.restrict D), 0 < μ.rnDeriv ν y)
    (hlt : ∀ᵐ y ∂(ν.restrict D), μ.rnDeriv ν y < ⊤) :
    ∫ y in D, ((μ.rnDeriv ν y).toReal)⁻¹ ∂ν =
      ∫ y, D.indicator (fun z ↦ (((μ.rnDeriv ν z).toReal) ^ 2)⁻¹) y ∂μ := by
  rw [integral_indicator hD, ← setIntegral_rnDeriv_smul hμν hD]
  refine integral_congr_ae ?_
  filter_upwards [hpos, hlt] with y hy0 hytop
  have hp : (μ.rnDeriv ν y).toReal ≠ 0 := (ENNReal.toReal_pos hy0.ne' hytop.ne).ne'
  rw [smul_eq_mul]
  field_simp [hp]

/-- The standard normal density `gaussianPDFReal 0 1` is a `ProbabilityTheory.IsDensityKernel`. -/
theorem isDensityKernel_gaussianPDFReal_zero_one :
    ProbabilityTheory.IsDensityKernel (gaussianPDFReal 0 1) :=
  ⟨integrable_gaussianPDFReal 0 1, gaussianPDFReal_nonneg 0 1,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩
/-- Continuity of `gaussianPDFReal 0 1`. -/
theorem continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [show gaussianPDFReal 0 1 =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) from
    funext TauCeti.Probability.gaussianPDFReal_zero_one]
  fun_prop
/-- For `0 < n` and `0 < h`, the Gaussian Parzen–Rosenblatt KDE is strictly positive
everywhere. -/
theorem parzenRosenblattKDE_gaussian_pos {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (y : Fin n → ℝ) (z : ℝ) :
    0 < ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y z := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [ProbabilityTheory.parzenRosenblattKDE_apply, ProbabilityTheory.scaledKernel_apply,
    Fintype.card_fin]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (Finset.sum_pos (fun j _ ↦ mul_pos (inv_pos.mpr hh)
      (gaussianPDFReal_pos 0 1 _ one_ne_zero)) Finset.univ_nonempty)
/-- Continuity of the Gaussian Parzen–Rosenblatt KDE `parzenRosenblattKDE`. -/
theorem continuous_parzenRosenblattKDE_gaussian (h : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    Continuous (ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y) := by
  rw [show ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y =
      fun z ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, h⁻¹ * gaussianPDFReal 0 1 ((z - y j) / h) from
    funext fun z ↦ by
      simp [ProbabilityTheory.parzenRosenblattKDE_apply, ProbabilityTheory.scaledKernel_apply]]
  exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_gaussianPDFReal_zero_one.comp
      ((continuous_id.sub continuous_const).div_const h)))
/-- Mass preservation: for `0 < n` and `0 < h`, the Gaussian Parzen–Rosenblatt KDE integrates to
`1` and defines a Borel probability measure. -/
theorem isProbabilityMeasure_withDensity_parzenRosenblattKDE_gaussian {n : ℕ} (hn : 0 < n)
    {h : ℝ} (hh : 0 < h) (y : Fin n → ℝ) :
    IsProbabilityMeasure (volume.withDensity fun z ↦
      ENNReal.ofReal (ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y z)) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact isDensityKernel_gaussianPDFReal_zero_one
    |>.isProbabilityMeasure_withDensity_parzenRosenblattKDE hh y
/-- Sample-average formula for the empirical `L²` density term inside `B_δ`. -/
theorem parzenRosenblattKDE_gaussian_avg_eq (h : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    (n : ℝ)⁻¹ *
        ∑ i : Fin n, ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y (y i) =
      ((n : ℝ) ^ 2 * h)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, gaussianPDFReal 0 1 ((y i - y j) / h) := by
  simp only [ProbabilityTheory.parzenRosenblattKDE_apply, ProbabilityTheory.scaledKernel_apply,
    Fintype.card_fin, ← Finset.mul_sum]
  ring
/-- Sample-average formula for the inverse-density term inside `B_0^ε`. -/
theorem invDensityTerm_eq {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (phi : ℝ → ℝ) (y : Fin n → ℝ) :
    (n : ℝ)⁻¹ *
        ∑ i : Fin n,
          phi (y i) / ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y (y i) ^ 2 =
      (n : ℝ) * h ^ 2 *
        ∑ i : Fin n, phi (y i) / (∑ j : Fin n, gaussianPDFReal 0 1 ((y i - y j) / h)) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hh0 : h ≠ 0 := hh.ne'
  have hterm : ∀ i : Fin n,
      phi (y i) / ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y (y i) ^ 2 =
        (n : ℝ) ^ 2 * h ^ 2 *
          (phi (y i) / (∑ j : Fin n, gaussianPDFReal 0 1 ((y i - y j) / h)) ^ 2) := fun i ↦ by
    simp only [ProbabilityTheory.parzenRosenblattKDE_apply, ProbabilityTheory.scaledKernel_apply,
      Fintype.card_fin, ← Finset.mul_sum]
    field_simp [hn0, hh0]
  simp_rw [hterm, ← Finset.mul_sum]; field_simp [hn0]

/-- Log-barrier `B_δ` enforcing the empirical KDE `L²` density bound `≤ M_delta`. -/
def densityBarrier (h M_delta : ℝ) {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  -Real.log (M_delta -
    (n : ℝ)⁻¹ * ∑ i : Fin n, ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y (y i))
/-- Defining identity for `densityBarrier`. -/
theorem densityBarrier_def (h M_delta : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    densityBarrier h M_delta y =
      -Real.log (M_delta - (n : ℝ)⁻¹ *
        ∑ i : Fin n, ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y (y i)) := by
  rfl
/-- Log-barrier `B_0^ε` enforcing the weighted inverse-density bound `≤ M_0`. -/
def invDensityBarrier (h M_0 : ℝ) {n : ℕ} (phi : ℝ → ℝ) (y : Fin n → ℝ) : ℝ :=
  -Real.log (M_0 - (n : ℝ)⁻¹ * ∑ i : Fin n,
    phi (y i) / ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y (y i) ^ 2)
/-- Defining identity for `invDensityBarrier`. -/
theorem invDensityBarrier_def (h M_0 : ℝ) {n : ℕ} (phi : ℝ → ℝ) (y : Fin n → ℝ) :
    invDensityBarrier h M_0 phi y =
      -Real.log (M_0 - (n : ℝ)⁻¹ * ∑ i : Fin n,
        phi (y i) /
          ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y (y i) ^ 2) := by
  rfl
/-- Full mollified barrier objective `L^{ε, t}` combining penalty and density log-barriers. -/
def fullBarrierObjective {n K : ℕ} (x : Fin n → ℝ) (fEps : Fin K → ℝ → ℝ)
    (fBar lam : Fin K → ℝ) (h M_delta M_0 lam_delta lam_0 t : ℝ)
    (phi : ℝ → ℝ) (y : Fin n → ℝ) : ℝ :=
  penaltyObjective x fEps fBar lam y + (lam_delta / t) * densityBarrier h M_delta y +
    (lam_0 / t) * invDensityBarrier h M_0 phi y
/-- Defining identity for `fullBarrierObjective`. -/
theorem fullBarrierObjective_def {n K : ℕ} (x : Fin n → ℝ) (fEps : Fin K → ℝ → ℝ)
    (fBar lam : Fin K → ℝ) (h M_delta M_0 lam_delta lam_0 t : ℝ)
    (phi : ℝ → ℝ) (y : Fin n → ℝ) :
    fullBarrierObjective x fEps fBar lam h M_delta M_0 lam_delta lam_0 t phi y =
      penaltyObjective x fEps fBar lam y + (lam_delta / t) * densityBarrier h M_delta y +
        (lam_0 / t) * invDensityBarrier h M_0 phi y := by rfl
/-- When the `L²` barrier slack lies in `(0, 1]`, `densityBarrier` is nonnegative. -/
theorem densityBarrier_nonneg_of_pos_of_le_one {h M_delta : ℝ} {n : ℕ} {y : Fin n → ℝ}
    (hpos : 0 < M_delta - (n : ℝ)⁻¹ *
      ∑ i : Fin n, ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y (y i))
    (hle : M_delta - (n : ℝ)⁻¹ *
      ∑ i : Fin n, ProbabilityTheory.parzenRosenblattKDE (gaussianPDFReal 0 1) h y (y i) ≤ 1) :
    0 ≤ densityBarrier h M_delta y := by
  rw [densityBarrier_def, neg_nonneg]; exact Real.log_nonpos hpos.le hle

private lemma hasDerivAt_neg_grad_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : E → ℝ} {g y : E} (hL : HasGradientAt L g y) :
    HasDerivAt (fun t : ℝ ↦ L (y - t • g)) (-‖g‖ ^ 2) 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ y - t • g) (-g) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • g) g 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const g
    have h2 : HasDerivAt (fun t : ℝ ↦ y - t • g) (0 - g) 0 := (hasDerivAt_const (0 : ℝ) y).sub h1
    rwa [zero_sub] at h2
  have hL' : HasFDerivAt L (InnerProductSpace.toDual ℝ E g) (y - (0 : ℝ) • g) := by
    simpa using hL.hasFDerivAt
  have hraw := hL'.comp_hasDerivAt (0 : ℝ) hcurve
  rwa [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq] at hraw

/-- Exact equivalence between `Optimization.SatisfiesArmijo` along the negative gradient ray
`t ↦ L (y - t • g)` and the sufficient-decrease inequality `L (y - η • g) ≤ L y - α * η * ‖g‖²`. -/
theorem satisfiesArmijo_neg_grad_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : E → ℝ} {g y : E} (hL : HasGradientAt L g y) (α η : ℝ) :
    Optimization.SatisfiesArmijo (fun t : ℝ ↦ L (y - t • g)) α η ↔
      0 < η ∧ L (y - η • g) ≤ L y - α * η * ‖g‖ ^ 2 := by
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt (hasDerivAt_neg_grad_line hL),
    zero_smul, sub_zero]
  refine and_congr_right fun _ ↦ ?_
  have hring : L y + α * η * (-‖g‖ ^ 2) = L y - α * η * ‖g‖ ^ 2 := by ring
  rw [hring]

/-- **Corrected Armijo step decrease**: any `η > 0` satisfying `L (y - η • g) ≤ L y - α * η * ‖g‖²`
with `α > 0` and `g ≠ 0` strictly decreases `L`. -/
theorem armijo_step_decreases {E : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    {L : E → ℝ} {g y : E} {η α : ℝ} (hη : 0 < η) (hα : 0 < α) (hg : g ≠ 0)
    (harm : L (y - η • g) ≤ L y - α * η * ‖g‖ ^ 2) : L (y - η • g) < L y := by
  have hdrop : 0 < α * η * ‖g‖ ^ 2 := mul_pos (mul_pos hα hη) (pow_pos (norm_pos_iff.mpr hg) 2)
  linarith

/-- **Corrected Armijo-Goldstein sufficient-decrease theorem**: if `HasGradientAt L g y`, `g ≠ 0`,
and `0 < α < 1`, then for all sufficiently small `η ∈ (0, η₀)`, `Optimization.SatisfiesArmijo`
holds along `t ↦ L (y - t • g)` with parameter `α`, `L (y - η • g) ≤ L y - α * η * ‖g‖²`, and
`L (y - η • g) < L y`. -/
theorem armijo_sufficient_decrease_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {g y : E}
    (hL : HasGradientAt L g y) (hg : g ≠ 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀,
      Optimization.SatisfiesArmijo (fun t : ℝ ↦ L (y - t • g)) α η ∧
        L (y - η • g) ≤ L y - α * η * ‖g‖ ^ 2 ∧ L (y - η • g) < L y := by
  have hcomp := hasDerivAt_neg_grad_line hL
  have hlt : -‖g‖ ^ 2 < -α * ‖g‖ ^ 2 := by nlinarith [pow_pos (norm_pos_iff.mpr hg) 2]
  have hev : {η : ℝ | slope (fun t : ℝ ↦ L (y - t • g)) 0 η < -α * ‖g‖ ^ 2} ∈ 𝓝[≠] (0 : ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).eventually (Iio_mem_nhds hlt)
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨η₀, hη₀, hball⟩ := hev
  refine ⟨η₀, hη₀, fun η hη ↦ ?_⟩
  have hmem : η ∈ Metric.ball (0 : ℝ) η₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]; exact hη.2
  have hslope := hball ⟨hmem, hη.1.ne'⟩
  simp only [Set.mem_ofPred_eq, slope_def_field, sub_zero, zero_smul, div_lt_iff₀ hη.1] at hslope
  have harm : L (y - η • g) ≤ L y - α * η * ‖g‖ ^ 2 := by linarith
  exact ⟨(satisfiesArmijo_neg_grad_iff hL α η).mpr ⟨hη.1, harm⟩,
    harm, armijo_step_decreases hη.1 hα0 hg harm⟩

end KDEBarriersAndArmijo

/-! ### 4. Section 6 exotic option payoffs, static replication, and log-normal priors -/

section FinanceOptions

/-- Vanilla European call payoff `(s - strike)⁺ = reluPayoff strike s`. -/
def vanillaCall (strike s : ℝ) : ℝ := reluPayoff strike s
/-- Defining identity for `vanillaCall`. -/
theorem vanillaCall_def (strike s : ℝ) : vanillaCall strike s = reluPayoff strike s := by rfl
/-- Explicit `max` formula for `vanillaCall`. -/
theorem vanillaCall_eq_max (strike s : ℝ) : vanillaCall strike s = max (s - strike) 0 := by
  rw [vanillaCall_def, reluPayoff_def]
/-- Down-and-out call payoff `max (s - s₁) 0 · 1_{[H₀, ∞)}(s)`. -/
def downAndOutCall (H₀ s₁ s : ℝ) : ℝ := if H₀ ≤ s then max (s - s₁) 0 else 0
/-- Defining identity for `downAndOutCall`. -/
theorem downAndOutCall_def (H₀ s₁ s : ℝ) :
    downAndOutCall H₀ s₁ s = if H₀ ≤ s then max (s - s₁) 0 else 0 := by rfl
/-- Cash-or-nothing binary call payoff `C · 1_{[s₂, ∞)}(s)`. -/
def cashOrNothing (C s₂ s : ℝ) : ℝ := if s₂ ≤ s then C else 0
/-- Defining identity for `cashOrNothing`. -/
theorem cashOrNothing_def (C s₂ s : ℝ) :
    cashOrNothing C s₂ s = if s₂ ≤ s then C else 0 := by rfl
/-- Asset-or-nothing binary call payoff `s · 1_{[s₃, ∞)}(s)`. -/
def assetOrNothing (s₃ s : ℝ) : ℝ := if s₃ ≤ s then s else 0
/-- Defining identity for `assetOrNothing`. -/
theorem assetOrNothing_def (s₃ s : ℝ) :
    assetOrNothing s₃ s = if s₃ ≤ s then s else 0 := by rfl

/-- Measurability of `vanillaCall strike`. -/
theorem measurable_vanillaCall (strike : ℝ) : Measurable (vanillaCall strike) :=
  measurable_reluPayoff strike
/-- Measurability of `downAndOutCall H₀ s₁`. -/
theorem measurable_downAndOutCall (H₀ s₁ : ℝ) : Measurable (downAndOutCall H₀ s₁) := by
  rw [show downAndOutCall H₀ s₁ = fun s ↦ if H₀ ≤ s then max (s - s₁) 0 else 0 from
    funext (downAndOutCall_def H₀ s₁)]
  exact Measurable.ite measurableSet_Ici ((measurable_id.sub_const s₁).max measurable_const)
    measurable_const
/-- Measurability of `cashOrNothing C s₂`. -/
theorem measurable_cashOrNothing (C s₂ : ℝ) : Measurable (cashOrNothing C s₂) := by
  rw [show cashOrNothing C s₂ = fun s ↦ if s₂ ≤ s then C else 0 from
    funext (cashOrNothing_def C s₂)]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const
/-- Measurability of `assetOrNothing s₃`. -/
theorem measurable_assetOrNothing (s₃ : ℝ) : Measurable (assetOrNothing s₃) := by
  rw [show assetOrNothing s₃ = fun s ↦ if s₃ ≤ s then s else 0 from
    funext (assetOrNothing_def s₃)]
  exact Measurable.ite measurableSet_Ici measurable_id measurable_const
/-- Nonnegativity of `downAndOutCall`. -/
theorem downAndOutCall_nonneg (H₀ s₁ s : ℝ) : 0 ≤ downAndOutCall H₀ s₁ s := by
  rw [downAndOutCall_def]; split_ifs; exacts [le_max_right _ _, le_rfl]

/-- Static replication of `assetOrNothing` as `vanillaCall + cashOrNothing`. -/
theorem assetOrNothing_eq_vanillaCall_add_cashOrNothing (s₃ s : ℝ) :
    assetOrNothing s₃ s = vanillaCall s₃ s + cashOrNothing s₃ s₃ s := by
  rw [assetOrNothing_def, vanillaCall_eq_max, cashOrNothing_def]
  by_cases hs : s₃ ≤ s
  · simp [hs]
  · simp [hs, max_eq_right (sub_nonpos.mpr (le_of_not_ge hs))]
/-- A down-and-out call is dominated everywhere by the corresponding vanilla call. -/
theorem downAndOutCall_le_vanillaCall (H₀ s₁ s : ℝ) :
    downAndOutCall H₀ s₁ s ≤ vanillaCall s₁ s := by
  rw [downAndOutCall_def, vanillaCall_eq_max]; split_ifs; exacts [le_rfl, le_max_right _ _]
/-- For `H₀ ≤ s₁`, `downAndOutCall H₀ s₁` equals `vanillaCall s₁`. -/
theorem downAndOutCall_eq_vanillaCall_of_le {H₀ s₁ : ℝ} (h : H₀ ≤ s₁) (s : ℝ) :
    downAndOutCall H₀ s₁ s = vanillaCall s₁ s := by
  rw [downAndOutCall_def, vanillaCall_eq_max]
  by_cases hs : H₀ ≤ s
  · simp [hs]
  · simp [hs, max_eq_right (sub_nonpos.mpr ((not_le.mp hs).trans_le h).le)]
/-- For `s₁ < H₀`, `downAndOutCall H₀ s₁` equals `vanillaCall H₀ + cashOrNothing (H₀ - s₁) H₀`. -/
theorem downAndOutCall_eq_of_lt {H₀ s₁ : ℝ} (h : s₁ < H₀) (s : ℝ) :
    downAndOutCall H₀ s₁ s = vanillaCall H₀ s + cashOrNothing (H₀ - s₁) H₀ s := by
  rw [downAndOutCall_def, vanillaCall_eq_max, cashOrNothing_def]
  by_cases hs : H₀ ≤ s
  · simp [hs, max_eq_left (by linarith : 0 ≤ s - s₁)]
  · simp [hs, max_eq_right (sub_nonpos.mpr (not_le.mp hs).le)]
/-- Model-free pointwise call-spread upper and lower bounds for `cashOrNothing 1 K` (`ε > 0`). -/
theorem cashOrNothing_callSpread_bounds {ε : ℝ} (hε : 0 < ε) (K s : ℝ) :
    (vanillaCall K s - vanillaCall (K + ε) s) / ε ≤ cashOrNothing 1 K s ∧
      cashOrNothing 1 K s ≤ (vanillaCall (K - ε) s - vanillaCall K s) / ε := by
  rw [cashOrNothing_def, vanillaCall_eq_max, vanillaCall_eq_max, vanillaCall_eq_max]
  refine ⟨(div_le_iff₀ hε).mpr ?_, (le_div_iff₀ hε).mpr ?_⟩
  · by_cases hK : K ≤ s
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hK h, one_mul, sub_le_iff_le_add]
      exact max_le (by linarith [le_max_left (s - (K + ε)) 0])
        (by linarith [le_max_right (s - (K + ε)) 0])
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hK, zero_mul, sub_nonpos,
        max_eq_right (sub_nonpos.mpr (not_le.mp hK).le)]
      exact le_max_right _ _
  · by_cases hK : K ≤ s
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hK h, one_mul,
        max_eq_left (sub_nonneg.mpr hK), le_sub_iff_add_le]
      exact le_max_of_le_left (by linarith)
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hK, zero_mul, sub_nonneg,
        max_eq_right (sub_nonpos.mpr (not_le.mp hK).le)]
      exact le_max_right _ _

private lemma integrable_id_of_hasFiniteMoment_one {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) : Integrable id μ :=
  memLp_one_iff_integrable.mp hμ.memLp_id

/-- Any finite measure with finite first moment integrates `vanillaCall strike`. -/
theorem integrable_vanillaCall_of_hasFiniteMoment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (strike : ℝ) : Integrable (vanillaCall strike) μ := by
  refine ((integrable_id_of_hasFiniteMoment_one hμ).norm.add (integrable_const |strike|)).mono'
    (measurable_vanillaCall strike).aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (by rw [vanillaCall_def]; exact reluPayoff_nonneg strike s),
    vanillaCall_def]
  exact (reluPayoff_le_abs_sub strike s).trans (abs_sub s strike)
/-- Any finite measure with finite first moment integrates `downAndOutCall H₀ s₁`. -/
theorem integrable_downAndOutCall_of_hasFiniteMoment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (H₀ s₁ : ℝ) :
    Integrable (downAndOutCall H₀ s₁) μ := by
  refine (integrable_vanillaCall_of_hasFiniteMoment hμ s₁).mono'
    (measurable_downAndOutCall H₀ s₁).aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (downAndOutCall_nonneg H₀ s₁ s)]
  exact downAndOutCall_le_vanillaCall H₀ s₁ s
/-- Any finite measure integrates `cashOrNothing C s₂`. -/
theorem integrable_cashOrNothing {μ : Measure ℝ} [IsFiniteMeasure μ] (C s₂ : ℝ) :
    Integrable (cashOrNothing C s₂) μ := by
  refine (integrable_const |C|).mono' (measurable_cashOrNothing C s₂).aestronglyMeasurable
    (.of_forall fun s ↦ ?_)
  rw [cashOrNothing_def]; split_ifs <;> simp
/-- Any finite measure with finite first moment integrates `assetOrNothing s₃`. -/
theorem integrable_assetOrNothing_of_hasFiniteMoment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (s₃ : ℝ) : Integrable (assetOrNothing s₃) μ := by
  refine (integrable_id_of_hasFiniteMoment_one hμ).norm.mono'
    (measurable_assetOrNothing s₃).aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [assetOrNothing_def]; split_ifs <;> simp [abs_nonneg]

/-- Model-free asset-or-nothing price identity under finite first moment. -/
theorem integral_assetOrNothing_eq_of_hasFiniteMoment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (s₃ : ℝ) :
    ∫ s, assetOrNothing s₃ s ∂μ =
      ∫ s, vanillaCall s₃ s ∂μ + ∫ s, cashOrNothing s₃ s₃ s ∂μ := by
  simp_rw [assetOrNothing_eq_vanillaCall_add_cashOrNothing s₃]
  exact integral_add (integrable_vanillaCall_of_hasFiniteMoment hμ s₃)
    (integrable_cashOrNothing s₃ s₃)
/-- Model-free upper bound on the down-and-out call price by the vanilla call price. -/
theorem integral_downAndOutCall_le_of_hasFiniteMoment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (H₀ s₁ : ℝ) :
    ∫ s, downAndOutCall H₀ s₁ s ∂μ ≤ ∫ s, vanillaCall s₁ s ∂μ :=
  integral_mono (integrable_downAndOutCall_of_hasFiniteMoment hμ H₀ s₁)
    (integrable_vanillaCall_of_hasFiniteMoment hμ s₁) (downAndOutCall_le_vanillaCall H₀ s₁)
/-- Model-free down-and-out call price identity for `H₀ ≤ s₁`. -/
theorem integral_downAndOutCall_eq_of_le (μ : Measure ℝ) {H₀ s₁ : ℝ} (h : H₀ ≤ s₁) :
    ∫ s, downAndOutCall H₀ s₁ s ∂μ = ∫ s, vanillaCall s₁ s ∂μ := by
  simp_rw [downAndOutCall_eq_vanillaCall_of_le h]
/-- Model-free down-and-out call price identity for `s₁ < H₀`. -/
theorem integral_downAndOutCall_eq_of_lt_of_hasFiniteMoment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {H₀ s₁ : ℝ} (h : s₁ < H₀) :
    ∫ s, downAndOutCall H₀ s₁ s ∂μ =
      ∫ s, vanillaCall H₀ s ∂μ + ∫ s, cashOrNothing (H₀ - s₁) H₀ s ∂μ := by
  simp_rw [downAndOutCall_eq_of_lt h]
  exact integral_add (integrable_vanillaCall_of_hasFiniteMoment hμ H₀)
    (integrable_cashOrNothing (H₀ - s₁) H₀)
/-- Model-free call-spread arbitrage bounds on the unit cash-or-nothing price (`ε > 0`). -/
theorem integral_cashOrNothing_callSpread_bounds_of_hasFiniteMoment {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ) {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    (∫ s, vanillaCall K s ∂μ - ∫ s, vanillaCall (K + ε) s ∂μ) / ε ≤
        ∫ s, cashOrNothing 1 K s ∂μ ∧
      ∫ s, cashOrNothing 1 K s ∂μ ≤
        (∫ s, vanillaCall (K - ε) s ∂μ - ∫ s, vanillaCall K s ∂μ) / ε := by
  have hK := integrable_vanillaCall_of_hasFiniteMoment hμ K
  have hKp := integrable_vanillaCall_of_hasFiniteMoment hμ (K + ε)
  have hKm := integrable_vanillaCall_of_hasFiniteMoment hμ (K - ε)
  have hC := integrable_cashOrNothing (μ := μ) 1 K
  refine ⟨?_, ?_⟩
  · rw [← integral_sub hK hKp, div_eq_inv_mul, ← integral_const_mul]
    exact integral_mono ((hK.sub hKp).const_mul ε⁻¹) hC fun s ↦ by
      simpa [div_eq_inv_mul] using (cashOrNothing_callSpread_bounds hε K s).1
  · rw [← integral_sub hKm hK, div_eq_inv_mul, ← integral_const_mul]
    exact integral_mono hC ((hKm.sub hK).const_mul ε⁻¹) fun s ↦ by
      simpa [div_eq_inv_mul] using (cashOrNothing_callSpread_bounds hε K s).2
/-- Calibrated asset-or-nothing identity and down-and-out call bound under
`ExpectationConstrained (fun j ↦ vanillaCall (ω j)) fBar μ`. -/
theorem calibrated_option_identities {ι : Type*} {ω : ι → ℝ} {fBar : ι → ℝ} {μ : Measure ℝ}
    (hcon : ExpectationConstrained (fun j ↦ vanillaCall (ω j)) fBar μ)
    (hμ : TauCeti.HasFiniteMoment 1 μ) (k : ι) (H₀ : ℝ) :
    ∫ s, assetOrNothing (ω k) s ∂μ = fBar k + ∫ s, cashOrNothing (ω k) (ω k) s ∂μ ∧
      ∫ s, downAndOutCall H₀ (ω k) s ∂μ ≤ fBar k := by
  let _ : IsProbabilityMeasure μ := hcon.isProbabilityMeasure
  rw [← hcon.integral_eq k]
  exact ⟨integral_assetOrNothing_eq_of_hasFiniteMoment hμ (ω k),
    integral_downAndOutCall_le_of_hasFiniteMoment hμ H₀ (ω k)⟩
/-- Calibrated call-spread bounds for `cashOrNothing 1 K` at strikes `K - ε`, `K`, `K + ε`. -/
theorem calibrated_cashOrNothing_callSpread_bounds {ι : Type*} {ω : ι → ℝ} {fBar : ι → ℝ}
    {μ : Measure ℝ} (hcon : ExpectationConstrained (fun j ↦ vanillaCall (ω j)) fBar μ)
    (hμ : TauCeti.HasFiniteMoment 1 μ) {ε K : ℝ} (hε : 0 < ε) {k₁ k₂ k₃ : ι}
    (hk₁ : ω k₁ = K - ε) (hk₂ : ω k₂ = K) (hk₃ : ω k₃ = K + ε) :
    (fBar k₂ - fBar k₃) / ε ≤ ∫ s, cashOrNothing 1 K s ∂μ ∧
      ∫ s, cashOrNothing 1 K s ∂μ ≤ (fBar k₁ - fBar k₂) / ε := by
  let _ : IsProbabilityMeasure μ := hcon.isProbabilityMeasure
  have hb := integral_cashOrNothing_callSpread_bounds_of_hasFiniteMoment hμ hε K
  rw [← hk₁, ← hk₃] at hb
  rw [hcon.integral_eq k₁, hcon.integral_eq k₃] at hb
  have hk2eq : ∫ s, vanillaCall K s ∂μ = fBar k₂ := by rw [← hk₂]; exact hcon.integral_eq k₂
  rwa [hk2eq] at hb

/-- Every log-normal probability measure `logNormalMeasure m v` has finite second moment. -/
theorem hasFiniteMoment_two_logNormalMeasure (m : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment 2 (TauCeti.Probability.logNormalMeasure m v) := by
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, ?_⟩
  have h2 : MemLp id 2 (TauCeti.Probability.logNormalMeasure m v) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (by simpa using TauCeti.Probability.integrable_pow_logNormalMeasure m v 2)
  exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
    aestronglyMeasurable_id (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])).2 h2
/-- Every log-normal probability measure `logNormalMeasure m v` has finite first moment. -/
theorem hasFiniteMoment_one_logNormalMeasure (m : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment 1 (TauCeti.Probability.logNormalMeasure m v) := by
  have h2 := hasFiniteMoment_two_logNormalMeasure m v
  rw [TauCeti.hasFiniteMoment_def] at h2 ⊢
  obtain ⟨x₀, hx₀⟩ := h2
  exact ⟨x₀, hx₀.mono_exponent (by norm_num)⟩
/-- All four option payoffs (`vanillaCall`, `downAndOutCall`, `cashOrNothing`, `assetOrNothing`)
are integrable against `logNormalMeasure m v`. -/
theorem integrable_optionPayoffs_logNormalMeasure (m : ℝ) (v : ℝ≥0)
    (strike H₀ s₁ C s₂ s₃ : ℝ) :
    Integrable (vanillaCall strike) (TauCeti.Probability.logNormalMeasure m v) ∧
      Integrable (downAndOutCall H₀ s₁) (TauCeti.Probability.logNormalMeasure m v) ∧
      Integrable (cashOrNothing C s₂) (TauCeti.Probability.logNormalMeasure m v) ∧
      Integrable (assetOrNothing s₃) (TauCeti.Probability.logNormalMeasure m v) :=
  have h1 := hasFiniteMoment_one_logNormalMeasure m v
  ⟨integrable_vanillaCall_of_hasFiniteMoment h1 strike,
    integrable_downAndOutCall_of_hasFiniteMoment h1 H₀ s₁,
    integrable_cashOrNothing C s₂,
    integrable_assetOrNothing_of_hasFiniteMoment h1 s₃⟩

/-- **Non-normalizability of KL upward ReLU tilting on log-normal priors**: for `v ≠ 0` and
`0 < lam`, `Real.exp (lam * reluPayoff ω x)` is not integrable against `logNormalMeasure m v`. -/
theorem not_integrable_kl_upward_relu_logNormal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (ω : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ Integrable (fun x ↦ Real.exp (lam * reluPayoff ω x))
      (TauCeti.Probability.logNormalMeasure m v) := by
  intro hInt
  apply TauCeti.Probability.not_integrable_exp_mul_logNormalMeasure m hv hlam
  refine (hInt.const_mul (Real.exp (lam * ω))).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hmono : Real.exp (lam * (x - ω)) ≤ Real.exp (lam * reluPayoff ω x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by rw [reluPayoff_def]; exact le_max_left _ _)
      hlam.le)
  calc Real.exp (lam * x) = Real.exp (lam * ω) * Real.exp (lam * (x - ω)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (lam * ω) * Real.exp (lam * reluPayoff ω x) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le

/-- **Multi-ReLU KL non-normalizability on log-normal priors**: whenever `v ≠ 0` and
`0 < ∑ k, lam k`, `Real.exp (∑ k, lam k * reluPayoff (ω k) x)` is not integrable against
`logNormalMeasure m v`. -/
theorem not_integrable_kl_multiRelu_logNormal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {K : ℕ}
    (ω lam : Fin K → ℝ) (hsum : 0 < ∑ k : Fin K, lam k) :
    ¬ Integrable (fun x ↦ Real.exp (∑ k : Fin K, lam k * reluPayoff (ω k) x))
      (TauCeti.Probability.logNormalMeasure m v) := by
  intro hInt
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact lt_irrefl 0 hsum
  let M : ℝ := Finset.univ.sup' hne ω
  apply TauCeti.Probability.not_integrable_exp_mul_logNormalMeasure m hv hsum
  refine ((integrable_const (Real.exp ((∑ k : Fin K, lam k) * M))).add
    (hInt.const_mul (Real.exp (∑ k : Fin K, lam k * ω k)))).mono' (by fun_prop)
      (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases le_or_gt M x with hMx | hxM
  · have hsum_eq : ∑ k : Fin K, lam k * reluPayoff (ω k) x =
        (∑ k : Fin K, lam k) * x - ∑ k : Fin K, lam k * ω k := by
      have hterm : ∀ k : Fin K, lam k * reluPayoff (ω k) x = lam k * x - lam k * ω k := fun k ↦ by
        have hk : ω k ≤ x := (Finset.le_sup' ω (Finset.mem_univ k)).trans hMx
        rw [reluPayoff_def, max_eq_left (sub_nonneg.mpr hk)]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hexact : Real.exp ((∑ k : Fin K, lam k) * x) = Real.exp (∑ k : Fin K, lam k * ω k) *
        Real.exp (∑ k : Fin K, lam k * reluPayoff (ω k) x) := by
      rw [hsum_eq, ← Real.exp_add]; congr 1; ring
    linarith [Real.exp_pos ((∑ k : Fin K, lam k) * M)]
  · have hle : Real.exp ((∑ k : Fin K, lam k) * x) ≤ Real.exp ((∑ k : Fin K, lam k) * M) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxM.le hsum.le)
    linarith [mul_nonneg (Real.exp_pos (∑ k : Fin K, lam k * ω k)).le
      (Real.exp_pos (∑ k : Fin K, lam k * reluPayoff (ω k) x)).le]

end FinanceOptions

end Papers.arxiv_2601_06830
