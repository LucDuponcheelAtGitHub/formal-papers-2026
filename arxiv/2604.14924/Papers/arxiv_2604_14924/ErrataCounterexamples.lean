module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Liu, Alexander Schied, Zhenyu Shen,
   "Dynamic Lagrange Multipliers in a Non-concave Utility Framework", arXiv:2604.14924,
   https://arxiv.org/abs/2604.14924. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2604_14924.DynamicConjugate
public import Papers.arxiv_2604_14924.OptimalReplication

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Concrete Counterexamples for Statement Discrepancies

This module constructs genuine Black–Scholes markets, admissible utility functions, and Brownian
wealth trajectories witnessing the statement discrepancies recorded in
`Papers/arxiv_2604_14924/README.md` (`## Formalization Notes`) for
`main.tex` (`arXiv:2604.14924v1`):

1. **Shifted logarithmic utility `shiftedLogUtility L`** (`x ↦ log(x - L)` on `(L, ∞)`): satisfies
   all three standing assumptions (`IsAdmissibleUtility`, `HasEnvelopeInada`,
   `HasPolynomialDualGrowth`) for every `L : ℝ`, with closed-form `V`, `U^{**}`, `I`, `Λ`, `g`,
   `Y`, and `\partial_y g`.
2. **Zero market price of risk (`θ = 0`)**: on `zeroRiskPremiumMarket` (`T = 1, r = 0, μ = 0,
   σ = 1`) with the `C¹` concave admissible utility `flatSegmentUtility` (`2√x - 1` on `[0, 1]`,
   `x` on `[1, 2]`, `2 + log(x - 1)` on `[2, ∞)`), every pointwise-admissible wealth process has
   expected utility `≤ flatSegmentVal x` and the pure-bond portfolio achieves `flatSegmentVal x`.
   Hence the primal value function is `flatSegmentVal`, refuting strict concavity of `u(t, ·)`,
   differentiability of `v(t, ·)` at `y = 1` (Eq. (5.13)), uniqueness of the conjugate maximizer
   `i(t, 1)`, and `g(t, Y(t, x)) = x` on `(1, 2)` when `θ = 0`.
3. **Non-zero left endpoint (`L ≠ 0`)**:
   - On `posRateMarket` (`T = 1, r = 1, μ = 2, σ = 1`) with `shiftedLogUtility 1`,
     `dualMultiplierRange = (0, (1 - e⁻¹)⁻¹) ≠ (0, ∞)`, refuting `D_I = (0, ∞)` for `L ≥ 0`.
   - On `negRateMarket` (`T = 1, r = -1, μ = 0, σ = 1`) with `shiftedLogUtility 1`,
     `dualDom = (e, ∞)` and `dualMultiplierRange = (0, ∞)`, yet at `(t, y) = (1/2, 10)`,
     `g(1/2, 10) = e^{1/2} + 1/10 < e`, so `g(1/2, 10) ∉ dualDom`, the conjugate maximizer set
     on `dualDom` is empty, `dynConjPoint ≠ dualExpectation`, and
     `dynConjFun < expectedUtilityConj`, refuting Theorem 4.2 on static `D_U`.
   - On `posRateMarket` with `shiftedLogUtility 1` and `x₀ = 2 ∈ dualDom`, the optimal wealth
     process `X^*` of Theorem 4.4 is discounted-admissible yet exits
     `effDom (shiftedLogUtility 1) = (1, ∞)` at `t = 1/2` with strictly positive probability, so
     `¬ IsPointwiseAdmissibleWealth`.
4. **Non-symmetric volatility matrix (`d = 2`)**: on `nonSymmMarket` (`T = 1, r = 0, μ = (1, 0)`,
   `σ = [[1, 1], [0, 1]]`) with `shiftedLogUtility 0`, `dualOptimalPortfolio` is `(x, -x)` whereas
   the un-transposed formula `paperUntransposedPortfolio` gives `(x, 0) ≠ (x, -x)`, fails the
   diffusion-matching identity `σᵀ π = x • θ`, and drives a pointwise-admissible wealth process
   with strictly suboptimal expected log utility (`0 < 1/2`).

Additional discrepancies are witnessed directly in companion modules:
* Unbounded concavification gap without Inada (Lemma 3.1(c)):
  `not_exists_bounded_disjoint_Ioo_stepGapUtility` in `EnvelopeDuality.lean`.
* Failure of Eq. (5.6) for Cantor-singular `I`:
  `deriv_dualExpectation_cantorUtility_lt_ac_integral` in `CantorCounterexample.lean`.
* Failure of upper semicontinuity at `x = 1` for the literal Section 6 display:
  `not_isAdmissibleUtility_benchmarkUtilityLiteral` in `BenchmarkUtility.lean`.

## Main declarations

* `shiftedLogUtility`, `effDom_shiftedLogUtility`, `isAdmissibleUtility_shiftedLogUtility`,
  `hasEnvelopeInada_shiftedLogUtility`, `hasPolynomialDualGrowth_shiftedLogUtility`,
  `utilityConjReal_shiftedLogUtility`, `concaveEnvReal_shiftedLogUtility`,
  `conjPoint_shiftedLogUtility`, `conjDualPoint_shiftedLogUtility`,
  `dualExpectation_shiftedLogUtility`, `dualMultiplier_shiftedLogUtility`,
  `deriv_dualExpectation_shiftedLogUtility`.
* `zeroRiskPremiumMarket`, `flatSegmentVal`, `flatSegmentUtility`,
  `isAdmissibleUtility_flatSegmentUtility`, `hasEnvelopeInada_flatSegmentUtility`,
  `hasPolynomialDualGrowth_flatSegmentUtility`,
  `zeroRiskPremium_expected_utility_le_flatSegmentVal`,
  `zeroRiskPremium_pureBond_pointwiseAdmissible`, `not_strictConcaveOn_flatSegmentVal`,
  `not_unique_isDynConjMaximizer_flatSegment`, `dynConjFun_flatSegment`,
  `not_differentiableAt_dynConjFun_flatSegment`, `zeroRiskPremium_dualExpectation_ne`.
* `posRateMarket`, `negRateMarket`, `dualMultiplierRange_posRate_eq_Ioo`,
  `dualMultiplierRange_posRate_ne_Ioi`, `dualExpectation_negRate_notMem_dualDom`,
  `dynConj_negRate_failure`, `probReal_optimalWealth_posRate_notMem_effDom_pos`.
* `nonSymmMarket`, `paperUntransposedPortfolio`,
  `dualOptimalPortfolio_nonSymm_ne_paperUntransposed`, `untransposedWealth`,
  `untransposedPortfolio`, `untransposed_strictly_suboptimal`.

## Source correspondence

Counterexamples to statement discrepancies in `main.tex`
(`arXiv:2604.14924v1`): Lemma 5.2, Eq. (5.13), Eq. (3.6) (line 568), Eq. (3.9), and
Theorem 4.4. See `Papers/arxiv_2604_14924/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

/-- Uniform ellipticity witness for 1D Black–Scholes markets with unit volatility `σ = 1`. -/
theorem oneDimMarket_ellipticity :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : EuclideanSpace ℝ (Fin 1),
      ε * ‖η‖ ^ 2 ≤ ⟪η, Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)]] *
        (Matrix.of ![![(1 : ℝ)]]).transpose) η⟫ :=
  ⟨1, zero_lt_one, fun η ↦ by
    have h : ⟪η, Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)]] *
        (Matrix.of ![![(1 : ℝ)]]).transpose) η⟫ = (η 0) ^ 2 := by
      rw [PiLp.inner_apply]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, RCLike.inner_apply, conj_trivial, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]; ring
    rw [h, EuclideanSpace.norm_sq_eq]; simp⟩

/-! ### 1. Shifted Logarithmic Admissible Utility (`shiftedLogUtility L`) -/

section ShiftedLogUtility

/-- Shifted logarithmic utility `x ↦ log(x - L)` on `(L, ∞)` and `⊥` on `(-∞, L]`. -/
def shiftedLogUtility (L : ℝ) (x : ℝ) : EReal :=
  if L < x then ((Real.log (x - L) : ℝ) : EReal) else ⊥

/-- Definitional unfolding of `shiftedLogUtility`. -/
theorem shiftedLogUtility_def (L x : ℝ) :
    shiftedLogUtility L x = if L < x then ((Real.log (x - L) : ℝ) : EReal) else ⊥ := by
  unfold shiftedLogUtility; rfl

theorem shiftedLogUtility_of_gt {L x : ℝ} (hx : L < x) :
    shiftedLogUtility L x = ((Real.log (x - L) : ℝ) : EReal) := by
  simp [shiftedLogUtility_def, hx]

theorem shiftedLogUtility_of_le {L x : ℝ} (hx : x ≤ L) :
    shiftedLogUtility L x = ⊥ := by simp [shiftedLogUtility_def, not_lt.mpr hx]

theorem realVal_shiftedLogUtility_of_gt {L x : ℝ} (hx : L < x) :
    realVal (shiftedLogUtility L) x = Real.log (x - L) := by
  rw [realVal_def, shiftedLogUtility_of_gt hx, EReal.toReal_coe]

/-- Effective domain `dom(shiftedLogUtility L) = (L, ∞)`. -/
theorem effDom_shiftedLogUtility (L : ℝ) : effDom (shiftedLogUtility L) = Set.Ioi L := by
  ext x
  simp only [mem_effDom_iff, Set.mem_Ioi, shiftedLogUtility_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ EReal.bot_lt_coe _⟩
  · exact ⟨fun hlt ↦ absurd hlt (lt_irrefl _), fun hx ↦ absurd hx h⟩

private lemma hasDerivAt_log_sub {L x : ℝ} (hx : L < x) :
    HasDerivAt (fun z : ℝ ↦ Real.log (z - L)) (x - L)⁻¹ x := by
  simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const L).log (sub_pos.mpr hx).ne'

private lemma hasDerivAt_realVal_shiftedLogUtility {L x : ℝ} (hx : L < x) :
    HasDerivAt (realVal (shiftedLogUtility L)) (x - L)⁻¹ x :=
  (hasDerivAt_log_sub hx).congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds hx] with _ hz; exact realVal_shiftedLogUtility_of_gt hz

/-- `shiftedLogUtility L` satisfies Assumption 1 for every `L : ℝ`. -/
theorem isAdmissibleUtility_shiftedLogUtility (L : ℝ) :
    IsAdmissibleUtility (shiftedLogUtility L) L := by
  refine ⟨Or.inr (effDom_shiftedLogUtility L), fun x ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shiftedLogUtility_def]; split_ifs <;> [exact EReal.coe_ne_top _; exact bot_ne_top]
  · refine ⟨∅, countable_empty, fun x hx ↦ ?_, ?_⟩
    · rw [Set.sdiff_empty, effDom_shiftedLogUtility] at hx
      exact (hasDerivAt_realVal_shiftedLogUtility hx).differentiableAt
    · exact ((tendsto_inv_atTop_zero.comp
        (tendsto_id.atTop_add tendsto_const_nhds)).mono_left inf_le_left).congr'
        (((eventually_gt_atTop L).filter_mono inf_le_left).mono fun _ hx ↦
          (hasDerivAt_realVal_shiftedLogUtility hx).deriv.symm)
  · intro x hx y hy hxy
    rw [effDom_shiftedLogUtility] at hx hy
    rw [realVal_shiftedLogUtility_of_gt hx, realVal_shiftedLogUtility_of_gt hy]
    exact Real.log_le_log (sub_pos.mpr hx) (by linarith)
  · exact (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr'
      ((eventually_gt_atTop L).mono fun _ hx ↦ (realVal_shiftedLogUtility_of_gt hx).symm)
  · intro x c hxc
    rcases lt_trichotomy x L with hxL | rfl | hxL
    · filter_upwards [Iio_mem_nhds hxL] with z hz
      rwa [shiftedLogUtility_of_le (le_of_lt hz), ← shiftedLogUtility_of_le hxL.le]
    · rcases eq_or_ne c ⊤ with rfl | hctop
      · exact .of_forall fun z ↦ lt_of_le_of_ne le_top (by
          rw [shiftedLogUtility_def]; split_ifs <;> [exact EReal.coe_ne_top _; exact bot_ne_top])
      · have hcbot : c ≠ ⊥ := by
          rw [shiftedLogUtility_of_le le_rfl] at hxc; exact ne_of_gt hxc
        have hc : (c.toReal : EReal) = c := EReal.coe_toReal hctop hcbot
        filter_upwards [Iio_mem_nhds (lt_add_of_pos_right x (Real.exp_pos (c.toReal - 1)))]
          with z hz
        rcases le_or_gt z x with hzx | hzx
        · rw [shiftedLogUtility_of_le hzx]; exact bot_lt_iff_ne_bot.mpr hcbot
        · rw [shiftedLogUtility_of_gt hzx, ← hc, EReal.coe_lt_coe_iff]
          have hlt := (Real.log_lt_iff_lt_exp (sub_pos.mpr hzx)).mpr
            (by linarith [Set.mem_Iio.mp hz])
          linarith
    · have hcont : ContinuousAt (fun z : ℝ ↦ ((Real.log (z - L) : ℝ) : EReal)) x :=
        continuous_coe_real_ereal.continuousAt.comp (hasDerivAt_log_sub hxL).continuousAt
      rw [shiftedLogUtility_of_gt hxL] at hxc
      filter_upwards [Ioi_mem_nhds hxL, hcont.preimage_mem_nhds (Iio_mem_nhds hxc)] with z hzL hz
      rwa [shiftedLogUtility_of_gt hzL]
  · refine ⟨1, -L, fun x hx ↦ ?_⟩
    rw [effDom_shiftedLogUtility] at hx; rw [realVal_shiftedLogUtility_of_gt hx]
    linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hx)]

/-- Explicit Legendre–Fenchel conjugate `V(y) = -log y - 1 - L y` of `shiftedLogUtility L`. -/
theorem utilityConjReal_shiftedLogUtility (L : ℝ) {y : ℝ} (hy : 0 < y) :
    utilityConjReal (shiftedLogUtility L) y = -Real.log y - 1 - L * y := by
  have hV : utilityConj (shiftedLogUtility L) y = ((-Real.log y - 1 - L * y : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [utilityConj_le_iff]; intro x hx; rw [effDom_shiftedLogUtility] at hx
      rw [shiftedLogUtility_of_gt hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hlog := Real.log_le_sub_one_of_pos (mul_pos (sub_pos.mpr hx) hy)
      rw [Real.log_mul (sub_pos.mpr hx).ne' hy.ne'] at hlog; linarith
    · have hmem : L + y⁻¹ ∈ effDom (shiftedLogUtility L) := by
        rw [effDom_shiftedLogUtility, Set.mem_Ioi]; linarith [inv_pos.mpr hy]
      have hle := sub_le_utilityConj hmem y
      rw [shiftedLogUtility_of_gt (by rwa [effDom_shiftedLogUtility] at hmem),
        add_sub_cancel_left, Real.log_inv, ← EReal.coe_sub] at hle
      exact (le_of_eq (by congr 1; field_simp [hy.ne']; ring)).trans hle
  rw [utilityConjReal_def, hV, EReal.toReal_coe]

/-- Explicit concave envelope `U^{**}(x) = log(x - L)` of `shiftedLogUtility L`. -/
theorem concaveEnvReal_shiftedLogUtility (L : ℝ) {x : ℝ} (hx : L < x) :
    concaveEnvReal (shiftedLogUtility L) x = Real.log (x - L) := by
  have hU := isAdmissibleUtility_shiftedLogUtility L
  have hxdom : x ∈ effDom (shiftedLogUtility L) := by rw [effDom_shiftedLogUtility]; exact hx
  refine le_antisymm ?_ (by
    rw [← realVal_shiftedLogUtility_of_gt hx]; exact le_concaveEnvReal_of_mem hU hxdom)
  have hconc : ConcaveOn ℝ (effDom (shiftedLogUtility L)) (fun z ↦ Real.log (z - L)) := by
    rw [effDom_shiftedLogUtility]
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioi L)
      (fun _ hz ↦ (hasDerivAt_log_sub hz).continuousAt.continuousWithinAt)
      (fun _ hz ↦ by
        rw [interior_Ioi] at hz
        exact (hasDerivAt_log_sub hz).differentiableAt.differentiableWithinAt)
      fun _ ha _ hb hab ↦ ?_
    rw [interior_Ioi] at ha hb
    rw [(hasDerivAt_log_sub ha).deriv, (hasDerivAt_log_sub hb).deriv]
    exact inv_anti₀ (sub_pos.mpr ha) (by linarith)
  exact concaveEnvReal_le_of_concaveOn hU hconc (fun _ hz ↦ by
    rw [effDom_shiftedLogUtility] at hz; rw [realVal_shiftedLogUtility_of_gt hz]) x hxdom

private lemma concaveEnvRightDeriv_shiftedLogUtility (L : ℝ) {x : ℝ} (hx : L < x) :
    concaveEnvRightDeriv (shiftedLogUtility L) x = (x - L)⁻¹ := by
  have hev : concaveEnvReal (shiftedLogUtility L) =ᶠ[𝓝[>] x] fun z ↦ Real.log (z - L) := by
    filter_upwards [self_mem_nhdsWithin] with _ hz
    exact concaveEnvReal_shiftedLogUtility L (hx.trans hz)
  rw [concaveEnvRightDeriv_def]
  exact ((hasDerivAt_log_sub hx).hasDerivWithinAt.congr_of_eventuallyEq hev
    (concaveEnvReal_shiftedLogUtility L hx)).derivWithin (uniqueDiffWithinAt_Ioi x)

/-- `shiftedLogUtility L` satisfies the envelope Inada condition for every `L : ℝ`. -/
theorem hasEnvelopeInada_shiftedLogUtility (L : ℝ) :
    HasEnvelopeInada (shiftedLogUtility L) L :=
  HasEnvelopeInada.of_tendsto_atTop (isAdmissibleUtility_shiftedLogUtility L) <|
    (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr' <|
      (eventually_gt_atTop L).mono fun _ hx ↦ (concaveEnvRightDeriv_shiftedLogUtility L hx).symm

/-- Explicit conjugate point `I(y) = L + y⁻¹` of `shiftedLogUtility L` for `y > 0`. -/
theorem conjPoint_shiftedLogUtility (L : ℝ) {y : ℝ} (hy : 0 < y) :
    conjPoint (shiftedLogUtility L) y = L + y⁻¹ := by
  have hU := isAdmissibleUtility_shiftedLogUtility L
  have hset : {x ∈ effDom (shiftedLogUtility L) |
      concaveEnvRightSlope (shiftedLogUtility L) x ≤ (y : EReal)} = Set.Ici (L + y⁻¹) := by
    ext x
    simp only [Set.mem_ofPred_eq, effDom_shiftedLogUtility, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · rintro ⟨hxL, hslope⟩
      rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hxL, EReal.coe_le_coe_iff,
        concaveEnvRightDeriv_shiftedLogUtility L hxL] at hslope
      linarith [(inv_le_comm₀ (sub_pos.mpr hxL) hy).mp hslope]
    · intro hge
      have hxL : L < x := by linarith [inv_pos.mpr hy]
      refine ⟨hxL, ?_⟩
      rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hxL, EReal.coe_le_coe_iff,
        concaveEnvRightDeriv_shiftedLogUtility L hxL]
      exact (inv_le_comm₀ (sub_pos.mpr hxL) hy).mpr (by linarith)
  rw [conjPoint_def, hset, csInf_Ici]

/-- Explicit conjugate dual point `Λ(x) = (x - L)⁻¹` of `shiftedLogUtility L` for `x > L`. -/
theorem conjDualPoint_shiftedLogUtility (L : ℝ) {x : ℝ} (hx : L < x) :
    conjDualPoint (shiftedLogUtility L) x = (x - L)⁻¹ := by
  rw [conjDualPoint_eq_rightDeriv (isAdmissibleUtility_shiftedLogUtility L)
    (hasEnvelopeInada_shiftedLogUtility L) hx, concaveEnvRightDeriv_shiftedLogUtility L hx]

/-- `shiftedLogUtility L` satisfies Assumption 3 (polynomial dual growth) for every
`L : ℝ`. -/
theorem hasPolynomialDualGrowth_shiftedLogUtility (L : ℝ) :
    HasPolynomialDualGrowth (shiftedLogUtility L) L := (hasPolynomialDualGrowth_def _ _).2 <| by
  refine ⟨1 / 2, |L| + 1, 1, by norm_num, by positivity, one_pos, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [conjPoint_shiftedLogUtility L hy.1]; simp only [Nat.cast_one, zpow_neg_one]
    have h1 : (1 / 2 : ℝ)⁻¹ < y⁻¹ := inv_strictAnti₀ hy.1 hy.2
    norm_num at h1; nlinarith [le_abs_self L, abs_nonneg L]
  · rw [concaveEnvReal_shiftedLogUtility L hx.1]; simp only [Nat.cast_one, zpow_neg_one]
    have hpos : 0 < x - L := sub_pos.mpr hx.1
    rw [abs_of_pos hpos, abs_of_neg (Real.log_neg hpos (by linarith [hx.2]))]
    have hlog : -Real.log (x - L) ≤ (x - L)⁻¹ := by
      rw [← Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)]
    nlinarith [abs_nonneg L, inv_pos.mpr hpos]

/-- Explicit dual expectation `g(t, y) = L e^{-r(T - t)} + y⁻¹` for `shiftedLogUtility L` in any
non-degenerate Black–Scholes market. -/
theorem dualExpectation_shiftedLogUtility {d : ℕ} (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) (L : ℝ) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    dualExpectation M (shiftedLogUtility L) t y =
      L * Real.exp (-M.rate * (M.horizon - t)) + y⁻¹ := by
  have hpdf_int : IntegrableOn (pricingRatioPDF M t) (Set.Ioi 0) :=
    ((pricingRatioSchwartz M hθ ht : schwartzHalfLine).1.integrable.integrableOn).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hwpdf_int : IntegrableOn (weightedPricingRatioPDF M t) (Set.Ioi 0) :=
    ((weightedPricingRatioSchwartz M hθ ht : schwartzHalfLine).1.integrable.integrableOn).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  rw [dualExpectation_def]
  have hcongr : Set.EqOn
      (fun z ↦ conjPoint (shiftedLogUtility L) (y * z) * weightedPricingRatioPDF M t z)
      (fun z ↦ L * weightedPricingRatioPDF M t z + y⁻¹ * pricingRatioPDF M t z) (Set.Ioi 0) := by
    intro z (hz : 0 < z); dsimp only
    rw [conjPoint_shiftedLogUtility L (mul_pos hy hz), weightedPricingRatioPDF_def]
    field_simp [hy.ne', hz.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add (hwpdf_int.const_mul L) (hpdf_int.const_mul y⁻¹),
    integral_const_mul, integral_const_mul,
    integral_weightedPricingRatioPDF M hθ ht, integral_pricingRatioPDF_eq_one M hθ ht, mul_one]

/-- Explicit dynamic Lagrange multiplier `Y(t, x) = (x - L e^{-r(T - t)})⁻¹` for
`shiftedLogUtility L` on `discountedDom L M t`. -/
theorem dualMultiplier_shiftedLogUtility {d : ℕ} (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) (L : ℝ) {t x : ℝ} (ht : t < M.horizon)
    (hx : x ∈ discountedDom L M t) :
    dualMultiplier M (shiftedLogUtility L) t x =
      (x - L * Real.exp (-M.rate * (M.horizon - t)))⁻¹ := by
  have hy : 0 < (x - L * Real.exp (-M.rate * (M.horizon - t)))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr ((mem_discountedDom_iff ..).1 hx))
  have hgx : dualExpectation M (shiftedLogUtility L) t
      (x - L * Real.exp (-M.rate * (M.horizon - t)))⁻¹ = x := by
    rw [dualExpectation_shiftedLogUtility M hθ L ht hy, inv_inv]; ring
  have h := dualMultiplier_dualExpectation M (isAdmissibleUtility_shiftedLogUtility L)
    (hasEnvelopeInada_shiftedLogUtility L) (hasPolynomialDualGrowth_shiftedLogUtility L) hθ ht hy
  rwa [hgx] at h

/-- Explicit derivative `\partial_y g(t, y) = -(y ^ 2)⁻¹` for `shiftedLogUtility L`. -/
theorem deriv_dualExpectation_shiftedLogUtility {d : ℕ} (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) (L : ℝ) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    deriv (dualExpectation M (shiftedLogUtility L) t) y = -(y ^ 2)⁻¹ := by
  have hd : HasDerivAt (fun w : ℝ ↦ L * Real.exp (-M.rate * (M.horizon - t)) + w⁻¹)
      (-(y ^ 2)⁻¹) y := by
    simpa [neg_div] using
      (hasDerivAt_inv hy.ne').const_add (L * Real.exp (-M.rate * (M.horizon - t)))
  refine (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hy] with _ hw
  exact dualExpectation_shiftedLogUtility M hθ L ht hw

end ShiftedLogUtility

/-! ### 2. Counterexample 1: Zero Market Price of Risk (`θ = 0`) -/

section ZeroRiskPremiumCounterexample

/-- Concrete 1D Black–Scholes market with `T = 1, r = 0, μ = 0, σ = 1` (`θ = 0`). -/
def zeroRiskPremiumMarket : BlackScholesMarket 1 where
  horizon := 1
  horizon_pos := zero_lt_one
  rate := 0
  drift := 0
  vol := Matrix.of ![![(1 : ℝ)]]
  ellipticity_exists := oneDimMarket_ellipticity

/-- Definitional unfolding of `zeroRiskPremiumMarket`. -/
theorem zeroRiskPremiumMarket_def : zeroRiskPremiumMarket =
    { horizon := 1, horizon_pos := zero_lt_one, rate := 0, drift := 0,
      vol := Matrix.of ![![(1 : ℝ)]], ellipticity_exists := oneDimMarket_ellipticity } := by
  unfold zeroRiskPremiumMarket; rfl

@[simp]
theorem zeroRiskPremiumMarket_horizon : zeroRiskPremiumMarket.horizon = 1 := by
  unfold zeroRiskPremiumMarket; rfl

@[simp]
theorem zeroRiskPremiumMarket_rate : zeroRiskPremiumMarket.rate = 0 := by
  unfold zeroRiskPremiumMarket; rfl

theorem zeroRiskPremiumMarket_marketPriceOfRisk_eq_zero :
    zeroRiskPremiumMarket.marketPriceOfRisk = 0 := by
  by_contra h
  exact ((BlackScholesMarket.marketPriceOfRisk_ne_zero_iff zeroRiskPremiumMarket).mp h)
    (by simp [zeroRiskPremiumMarket])

/-- In `zeroRiskPremiumMarket`, `Z_{t,s} = 1` identically. -/
theorem pricingRatio_zeroRiskPremiumMarket {Ω : Type*} (W : Fin 1 → ℝ≥0 → Ω → ℝ) (t s : ℝ≥0)
    (ω : Ω) : pricingRatio zeroRiskPremiumMarket W t s ω = 1 := by
  simp [zeroRiskPremiumMarket_marketPriceOfRisk_eq_zero]

/-- Real value of a `C¹` concave admissible utility with an affine segment on `[1, 2]`:
`2√x - 1` on `[0, 1]`, `x` on `[1, 2]`, and `2 + log(x - 1)` on `[2, ∞)`. -/
def flatSegmentVal (x : ℝ) : ℝ :=
  if x ≤ 1 then 2 * Real.sqrt x - 1
  else if x ≤ 2 then x
  else 2 + Real.log (x - 1)

/-- Definitional unfolding of `flatSegmentVal`. -/
theorem flatSegmentVal_def (x : ℝ) :
    flatSegmentVal x =
      if x ≤ 1 then 2 * Real.sqrt x - 1
      else if x ≤ 2 then x
      else 2 + Real.log (x - 1) := by
  unfold flatSegmentVal; rfl

/-- Extended-real utility equal to `flatSegmentVal` on `[0, ∞)` and `⊥` on `(-∞, 0)`. -/
def flatSegmentUtility (x : ℝ) : EReal :=
  if 0 ≤ x then ((flatSegmentVal x : ℝ) : EReal) else ⊥

/-- Definitional unfolding of `flatSegmentUtility`. -/
theorem flatSegmentUtility_def (x : ℝ) :
    flatSegmentUtility x = if 0 ≤ x then ((flatSegmentVal x : ℝ) : EReal) else ⊥ := by
  unfold flatSegmentUtility; rfl

theorem effDom_flatSegmentUtility : effDom flatSegmentUtility = Set.Ici 0 := by
  ext x; simp only [mem_effDom_iff, Set.mem_Ici, flatSegmentUtility_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ EReal.bot_lt_coe _⟩
  · exact ⟨fun hlt ↦ absurd hlt (lt_irrefl _), fun hx ↦ absurd hx h⟩

theorem realVal_flatSegmentUtility_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    realVal flatSegmentUtility x = flatSegmentVal x := by
  rw [realVal_def, flatSegmentUtility_def, ite_eq_left hx, EReal.toReal_coe]

private def flatSegmentDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 then (Real.sqrt x)⁻¹ else if x ≤ 2 then 1 else (x - 1)⁻¹

private lemma hasDerivAt_flatSegmentVal {x : ℝ} (hx : 0 < x) :
    HasDerivAt flatSegmentVal (flatSegmentDeriv x) x := by
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hsq : HasDerivAt (fun z : ℝ ↦ 2 * Real.sqrt z - 1) (Real.sqrt x)⁻¹ x := by
      refine (((Real.hasDerivAt_sqrt hx.ne').const_mul 2).sub_const 1).congr_deriv ?_
      have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      field_simp [hne]
    refine (hsq.congr_of_eventuallyEq ?_).congr_deriv (by simp [flatSegmentDeriv, hx1.le])
    filter_upwards [Iio_mem_nhds hx1] with _ hz; simp [flatSegmentVal_def, le_of_lt hz]
  · have hleft : HasDerivWithinAt flatSegmentVal 1 (Set.Iic 1) 1 := by
      have hsq : HasDerivAt (fun z : ℝ ↦ 2 * Real.sqrt z - 1) 1 1 := by
        simpa using ((Real.hasDerivAt_sqrt one_ne_zero).const_mul 2).sub_const 1
      exact hsq.hasDerivWithinAt.congr (fun _ hz ↦ by simp [flatSegmentVal_def, Set.mem_Iic.mp hz])
        (by norm_num [flatSegmentVal_def])
    have hright : HasDerivWithinAt flatSegmentVal 1 (Set.Ici 1) 1 := by
      refine (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (by norm_num [flatSegmentVal_def])
      filter_upwards [Ico_mem_nhdsGE (by norm_num : (1 : ℝ) < 2)] with _ hz
      rcases eq_or_lt_of_le hz.1 with rfl | hgt
      · norm_num [flatSegmentVal_def]
      · simp [flatSegmentVal_def, not_le.mpr hgt, hz.2.le]
    simpa [flatSegmentDeriv] using
      (show HasDerivWithinAt flatSegmentVal 1 Set.univ 1 by
        simpa [Set.Iic_union_Ici] using hleft.union hright).hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy x 2 with hx2 | rfl | hx2
    · refine ((hasDerivAt_id x).congr_of_eventuallyEq ?_).congr_deriv
        (by simp [flatSegmentDeriv, not_le.mpr hx1, hx2.le])
      filter_upwards [Ioo_mem_nhds hx1 hx2] with _ hz
      simp [flatSegmentVal_def, not_le.mpr hz.1, hz.2.le]
    · have hleft : HasDerivWithinAt flatSegmentVal 1 (Set.Iic 2) 2 := by
        refine (hasDerivAt_id (2 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (by norm_num [flatSegmentVal_def])
        filter_upwards [Ioc_mem_nhdsLE (by norm_num : (1 : ℝ) < 2)] with _ hz
        simp [flatSegmentVal_def, not_le.mpr hz.1, hz.2]
      have hright : HasDerivWithinAt flatSegmentVal 1 (Set.Ici 2) 2 := by
        have hlog : HasDerivAt (fun z : ℝ ↦ 2 + Real.log (z - 1)) 1 2 :=
          ((hasDerivAt_log_sub (L := 1) (by norm_num : (1 : ℝ) < 2)).const_add 2).congr_deriv
            (by norm_num)
        refine hlog.hasDerivWithinAt.congr (fun z hz ↦ ?_) (by norm_num [flatSegmentVal_def])
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hz) with rfl | hgt
        · norm_num [flatSegmentVal_def]
        · simp [flatSegmentVal_def, show ¬ z ≤ 1 by linarith, not_le.mpr hgt]
      simpa [flatSegmentDeriv] using
        (show HasDerivWithinAt flatSegmentVal 1 Set.univ 2 by
          simpa [Set.Iic_union_Ici] using hleft.union hright).hasDerivAt Filter.univ_mem
    · refine (((hasDerivAt_log_sub (L := 1) (by linarith)).const_add 2).congr_of_eventuallyEq
        ?_).congr_deriv (by simp [flatSegmentDeriv, not_le.mpr hx1, not_le.mpr hx2])
      filter_upwards [Ioi_mem_nhds hx2] with z (hz : 2 < z)
      simp [flatSegmentVal_def, show ¬ z ≤ 1 by linarith, not_le.mpr hz]

private lemma continuousOn_flatSegmentVal : ContinuousOn flatSegmentVal (Set.Ici 0) := fun x hx ↦ by
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxpos
  · have hcont : ContinuousWithinAt (fun z : ℝ ↦ 2 * Real.sqrt z - 1) (Set.Ici 0) 0 :=
      ((continuous_const.mul Real.continuous_sqrt).sub continuous_const).continuousAt
        |>.continuousWithinAt
    refine hcont.congr_of_eventuallyEq ?_ (by simp [flatSegmentVal_def])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with _ hz
    simp [flatSegmentVal_def, le_of_lt hz]
  · exact (hasDerivAt_flatSegmentVal hxpos).continuousAt.continuousWithinAt

private lemma antitoneOn_flatSegmentDeriv : AntitoneOn flatSegmentDeriv (Set.Ioi 0) := by
  intro a ha b hb hab; simp only [flatSegmentDeriv]
  by_cases ha1 : a ≤ 1 <;> by_cases hb1 : b ≤ 1
  · simp only [ha1, hb1, ↓reduceIte]
    exact inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hab)
  · simp only [ha1, hb1, ↓reduceIte]
    have ha_ge : 1 ≤ (Real.sqrt a)⁻¹ :=
      (one_le_inv₀ (Real.sqrt_pos.mpr ha)).mpr (Real.sqrt_le_one.mpr ha1)
    by_cases hb2 : b ≤ 2
    · simpa [hb2] using ha_ge
    · simp only [hb2, ↓reduceIte]; exact (inv_le_one_of_one_le₀ (by linarith)).trans ha_ge
  · linarith
  · simp only [ha1, hb1, ↓reduceIte]
    by_cases ha2 : a ≤ 2 <;> by_cases hb2 : b ≤ 2
    · simp [ha2, hb2]
    · simp only [ha2, hb2, ↓reduceIte]; exact inv_le_one_of_one_le₀ (by linarith)
    · linarith
    · simp only [ha2, hb2, ↓reduceIte]; exact inv_anti₀ (by linarith) (by linarith)

/-- `flatSegmentVal` is concave on `[0, ∞)`. -/
theorem concaveOn_flatSegmentVal : ConcaveOn ℝ (Set.Ici 0) flatSegmentVal := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuousOn_flatSegmentVal
    (fun _ hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_flatSegmentVal hx).differentiableAt.differentiableWithinAt)
    fun _ ha _ hb hab ↦ ?_
  rw [interior_Ici] at ha hb
  rw [(hasDerivAt_flatSegmentVal ha).deriv, (hasDerivAt_flatSegmentVal hb).deriv]
  exact antitoneOn_flatSegmentDeriv ha hb hab

/-- `flatSegmentVal` is monotone on `[0, ∞)`. -/
theorem monotoneOn_flatSegmentVal : MonotoneOn flatSegmentVal (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuousOn_flatSegmentVal
    (fun _ hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_flatSegmentVal hx).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [(hasDerivAt_flatSegmentVal hx).deriv]; simp only [flatSegmentDeriv]
  split_ifs with h1 h2
  · positivity
  · exact zero_le_one
  · have : 0 < x - 1 := by linarith
    positivity

/-- `flatSegmentUtility` satisfies Assumption 1 with `L = 0`. -/
theorem isAdmissibleUtility_flatSegmentUtility : IsAdmissibleUtility flatSegmentUtility 0 := by
  refine ⟨Or.inl effDom_flatSegmentUtility, fun x ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [flatSegmentUtility_def]; split_ifs <;> [exact EReal.coe_ne_top _; exact bot_ne_top]
  · refine ⟨({0} : Set ℝ), countable_singleton 0, fun x hx ↦ ?_, ?_⟩
    · rw [effDom_flatSegmentUtility] at hx
      have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm (by simpa using hx.2))
      refine ((hasDerivAt_flatSegmentVal hxpos).congr_of_eventuallyEq ?_).differentiableAt
      filter_upwards [Ioi_mem_nhds hxpos] with _ hz
      exact realVal_flatSegmentUtility_of_nonneg (le_of_lt hz)
    · have hinv : Tendsto (fun x : ℝ ↦ (x - 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
      refine (hinv.mono_left inf_le_left).congr' ?_
      filter_upwards [(eventually_gt_atTop (2 : ℝ)).filter_mono inf_le_left] with x hx
      have hd : HasDerivAt (realVal flatSegmentUtility) (flatSegmentDeriv x) x := by
        refine (hasDerivAt_flatSegmentVal (by linarith)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < x)] with _ hz
        exact realVal_flatSegmentUtility_of_nonneg (le_of_lt hz)
      rw [hd.deriv]; simp [flatSegmentDeriv, show ¬ x ≤ 1 by linarith, not_le.mpr hx]
  · intro x hx y hy hxy
    rw [effDom_flatSegmentUtility] at hx hy
    rw [realVal_flatSegmentUtility_of_nonneg hx, realVal_flatSegmentUtility_of_nonneg hy]
    exact monotoneOn_flatSegmentVal hx hy hxy
  · have hlim : Tendsto (fun x : ℝ ↦ 2 + Real.log (x - 1)) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    rw [realVal_flatSegmentUtility_of_nonneg (by linarith), flatSegmentVal_def,
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · intro x c hxc
    rcases lt_or_ge x 0 with hx0 | hx0
    · filter_upwards [Iio_mem_nhds hx0] with _ hz
      rwa [flatSegmentUtility_def, ite_eq_right (not_le.mpr hz),
        ← show flatSegmentUtility x = ⊥ by simp [flatSegmentUtility_def, not_le.mpr hx0]]
    · rw [flatSegmentUtility_def, ite_eq_left hx0] at hxc
      have hcont := continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
        (continuousOn_flatSegmentVal x hx0)
      obtain ⟨U, hUopen, hUx, hUsub⟩ := mem_nhdsWithin.mp (hcont (Iio_mem_nhds hxc))
      filter_upwards [hUopen.mem_nhds hUx] with z hz
      rcases lt_or_ge z 0 with hz0 | hz0
      · rw [flatSegmentUtility_def, ite_eq_right (not_le.mpr hz0)]
        exact lt_of_le_of_lt bot_le hxc
      · rw [flatSegmentUtility_def, ite_eq_left hz0]; exact hUsub ⟨hz, Set.mem_Ici.mpr hz0⟩
  · refine ⟨1, 2, fun x hx ↦ ?_⟩
    rw [effDom_flatSegmentUtility, Set.mem_Ici] at hx
    rw [realVal_flatSegmentUtility_of_nonneg hx, flatSegmentVal_def]
    split_ifs with h1 h2
    · linarith [Real.sqrt_le_one.mpr h1]
    · linarith
    · linarith [Real.log_le_sub_one_of_pos (show 0 < x - 1 by linarith)]

/-- Since `flatSegmentVal` is concave on `[0, ∞)`, `concaveEnvReal flatSegmentUtility` equals
`flatSegmentVal`. -/
theorem concaveEnvReal_flatSegmentUtility {x : ℝ} (hx : 0 ≤ x) :
    concaveEnvReal flatSegmentUtility x = flatSegmentVal x := by
  have hU := isAdmissibleUtility_flatSegmentUtility
  have hxdom : x ∈ effDom flatSegmentUtility := by rw [effDom_flatSegmentUtility]; exact hx
  refine le_antisymm ?_ (by
    rw [← realVal_flatSegmentUtility_of_nonneg hx]; exact le_concaveEnvReal_of_mem hU hxdom)
  exact concaveEnvReal_le_of_concaveOn hU
    (by rw [effDom_flatSegmentUtility]; exact concaveOn_flatSegmentVal)
    (fun _ hz ↦ by
      rw [effDom_flatSegmentUtility] at hz; rw [realVal_flatSegmentUtility_of_nonneg hz]) x hxdom

private lemma concaveEnvRightDeriv_flatSegmentUtility {x : ℝ} (hx : 0 < x) :
    concaveEnvRightDeriv flatSegmentUtility x = flatSegmentDeriv x := by
  have hev : concaveEnvReal flatSegmentUtility =ᶠ[𝓝[>] x] flatSegmentVal := by
    filter_upwards [self_mem_nhdsWithin] with _ hz
    exact concaveEnvReal_flatSegmentUtility (le_of_lt (hx.trans hz))
  rw [concaveEnvRightDeriv_def]
  exact ((hasDerivAt_flatSegmentVal hx).hasDerivWithinAt.congr_of_eventuallyEq hev
    (concaveEnvReal_flatSegmentUtility hx.le)).derivWithin (uniqueDiffWithinAt_Ioi x)

/-- `flatSegmentUtility` satisfies the envelope Inada condition. -/
theorem hasEnvelopeInada_flatSegmentUtility : HasEnvelopeInada flatSegmentUtility 0 := by
  refine HasEnvelopeInada.of_tendsto_atTop isAdmissibleUtility_flatSegmentUtility ?_
  have hinv : Tendsto (fun x : ℝ ↦ (x - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  rw [concaveEnvRightDeriv_flatSegmentUtility (by linarith)]
  simp [flatSegmentDeriv, show ¬ x ≤ 1 by linarith, not_le.mpr hx]

/-- Explicit conjugate point `I(y)` of `flatSegmentUtility`: `1 + y⁻¹` for `0 < y < 1` and
`(y ^ 2)⁻¹` for `y ≥ 1`. -/
theorem conjPoint_flatSegmentUtility {y : ℝ} (hy : 0 < y) :
    conjPoint flatSegmentUtility y = if y < 1 then 1 + y⁻¹ else (y ^ 2)⁻¹ := by
  have hU := isAdmissibleUtility_flatSegmentUtility
  have hslope0 : concaveEnvRightSlope flatSegmentUtility 0 = ⊤ := by
    rw [EReal.eq_top_iff_forall_lt]; intro M
    let z : ℝ := min 1 ((max M 1 + 1) ^ 2)⁻¹
    have hz_pos : 0 < z :=
      lt_min zero_lt_one (inv_pos.mpr (sq_pos_of_pos (by linarith [le_max_right M 1])))
    have hle := le_biSup (fun w ↦
      (((concaveEnvReal flatSegmentUtility w - concaveEnvReal flatSegmentUtility 0) /
        (w - 0) : ℝ) : EReal)) (Set.mem_Ioi.mpr hz_pos)
    rw [← concaveEnvRightSlope_def] at hle
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hle
    rw [concaveEnvReal_flatSegmentUtility hz_pos.le, concaveEnvReal_flatSegmentUtility le_rfl,
      flatSegmentVal_def, ite_eq_left (min_le_left _ _), flatSegmentVal_def,
      ite_eq_left zero_le_one, Real.sqrt_zero]
    have hsq_eq : (2 * Real.sqrt z - 1 - (2 * 0 - 1)) / (z - 0) = 2 / Real.sqrt z := by
      have hne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
      have hmul : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz_pos.le
      field_simp [hne, hz_pos.ne']; linarith
    have hle2 : z ≤ ((max M 1 + 1)⁻¹) ^ 2 := by
      rw [inv_pow]; exact min_le_right (1 : ℝ) ((max M 1 + 1) ^ 2)⁻¹
    have hnn : 0 ≤ (max M 1 + 1)⁻¹ := inv_nonneg.mpr (by linarith [le_max_right M 1])
    have hgt : max M 1 + 1 ≤ (Real.sqrt z)⁻¹ :=
      (le_inv_comm₀ (by linarith [le_max_right M 1]) (Real.sqrt_pos.mpr hz_pos)).mpr
        ((Real.sqrt_le_sqrt hle2).trans_eq (Real.sqrt_sq hnn))
    rw [hsq_eq, div_eq_mul_inv]; linarith [le_max_left M 1, le_max_right M 1]
  have hmem_iff (x : ℝ) : (x ∈ effDom flatSegmentUtility ∧
      concaveEnvRightSlope flatSegmentUtility x ≤ (y : EReal)) ↔
      (0 < x ∧ flatSegmentDeriv x ≤ y) := by
    rw [effDom_flatSegmentUtility, Set.mem_Ici]; constructor
    · rintro ⟨hx0, hle⟩
      rcases eq_or_lt_of_le hx0 with rfl | hxpos
      · rw [hslope0] at hle; exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top y)
      · rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hxpos, EReal.coe_le_coe_iff,
          concaveEnvRightDeriv_flatSegmentUtility hxpos] at hle
        exact ⟨hxpos, hle⟩
    · rintro ⟨hxpos, hle⟩; refine ⟨hxpos.le, ?_⟩
      rwa [concaveEnvRightSlope_eq_coe_rightDeriv hU hxpos, EReal.coe_le_coe_iff,
        concaveEnvRightDeriv_flatSegmentUtility hxpos]
  split_ifs with hy1
  · have hset : {x ∈ effDom flatSegmentUtility |
        concaveEnvRightSlope flatSegmentUtility x ≤ (y : EReal)} = Set.Ici (1 + y⁻¹) := by
      ext x; rw [Set.mem_ofPred_eq, hmem_iff, Set.mem_Ici]; constructor
      · rintro ⟨hxpos, hle⟩; simp only [flatSegmentDeriv] at hle; split_ifs at hle with h1 h2
        · linarith [(one_le_inv₀ (Real.sqrt_pos.mpr hxpos)).mpr (Real.sqrt_le_one.mpr h1)]
        · linarith
        · linarith [(inv_le_comm₀ (by linarith : 0 < x - 1) hy).mp hle]
      · intro hge; have hx2 : 2 < x := by linarith [(one_lt_inv₀ hy).mpr hy1]
        refine ⟨by linarith, ?_⟩
        simp only [flatSegmentDeriv, show ¬ x ≤ 1 by linarith, show ¬ x ≤ 2 by linarith, ↓reduceIte]
        exact (inv_le_comm₀ (by linarith : 0 < x - 1) hy).mpr (by linarith)
    rw [conjPoint_def, hset, csInf_Ici]
  · have hyge : 1 ≤ y := not_lt.mp hy1
    have hset : {x ∈ effDom flatSegmentUtility |
        concaveEnvRightSlope flatSegmentUtility x ≤ (y : EReal)} = Set.Ici (y ^ 2)⁻¹ := by
      ext x; rw [Set.mem_ofPred_eq, hmem_iff, Set.mem_Ici]; constructor
      · rintro ⟨hxpos, hle⟩; simp only [flatSegmentDeriv] at hle
        by_cases hx1 : x ≤ 1
        · simp only [hx1, ↓reduceIte] at hle
          have hsq := mul_self_le_mul_self (inv_nonneg.mpr hy.le)
            ((inv_le_comm₀ (Real.sqrt_pos.mpr hxpos) hy).mp hle)
          rwa [Real.mul_self_sqrt hxpos.le, ← sq, inv_pow] at hsq
        · linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ y ^ 2 by nlinarith)]
      · intro hge
        have hxpos : 0 < x := lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hy)) hge
        refine ⟨hxpos, ?_⟩; simp only [flatSegmentDeriv]; split_ifs with h1 h2
        · have hsq := Real.sqrt_le_sqrt hge; rw [Real.sqrt_inv, Real.sqrt_sq hy.le] at hsq
          exact (inv_le_comm₀ (Real.sqrt_pos.mpr hxpos) hy).mpr hsq
        · exact hyge
        · exact (inv_le_one_of_one_le₀ (by linarith)).trans hyge
    rw [conjPoint_def, hset, csInf_Ici]

/-- `flatSegmentUtility` satisfies Assumption 3 (polynomial dual growth). -/
theorem hasPolynomialDualGrowth_flatSegmentUtility :
    HasPolynomialDualGrowth flatSegmentUtility 0 := (hasPolynomialDualGrowth_def _ _).2 <| by
  refine ⟨1 / 2, 2, 1, by norm_num, by norm_num, one_pos, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [conjPoint_flatSegmentUtility hy.1, ite_eq_left (by linarith [hy.2])]
    simp only [Nat.cast_one, zpow_neg_one]
    have h1 : (1 / 2 : ℝ)⁻¹ < y⁻¹ := inv_strictAnti₀ hy.1 hy.2
    norm_num at h1; linarith
  · rw [concaveEnvReal_flatSegmentUtility hx.1.le, flatSegmentVal_def,
      ite_eq_left (by linarith [hx.2]), sub_zero, abs_of_pos hx.1]
    simp only [Nat.cast_one, zpow_neg_one]
    have hsq : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hx.2])
    have hnn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have h1 : (1 / 2 : ℝ)⁻¹ < x⁻¹ := inv_strictAnti₀ hx.1 (by linarith [hx.2])
    norm_num at h1; rw [abs_le]; constructor <;> linarith

/-- In `zeroRiskPremiumMarket`, every pointwise-admissible wealth process starting at `(t₀, x)`
has terminal expected utility bounded above by `flatSegmentVal x` (Jensen + budget bound). -/
theorem zeroRiskPremium_expected_utility_le_flatSegmentVal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ} (hx : 0 < x)
    {port : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsPointwiseAdmissibleWealth zeroRiskPremiumMarket flatSegmentUtility hW t₀ T x port X)
    (hintU : Integrable (fun ω ↦ realVal flatSegmentUtility (X T ω)) P) :
    ∫ ω, realVal flatSegmentUtility (X T ω) ∂P ≤ flatSegmentVal x := by
  have := hW.isProbabilityMeasure
  have hbud := budget_condExp_le_of_pointwiseAdmissible zeroRiskPremiumMarket
    isAdmissibleUtility_flatSegmentUtility hW hc ht₀T hX
  have hZ1 : (fun ω ↦ pricingRatio zeroRiskPremiumMarket W t₀ T ω * X T ω) = fun ω ↦ X T ω := by
    ext ω; rw [pricingRatio_zeroRiskPremiumMarket, one_mul]
  have hXT_int : Integrable (fun ω ↦ X T ω) P := hZ1 ▸ hbud.1
  have hXT_le : ∫ ω, X T ω ∂P ≤ x := hZ1 ▸ hbud.2.2.1
  have hXT_nn : ∀ᵐ ω ∂P, X T ω ∈ Set.Ici (0 : ℝ) :=
    ((isPointwiseAdmissibleWealth_def ..).1 hX).2.mono fun _ hω ↦
      effDom_flatSegmentUtility ▸ hω T ⟨ht₀T, le_rfl⟩
  have hU_eq : (fun ω ↦ realVal flatSegmentUtility (X T ω)) =ᵐ[P] fun ω ↦ flatSegmentVal (X T ω) :=
    hXT_nn.mono fun _ hω ↦ realVal_flatSegmentUtility_of_nonneg hω
  rw [integral_congr_ae hU_eq]
  exact (concaveOn_flatSegmentVal.le_map_integral continuousOn_flatSegmentVal isClosed_Ici hXT_nn
    hXT_int (hintU.congr hU_eq)).trans
    (monotoneOn_flatSegmentVal (integral_nonneg_of_ae hXT_nn) hx.le hXT_le)

/-- In `zeroRiskPremiumMarket`, the pure-bond strategy `π = 0, X_s = x` is pointwise-admissible
and attains terminal expected utility `flatSegmentVal x`. -/
theorem zeroRiskPremium_pureBond_pointwiseAdmissible {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (t₀ T : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    IsPointwiseAdmissibleWealth zeroRiskPremiumMarket flatSegmentUtility hW t₀ T x 0
      (fun _ _ ↦ x) ∧
      ∫ ω, realVal flatSegmentUtility ((fun (_ : ℝ≥0) (_ : Ω) ↦ x) T ω) ∂P =
        flatSegmentVal x := by
  have := hW.isProbabilityMeasure
  rw [isPointwiseAdmissibleWealth_def]
  refine ⟨⟨?_, .of_forall fun _ _ _ ↦ by rw [effDom_flatSegmentUtility]; exact hx.le⟩, ?_⟩
  · simpa [zeroRiskPremiumMarket_rate] using
      IsWealthProcess.pureBond zeroRiskPremiumMarket hW hc t₀ T x
  · simp [realVal_flatSegmentUtility_of_nonneg hx.le]

/-- Thus in `zeroRiskPremiumMarket`, the exact primal value function `u(t, x) = flatSegmentVal x`
is affine on `[1, 2]` and fails strict concavity on `(0, ∞)` (falsifying
Lemma 5.2 when `θ = 0`). -/
theorem not_strictConcaveOn_flatSegmentVal :
    ¬ StrictConcaveOn ℝ (Set.Ioi 0) flatSegmentVal := fun hsc ↦ by
  have h := hsc.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (by norm_num : (1 : ℝ) ≠ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, flatSegmentVal_def] at h; norm_num at h

/-- Every `x ∈ [1, 2]` maximizes `z ↦ flatSegmentVal z - z * 1` on `(0, ∞)`, falsifying
uniqueness of the dynamic conjugate maximizer `i(t, 1)` when `θ = 0`. -/
theorem not_unique_isDynConjMaximizer_flatSegment :
    IsDynConjMaximizer (Set.Ioi 0) flatSegmentVal 1 1 ∧
      IsDynConjMaximizer (Set.Ioi 0) flatSegmentVal 1 2 := by
  have hle : ∀ z ∈ Set.Ioi (0 : ℝ), flatSegmentVal z - z * 1 ≤ 0 := fun z hz ↦ by
    rw [mul_one, flatSegmentVal_def]; split_ifs with h1 h2
    · nlinarith [sq_nonneg (Real.sqrt z - 1), Real.sq_sqrt hz.le]
    · linarith
    · linarith [Real.log_le_sub_one_of_pos (show 0 < z - 1 by linarith)]
  simp only [isDynConjMaximizer_def]
  refine ⟨⟨by norm_num, fun z hz ↦ ?_⟩, ⟨by norm_num, fun z hz ↦ ?_⟩⟩
  · rw [show flatSegmentVal 1 - 1 * 1 = 0 by norm_num [flatSegmentVal_def]]; exact hle z hz
  · rw [show flatSegmentVal 2 - 2 * 1 = 0 by norm_num [flatSegmentVal_def]]; exact hle z hz

/-- Closed-form dynamic conjugate `v(t, y)` of `u(t, x) = flatSegmentVal x` on `(0, ∞)` for
`t < 1`. -/
theorem dynConjFun_flatSegment {t y : ℝ} (ht : t < 1) (hy : 0 < y) :
    dynConjFun flatSegmentUtility 1 (fun _ ↦ Set.Ioi 0) (fun _ x ↦ flatSegmentVal x) t y =
      if y < 1 then 1 - Real.log y - y else y⁻¹ - 1 := by
  rw [dynConjFun_of_lt flatSegmentUtility _ _ ht]
  split_ifs with hy1
  · have hgt2 : 2 < 1 + y⁻¹ := by linarith [(one_lt_inv₀ hy).mpr hy1]
    have hmax : ∀ z ∈ Set.Ioi (0 : ℝ), flatSegmentVal z - z * y ≤ 1 - Real.log y - y := by
      intro z hz
      have h := concaveEnvReal_le_tangent_of_rightDeriv isAdmissibleUtility_flatSegmentUtility
        (show (0 : ℝ) < 1 + y⁻¹ by positivity)
        (show z ∈ effDom flatSegmentUtility by rw [effDom_flatSegmentUtility]; exact hz.le)
      rw [concaveEnvReal_flatSegmentUtility hz.le,
        concaveEnvReal_flatSegmentUtility (by positivity),
        concaveEnvRightDeriv_flatSegmentUtility (by positivity)] at h
      simp only [flatSegmentDeriv, show ¬ 1 + y⁻¹ ≤ 1 by linarith,
        show ¬ 1 + y⁻¹ ≤ 2 by linarith, ↓reduceIte, add_sub_cancel_left, inv_inv] at h
      have hval : flatSegmentVal (1 + y⁻¹) = 2 - Real.log y := by
        simp [flatSegmentVal_def, show ¬ 1 + y⁻¹ ≤ 1 by linarith,
          show ¬ 1 + y⁻¹ ≤ 2 by linarith, Real.log_inv]; ring
      rw [hval] at h; nlinarith [mul_inv_cancel₀ hy.ne']
    have hmem : (1 - Real.log y - y) ∈ (fun x ↦ flatSegmentVal x - x * y) '' Set.Ioi 0 :=
      ⟨1 + y⁻¹, Set.mem_Ioi.mpr (by positivity), by
        simp only [flatSegmentVal_def, show ¬ 1 + y⁻¹ ≤ 1 by linarith,
          show ¬ 1 + y⁻¹ ≤ 2 by linarith, ↓reduceIte, add_sub_cancel_left, Real.log_inv]
        field_simp [hy.ne']; ring⟩
    refine le_antisymm (csSup_le ⟨_, hmem⟩ fun _ ⟨_, hz, h⟩ ↦ by subst h; exact hmax _ hz)
      (le_csSup ⟨_, fun _ ⟨_, hz, h⟩ ↦ by subst h; exact hmax _ hz⟩ hmem)
  · have hle1 : (y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [not_lt.mp hy1])
    have hrt : Real.sqrt (y ^ 2)⁻¹ = y⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hy.le]
    have hmax : ∀ z ∈ Set.Ioi (0 : ℝ), flatSegmentVal z - z * y ≤ y⁻¹ - 1 := fun z hz ↦ by
      have h := concaveEnvReal_le_tangent_of_rightDeriv isAdmissibleUtility_flatSegmentUtility
        (show (0 : ℝ) < (y ^ 2)⁻¹ by positivity)
        (show z ∈ effDom flatSegmentUtility by rw [effDom_flatSegmentUtility]; exact hz.le)
      rw [concaveEnvReal_flatSegmentUtility hz.le,
        concaveEnvReal_flatSegmentUtility (by positivity),
        concaveEnvRightDeriv_flatSegmentUtility (by positivity)] at h
      simp only [flatSegmentDeriv, hle1, ↓reduceIte, hrt, inv_inv] at h
      rw [show flatSegmentVal (y ^ 2)⁻¹ = 2 * y⁻¹ - 1 by simp [flatSegmentVal_def, hle1, hrt]] at h
      have hyinv : y * (y ^ 2)⁻¹ = y⁻¹ := by field_simp [hy.ne']
      nlinarith
    have hmem : (y⁻¹ - 1) ∈ (fun x ↦ flatSegmentVal x - x * y) '' Set.Ioi 0 :=
      ⟨(y ^ 2)⁻¹, Set.mem_Ioi.mpr (by positivity), by
        simp only [flatSegmentVal_def, hle1, ↓reduceIte, hrt]; field_simp [hy.ne']; ring⟩
    refine le_antisymm (csSup_le ⟨_, hmem⟩ fun _ ⟨_, hz, h⟩ ↦ by subst h; exact hmax _ hz)
      (le_csSup ⟨_, fun _ ⟨_, hz, h⟩ ↦ by subst h; exact hmax _ hz⟩ hmem)

/-- The dynamic conjugate `v(t, ·)` of `u(t, ·) = flatSegmentVal` fails differentiability at
`y = 1` (left derivative `-2`, right derivative `-1`), falsifying Eq. (5.13) when
`θ = 0`. -/
theorem not_differentiableAt_dynConjFun_flatSegment {t : ℝ} (ht : t < 1) :
    ¬ DifferentiableAt ℝ
      (dynConjFun flatSegmentUtility 1 (fun _ ↦ Set.Ioi 0) (fun _ x ↦ flatSegmentVal x) t) 1 := by
  intro hdiff
  have hleft : HasDerivWithinAt
      (dynConjFun flatSegmentUtility 1 (fun _ ↦ Set.Ioi 0) (fun _ x ↦ flatSegmentVal x) t)
      (-2) (Set.Iio 1) 1 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - Real.log y - y) (-2) 1 :=
      (((Real.hasDerivAt_log one_ne_zero).const_sub 1).sub (hasDerivAt_id 1)).congr_deriv
        (by norm_num)
    refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (by rw [dynConjFun_flatSegment ht zero_lt_one, ite_eq_right (lt_irrefl _)]; norm_num)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
    rw [dynConjFun_flatSegment ht hy.1, ite_eq_left hy.2]
  have hright : HasDerivWithinAt
      (dynConjFun flatSegmentUtility 1 (fun _ ↦ Set.Ioi 0) (fun _ x ↦ flatSegmentVal x) t)
      (-1) (Set.Ioi 1) 1 := by
    have h2 : HasDerivAt (fun y : ℝ ↦ y⁻¹ - 1) (-1) 1 :=
      ((hasDerivAt_inv one_ne_zero).sub_const 1).congr_deriv (by norm_num)
    refine h2.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (by rw [dynConjFun_flatSegment ht zero_lt_one, ite_eq_right (lt_irrefl _)])
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
    rw [dynConjFun_flatSegment ht (zero_lt_one.trans hy), ite_eq_right (not_lt.mpr hy.le)]
  have heqL := (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 1)).derivWithin
    (uniqueDiffWithinAt_Iio 1)
  have heqR := (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 1)).derivWithin
    (uniqueDiffWithinAt_Ioi 1)
  rw [hleft.derivWithin (uniqueDiffWithinAt_Iio 1)] at heqL
  rw [hright.derivWithin (uniqueDiffWithinAt_Ioi 1)] at heqR
  linarith

/-- For `x = 3/2 ∈ (1, 2)`, the conjugate dual minimizer is `λ(t, 3/2) = 1`, yet the zero-risk
pricing expectation `𝔼[Z_{t,T} I(1 · Z_{t,T})] = I(1) = 1 ≠ 3/2`, falsifying `g(t, Y(t, x)) = x`
when `θ = 0`. -/
theorem zeroRiskPremium_dualExpectation_ne {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t T : ℝ≥0} (ht : (t : ℝ) < 1) :
    dynConjDual flatSegmentUtility 1 (fun _ ↦ Set.Ioi 0) (fun _ x ↦ flatSegmentVal x) (t : ℝ)
        (3 / 2) = 1 ∧
      ∫ ω, pricingRatio zeroRiskPremiumMarket W t T ω *
        conjPoint flatSegmentUtility (1 * pricingRatio zeroRiskPremiumMarket W t T ω) ∂P ≠
        (3 / 2 : ℝ) := by
  have := hW.isProbabilityMeasure
  have hset : {y : ℝ | IsDynConjDualMinimizer
      (dynConjFun flatSegmentUtility 1 (fun _ ↦ Set.Ioi 0) (fun _ x ↦ flatSegmentVal x) (t : ℝ))
      (3 / 2) y} = {1} := by
    ext y
    simp only [Set.mem_ofPred_eq, isDynConjDualMinimizer_def, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, hmin⟩
      have h1 := hmin 1 zero_lt_one
      rw [dynConjFun_flatSegment ht zero_lt_one, ite_eq_right (lt_irrefl _),
        dynConjFun_flatSegment ht hy] at h1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_left hlt] at h1; linarith [Real.log_lt_sub_one_of_pos hy hne]
      · rw [ite_eq_right (not_lt.mpr hgt.le)] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hy.le
        nlinarith [sq_pos_of_pos (sub_pos.mpr hgt), mul_inv_cancel₀ hy.ne']
    · rintro rfl
      refine ⟨zero_lt_one, fun w hw ↦ ?_⟩
      rw [dynConjFun_flatSegment ht zero_lt_one, ite_eq_right (lt_irrefl _),
        dynConjFun_flatSegment ht hw]
      split_ifs with hw1
      · linarith [Real.log_le_sub_one_of_pos hw]
      · have hge : 1 ≤ w := not_lt.mp hw1
        have hdiff : 0 ≤ w * (w⁻¹ - 1 + 3 / 2 * w - (1⁻¹ - 1 + 3 / 2 * 1)) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hge) (show 0 ≤ 3 * w - 2 by linarith),
            mul_inv_cancel₀ hw.ne']
        linarith [nonneg_of_mul_nonneg_right hdiff hw]
  refine ⟨by rw [dynConjDual_of_lt _ _ _ ht, hset, csInf_singleton], ?_⟩
  simp only [pricingRatio_zeroRiskPremiumMarket, one_mul,
    conjPoint_flatSegmentUtility zero_lt_one, lt_irrefl, ↓reduceIte, one_pow, inv_one,
    integral_const, probReal_univ, one_smul]; norm_num

end ZeroRiskPremiumCounterexample

/-! ### 3. Counterexample 2: Non-Zero Left Endpoint (`L ≠ 0`) -/

section NonZeroLeftEndpointCounterexamples

/-- 1D Black–Scholes market with positive interest rate (`T = 1, r = 1, μ = 2, σ = 1`, `θ = 1`). -/
def posRateMarket : BlackScholesMarket 1 where
  horizon := 1
  horizon_pos := zero_lt_one
  rate := 1
  drift := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  vol := Matrix.of ![![(1 : ℝ)]]
  ellipticity_exists := oneDimMarket_ellipticity

/-- Definitional unfolding of `posRateMarket`. -/
theorem posRateMarket_def : posRateMarket =
    { horizon := 1, horizon_pos := zero_lt_one, rate := 1,
      drift := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)),
      vol := Matrix.of ![![(1 : ℝ)]], ellipticity_exists := oneDimMarket_ellipticity } := by
  unfold posRateMarket; rfl

theorem posRateMarket_marketPriceOfRisk_ne_zero : posRateMarket.marketPriceOfRisk ≠ 0 := by
  rw [BlackScholesMarket.marketPriceOfRisk_ne_zero_iff]; intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  norm_num [posRateMarket, onesVec_apply] at h0

/-- 1D Black–Scholes market with negative interest rate (`T = 1, r = -1, μ = 0, σ = 1`, `θ = 1`). -/
def negRateMarket : BlackScholesMarket 1 where
  horizon := 1
  horizon_pos := zero_lt_one
  rate := -1
  drift := 0
  vol := Matrix.of ![![(1 : ℝ)]]
  ellipticity_exists := oneDimMarket_ellipticity

/-- Definitional unfolding of `negRateMarket`. -/
theorem negRateMarket_def : negRateMarket =
    { horizon := 1, horizon_pos := zero_lt_one, rate := -1, drift := 0,
      vol := Matrix.of ![![(1 : ℝ)]], ellipticity_exists := oneDimMarket_ellipticity } := by
  unfold negRateMarket; rfl

theorem negRateMarket_marketPriceOfRisk_ne_zero : negRateMarket.marketPriceOfRisk ≠ 0 := by
  rw [BlackScholesMarket.marketPriceOfRisk_ne_zero_iff]; intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  norm_num [negRateMarket, onesVec_apply] at h0

/-- **Part 2a (`L = 1 ≥ 0, r = 1 > 0`)**: `dualMultiplierRange posRateMarket` for
`shiftedLogUtility 1` equals `(0, (1 - e⁻¹)⁻¹)`, which is strictly bounded and not equal to
`(0, ∞)`, falsifying line 568 of `main.tex`. -/
theorem dualMultiplierRange_posRate_eq_Ioo :
    dualMultiplierRange posRateMarket (shiftedLogUtility 1) 1 =
      Set.Ioo 0 (1 - Real.exp (-1))⁻¹ := by
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdom : dualDom 1 posRateMarket = Set.Ioi 1 := by
    rw [dualDom_def]; simp only [posRateMarket, one_mul, mul_one]; rw [max_eq_right hexp_lt.le]
  ext y; rw [mem_dualMultiplierRange_iff, hdom]; constructor
  · rintro ⟨x, hx, rfl⟩
    have hxdisc := dualDom_subset_discountedDom 1 posRateMarket le_rfl zero_le_one (hdom ▸ hx)
    rw [dualMultiplier_shiftedLogUtility posRateMarket posRateMarket_marketPriceOfRisk_ne_zero
      1 zero_lt_one hxdisc]
    simp only [posRateMarket, one_mul, sub_zero, mul_one, Set.mem_Ioo]
    exact ⟨inv_pos.mpr (by linarith [Set.mem_Ioi.mp hx]),
      inv_strictAnti₀ (sub_pos.mpr hexp_lt) (by linarith [Set.mem_Ioi.mp hx])⟩
  · rintro ⟨hy0, hylt⟩
    refine ⟨Real.exp (-1) + y⁻¹, ?_, ?_⟩
    · simp only [Set.mem_Ioi]; linarith [(lt_inv_comm₀ hy0 (sub_pos.mpr hexp_lt)).mp hylt]
    · have hxdisc : Real.exp (-1) + y⁻¹ ∈ discountedDom 1 posRateMarket 0 := by
        simp only [mem_discountedDom_iff, posRateMarket, one_mul, sub_zero, mul_one]
        linarith [inv_pos.mpr hy0]
      rw [dualMultiplier_shiftedLogUtility posRateMarket posRateMarket_marketPriceOfRisk_ne_zero
        1 zero_lt_one hxdisc]
      simp [posRateMarket]

theorem dualMultiplierRange_posRate_ne_Ioi :
    dualMultiplierRange posRateMarket (shiftedLogUtility 1) 1 ≠ Set.Ioi 0 := by
  rw [dualMultiplierRange_posRate_eq_Ioo]; intro h
  have hpos : (1 - Real.exp (-1))⁻¹ ∈ Set.Ioi (0 : ℝ) :=
    inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  rw [← h] at hpos; exact lt_irrefl _ hpos.2

private lemma exp_half_add_tenth_lt_exp_one : Real.exp (1 / 2) + (10 : ℝ)⁻¹ < Real.exp 1 := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hrt : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
  linarith

/-- **Part 2b (`L = 1 > 0, r = -1 < 0`)**: `dualDom = (e, ∞)` and `dualMultiplierRange = (0, ∞)`,
yet at `t = 1/2, y = 10 ∈ (0, ∞)`, `g(1/2, 10) = e^{1/2} + 1/10 < e`, so `g(1/2, 10) ∉ dualDom`. -/
theorem dualExpectation_negRate_notMem_dualDom :
    dualMultiplierRange negRateMarket (shiftedLogUtility 1) 1 = Set.Ioi 0 ∧
      dualExpectation negRateMarket (shiftedLogUtility 1) (1 / 2) 10 ∉
        dualDom 1 negRateMarket := by
  have hL : (1 : ℝ) ≤ 1 * Real.exp (-negRateMarket.rate * negRateMarket.horizon) := by
    simp [negRateMarket, Real.one_le_exp zero_le_one]
  have ht : (1 / 2 : ℝ) < negRateMarket.horizon := by norm_num [negRateMarket]
  refine ⟨dualMultiplierRange_eq_Ioi_of_le negRateMarket
      (isAdmissibleUtility_shiftedLogUtility 1) (hasEnvelopeInada_shiftedLogUtility 1)
      (hasPolynomialDualGrowth_shiftedLogUtility 1) negRateMarket_marketPriceOfRisk_ne_zero hL, ?_⟩
  rw [dualExpectation_shiftedLogUtility negRateMarket negRateMarket_marketPriceOfRisk_ne_zero
    1 ht (by norm_num : (0 : ℝ) < 10), mem_dualDom_iff]
  simp only [negRateMarket, one_mul, neg_neg, mul_one, not_lt]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact exp_half_add_tenth_lt_exp_one.le.trans (le_max_left _ _)

/-- Consequently, on the static domain `dualDom 1 negRateMarket = (e, ∞)`, the conjugate maximizer
set at `(t, y) = (1/2, 10)` is empty, `dynConjPoint = 0 ≠ dualExpectation`, and
`dynConjFun < expectedUtilityConj`, refuting Theorem 4.2 on static `\mathcal{D}_U`. -/
theorem dynConj_negRate_failure :
    {x : ℝ | IsDynConjMaximizer (dualDom 1 negRateMarket)
        (dualValueFun negRateMarket (shiftedLogUtility 1) (1 / 2)) 10 x} = ∅ ∧
      dynConjPoint (shiftedLogUtility 1) negRateMarket.horizon
        (fun _ ↦ dualDom 1 negRateMarket) (dualValueFun negRateMarket (shiftedLogUtility 1))
        (1 / 2) 10 ≠ dualExpectation negRateMarket (shiftedLogUtility 1) (1 / 2) 10 ∧
      dynConjFun (shiftedLogUtility 1) negRateMarket.horizon
        (fun _ ↦ dualDom 1 negRateMarket) (dualValueFun negRateMarket (shiftedLogUtility 1))
        (1 / 2) 10 < expectedUtilityConj negRateMarket (shiftedLogUtility 1) (1 / 2) 10 := by
  have hU := isAdmissibleUtility_shiftedLogUtility 1
  have hInada := hasEnvelopeInada_shiftedLogUtility 1
  have hPoly := hasPolynomialDualGrowth_shiftedLogUtility 1
  have hθ := negRateMarket_marketPriceOfRisk_ne_zero
  have ht : (1 / 2 : ℝ) < negRateMarket.horizon := by norm_num [negRateMarket]
  have hy10 : (0 : ℝ) < 10 := by norm_num
  have hg_lt_e : dualExpectation negRateMarket (shiftedLogUtility 1) (1 / 2) 10 < Real.exp 1 := by
    rw [dualExpectation_shiftedLogUtility negRateMarket hθ 1 ht hy10]
    simp only [negRateMarket, one_mul, neg_neg]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact exp_half_add_tenth_lt_exp_one
  have hdom_eq : dualDom 1 negRateMarket = Set.Ioi (Real.exp 1) := by
    rw [dualDom_def]; simp only [negRateMarket, one_mul, neg_neg, mul_one]
    rw [max_eq_left (Real.one_le_exp zero_le_one)]
  have hg_disc := dualExpectation_mem_discountedDom negRateMarket hU hInada hPoly hθ ht hy10
  have hderiv_obj : ∀ z ∈ discountedDom 1 negRateMarket (1 / 2),
      HasDerivAt (fun w ↦ dualValueFun negRateMarket (shiftedLogUtility 1) (1 / 2) w - w * 10)
        (dualMultiplier negRateMarket (shiftedLogUtility 1) (1 / 2) z - 10) z := fun z hz ↦ by
    simpa [one_mul] using
      (hasDerivAt_dualValueFun_x negRateMarket hU hInada hPoly hθ ht hz).fun_sub
        ((hasDerivAt_id z).mul_const 10)
  have hstrict_anti : StrictAntiOn
      (fun x ↦ dualValueFun negRateMarket (shiftedLogUtility 1) (1 / 2) x - x * 10)
      (Set.Ici (dualExpectation negRateMarket (shiftedLogUtility 1) (1 / 2) 10)) := by
    have hsub : Set.Ici (dualExpectation negRateMarket (shiftedLogUtility 1) (1 / 2) 10) ⊆
        discountedDom 1 negRateMarket (1 / 2) := fun _ hz ↦
      (mem_discountedDom_iff ..).2 (lt_of_lt_of_le ((mem_discountedDom_iff ..).1 hg_disc) hz)
    refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun z hz ↦ (hderiv_obj z (hsub hz)).continuousAt.continuousWithinAt) fun z hz ↦ ?_
    rw [interior_Ici] at hz
    have hzd := hsub (le_of_lt hz); rw [(hderiv_obj z hzd).deriv]
    have hY_lt : dualMultiplier negRateMarket (shiftedLogUtility 1) (1 / 2) z < 10 := by
      rw [← dualMultiplier_dualExpectation negRateMarket hU hInada hPoly hθ ht hy10]
      exact strictAntiOn_dualMultiplier negRateMarket hU hInada hPoly hθ ht hg_disc hzd hz
    linarith
  have hempty : {x : ℝ | IsDynConjMaximizer (dualDom 1 negRateMarket)
      (dualValueFun negRateMarket (shiftedLogUtility 1) (1 / 2)) 10 x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, isDynConjMaximizer_def]
    rintro ⟨hx, hmax⟩; rw [hdom_eq, Set.mem_Ioi] at hx
    let z : ℝ := (Real.exp 1 + x) / 2
    have hze : Real.exp 1 < z := by dsimp only [z]; linarith
    have hzx : z < x := by dsimp only [z]; linarith
    linarith [hstrict_anti (hg_lt_e.trans hze).le (hg_lt_e.trans hx).le hzx,
      hmax z (hdom_eq ▸ hze)]
  refine ⟨hempty, ?_, ?_⟩
  · rw [dynConjPoint_of_lt _ _ _ ht, hempty, Real.sInf_empty,
      dualExpectation_shiftedLogUtility negRateMarket hθ 1 ht hy10]
    exact ne_of_lt (by positivity)
  · have hsup_le : dynConjFun (shiftedLogUtility 1) negRateMarket.horizon
        (fun _ ↦ dualDom 1 negRateMarket) (dualValueFun negRateMarket (shiftedLogUtility 1))
        (1 / 2) 10 ≤
        dualValueFun negRateMarket (shiftedLogUtility 1) (1 / 2) (Real.exp 1) -
          Real.exp 1 * 10 := by
      rw [dynConjFun_of_lt _ _ _ ht]
      refine csSup_le ⟨_, Real.exp 1 + 1, by rw [hdom_eq]; simp, rfl⟩ fun _ ⟨z, hz, h⟩ ↦ ?_
      rw [hdom_eq, Set.mem_Ioi] at hz
      exact h ▸ (hstrict_anti hg_lt_e.le (hg_lt_e.trans hz).le hz).le
    have hV_eq : expectedUtilityConj negRateMarket (shiftedLogUtility 1) (1 / 2) 10 =
        dualValueFun negRateMarket (shiftedLogUtility 1) (1 / 2)
          (dualExpectation negRateMarket (shiftedLogUtility 1) (1 / 2) 10) -
          dualExpectation negRateMarket (shiftedLogUtility 1) (1 / 2) 10 * 10 := by
      rw [dualValueFun_eq_expectedUtilityConj_add negRateMarket hU hInada hPoly hθ ht hg_disc,
        dualMultiplier_dualExpectation negRateMarket hU hInada hPoly hθ ht hy10]
      ring
    rw [hV_eq]; exact lt_of_le_of_lt hsup_le (hstrict_anti le_rfl hg_lt_e.le hg_lt_e)

/-- **Part 2c (`L = 1 > 0, r = 1 > 0, x₀ = 2 ∈ dualDom`)**: the optimal wealth process `X^*` of
Theorem 4.4 exits `effDom (shiftedLogUtility 1) = (1, ∞)` at `t = 1/2` with
strictly positive probability, so `¬ IsPointwiseAdmissibleWealth`, whereas
`IsDiscountedAdmissibleWealth` holds. -/
theorem probReal_optimalWealth_posRate_notMem_effDom_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) :
    let Xstar := optimalWealthProcess posRateMarket (shiftedLogUtility 1) hW
      posRateMarket_marketPriceOfRisk_ne_zero 0 1 2
    let portStar := optimalPortfolio posRateMarket (shiftedLogUtility 1) W 0 1 2
    IsDiscountedAdmissibleWealth posRateMarket (shiftedLogUtility 1) hW 0 1 2 portStar Xstar ∧
      0 < P.real {ω | Xstar (1 / 2 : ℝ≥0) ω ∉ effDom (shiftedLogUtility 1)} ∧
      ¬ IsPointwiseAdmissibleWealth posRateMarket (shiftedLogUtility 1) hW 0 1 2
          portStar Xstar := by
  have := hW.isProbabilityMeasure
  have hU := isAdmissibleUtility_shiftedLogUtility 1
  have hInada := hasEnvelopeInada_shiftedLogUtility 1
  have hPoly := hasPolynomialDualGrowth_shiftedLogUtility 1
  have hθ := posRateMarket_marketPriceOfRisk_ne_zero
  have hT : ((1 : ℝ≥0) : ℝ) = posRateMarket.horizon := by simp [posRateMarket]
  have hx2 : (2 : ℝ) ∈ discountedDom 1 posRateMarket ((0 : ℝ≥0) : ℝ) := by
    simp only [mem_discountedDom_iff, posRateMarket, NNReal.coe_zero, sub_zero, one_mul, mul_one]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hdisc := isDiscountedAdmissibleWealth_optimal posRateMarket hW hc hθ hU hInada hPoly
    hT zero_lt_one hx2
  let y₀ : ℝ := dualMultiplier posRateMarket (shiftedLogUtility 1) 0 2
  have hy₀ : 0 < y₀ := dualMultiplier_pos posRateMarket hU hInada hPoly hθ zero_lt_one hx2
  have hhalf_lt : ((1 / 2 : ℝ≥0) : ℝ) < posRateMarket.horizon := by norm_num [posRateMarket]
  have he_half_lt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let c : ℝ := (y₀ * (1 - Real.exp (-(1 / 2 : ℝ))))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos hy₀ (sub_pos.mpr he_half_lt))
  have hθ0 : posRateMarket.marketPriceOfRisk 0 = 1 := by
    have hvol := congrFun posRateMarket.vol_mulVec_marketPriceOfRisk 0
    have hlhs : posRateMarket.vol.mulVec posRateMarket.marketPriceOfRisk.ofLp 0 =
        posRateMarket.marketPriceOfRisk 0 := by simp [posRateMarket, Matrix.mulVec, dotProduct]
    have hrhs : (posRateMarket.drift - posRateMarket.rate • onesVec 1).ofLp 0 = 1 := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, posRateMarket]
      norm_num
    rw [hlhs, hrhs] at hvol; exact hvol
  have hθ_norm : ‖posRateMarket.marketPriceOfRisk‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Finset.univ_unique, hθ0]
  have hlaw := hasLaw_sum_marketPriceOfRisk_mul_sub posRateMarket hW
    (zero_le : (0 : ℝ≥0) ≤ (1 / 2 : ℝ≥0))
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin 1, posRateMarket.marketPriceOfRisk i *
    (W i (1 / 2 : ℝ≥0) ω - W i 0 ω)
  let v : ℝ≥0 := Real.toNNReal (‖posRateMarket.marketPriceOfRisk‖ ^ 2 *
    (((1 / 2 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)))
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 : (v : ℝ) = 1 / 2 := by
      dsimp only [v]
      rw [Real.coe_toNNReal _ (by rw [hθ_norm]; norm_num), hθ_norm]; norm_num
    have h0 : (v : ℝ) = 0 := by rw [hv0]; rfl
    linarith
  let thresh : ℝ := -(3 / 4 : ℝ) - Real.log c
  have hprob_Y : 0 < P.real {ω | Y ω ≤ thresh} := by
    rw [hlaw.measureReal_eq (p := fun y : ℝ ↦ y ≤ thresh) measurableSet_Iic]
    change 0 < (gaussianReal 0 v).real (Set.Iic thresh)
    rw [← ProbabilityTheory.cdf_eq_real]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 hv_ne thresh
  have hae_sub : ∀ᵐ ω ∂P, Y ω ≤ thresh →
      optimalWealthProcess posRateMarket (shiftedLogUtility 1) hW hθ 0 1 2 (1 / 2 : ℝ≥0) ω ∉
        effDom (shiftedLogUtility 1) := by
    filter_upwards [optimalWealthProcess_eq_dualExpectation_ae posRateMarket hW hc hθ hU hInada
      hPoly hT zero_lt_one hx2] with ω hω hYω
    have hZpos : 0 < pricingRatio posRateMarket W 0 (1 / 2 : ℝ≥0) ω := pricingRatio_pos ..
    have hZge : c ≤ pricingRatio posRateMarket W 0 (1 / 2 : ℝ≥0) ω := by
      rw [pricingRatio_eq_exp, hθ_norm, ← Real.log_le_iff_le_exp hc_pos]
      have hrate : posRateMarket.rate = 1 := rfl
      rw [hrate]; dsimp only [Y, thresh] at hYω ⊢; norm_num at hYω ⊢; linarith
    rw [hω (1 / 2 : ℝ≥0) ⟨zero_le, by norm_num⟩,
      show dualMultiplier posRateMarket (shiftedLogUtility 1) ((0 : ℝ≥0) : ℝ) 2 = y₀ from rfl,
      dualExpectation_shiftedLogUtility posRateMarket hθ 1 hhalf_lt (mul_pos hy₀ hZpos),
      effDom_shiftedLogUtility, Set.mem_Ioi, not_lt]
    have hinv_le : (y₀ * pricingRatio posRateMarket W 0 (1 / 2 : ℝ≥0) ω)⁻¹ ≤
        1 - Real.exp (-(1 / 2 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hZge hy₀.le
      have h2 : y₀ * c = (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
        dsimp only [c]; rw [mul_inv]; field_simp [hy₀.ne']
      rw [h2] at h1
      exact (inv_le_comm₀ (mul_pos hy₀ hZpos) (sub_pos.mpr he_half_lt)).mpr h1
    have hexp_eq : (1 : ℝ) * Real.exp (-posRateMarket.rate *
        (posRateMarket.horizon - ((1 / 2 : ℝ≥0) : ℝ))) = Real.exp (-(1 / 2 : ℝ)) := by
      simp [posRateMarket]; norm_num
    rw [hexp_eq]; linarith
  have hpos_exit : 0 < P.real
      {ω | optimalWealthProcess posRateMarket (shiftedLogUtility 1) hW hθ 0 1 2 (1 / 2 : ℝ≥0) ω ∉
        effDom (shiftedLogUtility 1)} :=
    hprob_Y.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub))
  refine ⟨hdisc, hpos_exit, fun hpw ↦ ?_⟩
  have hzero : P {ω | optimalWealthProcess posRateMarket (shiftedLogUtility 1) hW hθ 0 1 2
      (1 / 2 : ℝ≥0) ω ∉ effDom (shiftedLogUtility 1)} = 0 := by
    rw [← ae_iff]
    exact ((isPointwiseAdmissibleWealth_def ..).1 hpw).2.mono fun _ hω ↦ by
      simpa only [not_not] using hω (1 / 2 : ℝ≥0) ⟨zero_le, by norm_num⟩
  rw [measureReal_def, hzero, ENNReal.toReal_zero] at hpos_exit; exact lt_irrefl 0 hpos_exit

end NonZeroLeftEndpointCounterexamples

/-! ### 4. Counterexample 4: Non-Symmetric Volatility Matrix `σ` (`d = 2`) -/

section NonSymmetricVolCounterexample

/-- Uniform ellipticity witness for `nonSymmMarket` (`σ = [[1, 1], [0, 1]]`). -/
theorem nonSymmMarket_ellipticity :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : EuclideanSpace ℝ (Fin 2),
      ε * ‖η‖ ^ 2 ≤ ⟪η, Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ), 1], ![0, 1]] *
        (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]).transpose) η⟫ :=
  ⟨1 / 5, by norm_num, fun η ↦ by
    have hquad : ⟪η, Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ), 1], ![0, 1]] *
        (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]).transpose) η⟫ =
        2 * (η 0) ^ 2 + 2 * (η 0) * (η 1) + (η 1) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hquad, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (2 * η 0 + η 1)]⟩

/-- Concrete 2D Black–Scholes market with non-symmetric volatility `σ = [[1, 1], [0, 1]]`,
`T = 1, r = 0, μ = (1, 0)`. -/
def nonSymmMarket : BlackScholesMarket 2 where
  horizon := 1
  horizon_pos := zero_lt_one
  rate := 0
  drift := WithLp.toLp 2 ![1, 0]
  vol := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  ellipticity_exists := nonSymmMarket_ellipticity

/-- Definitional unfolding of `nonSymmMarket`. -/
theorem nonSymmMarket_def : nonSymmMarket =
    { horizon := 1, horizon_pos := zero_lt_one, rate := 0, drift := WithLp.toLp 2 ![1, 0],
      vol := Matrix.of ![![(1 : ℝ), 1], ![0, 1]],
      ellipticity_exists := nonSymmMarket_ellipticity } := by
  unfold nonSymmMarket; rfl

theorem nonSymmMarket_vol_inv :
    nonSymmMarket.vol⁻¹ = Matrix.of ![![(1 : ℝ), -1], ![0, 1]] := by
  have hmul : nonSymmMarket.vol * Matrix.of ![![(1 : ℝ), -1], ![0, 1]] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [nonSymmMarket, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Matrix.mul_one nonSymmMarket.vol⁻¹, ← hmul, ← Matrix.mul_assoc,
    nonSymmMarket.inv_mul_vol, Matrix.one_mul]

theorem nonSymmMarket_vol_transpose_inv :
    nonSymmMarket.vol.transpose⁻¹ = Matrix.of ![![(1 : ℝ), 0], ![-1, 1]] := by
  rw [← Matrix.transpose_nonsing_inv, nonSymmMarket_vol_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem nonSymmMarket_marketPriceOfRisk :
    nonSymmMarket.marketPriceOfRisk = WithLp.toLp 2 ![1, 0] := by
  ext i; rw [BlackScholesMarket.marketPriceOfRisk_def, nonSymmMarket_vol_inv]
  fin_cases i <;> simp [nonSymmMarket, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem nonSymmMarket_marketPriceOfRisk_ne_zero : nonSymmMarket.marketPriceOfRisk ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [nonSymmMarket_marketPriceOfRisk] at h0; norm_num at h0

/-- The un-transposed portfolio formula (Eq. (3.9) / Theorem 4.4):
`-\sigma^{-1} \theta Y(t, x) \partial_y g(t, Y(t, x))` (missing the transpose on `\sigma`). -/
def paperUntransposedPortfolio {d : ℕ} (M : BlackScholesMarket d) (U : ℝ → EReal) (t x : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (M.vol⁻¹.mulVec
    (-(dualMultiplier M U t x * deriv (dualExpectation M U t) (dualMultiplier M U t x)) •
      M.marketPriceOfRisk.ofLp))

/-- Definitional unfolding of `paperUntransposedPortfolio`. -/
theorem paperUntransposedPortfolio_def {d : ℕ} (M : BlackScholesMarket d) (U : ℝ → EReal)
    (t x : ℝ) :
    paperUntransposedPortfolio M U t x =
      WithLp.toLp 2 (M.vol⁻¹.mulVec
        (-(dualMultiplier M U t x * deriv (dualExpectation M U t) (dualMultiplier M U t x)) •
          M.marketPriceOfRisk.ofLp)) := by rfl

/-- In `nonSymmMarket` with `shiftedLogUtility 0`, `dualOptimalPortfolio` is `(x, -x)` whereas
`paperUntransposedPortfolio` is `(x, 0)`, which disagrees and fails the diffusion-matching identity
`σᵀ π = x • θ` for every `t < 1` and `x > 0`. -/
theorem dualOptimalPortfolio_nonSymm_ne_paperUntransposed {t x : ℝ} (ht : t < 1) (hx : 0 < x) :
    dualOptimalPortfolio nonSymmMarket (shiftedLogUtility 0) t x = WithLp.toLp 2 ![x, -x] ∧
      paperUntransposedPortfolio nonSymmMarket (shiftedLogUtility 0) t x = WithLp.toLp 2 ![x, 0] ∧
      dualOptimalPortfolio nonSymmMarket (shiftedLogUtility 0) t x ≠
        paperUntransposedPortfolio nonSymmMarket (shiftedLogUtility 0) t x ∧
      nonSymmMarket.vol.transpose.mulVec
          (paperUntransposedPortfolio nonSymmMarket (shiftedLogUtility 0) t x).ofLp ≠
        x • nonSymmMarket.marketPriceOfRisk.ofLp := by
  have hθ := nonSymmMarket_marketPriceOfRisk_ne_zero
  have hxd : x ∈ discountedDom 0 nonSymmMarket t := by
    rw [mem_discountedDom_iff, zero_mul]; exact hx
  have hY : dualMultiplier nonSymmMarket (shiftedLogUtility 0) t x = x⁻¹ := by
    simpa using dualMultiplier_shiftedLogUtility nonSymmMarket hθ 0
      (show t < nonSymmMarket.horizon from ht) hxd
  have hdg : deriv (dualExpectation nonSymmMarket (shiftedLogUtility 0) t) x⁻¹ = -(x ^ 2) := by
    rw [deriv_dualExpectation_shiftedLogUtility nonSymmMarket hθ 0
      (show t < nonSymmMarket.horizon from ht) (inv_pos.mpr hx)]
    field_simp [hx.ne']
  have hcoeff : -(dualMultiplier nonSymmMarket (shiftedLogUtility 0) t x *
      deriv (dualExpectation nonSymmMarket (shiftedLogUtility 0) t)
        (dualMultiplier nonSymmMarket (shiftedLogUtility 0) t x)) = x := by
    rw [hY, hdg]; field_simp [hx.ne']
  have hopt : dualOptimalPortfolio nonSymmMarket (shiftedLogUtility 0) t x =
      WithLp.toLp 2 ![x, -x] := by
    ext i
    rw [dualOptimalPortfolio_def, hcoeff, nonSymmMarket_vol_transpose_inv,
      nonSymmMarket_marketPriceOfRisk]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpaper : paperUntransposedPortfolio nonSymmMarket (shiftedLogUtility 0) t x =
      WithLp.toLp 2 ![x, 0] := by
    ext i
    rw [paperUntransposedPortfolio_def, hcoeff, nonSymmMarket_vol_inv,
      nonSymmMarket_marketPriceOfRisk]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hopt, hpaper, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (hopt.symm.trans (heq.trans hpaper))
    simp at h1; linarith
  · have h1 := congrFun heq 1
    rw [hpaper, nonSymmMarket_marketPriceOfRisk] at h1
    simp [nonSymmMarket, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1; linarith

/-- Exponential wealth process `X_s = exp(W_{0, s} + W_{1, s})` generated by the un-transposed
Merton feedback portfolio `(X_s, 0)` in `nonSymmMarket` starting at `(0, 1)`. -/
def untransposedWealth {Ω : Type*} (W : Fin 2 → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (W 0 s ω + W 1 s ω)

/-- Definitional unfolding of `untransposedWealth`. -/
theorem untransposedWealth_def {Ω : Type*} (W : Fin 2 → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    untransposedWealth W s ω = Real.exp (W 0 s ω + W 1 s ω) := by unfold untransposedWealth; rfl

/-- Raw-filtration predictable un-transposed feedback portfolio `(X_{s⁻}, 0)` matching
`paperUntransposedPortfolio` at every continuous path. -/
def untransposedPortfolio {Ω : Type*} (W : Fin 2 → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![predictableLeftSample (untransposedWealth W) s ω, 0]

/-- Definitional unfolding of `untransposedPortfolio`. -/
theorem untransposedPortfolio_def {Ω : Type*} (W : Fin 2 → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    untransposedPortfolio W s ω =
      WithLp.toLp 2 ![predictableLeftSample (untransposedWealth W) s ω, 0] := by
  unfold untransposedPortfolio; rfl

/-- Auxiliary 2D market with `r = -1, μ = (-2, -2), σ = I₂`, whose pricing kernel equals
`untransposedWealth W` (`θ = (-1, -1)`, `-(r + ‖θ‖² / 2) = 0`), used to deduce the wealth SDE for
`(untransposedPortfolio W, untransposedWealth W)` directly from `pricingKernel_sde_indist`. -/
private def unitAuxMarket : BlackScholesMarket 2 where
  horizon := 1
  horizon_pos := zero_lt_one
  rate := -1
  drift := WithLp.toLp 2 ![-2, -2]
  vol := 1
  ellipticity_exists := ⟨1, zero_lt_one, fun η ↦ by
    have h : ⟪η, Matrix.toEuclideanLin ((1 : Matrix (Fin 2) (Fin 2) ℝ) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose) η⟫ = (η 0) ^ 2 + (η 1) ^ 2 := by
      rw [Matrix.transpose_one, Matrix.mul_one, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Matrix.toLpLin_apply, Matrix.one_mulVec, RCLike.inner_apply, conj_trivial]; ring
    rw [h, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]⟩

private lemma unitAuxMarket_marketPriceOfRisk :
    unitAuxMarket.marketPriceOfRisk = WithLp.toLp 2 ![-1, -1] := by
  ext i; have hvol := congrFun unitAuxMarket.vol_mulVec_marketPriceOfRisk i
  rw [show unitAuxMarket.vol = 1 from rfl, Matrix.one_mulVec] at hvol
  rw [hvol]; fin_cases i <;> simp [unitAuxMarket, onesVec_apply] <;> norm_num

private lemma pricingKernel_unitAuxMarket {Ω : Type*} (W : Fin 2 → ℝ≥0 → Ω → ℝ) :
    pricingKernel unitAuxMarket W = untransposedWealth W := by
  ext s ω; rw [pricingKernel_apply, untransposedWealth_def, unitAuxMarket_marketPriceOfRisk]
  have hnorm : ‖(WithLp.toLp 2 ![-1, -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  rw [hnorm, show unitAuxMarket.rate = -1 from rfl, Fin.sum_univ_two]; congr 1; norm_num; ring

/-- In `nonSymmMarket`, `(untransposedPortfolio W, untransposedWealth W)` is a pointwise-admissible
wealth process for `shiftedLogUtility 0` starting at `(0, 1)` implementing the un-transposed
feedback control `paperUntransposedPortfolio`, yet achieves strictly lower expected log utility
(`0 < 1/2`) than `optimalWealthProcess`. -/
theorem untransposed_strictly_suboptimal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) :
    IsPointwiseAdmissibleWealth nonSymmMarket (shiftedLogUtility 0) hW 0 1 1
      (untransposedPortfolio W) (untransposedWealth W) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Set.Ico (0 : ℝ≥0) 1,
        untransposedPortfolio W s ω =
          paperUntransposedPortfolio nonSymmMarket (shiftedLogUtility 0) (s : ℝ)
            (untransposedWealth W s ω)) ∧
      ∫ ω, realVal (shiftedLogUtility 0) (untransposedWealth W 1 ω) ∂P = 0 ∧
      ∫ ω, realVal (shiftedLogUtility 0)
        (optimalWealthProcess nonSymmMarket (shiftedLogUtility 0) hW
          nonSymmMarket_marketPriceOfRisk_ne_zero 0 1 1 1 ω) ∂P = 1 / 2 := by
  have := hW.isProbabilityMeasure
  have hθ := nonSymmMarket_marketPriceOfRisk_ne_zero
  have hU := isAdmissibleUtility_shiftedLogUtility 0
  have hInada := hasEnvelopeInada_shiftedLogUtility 0
  have hPoly := hasPolynomialDualGrowth_shiftedLogUtility 0
  have hT : ((1 : ℝ≥0) : ℝ) = nonSymmMarket.horizon := by simp [nonSymmMarket]
  have hX_eq : untransposedWealth W = pricingKernel unitAuxMarket W :=
    (pricingKernel_unitAuxMarket W).symm
  have hX_ad : Adapted ℱ (untransposedWealth W) := fun s ↦ by
    rw [hX_eq]; exact pricingKernel_measurable unitAuxMarket hW s
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ untransposedWealth W s ω) := by
    rw [hX_eq]; exact ae_continuous_pricingKernel unitAuxMarket hc
  have hX_pred : LocallyBrownianIntegrable ℱ P (predictableLeftSample (untransposedWealth W)) := by
    rw [hX_eq]
    exact locallyBrownianIntegrable_predictableLeftSample_pricingKernel unitAuxMarket hW hc
  have hπ_adm : IsAdmissiblePortfolio ℱ P (untransposedPortfolio W) := by
    rw [isAdmissiblePortfolio_def]; intro i; fin_cases i
    · have h0 : (fun s ω ↦ (untransposedPortfolio W s ω).ofLp 0) =
          predictableLeftSample (untransposedWealth W) := by
        ext s ω; simp [untransposedPortfolio_def]
      change LocallyBrownianIntegrable ℱ P (fun s ω ↦ (untransposedPortfolio W s ω).ofLp 0)
      rw [h0]; exact hX_pred
    · have h1 : (fun s ω ↦ (untransposedPortfolio W s ω).ofLp 1) = fun _ _ ↦ (0 : ℝ) := by
        ext s ω; simp [untransposedPortfolio_def]
      change LocallyBrownianIntegrable ℱ P (fun s ω ↦ (untransposedPortfolio W s ω).ofLp 1)
      rw [h1]
      exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
        stronglyMeasurable_const
  have hdiff_eq (j : Fin 2) :
      (fun s ω' ↦ -unitAuxMarket.marketPriceOfRisk j *
          predictableLeftSample (pricingKernel unitAuxMarket W) s ω') =
        wealthDiffusion nonSymmMarket (untransposedPortfolio W) j := by
    ext s ω'
    rw [unitAuxMarket_marketPriceOfRisk, pricingKernel_unitAuxMarket, wealthDiffusion_apply,
      untransposedPortfolio_def]
    fin_cases j <;> simp [nonSymmMarket, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0_zero : ∀ᵐ ω ∂P, multiLocalItoIntegral hW
      (wealthDiffusion nonSymmMarket (untransposedPortfolio W)) 0 ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun j ↦
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_time_ae_eq (hc j)
        (hπ_adm.locallyBrownianIntegrable_wealthDiffusion nonSymmMarket j)] with ω hω
    rw [multiLocalItoIntegral_apply]; exact Finset.sum_eq_zero fun j _ ↦ hω j
  have hwealth : IsWealthProcess nonSymmMarket hW 0 1 1 (untransposedPortfolio W)
      (untransposedWealth W) := by
    refine ⟨hπ_adm, hX_ad, hX_cont, ?_⟩
    filter_upwards [pricingKernel_sde_indist unitAuxMarket hW hc 1, h0_zero, hX_cont]
      with ω hsde h0z hcX s hs
    have h1 := hsde s hs.2
    rw [pricingKernel_unitAuxMarket] at h1
    have hstoch : multiLocalItoIntegral hW
        (fun i s ω' ↦ -unitAuxMarket.marketPriceOfRisk i *
          predictableLeftSample (untransposedWealth W) s ω') s ω =
        multiLocalItoIntegral hW (wealthDiffusion nonSymmMarket (untransposedPortfolio W)) s ω := by
      simp only [multiLocalItoIntegral_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hdiff_eq j; rw [pricingKernel_unitAuxMarket] at hj; rw [hj]
    have hIic : nnvolume.restrict (Iic s) = nnvolume.restrict (Ioc 0 s) := by
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
    have hdrift : ∫ u in Iic s, (-unitAuxMarket.rate * untransposedWealth W u ω) ∂nnvolume =
        ∫ u in Ioc 0 s, wealthDrift nonSymmMarket (untransposedWealth W u ω)
          (untransposedPortfolio W u ω) ∂nnvolume := by
      rw [hIic]; refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      have hr : unitAuxMarket.rate = -1 := rfl
      rw [hr, wealthDrift_def, untransposedPortfolio_def,
        predictableLeftSample_eq_of_continuous hcX u]
      simp [nonSymmMarket, Fin.sum_univ_two]
    rw [hstoch, hdrift] at h1; rw [h0z, sub_zero]; linarith
  have hpw : IsPointwiseAdmissibleWealth nonSymmMarket (shiftedLogUtility 0) hW 0 1 1
      (untransposedPortfolio W) (untransposedWealth W) := by
    rw [isPointwiseAdmissibleWealth_def]
    exact ⟨hwealth, .of_forall fun _ _ _ ↦ by
      rw [effDom_shiftedLogUtility, Set.mem_Ioi, untransposedWealth_def]; exact Real.exp_pos _⟩
  have hfeedback : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ico (0 : ℝ≥0) 1,
      untransposedPortfolio W s ω =
        paperUntransposedPortfolio nonSymmMarket (shiftedLogUtility 0) (s : ℝ)
          (untransposedWealth W s ω) := by
    filter_upwards [hX_cont] with ω hcX s hs
    have hpos : 0 < untransposedWealth W s ω := by
      rw [untransposedWealth_def]; exact Real.exp_pos _
    have hpaper := (dualOptimalPortfolio_nonSymm_ne_paperUntransposed
      (show (s : ℝ) < 1 by exact_mod_cast hs.2) hpos).2.1
    rw [hpaper, untransposedPortfolio_def, predictableLeftSample_eq_of_continuous hcX s]
  have hmean (i : Fin 2) : Integrable (fun ω ↦ W i 1 ω) P ∧ ∫ ω, W i 1 ω ∂P = 0 := by
    have hlawi := (hW.coord_isFilteredPreBrownianReal i).hasLaw_eval 1
    refine ⟨hlawi.integrable_comp ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl),
      ?_⟩
    simpa [ProbabilityTheory.integral_id_gaussianReal] using
      hlawi.integral_comp (f := id) continuous_id.aestronglyMeasurable
  have hint_untrans : ∫ ω, realVal (shiftedLogUtility 0) (untransposedWealth W 1 ω) ∂P = 0 := by
    have hcongr : (fun ω ↦ realVal (shiftedLogUtility 0) (untransposedWealth W 1 ω)) =
        fun ω ↦ W 0 1 ω + W 1 1 ω := funext fun ω ↦ by
      rw [untransposedWealth_def, realVal_shiftedLogUtility_of_gt (Real.exp_pos _), sub_zero,
        Real.log_exp]
    rw [hcongr, integral_add (hmean 0).1 (hmean 1).1, (hmean 0).2, (hmean 1).2, add_zero]
  have hint_opt : ∫ ω, realVal (shiftedLogUtility 0)
      (optimalWealthProcess nonSymmMarket (shiftedLogUtility 0) hW hθ 0 1 1 1 ω) ∂P = 1 / 2 := by
    have hx1 : (1 : ℝ) ∈ discountedDom 0 nonSymmMarket ((0 : ℝ≥0) : ℝ) := by
      simp [mem_discountedDom_iff]
    have hterm := optimalWealthProcess_terminal_ae nonSymmMarket hW hc hθ hU hInada hPoly hT
      zero_lt_one hx1
    have hY0 : dualMultiplier nonSymmMarket (shiftedLogUtility 0) ((0 : ℝ≥0) : ℝ) 1 = 1 := by
      simpa using dualMultiplier_shiftedLogUtility nonSymmMarket hθ 0 zero_lt_one hx1
    have hae : (fun ω ↦ realVal (shiftedLogUtility 0)
        (optimalWealthProcess nonSymmMarket (shiftedLogUtility 0) hW hθ 0 1 1 1 ω)) =ᵐ[P]
        fun ω ↦ (1 / 2 : ℝ) + W 0 1 ω := by
      filter_upwards [hterm, (hW.coord_isFilteredPreBrownianReal 0).eval_zero_ae_eq_zero]
        with ω hω hW0
      rw [hω, hY0, one_mul, conjPoint_shiftedLogUtility 0 (pricingRatio_pos ..), zero_add,
        realVal_shiftedLogUtility_of_gt (inv_pos.mpr (pricingRatio_pos ..)), sub_zero,
        Real.log_inv, pricingRatio_eq_exp]
      have hnorm : ‖nonSymmMarket.marketPriceOfRisk‖ ^ 2 = 1 := by
        rw [nonSymmMarket_marketPriceOfRisk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      rw [Real.log_exp, hnorm, nonSymmMarket_marketPriceOfRisk]
      simp [nonSymmMarket, Fin.sum_univ_two, show W 0 0 ω = 0 from hW0, add_comm]
    rw [integral_congr_ae hae, integral_add (integrable_const _) (hmean 0).1, (hmean 0).2, add_zero,
      integral_const, probReal_univ, one_smul]
  exact ⟨hpw, hfeedback, hint_untrans, hint_opt⟩

end NonSymmetricVolCounterexample
attribute [nolint defsWithUnderscore]
  shiftedLogUtility zeroRiskPremiumMarket flatSegmentVal flatSegmentUtility posRateMarket
  negRateMarket nonSymmMarket paperUntransposedPortfolio untransposedWealth untransposedPortfolio
end Papers.arxiv_2604_14924
