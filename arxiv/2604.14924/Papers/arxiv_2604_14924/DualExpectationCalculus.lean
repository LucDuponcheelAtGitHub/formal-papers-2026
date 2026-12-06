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

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2604_14924.EnvelopeConjugate
public import Papers.arxiv_2604_14924.SchwartzPricingKernel

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Dual Expectation Calculus and Distributional Derivative Identity

This module develops the tempered-growth, integrability, smoothness in `y`, and distributional
differentiation calculus for `dualExpectation` (`g(t, y)`), `expectedConcaveEnv`,
`expectedRealVal`, and `expectedUtilityConj`, together with the definitions of `discountedDom`,
`dualDom`, `jointDiscountedDom`, `dualMultiplier` (`Y(t, x)`), and `dualMultiplierRange`, from
`main.tex` (Sections 3, 5.1, and Lemma 5.1).

## Main declarations

* `dualExpectation`, `expectedConcaveEnv`, `expectedRealVal`, `expectedUtilityConj`,
  `discountedDom`, `dualDom`, `jointDiscountedDom`, `dualMultiplier`, `dualMultiplierRange`,
  `isOpen_discountedDom`, `isOpen_dualDom`, `isOpen_jointDiscountedDom`,
  `dualDom_subset_discountedDom`.
* `hasHalfLineTemperedGrowth_conjPoint`, `hasHalfLineTemperedGrowth_concaveEnv_conjPoint`,
  `hasHalfLineTemperedGrowth_realVal_conjPoint`, `hasHalfLineTemperedGrowth_utilityConjReal`,
  `HasHalfLineTemperedGrowth.integrableOn_mul_scale`.
* `integrable_pricingRatio_mul_conjPoint`, `memLp_two_pricingRatio_mul_conjPoint`,
  `integrable_concaveEnvReal_conjPoint_pricingRatio`,
  `integrable_realVal_conjPoint_pricingRatio`, `integrable_utilityConjReal_pricingRatio`,
  `integral_pricingRatio_mul_conjPoint_eq_dualExpectation`,
  `integral_concaveEnvReal_conjPoint_eq_expectedConcaveEnv`,
  `integral_realVal_conjPoint_eq_expectedRealVal`,
  `integral_utilityConjReal_eq_expectedUtilityConj`, `expectedRealVal_eq_expectedConcaveEnv`,
  `expectedUtilityConj_eq_expectedConcaveEnv_sub`,
  `expectedConcaveEnv_eq_expectedUtilityConj_add`.
* `integral_pricingRatioPDF_eq_one`, `integral_weightedPricingRatioPDF`,
  `hasDerivAt_dualExpectation`, `contDiffOn_dualExpectation`,
  `hasDerivAt_expectedConcaveEnv`, `contDiffOn_expectedConcaveEnv`,
  `contDiffOn_expectedUtilityConj`, `hasDerivAt_expectedUtilityConj`,
  `hasDerivAt_expectedConcaveEnv_eq_mul_deriv_dualExpectation`.

## Source correspondence

* Section 3 (Eq. (3.5), Eq. (3.6)): `dualMultiplier`,
  `discountedDom`, `dualDom`, `jointDiscountedDom`, `dualMultiplierRange`.
* Section 5.1: tempered growth, integrability,
  `L²` membership, and `C^∞` regularity in `y` of `g(t, y)`, `E[U^{**}(I(y Z_{t,T}))]`, and
  `E[V(y Z_{t,T})]`.
* Lemma 5.1: Legendre-conjugate derivative
  `hasDerivAt_expectedUtilityConj` and distributional derivative identity
  `hasDerivAt_expectedConcaveEnv_eq_mul_deriv_dualExpectation`.

## Formalization notes

See `Papers/arxiv_2604_14924/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal SchwartzMap

/-! ### 1. Core Definitions -/

section CoreDefs

variable {d : ℕ}

/-- The dual budget expectation `g(t, y) = ∫_0^∞ I(y z) z f_{Z_{t,T}}(z) dz`. -/
def dualExpectation (M : BlackScholesMarket d) (U : ℝ → EReal) (t y : ℝ) : ℝ :=
  ∫ z in Set.Ioi 0, conjPoint U (y * z) * weightedPricingRatioPDF M t z

theorem dualExpectation_def (M : BlackScholesMarket d) (U : ℝ → EReal) (t y : ℝ) :
    dualExpectation M U t y =
      ∫ z in Set.Ioi 0, conjPoint U (y * z) * weightedPricingRatioPDF M t z := by rfl

/-- The expected concave-envelope payoff `∫_0^∞ U^{**}(I(y z)) f_{Z_{t,T}}(z) dz`. -/
def expectedConcaveEnv (M : BlackScholesMarket d) (U : ℝ → EReal) (t y : ℝ) : ℝ :=
  ∫ z in Set.Ioi 0, concaveEnvReal U (conjPoint U (y * z)) * pricingRatioPDF M t z

theorem expectedConcaveEnv_def (M : BlackScholesMarket d) (U : ℝ → EReal) (t y : ℝ) :
    expectedConcaveEnv M U t y =
      ∫ z in Set.Ioi 0, concaveEnvReal U (conjPoint U (y * z)) * pricingRatioPDF M t z := by rfl

/-- The expected primal utility payoff `∫_0^∞ U(I(y z)) f_{Z_{t,T}}(z) dz`. -/
def expectedRealVal (M : BlackScholesMarket d) (U : ℝ → EReal) (t y : ℝ) : ℝ :=
  ∫ z in Set.Ioi 0, realVal U (conjPoint U (y * z)) * pricingRatioPDF M t z

theorem expectedRealVal_def (M : BlackScholesMarket d) (U : ℝ → EReal) (t y : ℝ) :
    expectedRealVal M U t y =
      ∫ z in Set.Ioi 0, realVal U (conjPoint U (y * z)) * pricingRatioPDF M t z := by rfl

/-- The expected dual conjugate value `∫_0^∞ V(y z) f_{Z_{t,T}}(z) dz`. -/
def expectedUtilityConj (M : BlackScholesMarket d) (U : ℝ → EReal) (t y : ℝ) : ℝ :=
  ∫ z in Set.Ioi 0, utilityConjReal U (y * z) * pricingRatioPDF M t z

theorem expectedUtilityConj_def (M : BlackScholesMarket d) (U : ℝ → EReal) (t y : ℝ) :
    expectedUtilityConj M U t y =
      ∫ z in Set.Ioi 0, utilityConjReal U (y * z) * pricingRatioPDF M t z := by rfl

/-- The time-dependent range `(L e^{-r(T - t)}, ∞)` of `y ↦ g(t, y)` on `(0, ∞)`. -/
def discountedDom (L : ℝ) (M : BlackScholesMarket d) (t : ℝ) : Set ℝ :=
  Set.Ioi (L * Real.exp (-M.rate * (M.horizon - t)))

theorem discountedDom_def (L : ℝ) (M : BlackScholesMarket d) (t : ℝ) :
    discountedDom L M t = Set.Ioi (L * Real.exp (-M.rate * (M.horizon - t))) := by rfl

@[simp, grind =]
theorem mem_discountedDom_iff (L : ℝ) (M : BlackScholesMarket d) (t x : ℝ) :
    x ∈ discountedDom L M t ↔ L * Real.exp (-M.rate * (M.horizon - t)) < x := by rfl

/-- The global wealth domain `D_U = (max(L e^{-r T}, L), ∞)`. -/
def dualDom (L : ℝ) (M : BlackScholesMarket d) : Set ℝ :=
  Set.Ioi (max (L * Real.exp (-M.rate * M.horizon)) L)

theorem dualDom_def (L : ℝ) (M : BlackScholesMarket d) :
    dualDom L M = Set.Ioi (max (L * Real.exp (-M.rate * M.horizon)) L) := by rfl

@[simp, grind =]
theorem mem_dualDom_iff (L : ℝ) (M : BlackScholesMarket d) (x : ℝ) :
    x ∈ dualDom L M ↔ max (L * Real.exp (-M.rate * M.horizon)) L < x := by rfl

/-- The open joint time-wealth domain `{(t, x) | t < M.horizon ∧ x ∈ discountedDom L M t}`. -/
def jointDiscountedDom (L : ℝ) (M : BlackScholesMarket d) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 < M.horizon ∧ p.2 ∈ discountedDom L M p.1}

theorem jointDiscountedDom_def (L : ℝ) (M : BlackScholesMarket d) :
    jointDiscountedDom L M = {p : ℝ × ℝ | p.1 < M.horizon ∧ p.2 ∈ discountedDom L M p.1} := by rfl

@[simp, grind =]
theorem mem_jointDiscountedDom_iff (L : ℝ) (M : BlackScholesMarket d) (p : ℝ × ℝ) :
    p ∈ jointDiscountedDom L M ↔
      p.1 < M.horizon ∧ L * Real.exp (-M.rate * (M.horizon - p.1)) < p.2 := by rfl

/-- The dynamic Lagrange multiplier `Y(t, x) = inf {y > 0 | g(t, y) ≤ x}`. -/
def dualMultiplier (M : BlackScholesMarket d) (U : ℝ → EReal) (t x : ℝ) : ℝ :=
  sInf {y : ℝ | 0 < y ∧ dualExpectation M U t y ≤ x}

theorem dualMultiplier_def (M : BlackScholesMarket d) (U : ℝ → EReal) (t x : ℝ) :
    dualMultiplier M U t x = sInf {y : ℝ | 0 < y ∧ dualExpectation M U t y ≤ x} := by rfl

/-- The image domain `D_I = Y(0, ·) '' D_U` of initial dual multipliers. -/
def dualMultiplierRange (M : BlackScholesMarket d) (U : ℝ → EReal) (L : ℝ) : Set ℝ :=
  dualMultiplier M U 0 '' dualDom L M

theorem dualMultiplierRange_def (M : BlackScholesMarket d) (U : ℝ → EReal) (L : ℝ) :
    dualMultiplierRange M U L = dualMultiplier M U 0 '' dualDom L M := by rfl

@[simp, grind =]
theorem mem_dualMultiplierRange_iff (M : BlackScholesMarket d) (U : ℝ → EReal) (L y : ℝ) :
    y ∈ dualMultiplierRange M U L ↔ ∃ x ∈ dualDom L M, dualMultiplier M U 0 x = y := by rfl

theorem isOpen_discountedDom (L : ℝ) (M : BlackScholesMarket d) (t : ℝ) :
    IsOpen (discountedDom L M t) := by
  rw [discountedDom_def _ M]; exact isOpen_Ioi

theorem isOpen_dualDom (L : ℝ) (M : BlackScholesMarket d) : IsOpen (dualDom L M) := by
  rw [dualDom_def _ M]; exact isOpen_Ioi

theorem isOpen_jointDiscountedDom (L : ℝ) (M : BlackScholesMarket d) :
    IsOpen (jointDiscountedDom L M) := by
  have h1 : IsOpen {p : ℝ × ℝ | p.1 < M.horizon} := isOpen_lt continuous_fst continuous_const
  have h2 : IsOpen {p : ℝ × ℝ | L * Real.exp (-M.rate * (M.horizon - p.1)) < p.2} :=
    isOpen_lt
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_fst))))
      continuous_snd
  simpa only [jointDiscountedDom_def, mem_discountedDom_iff, Set.ofPred_and] using h1.inter h2

theorem discountedDom_left_le_dualDom_left (L : ℝ) (M : BlackScholesMarket d) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ M.horizon) :
    L * Real.exp (-M.rate * (M.horizon - t)) ≤ max (L * Real.exp (-M.rate * M.horizon)) L := by
  have hTt0 : 0 ≤ M.horizon - t := sub_nonneg.mpr htT
  have hTtT : M.horizon - t ≤ M.horizon := sub_le_self _ ht0
  rcases le_total 0 L with hL | hL <;> rcases le_total 0 M.rate with hr | hr
  · have hexp : Real.exp (-M.rate * (M.horizon - t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    exact le_trans (mul_le_of_le_one_right hL hexp) (le_max_right _ _)
  · have hexp : Real.exp (-M.rate * (M.horizon - t)) ≤ Real.exp (-M.rate * M.horizon) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans (mul_le_mul_of_nonneg_left hexp hL) (le_max_left _ _)
  · have hexp : Real.exp (-M.rate * M.horizon) ≤ Real.exp (-M.rate * (M.horizon - t)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans (mul_le_mul_of_nonpos_left hexp hL) (le_max_left _ _)
  · have hexp : 1 ≤ Real.exp (-M.rate * (M.horizon - t)) :=
      Real.one_le_exp (by nlinarith)
    have hmul : L * Real.exp (-M.rate * (M.horizon - t)) ≤ L := by nlinarith
    exact le_trans hmul (le_max_right _ _)

theorem dualDom_subset_discountedDom (L : ℝ) (M : BlackScholesMarket d) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ M.horizon) :
    dualDom L M ⊆ discountedDom L M t := fun _ hx ↦
  lt_of_le_of_lt (discountedDom_left_le_dualDom_left L M ht0 htT) hx

end CoreDefs

/-! ### 2. Tempered Growth, Integrability, `MemLp 2`, and Expectation Identities -/

section TemperedAndIntegrability

private lemma measurable_on_Ioi_of_antitoneOn {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0)) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Set.EqOn f g (Set.Ioi 0) := by
  let hsub : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ f x.1
  have hanti : Antitone hsub := fun x y hxy ↦ hf x.2 y.2 hxy
  let g : ℝ → ℝ := fun z ↦ if hz : z ∈ Set.Ioi (0 : ℝ) then hsub ⟨z, hz⟩ else 0
  refine ⟨g, Measurable.dite hanti.measurable measurable_const measurableSet_Ioi,
    fun z (hz : 0 < z) ↦ ?_⟩
  simp only [g, Set.mem_Ioi, hz, ↓reduceDIte, hsub]

private lemma aestronglyMeasurable_of_antitoneOn_Ioi {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Ioi 0)) :
    AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
  obtain ⟨g, hgm, hgeq⟩ := measurable_on_Ioi_of_antitoneOn hf
  exact hgm.aestronglyMeasurable.congr
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ (hgeq hz).symm))

private lemma locallyIntegrableOn_of_antitoneOn_Ioi {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Ioi 0)) :
    LocallyIntegrableOn f (Set.Ioi 0) volume := by
  intro x (hx : 0 < x)
  have hsub : Set.Icc (x / 2) (x + 1) ⊆ Set.Ioi 0 := fun z hz ↦ lt_of_lt_of_le (half_pos hx) hz.1
  refine ⟨Set.Icc (x / 2) (x + 1),
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  refine IntegrableOn.of_bound measure_Icc_lt_top
    ((aestronglyMeasurable_of_antitoneOn_Ioi hf).mono_measure (Measure.restrict_mono hsub le_rfl))
    (max (|f (x / 2)|) (|f (x + 1)|)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  have h1 : f (x + 1) ≤ f z := hf (hsub hz) (show (0 : ℝ) < x + 1 by positivity) hz.2
  have h2 : f z ≤ f (x / 2) := hf (half_pos hx) (hsub hz) hz.1
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (f (x + 1)), le_max_right (|f (x / 2)|) (|f (x + 1)|)],
    by linarith [le_abs_self (f (x / 2)), le_max_left (|f (x / 2)|) (|f (x + 1)|)]⟩

private lemma hasHalfLineTemperedGrowth_congr_Ioi {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Ioi 0)) (hf : HasHalfLineTemperedGrowth f) :
    HasHalfLineTemperedGrowth g := by
  rw [hasHalfLineTemperedGrowth_def] at hf ⊢
  rcases hf with ⟨hloc, α₀, hα₀, ht0, htinf⟩
  have hae : f =ᵐ[volume.restrict (Set.Ioi 0)] g :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hfg)
  refine ⟨hloc.congr hae, α₀, hα₀, ?_, ?_⟩
  · exact ht0.congr' (Eventually.mono self_mem_nhdsWithin fun z hz ↦ by rw [hfg hz])
  · exact htinf.congr' (Eventually.mono (eventually_gt_atTop 0) fun z hz ↦ by rw [hfg hz])

private lemma hasHalfLineTemperedGrowth_of_poly_bound {H : ℝ → ℝ}
    (hloc : LocallyIntegrableOn H (Set.Ioi 0) volume)
    (hbd : ∃ K : ℝ, 0 ≤ K ∧ ∃ M : ℕ, ∀ y : ℝ, 0 < y →
      |H y| ≤ K * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ)))) :
    HasHalfLineTemperedGrowth H := by
  rw [hasHalfLineTemperedGrowth_def]
  obtain ⟨K, hK, M, hH⟩ := hbd
  refine ⟨hloc, M + 1, Nat.succ_pos M, ?_, ?_⟩
  · have hlim : Tendsto (fun z : ℝ ↦ K * (z ^ (M + 1) + z ^ (2 * M + 1) + z))
        (𝓝[>] 0) (𝓝 0) := by
      have hp (k : ℕ) (hk : 0 < k) : Tendsto (fun z : ℝ ↦ z ^ k) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_pow k).tendsto' 0 0 (zero_pow hk.ne')).mono_left nhdsWithin_le_nhds
      simpa using (((hp _ (Nat.succ_pos M)).add (hp _ (by omega))).add
        continuous_id.continuousWithinAt.tendsto).const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    rw [abs_mul, abs_of_pos (pow_pos hz _)]
    have h1 : z ^ (M + 1) * z ^ (M : ℤ) = z ^ (2 * M + 1) := by
      rw [← zpow_natCast, ← zpow_add₀ hz.ne', ← zpow_natCast]; congr 1; omega
    have h2 : z ^ (M + 1) * z ^ (-(M : ℤ)) = z := by
      rw [← zpow_natCast, ← zpow_add₀ hz.ne', show ((M + 1 : ℕ) : ℤ) + -(M : ℤ) = 1 by omega,
        zpow_one]
    calc z ^ (M + 1) * |H z|
        ≤ z ^ (M + 1) * (K * (1 + z ^ (M : ℤ) + z ^ (-(M : ℤ)))) :=
            mul_le_mul_of_nonneg_left (hH z hz) (pow_nonneg hz.le _)
      _ = K * (z ^ (M + 1) + z ^ (2 * M + 1) + z) := by
            linear_combination K * h1 + K * h2
  · have hlim : Tendsto (fun z : ℝ ↦ K * ((z ^ (M + 1))⁻¹ + z⁻¹ + (z ^ (2 * M + 1))⁻¹))
        atTop (𝓝 0) := by
      have hi (k : ℕ) (hk : k ≠ 0) : Tendsto (fun z : ℝ ↦ (z ^ k)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)
      simpa using (((hi _ (Nat.succ_ne_zero M)).add tendsto_inv_atTop_zero).add
        (hi _ (by omega))).const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z (hz : 0 < z)
    rw [abs_mul, abs_of_pos (zpow_pos hz _)]
    have h0 : z ^ (-((M + 1 : ℕ) : ℤ)) = (z ^ (M + 1))⁻¹ := by rw [zpow_neg, zpow_natCast]
    have h1 : z ^ (-((M + 1 : ℕ) : ℤ)) * z ^ (M : ℤ) = z⁻¹ := by
      rw [← zpow_add₀ hz.ne', show -((M + 1 : ℕ) : ℤ) + (M : ℤ) = -1 by omega, zpow_neg_one]
    have h2 : z ^ (-((M + 1 : ℕ) : ℤ)) * z ^ (-(M : ℤ)) = (z ^ (2 * M + 1))⁻¹ := by
      rw [← zpow_add₀ hz.ne', show -((M + 1 : ℕ) : ℤ) + -(M : ℤ) = -((2 * M + 1 : ℕ) : ℤ) by
        omega, zpow_neg, zpow_natCast]
    calc z ^ (-((M + 1 : ℕ) : ℤ)) * |H z|
        ≤ z ^ (-((M + 1 : ℕ) : ℤ)) * (K * (1 + z ^ (M : ℤ) + z ^ (-(M : ℤ)))) :=
            mul_le_mul_of_nonneg_left (hH z hz) (zpow_nonneg hz.le _)
      _ = K * ((z ^ (M + 1))⁻¹ + z⁻¹ + (z ^ (2 * M + 1))⁻¹) := by
            linear_combination K * h0 + K * h1 + K * h2

private lemma abs_conjPoint_poly_bound {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, 0 < M ∧ ∀ y : ℝ, 0 < y →
      |conjPoint U y| ≤ (|L| + C) + C * y ^ (-(M : ℤ)) := by
  rw [hasPolynomialDualGrowth_def] at hPoly
  obtain ⟨δ, C₀, M, hδ, hC₀, hM, hbI, _⟩ := hPoly
  obtain ⟨C, hC, hbdd⟩ := global_conjPoint_poly_bound hU hInada hδ hC₀ hM hbI
  refine ⟨C, hC, M, hM, fun y hy ↦ ?_⟩
  have h1 := (hbdd y hy).1
  have h2 := (hbdd y hy).2
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have := neg_abs_le L
    have hpos : 0 ≤ C + C * y ^ (-(M : ℤ)) := by positivity
    linarith
  · have : 0 ≤ |L| := abs_nonneg L
    linarith

private lemma antitoneOn_concaveEnv_conjPoint {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) :
    AntitoneOn (fun y : ℝ ↦ concaveEnvReal U (conjPoint U y)) (Set.Ioi 0) :=
  fun _ hy₁ _ hy₂ hle ↦
    monotoneOn_concaveEnvReal hU (conjPoint_mem_effDom hU hInada hy₂)
      (conjPoint_mem_effDom hU hInada hy₁) (antitoneOn_conjPoint hU hInada hy₁ hy₂ hle)

theorem hasHalfLineTemperedGrowth_conjPoint {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) :
    HasHalfLineTemperedGrowth (conjPoint U) := by
  obtain ⟨C, hC, M, _, hbdd⟩ := abs_conjPoint_poly_bound hU hInada hPoly
  refine hasHalfLineTemperedGrowth_of_poly_bound
    (locallyIntegrableOn_of_antitoneOn_Ioi (antitoneOn_conjPoint hU hInada))
    ⟨|L| + C, by positivity, M, fun y hy ↦ ?_⟩
  have h1 := hbdd y hy
  have h2 : (|L| + C) + C * y ^ (-(M : ℤ)) ≤ (|L| + C) * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) := by
    have hp1 : 0 ≤ |L| * y ^ (-(M : ℤ)) := by positivity
    have hp2 : 0 ≤ (|L| + C) * y ^ (M : ℤ) := by positivity
    nlinarith
  exact h1.trans h2

theorem hasHalfLineTemperedGrowth_concaveEnv_conjPoint {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) :
    HasHalfLineTemperedGrowth (fun y : ℝ ↦ concaveEnvReal U (conjPoint U y)) := by
  obtain ⟨K, hK, M, _, hbdd⟩ := global_concaveEnv_conjPoint_poly_bound hU hInada hPoly
  exact hasHalfLineTemperedGrowth_of_poly_bound
    (locallyIntegrableOn_of_antitoneOn_Ioi (antitoneOn_concaveEnv_conjPoint hU hInada))
    ⟨K, hK.le, M, hbdd⟩

theorem hasHalfLineTemperedGrowth_realVal_conjPoint {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) :
    HasHalfLineTemperedGrowth (fun y : ℝ ↦ realVal U (conjPoint U y)) :=
  hasHalfLineTemperedGrowth_congr_Ioi (fun _ hy ↦ concaveEnvReal_conjPoint_eq hU hInada hy)
    (hasHalfLineTemperedGrowth_concaveEnv_conjPoint hU hInada hPoly)

theorem hasHalfLineTemperedGrowth_utilityConjReal {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) :
    HasHalfLineTemperedGrowth (utilityConjReal U) := by
  obtain ⟨K, hK, N, _, hbdd⟩ := global_utilityConj_poly_bound hU hInada hPoly
  have hloc1 : LocallyIntegrableOn (fun y : ℝ ↦ concaveEnvReal U (conjPoint U y)) (Set.Ioi 0) :=
    ((hasHalfLineTemperedGrowth_def _).1
      (hasHalfLineTemperedGrowth_concaveEnv_conjPoint hU hInada hPoly)).1
  have hloc2 : LocallyIntegrableOn (fun y : ℝ ↦ y * conjPoint U y) (Set.Ioi 0) :=
    (locallyIntegrableOn_of_antitoneOn_Ioi (antitoneOn_conjPoint hU hInada)).continuousOn_mul
      continuous_id.continuousOn isOpen_Ioi.isLocallyClosed
  have hae : (fun y ↦ concaveEnvReal U (conjPoint U y) - y * conjPoint U y)
      =ᵐ[volume.restrict (Set.Ioi 0)] utilityConjReal U :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y (hy : 0 < y) ↦ by
      dsimp only
      rw [utilityConjReal_eq_realVal_conjPoint_sub hU hInada hy,
        concaveEnvReal_conjPoint_eq hU hInada hy])
  exact hasHalfLineTemperedGrowth_of_poly_bound ((hloc1.sub hloc2).congr hae) ⟨K, hK.le, N, hbdd⟩

theorem HasHalfLineTemperedGrowth.integrableOn_mul_scale {H : ℝ → ℝ}
    (hH : HasHalfLineTemperedGrowth H) (φ : schwartzHalfLine) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun z : ℝ ↦ H (y * z) * (φ : 𝓢(ℝ, ℝ)) z) (Set.Ioi 0) ∧
      ∫ z in Set.Ioi 0, H (y * z) * (φ : 𝓢(ℝ, ℝ)) z =
        y⁻¹ * ∫ u in Set.Ioi 0, H u * ((scaleHalfLine y hy φ : schwartzHalfLine) : 𝓢(ℝ, ℝ)) u := by
  have hint_sc := hH.integrableOn_mul (scaleHalfLine y hy φ)
  have hcov : ∫ z in Set.Ioi 0, H (y * z) * (φ : 𝓢(ℝ, ℝ)) z =
      y⁻¹ * ∫ u in Set.Ioi 0, H u * ((scaleHalfLine y hy φ : schwartzHalfLine) : 𝓢(ℝ, ℝ)) u := by
    have hc := integral_comp_mul_left_Ioi (fun u ↦ H u * (φ : 𝓢(ℝ, ℝ)) (u / y)) 0 hy
    simp only [mul_zero, smul_eq_mul, scaleHalfLine_apply_coe] at hc ⊢
    rw [← hc]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [mul_div_cancel_left₀ z hy.ne']
  have hint_orig : IntegrableOn (fun z : ℝ ↦ H (y * z) * (φ : 𝓢(ℝ, ℝ)) z) (Set.Ioi 0) := by
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun u ↦
      H u * ((scaleHalfLine y hy φ : schwartzHalfLine) : 𝓢(ℝ, ℝ)) u) 0 hy).2
      (by simpa [mul_zero] using hint_sc)
    refine hcomp.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    simp only [scaleHalfLine_apply_coe, mul_div_cancel_left₀ z hy.ne']
  exact ⟨hint_orig, hcov⟩

section ProbabilisticIntegrability

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}

private lemma pricingRatio_mul_pos {y : ℝ} (hy : 0 < y) (M : BlackScholesMarket d)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t T : ℝ≥0) (ω : Ω) :
    0 < y * pricingRatio M W t T ω :=
  mul_pos hy (pricingRatio_pos M W t T ω)

private lemma aemeasurable_comp_pricingRatio_of_antitoneOn (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t T : ℝ≥0} (htT : t ≤ T)
    {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0)) {y : ℝ} (hy : 0 < y) :
    AEStronglyMeasurable (fun ω ↦ f (y * pricingRatio M W t T ω)) P := by
  obtain ⟨g, hgm, hgeq⟩ := measurable_on_Ioi_of_antitoneOn hf
  exact ((hgm.comp_aemeasurable
    ((aemeasurable_pricingRatio M hW htT).const_mul y)).aestronglyMeasurable).congr
    (Eventually.of_forall fun ω ↦ (hgeq (pricingRatio_mul_pos hy M W t T ω)).symm)

private lemma ae_pos_map_pricingRatio (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t T : ℝ≥0} (htT : t ≤ T) :
    ∀ᵐ z ∂Measure.map (pricingRatio M W t T) P, 0 < z := by
  rw [ae_iff]
  change (Measure.map (pricingRatio M W t T) P) (Set.Ioi 0)ᶜ = 0
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_pricingRatio M hW htT)
    (measurableSet_Ioi (a := (0 : ℝ))).compl, Set.compl_Ioi]
  have hpre : pricingRatio M W t T ⁻¹' Set.Iic 0 = ∅ := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact pricingRatio_pos M W t T ω
  rw [hpre, measure_empty]

private lemma aestronglyMeasurable_map_of_antitoneOn (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t T : ℝ≥0} (htT : t ≤ T)
    {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0)) {y : ℝ} (hy : 0 < y) :
    AEStronglyMeasurable (fun z : ℝ ↦ f (y * z)) (Measure.map (pricingRatio M W t T) P) := by
  obtain ⟨g, hgm, hgeq⟩ := measurable_on_Ioi_of_antitoneOn hf
  exact ((hgm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).congr
    ((ae_pos_map_pricingRatio M hW htT).mono fun z hz ↦ (hgeq (mul_pos hy hz)).symm)

theorem integrable_pricingRatio_mul_conjPoint {U : ℝ → EReal} {L : ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t T : ℝ≥0} (htT : t ≤ T) {y : ℝ} (hy : 0 < y) :
    Integrable (fun ω ↦ pricingRatio M W t T ω * conjPoint U (y * pricingRatio M W t T ω)) P := by
  obtain ⟨C, _, K, _, hbdd⟩ := abs_conjPoint_poly_bound hU hInada hPoly
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ pricingRatio M W t T ω * conjPoint U (y * pricingRatio M W t T ω)) P :=
    (aemeasurable_pricingRatio M hW htT).aestronglyMeasurable.mul
      (aemeasurable_comp_pricingRatio_of_antitoneOn M hW htT (antitoneOn_conjPoint hU hInada) hy)
  refine (((integrable_rpow_pricingRatio M hW htT 1).const_mul (|L| + C)).add
    ((integrable_rpow_pricingRatio M hW htT (1 - (K : ℝ))).const_mul (C * y ^ (-(K : ℤ))))).mono'
    hmeas (Eventually.of_forall fun ω ↦ ?_)
  set z := pricingRatio M W t T ω
  have hz : 0 < z := pricingRatio_pos M W t T ω
  have hzpow : z * (y * z) ^ (-(K : ℤ)) = y ^ (-(K : ℤ)) * z ^ (1 - (K : ℝ)) := by
    rw [mul_zpow, mul_left_comm]
    congr 1
    rw [← Real.rpow_intCast z (-(K : ℤ)), Int.cast_neg, Int.cast_natCast]
    nth_rw 1 [← Real.rpow_one z]
    rw [← Real.rpow_add hz, sub_eq_add_neg]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hz]
  calc z * |conjPoint U (y * z)|
      ≤ z * ((|L| + C) + C * (y * z) ^ (-(K : ℤ))) :=
          mul_le_mul_of_nonneg_left (hbdd (y * z) (mul_pos hy hz)) hz.le
    _ = (|L| + C) * z ^ (1 : ℝ) + C * y ^ (-(K : ℤ)) * z ^ (1 - (K : ℝ)) := by
          rw [Real.rpow_one]; linear_combination C * hzpow

theorem memLp_two_pricingRatio_mul_conjPoint {U : ℝ → EReal} {L : ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t T : ℝ≥0} (htT : t ≤ T) {y : ℝ} (hy : 0 < y) :
    MemLp (fun ω ↦ pricingRatio M W t T ω * conjPoint U (y * pricingRatio M W t T ω)) 2 P := by
  obtain ⟨C, _, K, _, hbdd⟩ := abs_conjPoint_poly_bound hU hInada hPoly
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ pricingRatio M W t T ω * conjPoint U (y * pricingRatio M W t T ω)) P :=
    (aemeasurable_pricingRatio M hW htT).aestronglyMeasurable.mul
      (aemeasurable_comp_pricingRatio_of_antitoneOn M hW htT (antitoneOn_conjPoint hU hInada) hy)
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  refine (((integrable_rpow_pricingRatio M hW htT 2).const_mul (2 * (|L| + C) ^ 2)).add
    ((integrable_rpow_pricingRatio M hW htT (2 - 2 * (K : ℝ))).const_mul
      (2 * (C * y ^ (-(K : ℤ))) ^ 2))).mono' (hmeas.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  set z := pricingRatio M W t T ω
  have hz : 0 < z := pricingRatio_pos M W t T ω
  have hsq : (z * conjPoint U (y * z)) ^ 2 ≤
      (z * ((|L| + C) + C * (y * z) ^ (-(K : ℤ)))) ^ 2 := by
    rw [← sq_abs (z * conjPoint U (y * z)), abs_mul, abs_of_pos hz]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hbdd (y * z) (mul_pos hy hz)) hz.le) 2
  have h2sq : (z * ((|L| + C) + C * (y * z) ^ (-(K : ℤ)))) ^ 2 ≤
      2 * (z * (|L| + C)) ^ 2 + 2 * (z * (C * (y * z) ^ (-(K : ℤ)))) ^ 2 := by
    nlinarith [sq_nonneg (z * (|L| + C) - z * (C * (y * z) ^ (-(K : ℤ))))]
  have hzpow2 : (z * (C * (y * z) ^ (-(K : ℤ)))) ^ 2 =
      (C * y ^ (-(K : ℤ))) ^ 2 * z ^ (2 - 2 * (K : ℝ)) := by
    have hzK : z ^ (2 - 2 * (K : ℝ)) = z ^ 2 * (z ^ (-(K : ℤ))) ^ 2 := by
      rw [← Real.rpow_intCast z (-(K : ℤ)), Int.cast_neg, Int.cast_natCast,
        ← Real.rpow_natCast z 2, ← Real.rpow_natCast (z ^ (-(K : ℝ))) 2,
        ← Real.rpow_mul hz.le, ← Real.rpow_add hz]
      congr 1; simp; ring
    rw [mul_zpow, hzK]; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc (z * conjPoint U (y * z)) ^ 2
      ≤ 2 * (z * (|L| + C)) ^ 2 + 2 * (z * (C * (y * z) ^ (-(K : ℤ)))) ^ 2 := hsq.trans h2sq
    _ = 2 * (|L| + C) ^ 2 * z ^ (2 : ℝ) +
          2 * (C * y ^ (-(K : ℤ))) ^ 2 * z ^ (2 - 2 * (K : ℝ)) := by
        rw [Real.rpow_two z, hzpow2]; ring

theorem integrable_concaveEnvReal_conjPoint_pricingRatio {U : ℝ → EReal} {L : ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t T : ℝ≥0} (htT : t ≤ T) {y : ℝ} (hy : 0 < y) :
    Integrable (fun ω ↦ concaveEnvReal U (conjPoint U (y * pricingRatio M W t T ω))) P := by
  obtain ⟨K, _, N, _, hbdd⟩ := global_concaveEnv_conjPoint_poly_bound hU hInada hPoly
  have hmeas := aemeasurable_comp_pricingRatio_of_antitoneOn M hW htT
    (antitoneOn_concaveEnv_conjPoint hU hInada) hy
  have := hW.isProbabilityMeasure
  refine (((integrable_const K).add
    ((integrable_rpow_pricingRatio M hW htT (N : ℝ)).const_mul (K * y ^ (N : ℤ)))).add
    ((integrable_rpow_pricingRatio M hW htT (-(N : ℝ))).const_mul (K * y ^ (-(N : ℤ))))).mono'
    hmeas (Eventually.of_forall fun ω ↦ ?_)
  set z := pricingRatio M W t T ω
  have hz : 0 < z := pricingRatio_pos M W t T ω
  rw [Real.norm_eq_abs]
  have heq : K * (1 + (y * z) ^ (N : ℤ) + (y * z) ^ (-(N : ℤ))) =
      K + K * y ^ (N : ℤ) * z ^ (N : ℝ) + K * y ^ (-(N : ℤ)) * z ^ (-(N : ℝ)) := by
    rw [mul_zpow, mul_zpow, ← Real.rpow_intCast z (N : ℤ), ← Real.rpow_intCast z (-(N : ℤ))]
    simp; ring
  exact (hbdd (y * z) (mul_pos hy hz)).trans_eq heq

theorem integrable_realVal_conjPoint_pricingRatio {U : ℝ → EReal} {L : ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t T : ℝ≥0} (htT : t ≤ T) {y : ℝ} (hy : 0 < y) :
    Integrable (fun ω ↦ realVal U (conjPoint U (y * pricingRatio M W t T ω))) P :=
  (integrable_concaveEnvReal_conjPoint_pricingRatio M hW hU hInada hPoly htT hy).congr
    (Eventually.of_forall fun ω ↦
      concaveEnvReal_conjPoint_eq hU hInada (pricingRatio_mul_pos hy M W t T ω))

theorem integrable_utilityConjReal_pricingRatio {U : ℝ → EReal} {L : ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t T : ℝ≥0} (htT : t ≤ T) {y : ℝ} (hy : 0 < y) :
    Integrable (fun ω ↦ utilityConjReal U (y * pricingRatio M W t T ω)) P := by
  have h1 := integrable_concaveEnvReal_conjPoint_pricingRatio M hW hU hInada hPoly htT hy
  have h2 := (integrable_pricingRatio_mul_conjPoint M hW hU hInada hPoly htT hy).const_mul y
  refine (h1.sub h2).congr (Eventually.of_forall fun ω ↦ ?_)
  have hyz : 0 < y * pricingRatio M W t T ω := pricingRatio_mul_pos hy M W t T ω
  simp only [Pi.sub_apply]
  rw [utilityConjReal_eq_realVal_conjPoint_sub hU hInada hyz,
    concaveEnvReal_conjPoint_eq hU hInada hyz]
  ring

theorem integral_pricingRatio_mul_conjPoint_eq_dualExpectation {U : ℝ → EReal} {L : ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hθ : M.marketPriceOfRisk ≠ 0) (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {t T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (ht : t < T)
    {y : ℝ} (hy : 0 < y) :
    ∫ ω, pricingRatio M W t T ω * conjPoint U (y * pricingRatio M W t T ω) ∂P =
      dualExpectation M U (t : ℝ) y := by
  have hm : AEStronglyMeasurable (fun z : ℝ ↦ z * conjPoint U (y * z))
      (Measure.map (pricingRatio M W t T) P) :=
    continuous_id.aestronglyMeasurable.mul
      (aestronglyMeasurable_map_of_antitoneOn M hW ht.le (antitoneOn_conjPoint hU hInada) hy)
  rw [integral_comp_pricingRatio M hW hθ hT ht hm, dualExpectation_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    rw [weightedPricingRatioPDF_def]; ring

theorem integral_concaveEnvReal_conjPoint_eq_expectedConcaveEnv {U : ℝ → EReal} {L : ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hθ : M.marketPriceOfRisk ≠ 0) (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {t T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (ht : t < T)
    {y : ℝ} (hy : 0 < y) :
    ∫ ω, concaveEnvReal U (conjPoint U (y * pricingRatio M W t T ω)) ∂P =
      expectedConcaveEnv M U (t : ℝ) y :=
  integral_comp_pricingRatio M hW hθ hT ht
    (aestronglyMeasurable_map_of_antitoneOn M hW ht.le
      (antitoneOn_concaveEnv_conjPoint hU hInada) hy)

theorem integral_realVal_conjPoint_eq_expectedRealVal {U : ℝ → EReal} {L : ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hθ : M.marketPriceOfRisk ≠ 0) (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {t T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (ht : t < T)
    {y : ℝ} (hy : 0 < y) :
    ∫ ω, realVal U (conjPoint U (y * pricingRatio M W t T ω)) ∂P =
      expectedRealVal M U (t : ℝ) y := by
  have h1 := integral_concaveEnvReal_conjPoint_eq_expectedConcaveEnv M hW hθ hU hInada hT ht hy
  have hL : ∫ ω, realVal U (conjPoint U (y * pricingRatio M W t T ω)) ∂P =
      ∫ ω, concaveEnvReal U (conjPoint U (y * pricingRatio M W t T ω)) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      (concaveEnvReal_conjPoint_eq hU hInada (pricingRatio_mul_pos hy M W t T ω)).symm)
  have hR : expectedRealVal M U (t : ℝ) y = expectedConcaveEnv M U (t : ℝ) y := by
    rw [expectedRealVal_def, expectedConcaveEnv_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ by
      rw [concaveEnvReal_conjPoint_eq hU hInada (mul_pos hy hz)]
  rw [hL, hR, h1]

theorem integral_utilityConjReal_eq_expectedUtilityConj {U : ℝ → EReal} {L : ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hθ : M.marketPriceOfRisk ≠ 0) (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {t T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (ht : t < T)
    {y : ℝ} (hy : 0 < y) :
    ∫ ω, utilityConjReal U (y * pricingRatio M W t T ω) ∂P =
      expectedUtilityConj M U (t : ℝ) y := by
  have hm1 := aestronglyMeasurable_map_of_antitoneOn M hW ht.le
    (antitoneOn_concaveEnv_conjPoint hU hInada) hy
  have hm2 : AEStronglyMeasurable (fun z : ℝ ↦ y * (z * conjPoint U (y * z)))
      (Measure.map (pricingRatio M W t T) P) :=
    continuous_const.aestronglyMeasurable.mul (continuous_id.aestronglyMeasurable.mul
      (aestronglyMeasurable_map_of_antitoneOn M hW ht.le (antitoneOn_conjPoint hU hInada) hy))
  have hm : AEStronglyMeasurable (fun z : ℝ ↦ utilityConjReal U (y * z))
      (Measure.map (pricingRatio M W t T) P) := by
    refine (hm1.sub hm2).congr ((ae_pos_map_pricingRatio M hW ht.le).mono fun z hz ↦ ?_)
    have hyz := mul_pos hy hz
    simp only [Pi.sub_apply]
    rw [utilityConjReal_eq_realVal_conjPoint_sub hU hInada hyz,
      concaveEnvReal_conjPoint_eq hU hInada hyz]
    ring
  exact integral_comp_pricingRatio M hW hθ hT ht hm

end ProbabilisticIntegrability

section AlgebraicExpectationIdentities

variable {d : ℕ}

theorem expectedRealVal_eq_expectedConcaveEnv (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    expectedRealVal M U t y = expectedConcaveEnv M U t y := by
  rw [expectedRealVal_def M, expectedConcaveEnv_def M]
  exact setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ by
    rw [concaveEnvReal_conjPoint_eq hU hInada (mul_pos hy hz)]

theorem expectedUtilityConj_eq_expectedConcaveEnv_sub (M : BlackScholesMarket d)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) {y : ℝ} (hy : 0 < y) :
    expectedUtilityConj M U t y = expectedConcaveEnv M U t y - y * dualExpectation M U t y := by
  have hint_E :=
    (HasHalfLineTemperedGrowth.integrableOn_mul_scale
      (hasHalfLineTemperedGrowth_concaveEnv_conjPoint hU hInada hPoly)
      (pricingRatioSchwartz M hθ ht) hy).1
  have hint_g :=
    (HasHalfLineTemperedGrowth.integrableOn_mul_scale
      (hasHalfLineTemperedGrowth_conjPoint hU hInada hPoly)
      (weightedPricingRatioSchwartz M hθ ht) hy).1
  have hint_E' : IntegrableOn
      (fun z ↦ concaveEnvReal U (conjPoint U (y * z)) * pricingRatioPDF M t z) (Set.Ioi 0) :=
    hint_E.congr_fun (fun z _ ↦ by simp) measurableSet_Ioi
  have hint_g' : IntegrableOn
      (fun z ↦ y * (conjPoint U (y * z) * weightedPricingRatioPDF M t z)) (Set.Ioi 0) :=
    (hint_g.const_mul y).congr (ae_of_all _ fun z ↦ by simp)
  rw [expectedUtilityConj_def, expectedConcaveEnv_def, dualExpectation_def,
    ← integral_const_mul, ← integral_sub hint_E' hint_g']
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  have hyz : 0 < y * z := mul_pos hy hz
  rw [utilityConjReal_eq_realVal_conjPoint_sub hU hInada hyz,
    concaveEnvReal_conjPoint_eq hU hInada hyz, weightedPricingRatioPDF_def]
  ring

theorem expectedConcaveEnv_eq_expectedUtilityConj_add (M : BlackScholesMarket d)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) {y : ℝ} (hy : 0 < y) :
    expectedConcaveEnv M U t y = expectedUtilityConj M U t y + y * dualExpectation M U t y := by
  linarith [expectedUtilityConj_eq_expectedConcaveEnv_sub M hU hInada hPoly hθ ht hy]

end AlgebraicExpectationIdentities

end TemperedAndIntegrability

/-! ### 3. Differentiation of Dual Expectations and Lemma `lem:distributional derivative` -/

section DistributionalDerivative

variable {d : ℕ}

theorem integral_pricingRatioPDF_eq_one (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ} (ht : t < M.horizon) :
    ∫ z in Set.Ioi 0, pricingRatioPDF M t z = 1 := by
  set σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)
  have hσ : 0 < σ := mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr ht))
  set m : ℝ := -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hv_ne : v ≠ 0 := fun hv0 ↦ hσ.ne' (sq_eq_zero_iff.mp (hv_coe ▸ congrArg NNReal.toReal hv0))
  have hdens_eq : ∀ y : ℝ, pricingRatioPDF M t (Real.exp y) * Real.exp y =
      gaussianPDFReal m v y := fun y ↦ by
    have hrt2 : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
      rw [Real.sqrt_mul (mul_nonneg zero_le_two Real.pi_pos.le), Real.sqrt_sq hσ.le]
    have hdhat : dHat M t (Real.exp y) = -(y - m) / σ := by
      rw [dHat_def]
      simp only [Real.log_exp, m, σ]; field_simp [hσ.ne']; ring
    rw [pricingRatioPDF_def, stdNormalPDF_def]
    simp only [Real.exp_pos, ↓reduceIte, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hv_coe]
    have hmul_eq : Real.exp y * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t) =
        Real.exp y * σ := by simp only [σ]; ring
    rw [hmul_eq, hrt2, hdhat,
      show -((-(y - m) / σ) ^ 2) / 2 = -(y - m) ^ 2 / (2 * σ ^ 2) by field_simp [hσ.ne']]
    field_simp [hσ.ne', (Real.exp_pos y).ne']
  have h1 : ∫ y : ℝ, Real.exp y • pricingRatioPDF M t (Real.exp y) = 1 := by
    have heq : (fun y : ℝ ↦ Real.exp y • pricingRatioPDF M t (Real.exp y)) =
        gaussianPDFReal m v := funext fun y ↦ by rw [smul_eq_mul, mul_comm, hdens_eq y]
    rw [heq]
    have hg1 := ProbabilityTheory.gaussianReal_apply_eq_integral m hv_ne Set.univ
    rw [measure_univ, setIntegral_univ] at hg1
    have hnn : 0 ≤ ∫ x : ℝ, gaussianPDFReal m v x :=
      integral_nonneg fun x ↦ gaussianPDFReal_nonneg m v x
    have hof := congrArg ENNReal.toReal hg1.symm
    rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal hnn] at hof
  rwa [integral_comp_exp] at h1

theorem integral_weightedPricingRatioPDF (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ} (ht : t < M.horizon) :
    ∫ z in Set.Ioi 0, weightedPricingRatioPDF M t z = Real.exp (-M.rate * (M.horizon - t)) := by
  set σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)
  have hσ : 0 < σ := mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr ht))
  set m : ℝ := -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hdens_eq : ∀ y : ℝ, weightedPricingRatioPDF M t (Real.exp y) * Real.exp y =
      Real.exp (m + σ ^ 2 / 2) * gaussianPDFReal (m + σ ^ 2) v y := fun y ↦ by
    have hrt2 : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
      rw [Real.sqrt_mul (mul_nonneg zero_le_two Real.pi_pos.le), Real.sqrt_sq hσ.le]
    have hdhat : dHat M t (Real.exp y) = -(y - m) / σ := by
      rw [dHat_def]
      simp only [Real.log_exp, m, σ]; field_simp [hσ.ne']; ring
    rw [weightedPricingRatioPDF_def, pricingRatioPDF_def, stdNormalPDF_def]
    simp only [Real.exp_pos, ↓reduceIte, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hv_coe]
    have hmul_eq : Real.exp y * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t) =
        Real.exp y * σ := by simp only [σ]; ring
    rw [hmul_eq, hrt2, hdhat,
      show -((-(y - m) / σ) ^ 2) / 2 = -(y - m) ^ 2 / (2 * σ ^ 2) by field_simp [hσ.ne']]
    have hexp_mul : Real.exp (-(y - m) ^ 2 / (2 * σ ^ 2)) * Real.exp y =
        Real.exp (m + σ ^ 2 / 2) * Real.exp (-(y - (m + σ ^ 2)) ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [hσ.ne']; ring
    calc (Real.exp y * (1 / (Real.exp y * σ) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * σ ^ 2))))) * Real.exp y
        = σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-(y - m) ^ 2 / (2 * σ ^ 2)) * Real.exp y) := by
          field_simp [hσ.ne', (Real.exp_pos y).ne']
      _ = Real.exp (m + σ ^ 2 / 2) * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ *
            Real.exp (-(y - (m + σ ^ 2)) ^ 2 / (2 * σ ^ 2))) := by
          rw [hexp_mul, mul_inv]; ring
  have h1 : ∫ y : ℝ, Real.exp y • weightedPricingRatioPDF M t (Real.exp y) =
      Real.exp (-M.rate * (M.horizon - t)) := by
    have hv_ne : v ≠ 0 := fun hv0 ↦ hσ.ne' (sq_eq_zero_iff.mp (hv_coe ▸ congrArg NNReal.toReal hv0))
    have heq : (fun y : ℝ ↦ Real.exp y • weightedPricingRatioPDF M t (Real.exp y)) =
        fun y ↦ Real.exp (m + σ ^ 2 / 2) * gaussianPDFReal (m + σ ^ 2) v y :=
      funext fun y ↦ by rw [smul_eq_mul, mul_comm, hdens_eq y]
    have hg1 := ProbabilityTheory.gaussianReal_apply_eq_integral (m + σ ^ 2) hv_ne Set.univ
    rw [measure_univ, setIntegral_univ] at hg1
    have hnn : 0 ≤ ∫ x : ℝ, gaussianPDFReal (m + σ ^ 2) v x :=
      integral_nonneg fun x ↦ gaussianPDFReal_nonneg _ v x
    have hof := congrArg ENNReal.toReal hg1.symm
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hnn] at hof
    rw [heq, integral_const_mul, hof, mul_one]
    congr 1
    simp only [m, σ, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht.le)]
    ring
  rwa [integral_comp_exp] at h1

theorem hasDerivAt_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (dualExpectation M U t)
      (-(1 / y ^ 2) * ∫ u in Set.Ioi 0, conjPoint U u *
        (weightedPricingRatioPDF M t (u / y) +
          (u / y) * deriv (weightedPricingRatioPDF M t) (u / y))) y := by
  have hd := hasDerivAt_integral_halfLine_mul_scale
    (hasHalfLineTemperedGrowth_conjPoint hU hInada hPoly)
    (weightedPricingRatioSchwartz M hθ ht) hy
  have hcongr : (fun w : ℝ ↦ ∫ z in Set.Ioi 0, conjPoint U (w * z) *
      ((weightedPricingRatioSchwartz M hθ ht : schwartzHalfLine) : 𝓢(ℝ, ℝ)) z) =ᶠ[𝓝 y]
      dualExpectation M U t :=
    Eventually.of_forall fun w ↦ by
      rw [dualExpectation_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        simp [weightedPricingRatioSchwartz_apply]
  refine (hd.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hsub : ((weightedPricingRatioSchwartz M hθ ht : schwartzHalfLine) : 𝓢(ℝ, ℝ)) =
      weightedPricingRatioPDF M t :=
    funext fun z ↦ weightedPricingRatioSchwartz_apply M hθ ht z
  rw [hsub]

theorem contDiffOn_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dualExpectation M U t) (Set.Ioi 0) := by
  refine (contDiffOn_integral_halfLine_mul_scale
    (hasHalfLineTemperedGrowth_conjPoint hU hInada hPoly)
    (weightedPricingRatioSchwartz M hθ ht)).congr fun w _ ↦ ?_
  rw [dualExpectation_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    simp [weightedPricingRatioSchwartz_apply]

theorem hasDerivAt_expectedConcaveEnv (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (expectedConcaveEnv M U t)
      (-(1 / y ^ 2) * ∫ u in Set.Ioi 0, concaveEnvReal U (conjPoint U u) *
        (pricingRatioPDF M t (u / y) + (u / y) * deriv (pricingRatioPDF M t) (u / y))) y := by
  have hd := hasDerivAt_integral_halfLine_mul_scale
    (hasHalfLineTemperedGrowth_concaveEnv_conjPoint hU hInada hPoly)
    (pricingRatioSchwartz M hθ ht) hy
  have hcongr : (fun w : ℝ ↦ ∫ z in Set.Ioi 0, concaveEnvReal U (conjPoint U (w * z)) *
      ((pricingRatioSchwartz M hθ ht : schwartzHalfLine) : 𝓢(ℝ, ℝ)) z) =ᶠ[𝓝 y]
      expectedConcaveEnv M U t :=
    Eventually.of_forall fun w ↦ by
      rw [expectedConcaveEnv_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        simp [pricingRatioSchwartz_apply]
  refine (hd.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hsub : ((pricingRatioSchwartz M hθ ht : schwartzHalfLine) : 𝓢(ℝ, ℝ)) =
      pricingRatioPDF M t :=
    funext fun z ↦ pricingRatioSchwartz_apply M hθ ht z
  rw [hsub]

theorem contDiffOn_expectedConcaveEnv (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    ContDiffOn ℝ (⊤ : ℕ∞) (expectedConcaveEnv M U t) (Set.Ioi 0) := by
  refine (contDiffOn_integral_halfLine_mul_scale
    (hasHalfLineTemperedGrowth_concaveEnv_conjPoint hU hInada hPoly)
    (pricingRatioSchwartz M hθ ht)).congr fun w _ ↦ ?_
  rw [expectedConcaveEnv_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    simp [pricingRatioSchwartz_apply]

theorem contDiffOn_expectedUtilityConj (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    ContDiffOn ℝ (⊤ : ℕ∞) (expectedUtilityConj M U t) (Set.Ioi 0) := by
  refine ((contDiffOn_expectedConcaveEnv M hU hInada hPoly hθ ht).sub
    (contDiffOn_id.mul (contDiffOn_dualExpectation M hU hInada hPoly hθ ht))).congr fun y hy ↦ ?_
  exact expectedUtilityConj_eq_expectedConcaveEnv_sub M hU hInada hPoly hθ ht hy

private lemma utilityConjReal_sub_ge_neg_mul_conjPoint {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    -(b - a) * conjPoint U a ≤ utilityConjReal U b - utilityConjReal U a := by
  have h1 := concaveEnv_conjPoint_add_mul_le hU hInada (conjPoint_mem_effDom hU hInada ha) hb
  rw [utilityConjReal_eq_realVal_conjPoint_sub hU hInada ha,
    ← concaveEnvReal_conjPoint_eq hU hInada ha]
  linarith

theorem hasDerivAt_expectedUtilityConj (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (expectedUtilityConj M U t) (-dualExpectation M U t y) y := by
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
  have hg_cont : ContinuousAt (dualExpectation M U t) y :=
    (contDiffOn_dualExpectation M hU hInada hPoly hθ ht).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hy)
  have ht_neg : Tendsto (fun w ↦ -dualExpectation M U t w) (𝓝[≠] y)
      (𝓝 (-dualExpectation M U t y)) :=
    hg_cont.neg.continuousWithinAt.tendsto
  have hint_V : ∀ w : ℝ, 0 < w → IntegrableOn
      (fun z ↦ utilityConjReal U (w * z) * pricingRatioPDF M t z) (Set.Ioi 0) :=
    fun w hw ↦ (HasHalfLineTemperedGrowth.integrableOn_mul_scale
      (hasHalfLineTemperedGrowth_utilityConjReal hU hInada hPoly)
      (pricingRatioSchwartz M hθ ht) hw).1.congr_fun
      (fun z _ ↦ by simp [pricingRatioSchwartz_apply]) measurableSet_Ioi
  have hint_g : ∀ w : ℝ, 0 < w → IntegrableOn
      (fun z ↦ conjPoint U (w * z) * weightedPricingRatioPDF M t z) (Set.Ioi 0) :=
    fun w hw ↦ (HasHalfLineTemperedGrowth.integrableOn_mul_scale
      (hasHalfLineTemperedGrowth_conjPoint hU hInada hPoly)
      (weightedPricingRatioSchwartz M hθ ht) hw).1.congr_fun
      (fun z _ ↦ by simp [weightedPricingRatioSchwartz_apply]) measurableSet_Ioi
  have hineq : ∀ w : ℝ, 0 < w →
      -(w - y) * dualExpectation M U t y ≤
          expectedUtilityConj M U t w - expectedUtilityConj M U t y ∧
        expectedUtilityConj M U t w - expectedUtilityConj M U t y ≤
          -(w - y) * dualExpectation M U t w := by
    intro w hw
    have hV_sub : expectedUtilityConj M U t w - expectedUtilityConj M U t y =
        ∫ z in Set.Ioi 0,
          (utilityConjReal U (w * z) - utilityConjReal U (y * z)) * pricingRatioPDF M t z := by
      rw [expectedUtilityConj_def, expectedUtilityConj_def, ← integral_sub (hint_V w hw)
        (hint_V y hy)]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
    have h_low : -(w - y) * dualExpectation M U t y =
        ∫ z in Set.Ioi 0, -(w - y) * z * conjPoint U (y * z) * pricingRatioPDF M t z := by
      rw [dualExpectation_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        rw [weightedPricingRatioPDF_def]; ring
    have h_high : -(w - y) * dualExpectation M U t w =
        ∫ z in Set.Ioi 0, -(w - y) * z * conjPoint U (w * z) * pricingRatioPDF M t z := by
      rw [dualExpectation_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        rw [weightedPricingRatioPDF_def]; ring
    have hint_low : IntegrableOn
        (fun z ↦ -(w - y) * z * conjPoint U (y * z) * pricingRatioPDF M t z) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hint_g y hy).const_mul (-(w - y)))
        (fun z _ ↦ by rw [weightedPricingRatioPDF_def]; ring) measurableSet_Ioi
    have hint_high : IntegrableOn
        (fun z ↦ -(w - y) * z * conjPoint U (w * z) * pricingRatioPDF M t z) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hint_g w hw).const_mul (-(w - y)))
        (fun z _ ↦ by rw [weightedPricingRatioPDF_def]; ring) measurableSet_Ioi
    have hint_diff : IntegrableOn
        (fun z ↦ (utilityConjReal U (w * z) - utilityConjReal U (y * z)) * pricingRatioPDF M t z)
        (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hint_V w hw).sub (hint_V y hy))
        (fun z _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    constructor
    · rw [hV_sub, h_low]
      refine setIntegral_mono_on hint_low hint_diff measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      have h1 := utilityConjReal_sub_ge_neg_mul_conjPoint hU hInada (mul_pos hy hz) (mul_pos hw hz)
      have hpdf : 0 ≤ pricingRatioPDF M t z := pricingRatioPDF_nonneg M t z
      have h1' : -(w - y) * z * conjPoint U (y * z) ≤
          utilityConjReal U (w * z) - utilityConjReal U (y * z) := by linarith
      simpa [sub_mul] using mul_le_mul_of_nonneg_right h1' hpdf
    · rw [hV_sub, h_high]
      refine setIntegral_mono_on hint_diff hint_high measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      have h2 := utilityConjReal_sub_ge_neg_mul_conjPoint hU hInada (mul_pos hw hz) (mul_pos hy hz)
      have hpdf : 0 ≤ pricingRatioPDF M t z := pricingRatioPDF_nonneg M t z
      have h2' : utilityConjReal U (w * z) - utilityConjReal U (y * z) ≤
          -(w - y) * z * conjPoint U (w * z) := by linarith
      simpa [sub_mul] using mul_le_mul_of_nonneg_right h2' hpdf
  have hmin : Tendsto (fun w ↦ min (-dualExpectation M U t y) (-dualExpectation M U t w))
      (𝓝[≠] y) (𝓝 (-dualExpectation M U t y)) := by
    simpa [min_self] using (tendsto_const_nhds (x := -dualExpectation M U t y)).min ht_neg
  have hmax : Tendsto (fun w ↦ max (-dualExpectation M U t y) (-dualExpectation M U t w))
      (𝓝[≠] y) (𝓝 (-dualExpectation M U t y)) := by
    simpa [max_self] using (tendsto_const_nhds (x := -dualExpectation M U t y)).max ht_neg
  have hbound : ∀ᶠ w in 𝓝[≠] y,
      min (-dualExpectation M U t y) (-dualExpectation M U t w) ≤
          (expectedUtilityConj M U t w - expectedUtilityConj M U t y) / (w - y) ∧
        (expectedUtilityConj M U t w - expectedUtilityConj M U t y) / (w - y) ≤
          max (-dualExpectation M U t y) (-dualExpectation M U t w) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hy), self_mem_nhdsWithin] with w (hw : 0 < w)
      (hne : w ≠ y)
    obtain ⟨hl, hu⟩ := hineq w hw
    rcases lt_or_gt_of_ne hne with hwy | hyw
    · have hneg : w - y < 0 := sub_neg.mpr hwy
      exact ⟨min_le_of_right_le ((le_div_iff_of_neg hneg).mpr (by linarith)),
        le_max_of_le_left ((div_le_iff_of_neg hneg).mpr (by linarith))⟩
    · have hpos : 0 < w - y := sub_pos.mpr hyw
      exact ⟨min_le_of_left_le ((le_div_iff₀ hpos).mpr (by linarith)),
        le_max_of_le_right ((div_le_iff₀ hpos).mpr (by linarith))⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
  · filter_upwards [hbound] with w hw; exact hw.1
  · filter_upwards [hbound] with w hw; exact hw.2

/-- **Lemma `lem:distributional derivative`**: for every admissible utility satisfying Envelope
Inada and polynomial dual growth, and every `t < M.horizon` and `y > 0`,
`\partial_y \mathbb{E}[U^{**}(I(y Z_{t,T}))] = y \cdot \partial_y g(t, y)`.
Proven unconditionally without assuming `I` has no Cantor singular-continuous part. -/
theorem hasDerivAt_expectedConcaveEnv_eq_mul_deriv_dualExpectation (M : BlackScholesMarket d)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (expectedConcaveEnv M U t) (y * deriv (dualExpectation M U t) y) y := by
  have hd_V := hasDerivAt_expectedUtilityConj M hU hInada hPoly hθ ht hy
  have hd_g := hasDerivAt_dualExpectation M hU hInada hPoly hθ ht hy
  have hprod : HasDerivAt (fun w ↦ expectedUtilityConj M U t w + w * dualExpectation M U t w)
      (y * deriv (dualExpectation M U t) y) y := by
    have h1 := hd_V.add ((hasDerivAt_id y).mul hd_g)
    refine h1.congr_deriv ?_
    rw [← hd_g.deriv]
    simp only [id_eq, one_mul]
    ring
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with w (hw : 0 < w)
  exact expectedConcaveEnv_eq_expectedUtilityConj_add M hU hInada hPoly hθ ht hw


end DistributionalDerivative

attribute [nolint defsWithUnderscore]
  dualExpectation expectedConcaveEnv expectedRealVal expectedUtilityConj discountedDom dualDom
  jointDiscountedDom dualMultiplier dualMultiplierRange

end Papers.arxiv_2604_14924
