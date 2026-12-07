module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyin Ma, Xinxin Zhang, "Optimal Savings
   under Transition Uncertainty and Learning Dynamics", arXiv:2603.08663 (v1),
   https://arxiv.org/abs/2603.08663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08663.TimeIteration
public import Papers.arxiv_2603_08663.EndogenousGrid
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2603.08663v1`

Provides genuine-carrier counterexamples and calibration/exponent checks for `arXiv:2603.08663v1`:

1. **Bounded `u'(0) < ∞` vs. clamped Euler sufficiency (Proposition 2.1, Theorem 2.1(2))**:
   `boundedMarginalCounterexampleModel` uses CARA utility (`u(c) = 1 - exp(-c)`,
   `u'(0) = 1 < ∞`), satisfies `FiniteExpectationAssump` and `UniformSpectralAssump`
   (`UniformSpectralAssumpInFamily` on `N = 1`), and its fixed point `c*` satisfies
   `EulerCondition` and `TransversalityCondition`, yet `boundedMarginalAltPolicy` strictly
   overtakes `c*` from `s₀`.
2. **Missing `u.marginalInf = 0` in Proposition 3.3**: `positiveInfMarginalUtility`
   (`u(c) = c/2 - exp(-c)`) satisfies `UtilityFn` (`u.marginalInf = 1/2 > 0`), and
   `neverBindingModel` satisfies `FiniteExpectationAssump` and `UniformSpectralAssump`
   (`UniformSpectralAssumpInFamily`), yet `(T c)(w, (), θ₀) = w` for all `c ∈ 𝒞` and `w ≥ 0`,
   so no finite binding threshold exists.
3. **Unclamped Euler failure, Section 4.2 discrepancies, `continuousWithinAt_zero`, and CRRA
   exponent check**:
   - At `(1/100, true, θ₀)` in `boundedMarginalCounterexampleModel`, `c* = 0` satisfies Eq. (5)
     while `u'(c_t) < 𝔼_t[β̂ R̂ u'(c_{t+1})]`.
   - In Section 4.2, `calibratedBayesianModel` and `calibratedContinuousBayesianModel` violate
     `UniformSpectralAssumpInFamily` (`P* ∉ 𝒫`) while satisfying `diagEntry_mono`, and under
     `ε^R ~ N(0, 1)` expected return obeys `𝔼_recession[R] < 𝔼_expansion[R]` while pointwise
     `mono_R` fails at `ε^R = 1` (`calibratedPortfolioReturn_not_monotone`).
   - `discontAtZeroUtility` shows why `continuousWithinAt_zero` in `UtilityFn` is necessary:
     smoothness on `(0, ∞)` without right-continuity at `0` violates global concavity.
   - In Proposition 3.5 (Appendix B), `(u')⁻¹(x) = x^(-1/γ)` inverts `u'(ξ) = ξ^(-γ)` to `ξ`,
     whereas `ξ^(-1/γ)` inverts to `ξ^(1/γ^2) ≠ ξ` for `γ ≠ 1, ξ ≠ 1`.

## Main declarations

* `boundedMarginalUtility`, `boundedMarginalP`, `boundedMarginalCounterexampleModel`,
  `boundedMarginalCounterexampleModel_uniformSpectralAssumpInFamily`,
  `boundedMarginalOptimalPolicy`, `boundedMarginalAltPolicy`,
  `boundedMarginalOptimalPolicy_not_overtakes_alt`,
  `boundedMarginalOptimalPolicy_not_isOptimalPolicy`.
* `positiveInfMarginalUtility`, `neverBindingModel`,
  `neverBindingModel_uniformSpectralAssumpInFamily`,
  `neverBindingModel_timeIter_eq_wealth`, `neverBindingModel_not_exists_binding_threshold`,
  `neverBindingModel_optimalPolicy_not_exists_binding_threshold`,
  `neverBindingModel_threshold_rhs_lt_marginalInf`.
* `boundedMarginalLowTrueState`, `boundedMarginalOptimalPolicy_at_low_true`,
  `boundedMarginalOptimalPolicy_euler_and_strict_unclamped_at_low_true`,
  `discontAtZeroUtility`, `discontAtZeroUtility_fails_continuousWithinAt_zero`,
  `discontAtZeroUtility_not_concave`,
  `calibratedBayesianModel_not_uniformSpectralAssumpInFamily`,
  `calibratedContinuousBayesianModel_not_uniformSpectralAssumpInFamily`,
  `calibratedBayesianModel_diagEntry_mono`,
  `calibratedPortfolioReturn_not_monotone`, `calibratedGaussianReturn`,
  `integral_calibratedGaussianReturn_gaussianReal`,
  `calibratedGaussianReturn_expected_recession_lt_expansion`,
  `calibratedGaussianReturn_not_monotone`, `crra_invMarginal_marginal_eq`,
  `crra_reciprocal_exponent_ne`.

## Source correspondence & statement discrepancies

`arXiv:2603.08663v1` (`ifp_bayes.tex`): Eq. (5) (L436–444), Proposition 2.1 (L469–473),
Proposition 2.2 (L564–567), Theorem 2.1(2) (L579), Proposition 3.3 (L612–626), Section 4.2
(L755–804), Proposition 3.5 (L657–665, Appendix B L1948–2008). Documents four discrepancies:
(1) bounded `u'(0) < ∞` invalidates clamped-FOC optimality; (2) Proposition 3.3 omits
`u.marginalInf = 0`; (3) Section 4.2 violates `UniformSpectralAssumpInFamily` (`P* ∉ 𝒫`) and
pointwise `mono_R` at `1` while `𝔼_recession[R] < 𝔼_expansion[R]`; (4) Appendix B (L1985) writes
`ξ^{-1/γ}` instead of `ξ^{-γ}`.
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2603_08663

open SavingsModel

/-! ## Shared Analytical Helpers -/

private lemma exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf : ∀ t : ℝ, HasDerivAt f (Real.exp (-t) - (1 - t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (0 - 1 + 2 * t ^ (2 - 1) / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
      (hasDerivAt_id t).neg.exp
    convert h1.sub h2 using 1; ring
  have h0 := monotone_of_deriv_nonneg (fun t ↦ (hf t).differentiableAt)
    (fun t ↦ by rw [(hf t).deriv]; linarith [Real.add_one_le_exp (-t)]) hx
  dsimp only [f] at h0; norm_num at h0; linarith

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private lemma stdSimplex_finOne_eq (θ : StdSimplex ℝ (Fin 1)) : θ = StdSimplex.single 0 := by
  refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
  fin_cases i
  have hsum := θ.total_of_fintype
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hsum
  simp [hsum]

private lemma subjectiveTransition_finOne {Z : Type*} (P : Fin 1 → Matrix Z Z ℝ)
    (θ : StdSimplex ℝ (Fin 1)) (z z' : Z) : subjectiveTransition P θ z z' = P 0 z z' := by
  rw [stdSimplex_finOne_eq θ, subjectiveTransition_apply]; simp

private lemma spectralRadius_lt_one_of_isIrreducible_mulVec {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hAw : ∀ i, (A *ᵥ w) i < w i) : spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  obtain ⟨r, u, v, _, hu, hv, hAu, hvA, _⟩ := Matrix.exists_left_right_perron_eigenvectors hA
  have hdot_pos : 0 < v ⬝ᵥ w :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hw i)) Finset.univ_nonempty
  have hdot_lt : r * (v ⬝ᵥ w) < v ⬝ᵥ w := by
    calc r * (v ⬝ᵥ w) = (r • v) ⬝ᵥ w := by rw [smul_dotProduct, smul_eq_mul]
      _ = (v ᵥ* A) ⬝ᵥ w := by rw [hvA]
      _ = v ⬝ᵥ (A *ᵥ w) := by rw [Matrix.dotProduct_mulVec]
      _ < v ⬝ᵥ w := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          mul_lt_mul_of_pos_left (hAw i) (hv i)
  rw [Matrix.spectralRadius_eq_perronRoot hA hu hAu]
  exact ENNReal.ofReal_lt_one.mpr (lt_of_mul_lt_mul_right (by linarith) hdot_pos.le)

private lemma hasDerivAt_expShift (k a c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ k + a * t - Real.exp (-t)) (a + Real.exp (-c)) c := by
  have h1 : HasDerivAt (fun t : ℝ ↦ k + a * t) (0 + a * 1) c :=
    (hasDerivAt_const c k).add ((hasDerivAt_id c).const_mul a)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-c) * -1) c :=
    (hasDerivAt_id c).neg.exp
  convert h1.sub h2 using 1; ring

private noncomputable def mkExpShiftUtility (k a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) : UtilityFn where
  toFun c := k + a * c - Real.exp (-c)
  atZero := ((k - 1 : ℝ) : EReal)
  continuousWithinAt_zero := by
    have ht : Tendsto (fun c : ℝ ↦ k + a * c - Real.exp (-c))
        (𝓝[>] 0) (𝓝 (k + a * 0 - Real.exp (-0))) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).sub
        (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hval : k + a * 0 - Real.exp (-0) = k - 1 := by simp
    simpa [hval] using EReal.tendsto_coe.mpr ht
  differentiableOn_pos c _ := (hasDerivAt_expShift k a c).differentiableAt.differentiableWithinAt
  deriv_differentiableOn_pos := by
    have hd : deriv (fun t : ℝ ↦ k + a * t - Real.exp (-t)) = fun t : ℝ ↦ a + Real.exp (-t) :=
      funext (hasDerivAt_expShift k a · |>.deriv)
    rw [hd]; exact fun _ _ ↦ (differentiableAt_const a |>.add
      differentiableAt_id.neg.exp).differentiableWithinAt
  deriv_pos c _ := by rw [(hasDerivAt_expShift k a c).deriv]; positivity
  secondDeriv_neg c _ := by
    have hd : deriv (fun t : ℝ ↦ k + a * t - Real.exp (-t)) = fun t : ℝ ↦ a + Real.exp (-t) :=
      funext (hasDerivAt_expShift k a · |>.deriv)
    have hd2 : HasDerivAt (fun t : ℝ ↦ a + Real.exp (-t)) (0 + Real.exp (-c) * -1) c :=
      (hasDerivAt_const c a).add (hasDerivAt_id c).neg.exp
    rw [hd, hd2.deriv]; linarith [Real.exp_pos (-c)]
  deriv_lt_one_eventually := by
    have ht : Tendsto (fun c : ℝ ↦ a + Real.exp (-c)) atTop (𝓝 (a + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : a + 0 < 1))] with c hc
    rwa [(hasDerivAt_expShift k a c).deriv]

private lemma mkExpShiftUtility_deriv {k a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (c : ℝ) :
    deriv (mkExpShiftUtility k a ha ha1) c = a + Real.exp (-c) :=
  (hasDerivAt_expShift k a c).deriv

private lemma mkExpShiftUtility_marginalAtZero {k a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    (mkExpShiftUtility k a ha ha1).marginalAtZero = ENNReal.ofReal (a + 1) := by
  rw [UtilityFn.marginalAtZero_def]
  refine le_antisymm (iSup_le fun ⟨c, hc⟩ ↦ ?_) ?_
  · rw [mkExpShiftUtility_deriv ha ha1 c]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc.le)])
  · refine le_of_tendsto (f := fun c : ℝ ↦ ENNReal.ofReal (a + Real.exp (-c)))
      (x := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have hcont : Continuous (fun c : ℝ ↦ ENNReal.ofReal (a + Real.exp (-c))) :=
        ENNReal.continuous_ofReal.comp
          (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c hc
      rw [← mkExpShiftUtility_deriv ha ha1 c]
      exact le_iSup (fun y : Set.Ioi (0 : ℝ) ↦
        ENNReal.ofReal (deriv (mkExpShiftUtility k a ha ha1) y.1)) ⟨c, hc⟩

private lemma mkExpShiftUtility_marginalInf {k a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    (mkExpShiftUtility k a ha ha1).marginalInf = ENNReal.ofReal a := by
  rw [UtilityFn.marginalInf_def]
  refine le_antisymm ?_ (le_iInf fun ⟨c, _⟩ ↦ ?_)
  · refine ge_of_tendsto (f := fun c : ℝ ↦ ENNReal.ofReal (a + Real.exp (-c))) (x := atTop) ?_ ?_
    · have ht : Tendsto (fun c : ℝ ↦ a + Real.exp (-c)) atTop (𝓝 a) := by
        simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      rw [← mkExpShiftUtility_deriv ha ha1 c]
      exact iInf_le (fun y : Set.Ioi (0 : ℝ) ↦
        ENNReal.ofReal (deriv (mkExpShiftUtility k a ha ha1) y.1)) ⟨c, hc⟩
  · rw [mkExpShiftUtility_deriv ha ha1 c]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-c)])

private lemma mkExpShiftUtility_marginal {k a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) {c : ℝ} (hc : 0 ≤ c) :
    (mkExpShiftUtility k a ha ha1).marginal c = ENNReal.ofReal (a + Real.exp (-c)) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [mkExpShiftUtility_marginalAtZero ha ha1]
  · rw [UtilityFn.marginal_of_pos _ hc_pos, mkExpShiftUtility_deriv ha ha1]

private lemma mkExpShiftUtility_eval {k a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) {c : ℝ} (hc : 0 ≤ c) :
    (mkExpShiftUtility k a ha ha1).eval c = ((k + a * c - Real.exp (-c) : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [mkExpShiftUtility]
  · rw [UtilityFn.eval_of_pos _ hc_pos]; rfl

private lemma finiteHorizonUtility_eq_coe_of_ae_nonneg {Z : Type*} {N : ℕ} {E : Type*}
    [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
    (M : SavingsModel Z N E) (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (L : ℕ)
    (f : TrajectorySpace Z N E → ℝ) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_eq : ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2),
      (∑ t ∈ Finset.range (L + 1),
        ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption c s₀ t ω)) =
      ((f ω : ℝ) : EReal))
    {v : ℝ} (hv_nn : 0 ≤ v)
    (hv_int : ∫⁻ ω, ENNReal.ofReal (f ω) ∂(M.pathLaw s₀.2.1 s₀.2.2) = ENNReal.ofReal v) :
    M.finiteHorizonUtility c s₀ L = (v : EReal) := by
  have hpos : ∫⁻ ω, erealPosPart (∑ t ∈ Finset.range (L + 1),
      ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption c s₀ t ω))
      ∂(M.pathLaw s₀.2.1 s₀.2.2) = ENNReal.ofReal v :=
    (lintegral_congr_ae (hf_eq.mono fun ω hω ↦ by rw [hω, erealPosPart_coe])).trans hv_int
  have hneg : ∫⁻ ω, erealNegPart (∑ t ∈ Finset.range (L + 1),
      ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption c s₀ t ω))
      ∂(M.pathLaw s₀.2.1 s₀.2.2) = 0 := by
    rw [lintegral_congr_ae (hf_eq.mono fun ω hω ↦ by
      rw [hω, erealNegPart_coe, ENNReal.ofReal_eq_zero]; exact neg_nonpos.mpr (hf_nn ω)),
      lintegral_zero]
  rw [SavingsModel.finiteHorizonUtility_def]; dsimp only
  rw [hpos, hneg, EReal.coe_ennreal_ofReal, max_eq_left hv_nn]; simp

private lemma candidatePolicy_transversality {Z : Type*} {N : ℕ} {E : Type*}
    [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
    (M : SavingsModel Z N E) (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (c : M.CandidatePolicy) :
    M.TransversalityCondition c.toFeasiblePolicy := by
  intro s₀
  obtain ⟨B, hB⟩ := c.bddAbove_marginal_diff
  set B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  let C : ℝ≥0∞ := M.u.marginal 1 + ENNReal.ofReal B'
  have hC_top : C ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨M.u.marginal_lt_top_of_pos zero_lt_one, ENNReal.ofReal_lt_top⟩).ne
  have hbound : ∀ t : ℕ,
      ∫⁻ ω, ENNReal.ofReal (M.cumDiscount (t + 1) ω) *
        M.u.marginal (M.inducedConsumption c.toFeasiblePolicy s₀ (t + 1) ω) *
        ENNReal.ofReal (M.inducedWealth c.toFeasiblePolicy s₀ (t + 1) ω)
        ∂(M.pathLaw s₀.2.1 s₀.2.2) ≤
      ∫⁻ ω, ENNReal.ofReal (M.cumDiscount (t + 1) ω) * M.u.marginal (M.incomeProc (t + 1) ω) +
        C * ENNReal.ofReal (M.cumDiscount (t + 1) ω * M.maxWealthPath s₀.1.1 (t + 1) ω)
        ∂(M.pathLaw s₀.2.1 s₀.2.2) := fun t ↦ by
    refine lintegral_mono_ae ?_
    filter_upwards [M.ae_inducedWealth_mem_wealthDomain hfin c.toFeasiblePolicy s₀ (t + 1)] with
      ω hmem
    set w := M.inducedWealth c.toFeasiblePolicy s₀ (t + 1) ω
    set cs := M.inducedConsumption c.toFeasiblePolicy s₀ (t + 1) ω
    have hcs_eq : cs = c (⟨w, hmem⟩, stateProc (t + 1) ω, beliefProc (t + 1) ω) := by
      dsimp only [cs]; rw [SavingsModel.inducedConsumption_def, M.evalPolicyAt_of_mem _ hmem]; rfl
    have hmarg_cs : M.u.marginal cs ≤ M.u.marginal w + ENNReal.ofReal B' := by
      rw [hcs_eq]
      have hspec := hB (⟨w, hmem⟩, stateProc (t + 1) ω, beliefProc (t + 1) ω)
      have hmw_lt := lt_of_le_of_lt (c.marginal_le_marginal_wealth _) hspec.2
      rw [← ENNReal.ofReal_toReal hspec.2.ne, ← ENNReal.ofReal_toReal hmw_lt.ne,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hB'_nn]
      exact ENNReal.ofReal_le_ofReal (by linarith [hspec.1, le_max_left B 0])
    have hw_inc : M.incomeProc (t + 1) ω ≤ w := by
      have hprod_nn : 0 ≤ M.returnProc (t + 1) ω *
          (M.inducedWealth c.toFeasiblePolicy s₀ t ω -
            M.inducedConsumption c.toFeasiblePolicy s₀ t ω) :=
        mul_nonneg (M.nonneg_R _ _)
          (sub_nonneg.mpr (M.inducedConsumption_le_inducedWealth c.toFeasiblePolicy s₀ t ω))
      change M.incomeProc (t + 1) ω ≤ M.inducedWealth c.toFeasiblePolicy s₀ (t + 1) ω
      rw [SavingsModel.inducedWealth_succ]; linarith
    have hprod_w : M.u.marginal w * ENNReal.ofReal w ≤
        M.u.marginal (M.incomeProc (t + 1) ω) +
          M.u.marginal 1 * ENNReal.ofReal (M.maxWealthPath s₀.1.1 (t + 1) ω) := by
      rcases le_or_gt w 1 with hw1 | hw1
      · exact (mul_le_mul (M.u.marginal_antitone hw_inc) (ENNReal.ofReal_le_one.mpr hw1)
          bot_le bot_le).trans_eq (mul_one _) |>.trans le_self_add
      · exact (mul_le_mul (M.u.marginal_antitone hw1.le)
          (ENNReal.ofReal_le_ofReal (M.inducedWealth_le_maxWealthPath _ _ _ _))
          bot_le bot_le).trans le_add_self
    have hdis_nn := M.cumDiscount_nonneg (t + 1) ω
    have hw_max := M.inducedWealth_le_maxWealthPath c.toFeasiblePolicy s₀ (t + 1) ω
    calc ENNReal.ofReal (M.cumDiscount (t + 1) ω) * M.u.marginal cs * ENNReal.ofReal w
        ≤ ENNReal.ofReal (M.cumDiscount (t + 1) ω) * (M.u.marginal w + ENNReal.ofReal B') *
            ENNReal.ofReal w := by gcongr
      _ = ENNReal.ofReal (M.cumDiscount (t + 1) ω) * (M.u.marginal w * ENNReal.ofReal w) +
            ENNReal.ofReal B' * (ENNReal.ofReal (M.cumDiscount (t + 1) ω) * ENNReal.ofReal w) := by
          ring
      _ ≤ ENNReal.ofReal (M.cumDiscount (t + 1) ω) * (M.u.marginal (M.incomeProc (t + 1) ω) +
              M.u.marginal 1 * ENNReal.ofReal (M.maxWealthPath s₀.1.1 (t + 1) ω)) +
            ENNReal.ofReal B' *
              ENNReal.ofReal (M.cumDiscount (t + 1) ω * M.maxWealthPath s₀.1.1 (t + 1) ω) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hprod_w bot_le) ?_
          rw [← ENNReal.ofReal_mul hdis_nn]
          exact mul_le_mul_of_nonneg_left
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw_max hdis_nn)) bot_le
      _ = ENNReal.ofReal (M.cumDiscount (t + 1) ω) * M.u.marginal (M.incomeProc (t + 1) ω) +
            C * ENNReal.ofReal (M.cumDiscount (t + 1) ω * M.maxWealthPath s₀.1.1 (t + 1) ω) := by
          rw [mul_add, mul_left_comm (ENNReal.ofReal (M.cumDiscount (t + 1) ω)),
            ← ENNReal.ofReal_mul hdis_nn]
          dsimp only [C]; ring
  have ht_inc := (M.tendsto_lintegral_cumDiscount_mul_marginal_income hfin hunif
    s₀.2.1 s₀.2.2).comp (tendsto_add_atTop_nat 1)
  have ht_max := (M.tendsto_lintegral_cumDiscount_mul_maxWealthPath hfin hunif
    (M.nonneg_of_mem_wealthDomain s₀.1.2) s₀.2.1 s₀.2.2).comp (tendsto_add_atTop_nat 1)
  have ht_rhs : Tendsto (fun t : ℕ ↦
      ∫⁻ ω, ENNReal.ofReal (M.cumDiscount (t + 1) ω) * M.u.marginal (M.incomeProc (t + 1) ω) +
        C * ENNReal.ofReal (M.cumDiscount (t + 1) ω * M.maxWealthPath s₀.1.1 (t + 1) ω)
        ∂(M.pathLaw s₀.2.1 s₀.2.2)) atTop (𝓝 0) := by
    have hsplit : ∀ t : ℕ,
        (∫⁻ ω, ENNReal.ofReal (M.cumDiscount (t + 1) ω) * M.u.marginal (M.incomeProc (t + 1) ω) +
          C * ENNReal.ofReal (M.cumDiscount (t + 1) ω * M.maxWealthPath s₀.1.1 (t + 1) ω)
          ∂(M.pathLaw s₀.2.1 s₀.2.2)) =
        (∫⁻ ω, ENNReal.ofReal (M.cumDiscount (t + 1) ω) * M.u.marginal (M.incomeProc (t + 1) ω)
          ∂(M.pathLaw s₀.2.1 s₀.2.2)) +
        C * ∫⁻ ω, ENNReal.ofReal (M.cumDiscount (t + 1) ω * M.maxWealthPath s₀.1.1 (t + 1) ω)
          ∂(M.pathLaw s₀.2.1 s₀.2.2) := fun t ↦ by
      have hm1 : Measurable (fun ω ↦ ENNReal.ofReal (M.cumDiscount (t + 1) ω) *
          M.u.marginal (M.incomeProc (t + 1) ω)) :=
        (ENNReal.continuous_ofReal.measurable.comp (M.measurable_cumDiscount (t + 1))).mul
          (M.u.marginal_antitone.measurable.comp (M.measurable_incomeProc (t + 1)))
      have hm2 : Measurable (fun ω ↦
          ENNReal.ofReal (M.cumDiscount (t + 1) ω * M.maxWealthPath s₀.1.1 (t + 1) ω)) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((M.measurable_cumDiscount (t + 1)).mul (M.measurable_maxWealthPath s₀.1.1 (t + 1)))
      rw [lintegral_add_left hm1, lintegral_const_mul _ hm2]
    simp_rw [hsplit]
    simpa [mul_zero, add_zero] using ht_inc.add (ENNReal.Tendsto.const_mul ht_max (Or.inr hC_top))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs (fun _ ↦ bot_le) hbound

/-! ## Counterexample 1: Bounded `u'(0) < ∞` vs. Clamped Euler Optimality -/

section Counterexample1

/-- CARA utility `u(c) = 1 - exp(-c)` with `u(0) = 0` and finite `u'(0) = 1 < ∞`. -/
noncomputable def boundedMarginalUtility : UtilityFn := mkExpShiftUtility 1 0 le_rfl zero_lt_one

/-- Two-state irreducible monotone stochastic matrix for Counterexample 1 (`false < true`). -/
noncomputable def boundedMarginalP : Matrix Bool Bool ℝ :=
  Matrix.of fun z z' ↦ match z, z' with
    | false, false => 99 / 100 | false, true => 1 / 100
    | true, false  => 9 / 10   | true, true  => 1 / 10

private lemma isStochasticMatrix_boundedMarginalP :
    ProbabilityTheory.IsStochasticMatrix boundedMarginalP := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun z z' ↦ ?_, fun z ↦ ?_⟩
  · cases z <;> cases z' <;> simp [boundedMarginalP] <;> norm_num
  · cases z <;> simp [boundedMarginalP] <;> norm_num

private lemma isIrreducible_boundedMarginalP : boundedMarginalP.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos isStochasticMatrix_boundedMarginalP.nonneg]
  exact fun z z' ↦ ⟨1, one_pos, by rw [pow_one]; cases z <;> cases z' <;> simp [boundedMarginalP]⟩

private lemma isMonotoneMatrix_boundedMarginalP : IsMonotoneMatrix boundedMarginalP := by
  intro h hh z₁ z₂ hz
  have hle : h false ≤ h true := hh (by decide : false ≤ true)
  cases z₁ <;> cases z₂
  · exact le_rfl
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, boundedMarginalP, Matrix.of_apply]
    linarith
  · exact absurd hz (by decide)
  · exact le_rfl

/-- Concrete `SavingsModel` with CARA utility (`u'(0) = 1 < ∞`), `Bool` states, `β = 3/4`,
zero income `Y = 0`, and gross return `R(z) ∈ {1, 10}`. -/
noncomputable def boundedMarginalCounterexampleModel : SavingsModel Bool 1 Unit where
  P _ := boundedMarginalP
  stochastic_P _ := isStochasticMatrix_boundedMarginalP
  π := Measure.dirac ()
  prob_π := inferInstance
  u := boundedMarginalUtility
  β _ _ := 3 / 4
  R z _ := if z then 10 else 1
  Y _ _ := 0
  measurable_β _ := measurable_const
  measurable_R _ := measurable_const
  measurable_Y _ := measurable_const
  nonneg_β _ _ := by norm_num
  nonneg_R z _ := by cases z <;> norm_num
  nonneg_Y _ _ := le_rfl

/-- `boundedMarginalCounterexampleModel` satisfies `FiniteExpectationAssump`. -/
theorem boundedMarginalCounterexampleModel_finiteExpectationAssump :
    boundedMarginalCounterexampleModel.FiniteExpectationAssump := by
  let _ := boundedMarginalCounterexampleModel.prob_π
  refine ⟨fun _ _ ↦ by dsimp [boundedMarginalCounterexampleModel]; norm_num,
    fun z _ ↦ by dsimp [boundedMarginalCounterexampleModel]; cases z <;> norm_num,
    fun _ _ _ _ ↦ le_rfl, fun _ z₁ z₂ hz ↦ ?_, fun _ ↦ Integrable.of_finite,
    fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · cases z₁ <;> cases z₂
    · exact le_rfl
    · dsimp [boundedMarginalCounterexampleModel]; norm_num
    · exact absurd hz (by decide)
    · exact le_rfl
  · dsimp [boundedMarginalCounterexampleModel, boundedMarginalUtility]
    rw [lintegral_dirac' _ measurable_const, UtilityFn.marginal_zero,
      mkExpShiftUtility_marginalAtZero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · dsimp [boundedMarginalCounterexampleModel, boundedMarginalUtility]
    rw [lintegral_dirac' _ measurable_const, UtilityFn.marginal_zero,
      mkExpShiftUtility_marginalAtZero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- `boundedMarginalCounterexampleModel` satisfies the strict in-family assumption
`UniformSpectralAssumpInFamily` (`P* = P_0 ∈ 𝒫`). -/
theorem boundedMarginalCounterexampleModel_uniformSpectralAssumpInFamily :
    boundedMarginalCounterexampleModel.UniformSpectralAssumpInFamily := by
  refine ⟨0, isIrreducible_boundedMarginalP, isMonotoneMatrix_boundedMarginalP,
    fun i ↦ by fin_cases i; exact fosd_refl _, fun α ↦ ?_⟩
  set M := boundedMarginalCounterexampleModel
  have hdiag_pos := boundedMarginalCounterexampleModel_finiteExpectationAssump.diagEntry_pos α
  have hA_irr : (boundedMarginalP * M.diagMat α).IsIrreducible := by
    have hnn : ∀ z z', 0 ≤ (boundedMarginalP * M.diagMat α) z z' := fun z z' ↦ by
      rw [Matrix.mul_apply, Fintype.sum_bool]
      cases z'
      · rw [SavingsModel.diagMat_apply_self, SavingsModel.diagMat_apply_ne _ _ (by decide),
          mul_zero, zero_add]
        exact mul_nonneg (isStochasticMatrix_boundedMarginalP.nonneg z false) (hdiag_pos false).le
      · rw [SavingsModel.diagMat_apply_self, SavingsModel.diagMat_apply_ne _ _ (by decide),
          mul_zero, add_zero]
        exact mul_nonneg (isStochasticMatrix_boundedMarginalP.nonneg z true) (hdiag_pos true).le
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
    refine fun z z' ↦ ⟨1, one_pos, ?_⟩
    rw [pow_one, Matrix.mul_apply, Fintype.sum_bool]
    cases z'
    · rw [SavingsModel.diagMat_apply_self, SavingsModel.diagMat_apply_ne _ _ (by decide),
        mul_zero, zero_add]
      exact mul_pos (by cases z <;> simp [boundedMarginalP]) (hdiag_pos false)
    · rw [SavingsModel.diagMat_apply_self, SavingsModel.diagMat_apply_ne _ _ (by decide),
        mul_zero, add_zero]
      exact mul_pos (by cases z <;> simp [boundedMarginalP]) (hdiag_pos true)
  exact spectralRadius_lt_one_of_isIrreducible_mulVec hA_irr (w := fun b ↦ if b then 3 else 1)
    (fun b ↦ by cases b <;> norm_num) fun z ↦ by
      rw [← Matrix.mulVec_mulVec]
      dsimp only [M]
      have hd00 : boundedMarginalCounterexampleModel.diagEntry 0 false = 3 / 4 := by
        simp [boundedMarginalCounterexampleModel, SavingsModel.diagEntry_zero]
      have hd01 : boundedMarginalCounterexampleModel.diagEntry 0 true = 3 / 4 := by
        simp [boundedMarginalCounterexampleModel, SavingsModel.diagEntry_zero]
      have hd10 : boundedMarginalCounterexampleModel.diagEntry 1 false = 3 / 4 := by
        simp [boundedMarginalCounterexampleModel, SavingsModel.diagEntry_one]
      have hd11 : boundedMarginalCounterexampleModel.diagEntry 1 true = 15 / 2 := by
        simp [boundedMarginalCounterexampleModel, SavingsModel.diagEntry_one]; norm_num
      have hP0 : boundedMarginalCounterexampleModel.P 0 = boundedMarginalP := rfl
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool]
      rw [SavingsModel.diagMat_apply_self, SavingsModel.diagMat_apply_ne _ _ (by decide),
        SavingsModel.diagMat_apply_ne _ _ (by decide), SavingsModel.diagMat_apply_self, hP0]
      simp only [boundedMarginalP, Matrix.of_apply]
      rcases eq_or_ne α 0 with rfl | hα
      · rw [hd01, hd00]
        cases z <;> norm_num
      · have h1 : α = 1 := Fin.ext (by omega)
        subst h1
        rw [hd11, hd10]
        cases z <;> norm_num

/-- `boundedMarginalCounterexampleModel` satisfies `UniformSpectralAssump`. -/
theorem boundedMarginalCounterexampleModel_uniformSpectralAssump :
    boundedMarginalCounterexampleModel.UniformSpectralAssump :=
  boundedMarginalCounterexampleModel_uniformSpectralAssumpInFamily.toUniformSpectralAssump

/-- The unique time-iteration fixed point `c* ∈ 𝒞` of `boundedMarginalCounterexampleModel`. -/
noncomputable def boundedMarginalOptimalPolicy :
    boundedMarginalCounterexampleModel.CandidatePolicy :=
  boundedMarginalCounterexampleModel.optimalPolicy
    boundedMarginalCounterexampleModel_finiteExpectationAssump
    boundedMarginalCounterexampleModel_uniformSpectralAssump

/-- `boundedMarginalOptimalPolicy` satisfies the clamped first-order condition (Eq. (5)). -/
theorem boundedMarginalOptimalPolicy_euler :
    boundedMarginalCounterexampleModel.EulerCondition boundedMarginalOptimalPolicy :=
  boundedMarginalCounterexampleModel.optimalPolicy_euler
    boundedMarginalCounterexampleModel_finiteExpectationAssump
    boundedMarginalCounterexampleModel_uniformSpectralAssump

/-- `boundedMarginalOptimalPolicy` satisfies the transversality condition (Eq. (7)). -/
theorem boundedMarginalOptimalPolicy_tvc :
    boundedMarginalCounterexampleModel.TransversalityCondition
      boundedMarginalOptimalPolicy.toFeasiblePolicy :=
  candidatePolicy_transversality boundedMarginalCounterexampleModel
    boundedMarginalCounterexampleModel_finiteExpectationAssump
    boundedMarginalCounterexampleModel_uniformSpectralAssump boundedMarginalOptimalPolicy

/-- Initial state `(w₀, z₀, θ₀) = (9/50, false, single 0)` for Counterexample 1. -/
noncomputable def boundedMarginalInitState : boundedMarginalCounterexampleModel.StateSpace :=
  (⟨9 / 50, boundedMarginalCounterexampleModel.mem_wealthDomain_of_pos (by norm_num)⟩,
    false, StdSimplex.single 0)

/-- At `s₀ = (9/50, false, θ₀)`, the fixed point `c*` consumes all wealth (`c*(s₀) = 9/50`). -/
theorem boundedMarginalOptimalPolicy_at_w0 :
    boundedMarginalOptimalPolicy boundedMarginalInitState = 9 / 50 := by
  set M := boundedMarginalCounterexampleModel
  set cStar := boundedMarginalOptimalPolicy
  set s₀ := boundedMarginalInitState
  by_contra hne
  have hm_lt : M.u.marginal (9 / 50) < M.u.marginal (cStar s₀) := by
    have hlt : cStar s₀ < 9 / 50 := lt_of_le_of_ne (cStar.le_wealth s₀) hne
    rw [show M.u = boundedMarginalUtility from rfl, boundedMarginalUtility,
      mkExpShiftUtility_marginal _ _ (by norm_num),
      mkExpShiftUtility_marginal _ _ (cStar.nonneg s₀), zero_add, zero_add]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (by linarith))
  have hexp_le : M.expectedNextMarginal cStar (cStar s₀) s₀.1 s₀.2.1 s₀.2.2 ≤
      ENNReal.ofReal (8175 / 10000) := by
    rw [SavingsModel.expectedNextMarginal_def, Fintype.sum_bool]
    have hdirac : ∀ (z' : Bool) (r : ℝ), r = M.β z' () * M.R z' () →
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.evalMarginalPolicy cStar (M.R z' ε' * (s₀.1.1 - cStar s₀) + M.Y z' ε') z'
            (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) s₀.2.2 s₀.2.1 z')
          ∂M.π ≤ ENNReal.ofReal r := fun z' r hr ↦ by
      change ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') * _ ∂(Measure.dirac ()) ≤ _
      rw [lintegral_dirac' _ Measurable.of_discrete, ← hr]
      have hm0 : M.u.marginalAtZero = ENNReal.ofReal 1 := by
        change boundedMarginalUtility.marginalAtZero = _; dsimp [boundedMarginalUtility]
        simpa using mkExpShiftUtility_marginalAtZero (k := 1) le_rfl zero_lt_one
      simpa [hm0] using mul_le_mul_of_nonneg_left
        (M.evalMarginalPolicy_le_marginalAtZero cStar _ _ _) bot_le
    have hp_t : subjectiveTransition M.P s₀.2.2 s₀.2.1 true = 1 / 100 := by
      change subjectiveTransition (fun _ ↦ boundedMarginalP) (StdSimplex.single 0) false true = _
      rw [subjectiveTransition_finOne]; rfl
    have hp_f : subjectiveTransition M.P s₀.2.2 s₀.2.1 false = 99 / 100 := by
      change subjectiveTransition (fun _ ↦ boundedMarginalP) (StdSimplex.single 0) false false = _
      rw [subjectiveTransition_finOne]; rfl
    have hsum_le : ENNReal.ofReal (1 / 100) * ENNReal.ofReal (3 / 4 * 10) +
        ENNReal.ofReal (99 / 100) * ENNReal.ofReal (3 / 4 * 1) =
        ENNReal.ofReal (8175 / 10000) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num
    rw [← hsum_le, hp_t, hp_f]
    exact add_le_add (mul_le_mul_of_nonneg_left (hdirac true (3 / 4 * 10) rfl) bot_le)
      (mul_le_mul_of_nonneg_left (hdirac false (3 / 4 * 1) rfl) bot_le)
  have hexp_lt : M.expectedNextMarginal cStar (cStar s₀) s₀.1 s₀.2.1 s₀.2.2 <
      M.u.marginal (9 / 50) := by
    refine lt_of_le_of_lt hexp_le ?_
    rw [show M.u = boundedMarginalUtility from rfl, boundedMarginalUtility,
      mkExpShiftUtility_marginal _ _ (by norm_num), zero_add]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
      (by linarith [one_sub_le_exp_neg (9 / 50)])
  have hrhs_eq : M.eulerRHS cStar (cStar s₀) s₀.1 s₀.2.1 s₀.2.2 = M.u.marginal (9 / 50) := by
    change min (max (M.expectedNextMarginal cStar (cStar s₀) s₀.1 s₀.2.1 s₀.2.2)
      (M.u.marginal (9 / 50))) M.u.marginalAtZero = M.u.marginal (9 / 50)
    rw [max_eq_right hexp_lt.le, min_eq_left
      ((M.u.marginal_antitone (by norm_num)).trans_eq M.u.marginal_zero)]
  have heul := boundedMarginalOptimalPolicy_euler s₀
  rw [hrhs_eq] at heul; exact hm_lt.ne heul.symm

/-- Exact finite-horizon utility of `c*` starting at `s₀ = (9/50, false, θ₀)`. -/
theorem finiteHorizonUtility_boundedMarginalOptimalPolicy_at_w0 (L : ℕ) :
    boundedMarginalCounterexampleModel.finiteHorizonUtility
        boundedMarginalOptimalPolicy.toFeasiblePolicy boundedMarginalInitState L =
      ((1 - Real.exp (-(9 / 50 : ℝ)) : ℝ) : EReal) := by
  set M := boundedMarginalCounterexampleModel
  set cStar := boundedMarginalOptimalPolicy.toFeasiblePolicy
  set s₀ := boundedMarginalInitState
  have hpos_nn : 0 ≤ 1 - Real.exp (-(9 / 50 : ℝ)) := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num : -(9 / 50 : ℝ) ≤ 0)]
  refine finiteHorizonUtility_eq_coe_of_ae_nonneg M cStar s₀ L (fun _ ↦ 1 - Real.exp (-(9 / 50)))
    (fun _ ↦ hpos_nn) ?_ hpos_nn ?_
  · filter_upwards [M.ae_stateProc_beliefProc_zero s₀.2.1 s₀.2.2] with ω ⟨hz0, hθ0⟩
    have hc0 : M.inducedConsumption cStar s₀ 0 ω = 9 / 50 := by
      rw [SavingsModel.inducedConsumption_def, SavingsModel.inducedWealth_zero,
        M.evalPolicyAt_of_mem cStar s₀.1.2, hz0, hθ0]
      exact boundedMarginalOptimalPolicy_at_w0
    have hw_zero : ∀ t : ℕ, 1 ≤ t → M.inducedWealth cStar s₀ t ω = 0 := fun t ht ↦ by
      induction t with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [SavingsModel.inducedWealth_succ, SavingsModel.inducedWealth_zero, hc0]
          change M.returnProc 1 ω * (9 / 50 - 9 / 50) + 0 = 0; ring
        · have hwk := ih hk
          have hck := le_antisymm ((M.inducedConsumption_le_inducedWealth cStar s₀ k ω).trans_eq
            hwk) (M.inducedConsumption_nonneg cStar s₀ k ω)
          rw [SavingsModel.inducedWealth_succ, hwk, hck]
          change M.returnProc (k + 1) ω * (0 - 0) + 0 = 0; ring
    have hu : ∀ x : ℝ, 0 ≤ x → M.u.eval x = ((1 - Real.exp (-x) : ℝ) : EReal) := fun _ hx ↦ by
      change boundedMarginalUtility.eval _ = _; dsimp [boundedMarginalUtility]
      simpa using mkExpShiftUtility_eval (k := 1) le_rfl zero_lt_one hx
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by
      have hck := le_antisymm ((M.inducedConsumption_le_inducedWealth cStar s₀ (k + 1) ω).trans_eq
        (hw_zero (k + 1) (by omega))) (M.inducedConsumption_nonneg cStar s₀ (k + 1) ω)
      rw [hck, hu 0 le_rfl]; simp]
    rw [zero_add, SavingsModel.cumDiscount_zero, EReal.coe_one, one_mul, hc0, hu _ (by norm_num)]
  · rw [lintegral_const]; let _ := M.instIsProbabilityMeasurePathLaw s₀.2.1 s₀.2.2; simp

/-- Alternative feasible policy `c_alt` saving `1/500` at `(9/50, false, θ₀)` and deferring
consumption in `Z₁ = true` until `t = 2`, strictly outperforming `c*`. -/
noncomputable def boundedMarginalAltPolicy :
    boundedMarginalCounterexampleModel.FeasiblePolicy where
  toFun s :=
    if s.2.1 = false then min s.1.1 (89 / 500)
    else if s.1.1 ≤ 1 / 50 then 0 else s.1.1
  measurable_toFun :=
    have hw : Measurable (fun s : boundedMarginalCounterexampleModel.StateSpace ↦ s.1.1) :=
      (continuous_subtype_val.comp continuous_fst).measurable
    Measurable.ite ((measurableSet_singleton false).preimage (measurable_fst.comp measurable_snd))
      (hw.min measurable_const)
      (Measurable.ite (measurableSet_le hw measurable_const) measurable_const hw)
  nonneg s := by
    have hw0 := boundedMarginalCounterexampleModel.nonneg_of_mem_wealthDomain s.1.2
    split_ifs <;> [exact le_min hw0 (by norm_num); exact le_rfl; exact hw0]
  le_wealth s := by
    have hw0 := boundedMarginalCounterexampleModel.nonneg_of_mem_wealthDomain s.1.2
    split_ifs <;> [exact min_le_left _ _; exact hw0; exact le_rfl]

private lemma lintegral_pathLaw_bool_two_steps (M : SavingsModel Bool 1 Unit) (z₀ : Bool)
    (F : Bool → Bool → ℝ≥0∞) :
    ∫⁻ ω, F (stateProc 1 ω) (stateProc 2 ω) ∂(M.pathLaw z₀ (StdSimplex.single 0)) =
      ∑ z₁ : Bool, ENNReal.ofReal (M.P 0 z₀ z₁) *
        ∑ z₂ : Bool, ENNReal.ofReal (M.P 0 z₁ z₂) * F z₁ z₂ := by
  let G : TrajectorySpace Bool 1 Unit → ℝ≥0∞ := fun η ↦ F (stateProc 0 η) (stateProc 1 η)
  have hm_sp (t : ℕ) : Measurable (stateProc (Z := Bool) (N := 1) (E := Unit) t) :=
    measurable_fst.comp (measurable_pi_apply t)
  have hG : Measurable G :=
    (Measurable.of_discrete (f := Function.uncurry F)).comp ((hm_sp 0).prodMk (hm_sp 1))
  change ∫⁻ ω, G (shift (ExogStep Bool 1 Unit) ω) ∂(M.pathLaw z₀ (StdSimplex.single 0)) = _
  rw [M.lintegral_pathLaw_shift_const z₀ (StdSimplex.single 0) hG]
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
  rw [subjectiveTransition_finOne]; congr 1
  set θ₁ := bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) (StdSimplex.single 0) z₀ z₁
  have hcongr : G =ᵐ[M.pathLaw z₁ θ₁]
      fun ω₁ ↦ F z₁ (stateProc 0 (shift (ExogStep Bool 1 Unit) ω₁)) :=
    (M.ae_stateProc_beliefProc_zero z₁ θ₁).mono fun ω₁ ⟨hz₁, _⟩ ↦ by dsimp only [G]; rw [hz₁]; rfl
  have hF₁ : Measurable (fun η ↦ F z₁ (stateProc 0 η)) :=
    (Measurable.of_discrete (f := F z₁)).comp (hm_sp 0)
  rw [lintegral_congr_ae hcongr]
  change ∫⁻ ω₁, (fun η ↦ F z₁ (stateProc 0 η)) (shift (ExogStep Bool 1 Unit) ω₁) ∂_ = _
  rw [M.lintegral_pathLaw_shift_const z₁ θ₁ hF₁]
  refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
  rw [subjectiveTransition_finOne]; congr 1
  set θ₂ := bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ₁ z₁ z₂
  have hcongr2 : (fun η ↦ F z₁ (stateProc 0 η)) =ᵐ[M.pathLaw z₂ θ₂] fun _ ↦ F z₁ z₂ :=
    (M.ae_stateProc_beliefProc_zero z₂ θ₂).mono fun ω₂ ⟨hz₂, _⟩ ↦ congrArg (F z₁) hz₂
  rw [lintegral_congr_ae hcongr2, lintegral_const]
  let _ := M.instIsProbabilityMeasurePathLaw z₂ θ₂; simp

private noncomputable def altPathVal (z₁ z₂ : Bool) : ℝ :=
  (1 - Real.exp (-(89 / 500 : ℝ))) +
    if z₁ then (9 / 16) * (1 - Real.exp (-(if z₂ then (1 / 5 : ℝ) else 1 / 50)))
    else (3 / 4) * (1 - Real.exp (-(1 / 500 : ℝ)))

private lemma altPathVal_nonneg (z₁ z₂ : Bool) : 0 ≤ altPathVal z₁ z₂ := by
  dsimp only [altPathVal]
  have h0 : 0 ≤ 1 - Real.exp (-(89 / 500 : ℝ)) := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num : -(89 / 500 : ℝ) ≤ 0)]
  cases z₁ <;> cases z₂ <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    linarith [Real.exp_le_one_iff.mpr (by norm_num : -(1 / 500 : ℝ) ≤ 0),
      Real.exp_le_one_iff.mpr (by norm_num : -(1 / 50 : ℝ) ≤ 0),
      Real.exp_le_one_iff.mpr (by norm_num : -(1 / 5 : ℝ) ≤ 0)]

private lemma boundedMarginalAltPolicy_path_eval {L : ℕ} (hL : 2 ≤ L)
    (ω : TrajectorySpace Bool 1 Unit) (hz0 : stateProc 0 ω = false) :
    (∑ t ∈ Finset.range (L + 1),
        ((boundedMarginalCounterexampleModel.cumDiscount t ω : ℝ) : EReal) *
          boundedMarginalCounterexampleModel.u.eval
            (boundedMarginalCounterexampleModel.inducedConsumption
              boundedMarginalAltPolicy boundedMarginalInitState t ω)) =
      ((altPathVal (stateProc 1 ω) (stateProc 2 ω) : ℝ) : EReal) := by
  set M := boundedMarginalCounterexampleModel
  set cAlt := boundedMarginalAltPolicy
  set s₀ := boundedMarginalInitState
  have heval : ∀ (r : ℝ), 0 ≤ r → ∀ (z : Bool) (θ : StdSimplex ℝ (Fin 1)),
      M.evalPolicyAt cAlt r z θ =
        if z = false then min r (89 / 500) else if r ≤ 1 / 50 then 0 else r := fun r hr _ _ ↦ by
    rw [M.evalPolicyAt_of_mem cAlt (M.mem_wealthDomain_of_nonneg_of_lt_top hr (by
      simp [M, boundedMarginalCounterexampleModel, boundedMarginalUtility,
        mkExpShiftUtility_marginalAtZero]))]
    rfl
  have hc0 : M.inducedConsumption cAlt s₀ 0 ω = 89 / 500 := by
    rw [SavingsModel.inducedConsumption_def, SavingsModel.inducedWealth_zero,
      heval _ (M.nonneg_of_mem_wealthDomain s₀.1.2), hz0]
    change min (9 / 50 : ℝ) (89 / 500) = 89 / 500; norm_num
  have hw1 : M.inducedWealth cAlt s₀ 1 ω = if stateProc 1 ω then 1 / 50 else 1 / 500 := by
    rw [SavingsModel.inducedWealth_succ, SavingsModel.inducedWealth_zero, hc0]
    change (if stateProc 1 ω then (10 : ℝ) else 1) * (9 / 50 - 89 / 500) + 0 = _
    cases stateProc 1 ω <;> norm_num
  have hc1 : M.inducedConsumption cAlt s₀ 1 ω = if stateProc 1 ω then 0 else 1 / 500 := by
    rw [SavingsModel.inducedConsumption_def, hw1, heval _ (by cases stateProc 1 ω <;> norm_num)]
    cases stateProc 1 ω <;> norm_num
  have hw2 : M.inducedWealth cAlt s₀ 2 ω =
      if stateProc 1 ω then (if stateProc 2 ω then 1 / 5 else 1 / 50) else 0 := by
    rw [SavingsModel.inducedWealth_succ, hw1, hc1]
    change (if stateProc 2 ω then (10 : ℝ) else 1) *
      ((if stateProc 1 ω then (1 / 50 : ℝ) else 1 / 500) -
        (if stateProc 1 ω then 0 else 1 / 500)) + 0 = _
    cases stateProc 1 ω <;> cases stateProc 2 ω <;> norm_num
  have hc2 : M.inducedConsumption cAlt s₀ 2 ω =
      if stateProc 1 ω then (if stateProc 2 ω then 1 / 5 else 1 / 50) else 0 := by
    rw [SavingsModel.inducedConsumption_def, hw2,
      heval _ (by cases stateProc 1 ω <;> cases stateProc 2 ω <;> norm_num)]
    cases stateProc 1 ω <;> cases stateProc 2 ω <;> norm_num
  have hw_tail : ∀ t : ℕ, 3 ≤ t → M.inducedWealth cAlt s₀ t ω = 0 := fun t ht ↦ by
    induction t with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le ht with hk | hk
      · have hk2 : k = 2 := by omega
        subst hk2; rw [SavingsModel.inducedWealth_succ, hw2, hc2]
        change M.returnProc 3 ω * (_ - _) + 0 = 0; ring
      · have hwk := ih (by omega)
        have hck := le_antisymm ((M.inducedConsumption_le_inducedWealth cAlt s₀ k ω).trans_eq hwk)
          (M.inducedConsumption_nonneg cAlt s₀ k ω)
        rw [SavingsModel.inducedWealth_succ, hwk, hck]
        change M.returnProc (k + 1) ω * (0 - 0) + 0 = 0; ring
  have hu : ∀ x : ℝ, 0 ≤ x → M.u.eval x = ((1 - Real.exp (-x) : ℝ) : EReal) := fun _ hx ↦ by
    change boundedMarginalUtility.eval _ = _; dsimp [boundedMarginalUtility]
    simpa using mkExpShiftUtility_eval (k := 1) le_rfl zero_lt_one hx
  have hsum_split : (∑ t ∈ Finset.range (L + 1),
      ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption cAlt s₀ t ω)) =
      ∑ t ∈ Finset.range 3,
        ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption cAlt s₀ t ω) := by
    rw [← Finset.sum_sdiff (Finset.range_mono (show 3 ≤ L + 1 by omega))]
    have hzero : ∑ t ∈ Finset.range (L + 1) \ Finset.range 3,
        ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption cAlt s₀ t ω) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at ht
        have hct := le_antisymm ((M.inducedConsumption_le_inducedWealth cAlt s₀ t ω).trans_eq
          (hw_tail t ht.2)) (M.inducedConsumption_nonneg cAlt s₀ t ω)
        rw [hct, hu 0 le_rfl]; simp
    rw [hzero, zero_add]
  have hd1 : M.cumDiscount 1 ω = 3 / 4 := by
    simp [SavingsModel.cumDiscount_def, M, boundedMarginalCounterexampleModel]
  have hd2 : M.cumDiscount 2 ω = 9 / 16 := by
    rw [SavingsModel.cumDiscount_succ, hd1]
    change (3 / 4 : ℝ) * (3 / 4) = 9 / 16; norm_num
  rw [hsum_split, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    SavingsModel.cumDiscount_zero, hd1, hd2, hc0, hc1, hc2, hu _ (by norm_num)]
  dsimp only [altPathVal]
  cases stateProc 1 ω <;> cases stateProc 2 ω <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    rw [hu _ (by norm_num), hu _ (by norm_num)] <;>
    simp only [neg_zero, Real.exp_zero, sub_self, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] <;> ring

/-- Exact finite-horizon utility of `boundedMarginalAltPolicy` at `s₀ = (9/50, false, θ₀)` for
every `L ≥ 2`. -/
theorem finiteHorizonUtility_boundedMarginalAltPolicy_at_w0 {L : ℕ} (hL : 2 ≤ L) :
    boundedMarginalCounterexampleModel.finiteHorizonUtility
        boundedMarginalAltPolicy boundedMarginalInitState L =
      (((1 - Real.exp (-(89 / 500 : ℝ))) +
        (99 / 100) * (3 / 4) * (1 - Real.exp (-(1 / 500 : ℝ))) +
        (1 / 100) * (3 / 4) *
          ((9 / 10) * (3 / 4) * (1 - Real.exp (-(1 / 50 : ℝ))) +
           (1 / 10) * (3 / 4) * (1 - Real.exp (-(1 / 5 : ℝ)))) : ℝ) : EReal) := by
  set M := boundedMarginalCounterexampleModel
  set cAlt := boundedMarginalAltPolicy
  set s₀ := boundedMarginalInitState
  have htot_nn : 0 ≤ (1 - Real.exp (-(89 / 500 : ℝ))) +
      (99 / 100) * (3 / 4) * (1 - Real.exp (-(1 / 500 : ℝ))) +
      (1 / 100) * (3 / 4) *
        ((9 / 10) * (3 / 4) * (1 - Real.exp (-(1 / 50 : ℝ))) +
         (1 / 10) * (3 / 4) * (1 - Real.exp (-(1 / 5 : ℝ)))) := by
    have ha : 0 ≤ 1 - Real.exp (-(89 / 500 : ℝ)) := by
      linarith [Real.exp_le_one_iff.mpr (by norm_num : -(89 / 500 : ℝ) ≤ 0)]
    have hb : 0 ≤ 1 - Real.exp (-(1 / 500 : ℝ)) := by
      linarith [Real.exp_le_one_iff.mpr (by norm_num : -(1 / 500 : ℝ) ≤ 0)]
    have hc : 0 ≤ 1 - Real.exp (-(1 / 50 : ℝ)) := by
      linarith [Real.exp_le_one_iff.mpr (by norm_num : -(1 / 50 : ℝ) ≤ 0)]
    have hd : 0 ≤ 1 - Real.exp (-(1 / 5 : ℝ)) := by
      linarith [Real.exp_le_one_iff.mpr (by norm_num : -(1 / 5 : ℝ) ≤ 0)]
    positivity
  refine finiteHorizonUtility_eq_coe_of_ae_nonneg M cAlt s₀ L
    (fun ω ↦ altPathVal (stateProc 1 ω) (stateProc 2 ω))
    (fun ω ↦ altPathVal_nonneg _ _) ?_ htot_nn ?_
  · filter_upwards [M.ae_stateProc_beliefProc_zero s₀.2.1 s₀.2.2] with ω ⟨hz0, _⟩
    exact boundedMarginalAltPolicy_path_eval hL ω hz0
  · change ∫⁻ ω, ENNReal.ofReal (altPathVal (stateProc 1 ω) (stateProc 2 ω))
      ∂(M.pathLaw false (StdSimplex.single 0)) = _
    rw [lintegral_pathLaw_bool_two_steps M false fun z₁ z₂ ↦ ENNReal.ofReal (altPathVal z₁ z₂)]
    simp only [Fintype.sum_bool, M, boundedMarginalCounterexampleModel, boundedMarginalP,
      Matrix.of_apply]
    have hnn1 : 0 ≤ (1 / 100 : ℝ) *
        ((1 / 10) * altPathVal true true + (9 / 10) * altPathVal true false) :=
      mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (altPathVal_nonneg _ _))
        (mul_nonneg (by norm_num) (altPathVal_nonneg _ _)))
    have hnn0 : 0 ≤ (99 / 100 : ℝ) *
        ((1 / 100) * altPathVal false true + (99 / 100) * altPathVal false false) :=
      mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (altPathVal_nonneg _ _))
        (mul_nonneg (by norm_num) (altPathVal_nonneg _ _)))
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 10),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9 / 10),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (altPathVal_nonneg _ _))
        (mul_nonneg (by norm_num) (altPathVal_nonneg _ _)),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 100),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 100),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 99 / 100),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (altPathVal_nonneg _ _))
        (mul_nonneg (by norm_num) (altPathVal_nonneg _ _)),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 99 / 100), ← ENNReal.ofReal_add hnn1 hnn0]
    congr 1; simp only [altPathVal, ite_true, ite_false, Bool.false_eq_true]; ring

/-- Strict finite-horizon utility domination: `V_{c*, L}(s₀) < V_{c_alt, L}(s₀)` for `L ≥ 2`. -/
theorem finiteHorizonUtility_boundedMarginalOptimalPolicy_lt_alt {L : ℕ} (hL : 2 ≤ L) :
    boundedMarginalCounterexampleModel.finiteHorizonUtility
        boundedMarginalOptimalPolicy.toFeasiblePolicy boundedMarginalInitState L <
      boundedMarginalCounterexampleModel.finiteHorizonUtility
        boundedMarginalAltPolicy boundedMarginalInitState L := by
  rw [finiteHorizonUtility_boundedMarginalOptimalPolicy_at_w0 L,
    finiteHorizonUtility_boundedMarginalAltPolicy_at_w0 hL, EReal.coe_lt_coe_iff]
  have h89 := exp_neg_le_one_sub_add_half_sq (x := 89 / 500) (by norm_num)
  have h1_500_ub := exp_neg_le_one_sub_add_half_sq (x := 1 / 500) (by norm_num)
  have h1_50_ub := exp_neg_le_one_sub_add_half_sq (x := 1 / 50) (by norm_num)
  have h1_5_ub := exp_neg_le_one_sub_add_half_sq (x := 1 / 5) (by norm_num)
  have h90_eq : Real.exp (-(9 / 50 : ℝ)) =
      Real.exp (-(89 / 500 : ℝ)) * Real.exp (-(1 / 500 : ℝ)) := by
    rw [← Real.exp_add]; ring_nf
  have hloss : (1 - Real.exp (-(9 / 50 : ℝ))) - (1 - Real.exp (-(89 / 500 : ℝ))) ≤
      (1 - 89 / 500 + (89 / 500 : ℝ) ^ 2 / 2) * (1 / 500) := by
    rw [show (1 - Real.exp (-(9 / 50 : ℝ))) - (1 - Real.exp (-(89 / 500 : ℝ))) =
        Real.exp (-(89 / 500 : ℝ)) * (1 - Real.exp (-(1 / 500 : ℝ))) by rw [h90_eq]; ring]
    have h1_sub : 1 - Real.exp (-(1 / 500 : ℝ)) ≤ 1 / 500 := by
      linarith [one_sub_le_exp_neg (1 / 500)]
    have h1_nn : 0 ≤ 1 - Real.exp (-(1 / 500 : ℝ)) := by
      linarith [Real.exp_le_one_iff.mpr (by norm_num : -(1 / 500 : ℝ) ≤ 0)]
    exact mul_le_mul h89 h1_sub h1_nn (by norm_num)
  linarith

/-- `c*` fails to overtake `boundedMarginalAltPolicy`, refuting clamped Proposition 2.1 and
Theorem 2.1(2) when `u'(0) < ∞`. -/
theorem boundedMarginalOptimalPolicy_not_overtakes_alt :
    ¬ boundedMarginalCounterexampleModel.Overtakes
        boundedMarginalOptimalPolicy.toFeasiblePolicy boundedMarginalAltPolicy := by
  intro hov
  have hle := hov boundedMarginalInitState
  set δ : ℝ :=
    ((1 - Real.exp (-(89 / 500 : ℝ))) +
      (99 / 100) * (3 / 4) * (1 - Real.exp (-(1 / 500 : ℝ))) +
      (1 / 100) * (3 / 4) *
        ((9 / 10) * (3 / 4) * (1 - Real.exp (-(1 / 50 : ℝ))) +
         (1 / 10) * (3 / 4) * (1 - Real.exp (-(1 / 5 : ℝ))))) -
    (1 - Real.exp (-(9 / 50 : ℝ)))
  have hδ_pos : 0 < δ := by
    have hlt := finiteHorizonUtility_boundedMarginalOptimalPolicy_lt_alt (L := 2) le_rfl
    rw [finiteHorizonUtility_boundedMarginalOptimalPolicy_at_w0 2,
      finiteHorizonUtility_boundedMarginalAltPolicy_at_w0 le_rfl, EReal.coe_lt_coe_iff] at hlt
    dsimp only [δ]; linarith
  have hev : (fun L : ℕ ↦
      boundedMarginalCounterexampleModel.finiteHorizonUtility
        boundedMarginalAltPolicy boundedMarginalInitState L -
      boundedMarginalCounterexampleModel.finiteHorizonUtility
        boundedMarginalOptimalPolicy.toFeasiblePolicy boundedMarginalInitState L)
      =ᶠ[atTop] fun _ ↦ (δ : EReal) := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    rw [finiteHorizonUtility_boundedMarginalAltPolicy_at_w0 hL,
      finiteHorizonUtility_boundedMarginalOptimalPolicy_at_w0 L, ← EReal.coe_sub]
  rw [Filter.limsup_congr hev, Filter.limsup_const, EReal.coe_nonpos] at hle
  linarith

/-- Consequently, `c*` is not optimal despite satisfying both `EulerCondition` and
`TransversalityCondition`. -/
theorem boundedMarginalOptimalPolicy_not_isOptimalPolicy :
    ¬ boundedMarginalCounterexampleModel.IsOptimalPolicy
        boundedMarginalOptimalPolicy.toFeasiblePolicy :=
  fun hopt ↦ boundedMarginalOptimalPolicy_not_overtakes_alt (hopt boundedMarginalAltPolicy)

end Counterexample1

/-! ## Counterexample 2: Missing `u.marginalInf = 0` Hypothesis in Proposition 3.3 -/

section Counterexample2

/-- Valid `UtilityFn` (`u(c) = c/2 - exp(-c)`, `u(0) = -1`) with `u'(c) → 1/2 > 0`. -/
noncomputable def positiveInfMarginalUtility : UtilityFn :=
  mkExpShiftUtility 0 (1 / 2) (by norm_num) (by norm_num)

/-- Single-state `SavingsModel Unit 1 Unit` with `positiveInfMarginalUtility`, `β = 1/10`,
`R = 1`, and `Y = 1` where the borrowing constraint binds for all `w ≥ 0`. -/
noncomputable def neverBindingModel : SavingsModel Unit 1 Unit where
  P _ := Matrix.of fun _ _ ↦ (1 : ℝ)
  stochastic_P _ := by
    rw [ProbabilityTheory.isStochasticMatrix_iff]
    exact ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp⟩
  π := Measure.dirac ()
  prob_π := inferInstance
  u := positiveInfMarginalUtility
  β _ _ := 1 / 10
  R _ _ := 1
  Y _ _ := 1
  measurable_β _ := measurable_const
  measurable_R _ := measurable_const
  measurable_Y _ := measurable_const
  nonneg_β _ _ := by norm_num
  nonneg_R _ _ := zero_le_one
  nonneg_Y _ _ := zero_le_one

/-- `neverBindingModel` satisfies `FiniteExpectationAssump`. -/
theorem neverBindingModel_finiteExpectationAssump :
    neverBindingModel.FiniteExpectationAssump := by
  let _ := neverBindingModel.prob_π
  refine ⟨fun _ _ ↦ by dsimp [neverBindingModel]; norm_num, fun _ _ ↦ one_pos,
    fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl, fun _ ↦ Integrable.of_finite,
    fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
  · dsimp [neverBindingModel]
    rw [lintegral_dirac' _ measurable_const, positiveInfMarginalUtility.marginal_of_pos one_pos]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- `neverBindingModel` satisfies `UniformSpectralAssumpInFamily` (`P* = P_0 ∈ 𝒫`). -/
theorem neverBindingModel_uniformSpectralAssumpInFamily :
    neverBindingModel.UniformSpectralAssumpInFamily := by
  refine ⟨0, ?_, ?_, fun i ↦ by fin_cases i; exact fosd_refl _, fun α ↦ ?_⟩
  · rw [Matrix.isIrreducible_iff_exists_pow_pos (neverBindingModel.stochastic_P 0).nonneg]
    exact fun _ _ ↦ ⟨1, one_pos, by simp [neverBindingModel]⟩
  · intro _ _ _ _ _; simp [Matrix.mulVec, dotProduct, neverBindingModel]
  · have hA_irr : (neverBindingModel.P 0 * neverBindingModel.diagMat α).IsIrreducible := by
      have hnn : ∀ z z', 0 ≤ (neverBindingModel.P 0 * neverBindingModel.diagMat α) z z' :=
        fun _ _ ↦ by
          rw [Matrix.mul_apply, Fintype.sum_unique, SavingsModel.diagMat_apply_self]
          exact mul_nonneg (by simp [neverBindingModel])
            (neverBindingModel_finiteExpectationAssump.diagEntry_pos α () |>.le)
      rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
      refine fun _ _ ↦ ⟨1, one_pos, ?_⟩
      rw [pow_one, Matrix.mul_apply, Fintype.sum_unique, SavingsModel.diagMat_apply_self]
      exact mul_pos (by simp [neverBindingModel])
        (neverBindingModel_finiteExpectationAssump.diagEntry_pos α ())
    refine spectralRadius_lt_one_of_isIrreducible_mulVec hA_irr (w := fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) fun z ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_unique,
      neverBindingModel.mulVec_diagMat]
    fin_cases α <;>
      simp [neverBindingModel, SavingsModel.diagEntry_zero, SavingsModel.diagEntry_one] <;>
      norm_num

/-- `neverBindingModel` satisfies `UniformSpectralAssump`. -/
theorem neverBindingModel_uniformSpectralAssump :
    neverBindingModel.UniformSpectralAssump :=
  neverBindingModel_uniformSpectralAssumpInFamily.toUniformSpectralAssump

/-- For every candidate policy `c` in `neverBindingModel`, `g_c ≤ 3/20`. -/
theorem neverBindingModel_expectedNextMarginal_le (c : neverBindingModel.CandidatePolicy)
    (ξ : ℝ) (w : neverBindingModel.wealthDomain) (z : Unit) (θ : StdSimplex ℝ (Fin 1)) :
    neverBindingModel.expectedNextMarginal c ξ w z θ ≤ ENNReal.ofReal (3 / 20) := by
  rw [SavingsModel.expectedNextMarginal_def, Fintype.sum_unique]
  have hp : subjectiveTransition neverBindingModel.P θ z () = 1 := by
    rw [subjectiveTransition_finOne]; rfl
  rw [hp, ENNReal.ofReal_one, one_mul]
  change ∫⁻ ε', ENNReal.ofReal (1 / 10 * 1) * neverBindingModel.evalMarginalPolicy c _ () _
    ∂(Measure.dirac ()) ≤ ENNReal.ofReal (3 / 20)
  rw [lintegral_dirac' _ Measurable.of_discrete]
  have hm0 : positiveInfMarginalUtility.marginalAtZero = ENNReal.ofReal (3 / 2) := by
    dsimp [positiveInfMarginalUtility]
    simpa [one_div] using
      (mkExpShiftUtility_marginalAtZero (k := 0) (a := 1 / 2) (by norm_num) (by norm_num) : _)
      |>.trans (by congr 1; norm_num)
  calc ENNReal.ofReal (1 / 10 * 1) * neverBindingModel.evalMarginalPolicy c _ () _
      ≤ ENNReal.ofReal (1 / 10 * 1) * ENNReal.ofReal (3 / 2) :=
        mul_le_mul_of_nonneg_left
          ((neverBindingModel.evalMarginalPolicy_le_marginalAtZero c _ _ _).trans_eq hm0) bot_le
    _ = ENNReal.ofReal (3 / 20) := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num

/-- Under `neverBindingModel`, `(T c)(w, z, θ) = w` for all `c ∈ 𝒞` and all `(w, z, θ) ∈ S`. -/
theorem neverBindingModel_timeIter_eq_wealth (c : neverBindingModel.CandidatePolicy)
    (s : neverBindingModel.StateSpace) :
    neverBindingModel.timeIter neverBindingModel_finiteExpectationAssump c s = s.1.1 := by
  rw [SavingsModel.timeIter_eq_iff]
  refine ⟨neverBindingModel.nonneg_of_mem_wealthDomain s.1.2, le_rfl, ?_⟩
  have hmarg_gt : ENNReal.ofReal (3 / 20) < neverBindingModel.u.marginal s.1.1 := by
    have hmarg_eq : neverBindingModel.u.marginal s.1.1 =
        ENNReal.ofReal (1 / 2 + Real.exp (-s.1.1)) := by
      change positiveInfMarginalUtility.marginal s.1.1 = _
      dsimp [positiveInfMarginalUtility]
      exact mkExpShiftUtility_marginal _ _ (neverBindingModel.nonneg_of_mem_wealthDomain s.1.2)
    rw [hmarg_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [Real.exp_pos (-s.1.1)])
  have hexp_lt := lt_of_le_of_lt
    (neverBindingModel_expectedNextMarginal_le c s.1.1 s.1 s.2.1 s.2.2) hmarg_gt
  rw [SavingsModel.eulerRHS_def, max_eq_right hexp_lt.le, min_eq_left
    ((neverBindingModel.u.marginal_antitone (neverBindingModel.nonneg_of_mem_wealthDomain
      s.1.2)).trans_eq neverBindingModel.u.marginal_zero)]

/-- Refutation of Proposition 3.3: no finite threshold `wBar : ℝ` satisfies
`T c(w, (), θ₀) = w ↔ w ≤ wBar`. -/
theorem neverBindingModel_not_exists_binding_threshold (c : neverBindingModel.CandidatePolicy) :
    ¬ ∃ wBar : ℝ, ∀ w : neverBindingModel.wealthDomain,
      neverBindingModel.timeIter neverBindingModel_finiteExpectationAssump c
        (w, (), StdSimplex.single 0) = w.1 ↔ w.1 ≤ wBar := by
  rintro ⟨wBar, hw⟩
  let w₀ : ℝ := max wBar 0 + 1
  have hw₀_mem := neverBindingModel.mem_wealthDomain_of_pos
    (add_pos_of_nonneg_of_pos (le_max_right wBar 0) zero_lt_one)
  have h1 := (hw ⟨w₀, hw₀_mem⟩).mp
    (neverBindingModel_timeIter_eq_wealth c (⟨w₀, hw₀_mem⟩, (), StdSimplex.single 0))
  exact (lt_of_le_of_lt (le_max_left wBar 0) (lt_add_one _)).not_ge h1

/-- Specifically, the optimal policy `c*` of `neverBindingModel` admits no finite threshold. -/
theorem neverBindingModel_optimalPolicy_not_exists_binding_threshold :
    let cStar := neverBindingModel.optimalPolicy
      neverBindingModel_finiteExpectationAssump neverBindingModel_uniformSpectralAssump
    ¬ ∃ wBar : ℝ, ∀ w : neverBindingModel.wealthDomain,
      cStar (w, (), StdSimplex.single 0) = w.1 ↔ w.1 ≤ wBar := by
  intro cStar ⟨wBar, hw⟩
  refine neverBindingModel_not_exists_binding_threshold cStar ⟨wBar, fun w ↦ ?_⟩
  have hfix := congrArg (fun p : neverBindingModel.CandidatePolicy ↦ p (w, (), StdSimplex.single 0))
    (neverBindingModel.optimalPolicy_fixedPoint
      neverBindingModel_finiteExpectationAssump neverBindingModel_uniformSpectralAssump)
  change neverBindingModel.timeIter neverBindingModel_finiteExpectationAssump cStar
      (w, (), StdSimplex.single 0) = cStar (w, (), StdSimplex.single 0) at hfix
  rw [hfix]; exact hw w

/-- Moreover, `min(𝔼[β̂ R̂ (u' ∘ c)(Ŷ, Ẑ, θ̂)], u'(0)) < u.marginalInf` lies outside
the domain of `(u')⁻¹`. -/
theorem neverBindingModel_threshold_rhs_lt_marginalInf (c : neverBindingModel.CandidatePolicy)
    (z : Unit) (θ : StdSimplex ℝ (Fin 1)) :
    let w0 : neverBindingModel.wealthDomain :=
      ⟨0, neverBindingModel.mem_wealthDomain_of_nonneg_of_lt_top le_rfl (by
        simp [neverBindingModel, positiveInfMarginalUtility, mkExpShiftUtility_marginalAtZero])⟩
    min (neverBindingModel.expectedNextMarginal c 0 w0 z θ)
        neverBindingModel.u.marginalAtZero < neverBindingModel.u.marginalInf := by
  intro w0
  refine (min_le_left _ _).trans_lt ((neverBindingModel_expectedNextMarginal_le c 0 w0 z θ).trans_lt
    ?_)
  change ENNReal.ofReal (3 / 20) < positiveInfMarginalUtility.marginalInf
  rw [positiveInfMarginalUtility, mkExpShiftUtility_marginalInf]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Counterexample2

/-! ## Counterexample 3: Unclamped FOC, Section 4.2 Discrepancies & CRRA Exponent Check -/

section Counterexample3

/-- Low-wealth state `(1/100, true, single 0)` in `boundedMarginalCounterexampleModel` where
`c* = 0` and Eq. (5) holds while `u'(c_t) < 𝔼_t[β̂ R̂ u'(c_{t+1})]`. -/
noncomputable def boundedMarginalLowTrueState : boundedMarginalCounterexampleModel.StateSpace :=
  (⟨1 / 100, boundedMarginalCounterexampleModel.mem_wealthDomain_of_pos (by norm_num)⟩,
    true, StdSimplex.single 0)

private lemma boundedMarginal_expectedNextMarginal_at_low_true_gt (ξ : ℝ) (hξ0 : 0 ≤ ξ)
    (hξw : ξ ≤ 1 / 100) :
    ENNReal.ofReal (5373 / 4000) ≤
      boundedMarginalCounterexampleModel.expectedNextMarginal
        boundedMarginalOptimalPolicy ξ boundedMarginalLowTrueState.1
        boundedMarginalLowTrueState.2.1 boundedMarginalLowTrueState.2.2 := by
  set M := boundedMarginalCounterexampleModel
  set cStar := boundedMarginalOptimalPolicy
  set sLow := boundedMarginalLowTrueState
  rw [SavingsModel.expectedNextMarginal_def, Fintype.sum_bool]
  have hbranch : ∀ (z' : Bool) (r cap : ℝ), 0 ≤ cap →
      r = M.β z' () * M.R z' () →
      M.R z' () * (1 / 100 - ξ) + M.Y z' () ≤ cap →
      ENNReal.ofReal r * ENNReal.ofReal (1 - cap) ≤
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.evalMarginalPolicy cStar (M.R z' ε' * (sLow.1.1 - ξ) + M.Y z' ε') z'
            (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) sLow.2.2 sLow.2.1 z')
          ∂M.π := fun z' r cap hcap hr hle ↦ by
    have hy_nn : 0 ≤ M.R z' () * (1 / 100 - ξ) + M.Y z' () :=
      add_nonneg (mul_nonneg (M.nonneg_R z' ()) (sub_nonneg.mpr hξw)) (M.nonneg_Y z' ())
    have hy_mem := M.mem_wealthDomain_of_nonneg_of_lt_top hy_nn (by
      simp [M, boundedMarginalCounterexampleModel, boundedMarginalUtility,
        mkExpShiftUtility_marginalAtZero])
    let θ' := bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) sLow.2.2 sLow.2.1 z'
    have hm : ENNReal.ofReal (1 - cap) ≤
        M.evalMarginalPolicy cStar (M.R z' () * (1 / 100 - ξ) + M.Y z' ()) z' θ' := by
      rw [M.evalMarginalPolicy_of_mem _ hy_mem]
      refine le_trans ?_ (M.u.marginal_antitone ((cStar.le_wealth (⟨_, hy_mem⟩, z', θ')).trans hle))
      rw [show M.u = boundedMarginalUtility from rfl, boundedMarginalUtility,
        mkExpShiftUtility_marginal _ _ hcap, zero_add]
      exact ENNReal.ofReal_le_ofReal (one_sub_le_exp_neg cap)
    change _ ≤ ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
      M.evalMarginalPolicy cStar (M.R z' ε' * (sLow.1.1 - ξ) + M.Y z' ε') z' θ'
      ∂(Measure.dirac ())
    rw [lintegral_dirac' _ Measurable.of_discrete, hr]
    exact mul_le_mul_of_nonneg_left hm bot_le
  have ht := hbranch true (3 / 4 * 10) (1 / 10) (by norm_num) rfl
    (by dsimp [M, boundedMarginalCounterexampleModel]; linarith)
  have hf := hbranch false (3 / 4 * 1) (1 / 100) (by norm_num) rfl
    (by dsimp [M, boundedMarginalCounterexampleModel]; linarith)
  have hp_t : subjectiveTransition M.P sLow.2.2 sLow.2.1 true = 1 / 10 := by
    change subjectiveTransition (fun _ ↦ boundedMarginalP) (StdSimplex.single 0) true true = _
    rw [subjectiveTransition_finOne]; rfl
  have hp_f : subjectiveTransition M.P sLow.2.2 sLow.2.1 false = 9 / 10 := by
    change subjectiveTransition (fun _ ↦ boundedMarginalP) (StdSimplex.single 0) true false = _
    rw [subjectiveTransition_finOne]; rfl
  have hsum_eq :
      ENNReal.ofReal (1 / 10) * (ENNReal.ofReal (3 / 4 * 10) * ENNReal.ofReal (1 - 1 / 10)) +
        ENNReal.ofReal (9 / 10) * (ENNReal.ofReal (3 / 4 * 1) * ENNReal.ofReal (1 - 1 / 100)) =
      ENNReal.ofReal (5373 / 4000) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [← hsum_eq, hp_t, hp_f]
  exact add_le_add (mul_le_mul_of_nonneg_left ht bot_le) (mul_le_mul_of_nonneg_left hf bot_le)

/-- At `sLow = (1/100, true, θ₀)`, the fixed point `c*` chooses zero consumption (`c* = 0`). -/
theorem boundedMarginalOptimalPolicy_at_low_true :
    boundedMarginalOptimalPolicy boundedMarginalLowTrueState = 0 := by
  set M := boundedMarginalCounterexampleModel
  set cStar := boundedMarginalOptimalPolicy
  set sLow := boundedMarginalLowTrueState
  have hfix := congrArg (fun p : M.CandidatePolicy ↦ p sLow) (M.optimalPolicy_fixedPoint
    boundedMarginalCounterexampleModel_finiteExpectationAssump
    boundedMarginalCounterexampleModel_uniformSpectralAssump)
  change M.timeIter boundedMarginalCounterexampleModel_finiteExpectationAssump cStar sLow =
    cStar sLow at hfix
  rw [← hfix, M.timeIter_eq_iff]
  refine ⟨le_rfl, by dsimp [sLow, boundedMarginalLowTrueState]; norm_num, ?_⟩
  have hgt : M.u.marginalAtZero < M.expectedNextMarginal cStar 0 sLow.1 sLow.2.1 sLow.2.2 := by
    refine lt_of_lt_of_le ?_
      (boundedMarginal_expectedNextMarginal_at_low_true_gt 0 le_rfl (by norm_num))
    change boundedMarginalUtility.marginalAtZero < ENNReal.ofReal (5373 / 4000)
    rw [boundedMarginalUtility, mkExpShiftUtility_marginalAtZero, zero_add]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  rw [SavingsModel.eulerRHS_def, max_eq_left ((M.u.marginal_antitone
    (M.nonneg_of_mem_wealthDomain sLow.1.2)).trans_eq M.u.marginal_zero |>.trans hgt.le),
    min_eq_right hgt.le, M.u.marginal_zero]

/-- Explicit refutation at `(1/100, true, θ₀)` of the unclamped Euler inequality used in the
sufficiency argument: `EulerCondition` holds everywhere, yet
`u'(c_t) < 𝔼_t[β̂ R̂ u'(c_{t+1})]` at `(1/100, true, θ₀)`. -/
theorem boundedMarginalOptimalPolicy_euler_and_strict_unclamped_at_low_true :
    boundedMarginalCounterexampleModel.EulerCondition boundedMarginalOptimalPolicy ∧
      boundedMarginalCounterexampleModel.u.marginal
          (boundedMarginalOptimalPolicy boundedMarginalLowTrueState) <
        boundedMarginalCounterexampleModel.expectedNextMarginal
          boundedMarginalOptimalPolicy
          (boundedMarginalOptimalPolicy boundedMarginalLowTrueState)
          boundedMarginalLowTrueState.1 boundedMarginalLowTrueState.2.1
          boundedMarginalLowTrueState.2.2 := by
  refine ⟨boundedMarginalOptimalPolicy_euler, ?_⟩
  rw [boundedMarginalOptimalPolicy_at_low_true, UtilityFn.marginal_zero]
  refine lt_of_lt_of_le ?_
    (boundedMarginal_expectedNextMarginal_at_low_true_gt 0 le_rfl (by norm_num))
  change boundedMarginalUtility.marginalAtZero < ENNReal.ofReal (5373 / 4000)
  rw [boundedMarginalUtility, mkExpShiftUtility_marginalAtZero, zero_add]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

private lemma sum_macroRegime (f : MacroRegime → ℝ) :
    (∑ z : MacroRegime, f z) = f .expansion + f .recession := by
  rw [Fintype.sum_equiv MacroRegime.equivBool f (fun b ↦ f (.ofBool b))
    (fun x ↦ by cases x <;> rfl), Fintype.sum_bool]
  rfl

private lemma not_uniformSpectralAssumpInFamily_of_P {E : Type*} [MeasurableSpace E]
    (M : SavingsModel MacroRegime 2 E) (hP : M.P = calibratedP) :
    ¬ M.UniformSpectralAssumpInFamily := by
  rintro ⟨i₀, _, _, hfosd, _⟩
  let h : MacroRegime → ℝ := fun z ↦ match z with | .recession => 0 | .expansion => 1
  have hmono : Monotone h := fun a b hab ↦ by
    cases a <;> cases b <;> simp only [h] <;> try exact le_rfl
    · norm_num
    · exact absurd hab (by decide : ¬ MacroRegime.expansion ≤ .recession)
  have hp0 : M.P 0 = calibratedP1 := by rw [hP]; rfl
  have hp1 : M.P 1 = calibratedP2 := by rw [hP]; rfl
  fin_cases i₀
  · have h1 := hfosd 1 hmono .expansion
    change (M.P 1 *ᵥ h) .expansion ≤ (M.P 0 *ᵥ h) .expansion at h1
    rw [hp1, hp0, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      sum_macroRegime, sum_macroRegime] at h1
    have h11 : calibratedP1 .expansion .expansion = 8 / 10 := rfl
    have h12 : calibratedP1 .expansion .recession = 2 / 10 := rfl
    have h21 : calibratedP2 .expansion .expansion = 9855 / 10000 := rfl
    have h22 : calibratedP2 .expansion .recession = 145 / 10000 := rfl
    have he : h .expansion = 1 := rfl
    have hr : h .recession = 0 := rfl
    rw [h11, h12, h21, h22, he, hr] at h1
    norm_num at h1
  · have h0 := hfosd 0 hmono .recession
    change (M.P 0 *ᵥ h) .recession ≤ (M.P 1 *ᵥ h) .recession at h0
    rw [hp0, hp1, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      sum_macroRegime, sum_macroRegime] at h0
    have h11 : calibratedP1 .recession .expansion = 3 / 10 := rfl
    have h12 : calibratedP1 .recession .recession = 7 / 10 := rfl
    have h21 : calibratedP2 .recession .expansion = 968 / 10000 := rfl
    have h22 : calibratedP2 .recession .recession = 9032 / 10000 := rfl
    have he : h .expansion = 1 := rfl
    have hr : h .recession = 0 := rfl
    rw [h11, h12, h21, h22, he, hr] at h0
    norm_num at h0

/-- In Section 4.2, `UniformSpectralAssumpInFamily` fails (`P₁, P₂` are
FOSD-incomparable), whereas `calibratedBayesianModel_uniformSpectralAssump` holds with
`P* ∉ {P₁, P₂}` (`calibratedPStar_not_mem_candidates`). -/
theorem calibratedBayesianModel_not_uniformSpectralAssumpInFamily :
    ¬ calibratedBayesianModel.UniformSpectralAssumpInFamily ∧
      (∀ i : Fin 2, calibratedP i ≠ calibratedPStar) ∧
      calibratedBayesianModel.UniformSpectralAssump :=
  ⟨not_uniformSpectralAssumpInFamily_of_P calibratedBayesianModel calibratedBayesianModel_P,
    calibratedPStar_not_mem_candidates, calibratedBayesianModel_uniformSpectralAssump⟩

/-- In Section 4.2, continuous `calibratedContinuousBayesianModel` also violates
`UniformSpectralAssumpInFamily` while satisfying `UniformSpectralAssump`. -/
theorem calibratedContinuousBayesianModel_not_uniformSpectralAssumpInFamily :
    ¬ calibratedContinuousBayesianModel.UniformSpectralAssumpInFamily ∧
      (∀ i : Fin 2, calibratedP i ≠ calibratedPStar) ∧
      calibratedContinuousBayesianModel.UniformSpectralAssump :=
  ⟨not_uniformSpectralAssumpInFamily_of_P calibratedContinuousBayesianModel
      calibratedContinuousBayesianModel_P,
    calibratedPStar_not_mem_candidates, calibratedContinuousBayesianModel_uniformSpectralAssump⟩

/-- Expected discounted returns `D_α(z) = 𝔼_z[β R^α]` on `calibratedBayesianModel` are monotone
in `z` for both `α ∈ {0, 1}` even though the underlying Section 4.2 return formula violates
pointwise `mono_R` at `ε^R = 1` (for continuous `calibratedContinuousBayesianModel`, see
`calibratedContinuousBayesianModel_diagEntry_mono` in `EndogenousGrid.lean`). -/
theorem calibratedBayesianModel_diagEntry_mono (α : Fin 2) :
    Monotone (calibratedBayesianModel.diagEntry α) :=
  calibratedBayesianModel_finiteExpectationAssump.diagEntry_mono α

/-- Utility `u(c) = 1 - exp(-c)` on `(0, ∞)` with a discontinuous spike `u(0) = 2`,
satisfying all `(0, ∞)` smoothness properties of `UtilityFn` while failing
`continuousWithinAt_zero`. -/
noncomputable def discontAtZeroUtility (c : ℝ) : ℝ :=
  if 0 < c then 1 - Real.exp (-c) else 2

/-- Necessity witness for `UtilityFn.continuousWithinAt_zero`: dropping right-continuity at `0`
causes the limit as `c → 0⁺` to disagree with `atZero`. -/
theorem discontAtZeroUtility_fails_continuousWithinAt_zero :
    ¬ Tendsto (fun c : ℝ ↦ ((discontAtZeroUtility c : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((discontAtZeroUtility 0 : ℝ) : EReal)) := by
  intro ht
  have ht0 : Tendsto (fun c : ℝ ↦ ((1 - Real.exp (-c) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((0 : ℝ) : EReal)) := by
    have hcont : Continuous (fun c : ℝ ↦ 1 - Real.exp (-c)) :=
      continuous_const.sub (Real.continuous_exp.comp continuous_neg)
    have hreal : Tendsto (fun c : ℝ ↦ 1 - Real.exp (-c)) (𝓝[>] 0) (𝓝 (1 - Real.exp (-0))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using EReal.tendsto_coe.mpr hreal
  have ht' : Tendsto (fun c : ℝ ↦ ((1 - Real.exp (-c) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((discontAtZeroUtility 0 : ℝ) : EReal)) :=
    ht.congr' (eventually_mem_nhdsWithin.mono fun _ hc ↦ by
      rw [Set.mem_Ioi] at hc
      simp [discontAtZeroUtility, hc])
  have heq := tendsto_nhds_unique ht' ht0
  have hval : discontAtZeroUtility 0 = 2 := by simp [discontAtZeroUtility]
  rw [hval, EReal.coe_eq_coe_iff] at heq
  norm_num at heq

/-- Without `continuousWithinAt_zero`, a smooth strictly increasing strictly concave function on
`(0, ∞)` with a spike at `0` fails concavity on `[0, ∞)` (and breaks utility maximization). -/
theorem discontAtZeroUtility_not_concave :
    discontAtZeroUtility ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2) <
      (1 / 2 : ℝ) * discontAtZeroUtility 0 + (1 / 2 : ℝ) * discontAtZeroUtility 2 := by
  simp only [mul_zero, zero_add, discontAtZeroUtility]
  have h0 : ¬ (0 : ℝ) < 0 := lt_irrefl 0
  have h1 : (0 : ℝ) < 1 / 2 * 2 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  simp only [h0, h1, h2, ↓reduceIte]
  have hexp2 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp1 : 0 < Real.exp (-(1 / 2 * 2 : ℝ)) := Real.exp_pos _
  linarith

/-- Pointwise monotonicity `mono_R` fails on `calibratedPortfolioReturn` (witnessed at `ε^R = 1`).
-/
theorem calibratedPortfolioReturn_not_monotone :
    ¬ (∀ εR : ℝ, Monotone fun z ↦ calibratedPortfolioReturn z εR) := fun hmono ↦
  (not_lt_of_ge (hmono 1 macroRegime_recession_lt_expansion.le))
    calibratedPortfolioReturn_recession_gt_expansion_at_one

/-- Section 4.2 continuous-shock gross portfolio return formula:
`R(z, ε^R) = (4/10) R_f exp(μ(z) + σ(z) ε^R) + (6/10) R_f`. -/
noncomputable def calibratedGaussianReturn (z : MacroRegime) (εR : ℝ) : ℝ :=
  (4 / 10 : ℝ) * Real.exp (3084 / 10000000) *
    Real.exp ((match z with
      | .expansion => 7139 / 1000000 | .recession => -1735 / 1000000) +
      (match z with
      | .expansion => 391 / 10000 | .recession => 577 / 10000) * εR) +
    (1 - 4 / 10) * Real.exp (3084 / 10000000)

/-- Exact expected gross portfolio return under `ε^R ~ N(0, 1)` in regime `z`. -/
theorem integral_calibratedGaussianReturn_gaussianReal (z : MacroRegime) :
    (∫ x, calibratedGaussianReturn z x ∂(gaussianReal 0 1)) =
      (4 / 10 : ℝ) * Real.exp (3084 / 10000000) *
        Real.exp ((match z with
          | .expansion => 7139 / 1000000 | .recession => -1735 / 1000000) +
          (match z with
          | .expansion => 391 / 10000 | .recession => 577 / 10000) ^ 2 / 2) +
        (1 - 4 / 10) * Real.exp (3084 / 10000000) := by
  let μz : ℝ := match z with | .expansion => 7139 / 1000000 | .recession => -1735 / 1000000
  let σz : ℝ := match z with | .expansion => 391 / 10000 | .recession => 577 / 10000
  let c : ℝ := (4 / 10) * Real.exp (3084 / 10000000) * Real.exp μz
  let d : ℝ := (1 - 4 / 10) * Real.exp (3084 / 10000000)
  have hfun : (fun x : ℝ ↦ calibratedGaussianReturn z x) = fun x : ℝ ↦ c * Real.exp (σz * x) + d :=
    funext fun x ↦ by
      dsimp only [calibratedGaussianReturn, c, d, μz, σz]
      rw [Real.exp_add]; ring
  have hi1 : Integrable (fun x : ℝ ↦ c * Real.exp (σz * x)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal σz).const_mul c
  rw [hfun, integral_add hi1 (integrable_const d), integral_const_mul,
    TauCeti.Probability.gaussian_exp_integral σz, integral_const]
  have hprob : (gaussianReal (0 : ℝ) 1).real Set.univ = 1 := by simp
  rw [hprob, smul_eq_mul, one_mul]
  dsimp only [c, d, μz, σz]
  rw [mul_assoc ((4 / 10 : ℝ) * Real.exp (3084 / 10000000)), ← Real.exp_add]
  cases z <;> simp only []

/-- Expected gross return satisfies `𝔼_recession[R] < 𝔼_expansion[R]` under `ε^R ~ N(0, 1)`,
even though pointwise `calibratedGaussianReturn .expansion 1 <`
`calibratedGaussianReturn .recession 1` and
`calibratedPortfolioReturn_recession_gt_expansion_at_one` violate `mono_R` at `1`. -/
theorem calibratedGaussianReturn_expected_recession_lt_expansion :
    (∫ x, calibratedGaussianReturn .recession x ∂(gaussianReal 0 1)) <
      (∫ x, calibratedGaussianReturn .expansion x ∂(gaussianReal 0 1)) := by
  rw [integral_calibratedGaussianReturn_gaussianReal .recession,
    integral_calibratedGaussianReturn_gaussianReal .expansion]
  have hexp : Real.exp (-1735 / 1000000 + (577 / 10000 : ℝ) ^ 2 / 2) <
      Real.exp (7139 / 1000000 + (391 / 10000 : ℝ) ^ 2 / 2) := Real.exp_lt_exp.mpr (by norm_num)
  have hc_pos : 0 < (4 / 10 : ℝ) * Real.exp (3084 / 10000000) := by positivity
  nlinarith

/-- Pointwise monotonicity `mono_R` fails on `calibratedGaussianReturn` at `ε^R = 1`. -/
theorem calibratedGaussianReturn_not_monotone :
    calibratedGaussianReturn .expansion 1 < calibratedGaussianReturn .recession 1 ∧
      ¬ (∀ εR : ℝ, Monotone fun z ↦ calibratedGaussianReturn z εR) := by
  have hlt : calibratedGaussianReturn .expansion 1 < calibratedGaussianReturn .recession 1 := by
    dsimp only [calibratedGaussianReturn]
    have hexp : Real.exp (7139 / 1000000 + 391 / 10000 * 1) <
        Real.exp (-1735 / 1000000 + 577 / 10000 * 1) := Real.exp_lt_exp.mpr (by norm_num)
    have hrf_pos : 0 < Real.exp (3084 / 10000000) := Real.exp_pos _
    nlinarith
  exact ⟨hlt, fun hmono ↦ (not_lt_of_ge (hmono 1 macroRegime_recession_lt_expansion.le)) hlt⟩

/-- CRRA exponent sanity check: `(u')⁻¹(x) = x^(-1/γ)` inverts
`u'(ξ) = ξ^(-γ)` to `ξ`. -/
theorem crra_invMarginal_marginal_eq {γ : ℝ} (hγ : 0 < γ) {ξ : ℝ} (hξ : 0 < ξ) :
    (crraUtility γ hγ).invMarginal (ENNReal.ofReal (ξ ^ (-γ))) = ξ ∧
      (ξ ^ (-γ)) ^ (-1 / γ) = ξ := by
  have h1 : (crraUtility γ hγ).invMarginal (ENNReal.ofReal (ξ ^ (-γ))) = ξ := by
    rw [crraUtility_invMarginal_ofReal hγ (Real.rpow_pos_of_pos hξ (-γ)), ← Real.rpow_mul hξ.le]
    have hexp : (-γ) * (-1 / γ) = 1 := by field_simp [hγ.ne']
    rw [hexp, Real.rpow_one]
  exact ⟨h1, by rwa [← crraUtility_invMarginal_ofReal hγ (Real.rpow_pos_of_pos hξ (-γ))]⟩

/-- Replacing `ξ^(-γ)` with `ξ^(-1/γ)` inside `(u')⁻¹(·)` yields `ξ^(1/γ^2) ≠ ξ` when `γ ≠ 1`
and `ξ ≠ 1` (explaining the exponent typo in Proposition 3.5). -/
theorem crra_reciprocal_exponent_ne {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1)
    {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≠ 1) :
    (crraUtility γ hγ).invMarginal (ENNReal.ofReal (ξ ^ (-1 / γ))) ≠ ξ := by
  rw [crraUtility_invMarginal_ofReal hγ (Real.rpow_pos_of_pos hξ (-1 / γ)), ← Real.rpow_mul hξ.le]
  intro heq
  have heq' : ξ ^ ((-1 / γ) * (-1 / γ)) = ξ ^ (1 : ℝ) := by simpa using heq
  have hexp := (Real.rpow_right_inj hξ hξ1).mp heq'
  have hsq : γ ^ 2 = 1 := by
    have hmul : (-1 / γ) * (-1 / γ) = 1 / γ ^ 2 := by ring
    rw [hmul, div_eq_one_iff_eq (pow_ne_zero 2 hγ.ne')] at hexp; exact hexp.symm
  rcases mul_eq_zero.mp (by linarith : (γ - 1) * (γ + 1) = 0) with hsub | hadd
  · exact hγ1 (sub_eq_zero.mp hsub)
  · linarith

end Counterexample3

end Papers.arxiv_2603_08663

end
