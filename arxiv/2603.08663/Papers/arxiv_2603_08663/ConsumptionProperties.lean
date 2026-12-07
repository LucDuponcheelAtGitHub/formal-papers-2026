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

import PaperLib.MeasureTheory.Integral.GeneralizedMinkowski
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Properties of Optimal Consumption and Saving

Formalizes Propositions 3.1–3.5 of `arXiv:2603.08663v1` (Section 3) together with joint
non-vacuity instantiations on `calibratedBayesianModel` and `calibratedContinuousBayesianModel`:

1. **Monotonicity in wealth** (Proposition 3.1): both `c*(·, z, θ)` and optimal savings
   `w ↦ w - c*(w, z, θ)` are increasing on `M.wealthDomain`.
2. **Monotonicity in income** (Proposition 3.2): `Y₁ ≤ Y₂` implies `c₁* ≤ c₂*` pointwise.
3. **Borrowing-constraint threshold** (Proposition 3.3): characterization of the binding threshold
   `bindingThreshold c z θ` where `Tc(w, z, θ) = w ↔ w ≤ bindingThreshold c z θ` under
   `u.marginalInf < bindingThresholdMarginal c z θ` (discharged when `u'(∞) = 0`), plus the
   complementary always-binding regime when `bindingThresholdMarginal c z θ ≤ u.marginalInf`.
4. **Uniform lower bound on consumption** (Proposition 3.4): for `s̄ ∈ (0, 1)` satisfying Eq. (11),
   `c*(w, z, θ) ≥ (1 - s̄) w`.
5. **Concavity and asymptotic linearity under CRRA** (Proposition 3.5): under CRRA utility,
   `c*(·, z, θ)` is concave on `(0, ∞)` and `c*(w, z, θ) / w → α(z, θ) ∈ [0, 1]` as `w → ∞`.
6. **Calibrated Bayesian non-vacuity**: joint instantiation of Propositions 3.1–3.3 and 3.5 on
   `calibratedBayesianModel` (via `FiniteExpectationAssump`) and continuous
   `calibratedContinuousBayesianModel` (via `ExpectedMonotoneAssump`).

## Main declarations

* `SavingsModel.IsMonotoneSavings`, `SavingsModel.monotone_optimalPolicy_wealth`,
  `SavingsModel.monotone_optimalSavings_wealth` (and `*_of_expected`).
* `SavingsModel.withIncome`, `SavingsModel.optimalPolicy_withIncome_le`,
  `SavingsModel.optimalPolicy_le_of_income_le` (and `*_of_expected`).
* `SavingsModel.bindingThresholdMarginal`, `SavingsModel.bindingThreshold`,
  `SavingsModel.timeIter_eq_self_iff`,
  `SavingsModel.timeIter_eq_self_of_bindingThresholdMarginal_le`,
  `SavingsModel.timeIter_eq_self_iff_of_marginalInf_eq_zero`,
  `SavingsModel.optimalPolicy_eq_self_iff`,
  `SavingsModel.optimalPolicy_eq_self_of_bindingThresholdMarginal_le`,
  `SavingsModel.optimalPolicy_eq_self_iff_of_marginalInf_eq_zero` (and `*_of_expected`).
* `SavingsModel.optimalPolicy_ge_one_sub_mul` (and `*_of_expected`).
* `SavingsModel.concaveOn_optimalPolicy_wealth`,
  `SavingsModel.tendsto_optimalPolicy_div_wealth` (and `*_of_expected`).
* `calibratedBayesianModel_optimalPolicy_monotone_wealth`,
  `calibratedBayesianModel_optimalSavings_monotone_wealth`,
  `calibratedBayesianModel_optimalPolicy_add_one_income_le`,
  `calibratedBayesianModel_optimalPolicy_bindingThreshold`,
  `calibratedBayesianModel_optimalPolicy_concave_and_asymptotic`,
  `calibratedContinuousBayesianModel_optimalPolicy_monotone_wealth`,
  `calibratedContinuousBayesianModel_optimalSavings_monotone_wealth`,
  `calibratedContinuousBayesianModel_optimalPolicy_add_one_income_le`,
  `calibratedContinuousBayesianModel_optimalPolicy_bindingThreshold`,
  `calibratedContinuousBayesianModel_optimalPolicy_concave_and_asymptotic`.

## Source correspondence

`arXiv:2603.08663v1` (`ifp_bayes.tex`, Section 3 and Appendix B):
* Proposition 3.1 (L594–598, L1731–1768): `monotone_optimalPolicy_wealth`,
  `monotone_optimalSavings_wealth`.
* Proposition 3.2 (L600–606, L1771–1796): `optimalPolicy_withIncome_le`,
  `optimalPolicy_le_of_income_le`.
* Proposition 3.3 (L612–626, L1799–1865): `bindingThreshold`, `timeIter_eq_self_iff`,
  `timeIter_eq_self_of_bindingThresholdMarginal_le`, `optimalPolicy_eq_self_iff`,
  `optimalPolicy_eq_self_of_bindingThresholdMarginal_le`,
  `optimalPolicy_eq_self_iff_of_marginalInf_eq_zero`.
* Proposition 3.4, Eq. (11) (L632–642, L1868–1903): `optimalPolicy_ge_one_sub_mul`.
* Proposition 3.5 (L657–665, L1905–2010): `concaveOn_optimalPolicy_wealth`,
  `tendsto_optimalPolicy_div_wealth`.

## Formalization Notes

1. In Proposition 3.3 (`arXiv:2603.08663v1`, L612–626, L1799–1865), the threshold formula
   `(u')⁻¹[min{𝔼_{z,θ} β̂ R̂ (u' ∘ c)(Ŷ, Ẑ, θ̂), u'(0)}]` requires
   `u.marginalInf < bindingThresholdMarginal c z θ` (automatic whenever `u.marginalInf = 0`, as
   for CRRA or CARA utility); when `bindingThresholdMarginal c z θ ≤ u.marginalInf`, the
   borrowing constraint binds identically for all `w ∈ M.wealthDomain` (`Tc(w, z, θ) = w`).
2. In the appendix proof of Proposition 3.5 (`arXiv:2603.08663v1`, L1985), the identity
   `𝔼_{z,θ}[h(ŵ_i, ν̂)]^{-γ} = ξ(w_i, z, θ)^{-1/γ}` is a typographical slip for
   `{𝔼_{z,θ}[h(ŵ_i, ν̂)]^{-γ}}^{-1/γ} = ξ(w_i, z, θ)` (used correctly in L2000–2005).
3. All propositions generalize directly to `ExpectedMonotoneAssump` (`*_of_expected`), with
   `FiniteExpectationAssump` versions delegating via `hfin.toExpectedMonotoneAssump`.
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2603_08663

namespace SavingsModel

section SharedHelpers

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]

private lemma marginal_lt_of_lt (M : SavingsModel Z N E) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    M.u.marginal y < M.u.marginal x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact (M.u.marginal_strictAntiOn (half_pos hxy) hxy (half_lt_self hxy)).trans_le
      (M.u.marginal_antitone (half_pos hxy).le)
  · exact M.u.marginal_strictAntiOn hx_pos (hx_pos.trans hxy) hxy

private lemma marginalInf_lt_of_mem_wealthDomain (M : SavingsModel Z N E) {w : M.wealthDomain} :
    M.u.marginalInf < M.u.marginal w.1 := by
  rcases eq_or_lt_of_le (M.nonneg_of_mem_wealthDomain w.2) with h0 | hpos
  · rw [← h0, M.u.marginal_zero]
    exact (M.u.marginalInf_lt_marginal zero_lt_one).trans_le
      ((M.u.marginal_antitone zero_le_one).trans_eq M.u.marginal_zero)
  · exact M.u.marginalInf_lt_marginal hpos

private lemma min_max_eq_of_min_le {a b c : ℝ≥0∞} (hbc : b ≤ c) (hmin : min a c ≤ b) :
    min (max a b) c = b := by
  rcases eq_or_lt_of_le hbc with rfl | hlt
  · exact min_eq_right (le_max_right a b)
  · have ha : a ≤ b := by
      rcases le_total a c with hac | hca
      · rwa [min_eq_left hac] at hmin
      · rw [min_eq_right hca] at hmin
        exact absurd hmin hlt.not_ge
    rw [max_eq_right ha, min_eq_left hbc]

private lemma evalMarginalPolicy_antitone_real (M : SavingsModel Z N E) (c : M.CandidatePolicy)
    (z' : Z) (θ' : StdSimplex ℝ (Fin N)) ⦃y₁ y₂ : ℝ⦄ (hy : y₁ ≤ y₂) :
    M.evalMarginalPolicy c y₂ z' θ' ≤ M.evalMarginalPolicy c y₁ z' θ' := by
  by_cases h1 : y₁ ∈ M.wealthDomain
  · have h2 : y₂ ∈ M.wealthDomain := by
      rw [wealthDomain_def] at h1 ⊢
      split_ifs at h1 ⊢
      · exact lt_of_lt_of_le h1 hy
      · exact le_trans h1 hy
    rw [M.evalMarginalPolicy_of_mem c h2, M.evalMarginalPolicy_of_mem c h1]
    exact M.u.marginal_antitone (c.monotone_wealth z' θ' (Subtype.mk_le_mk.mpr hy))
  · rw [M.evalMarginalPolicy_of_notMem c h1]
    exact M.evalMarginalPolicy_le_marginalAtZero c y₂ z' θ'

end SharedHelpers

/-! ## Proposition 3.1: Monotonicity with Respect to Wealth -/

section MonotoneWealth

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

/-- Candidate consumption policy `c` has nondecreasing savings `w ↦ w - c(w, z, θ)` on
`M.wealthDomain` for every `(z, θ)`. -/
@[expose] def IsMonotoneSavings (c : M.CandidatePolicy) : Prop :=
  ∀ z θ, Monotone (fun w : M.wealthDomain ↦ w.1 - c (w, z, θ))

lemma isMonotoneSavings_def (c : M.CandidatePolicy) :
    M.IsMonotoneSavings c ↔ ∀ z θ, Monotone (fun w : M.wealthDomain ↦ w.1 - c (w, z, θ)) :=
  Iff.rfl

/-- The identity consumption policy `M.idPolicy` trivially belongs to `𝒞₀`. -/
theorem idPolicy_isMonotoneSavings : M.IsMonotoneSavings M.idPolicy := by
  intro z θ w₁ w₂ hw
  simp

/-- The monotone-savings subspace `𝒞₀ ⊆ 𝒞` is closed in `(𝒞, ρ)`. -/
theorem isClosed_isMonotoneSavings :
    IsClosed { c : M.CandidatePolicy | M.IsMonotoneSavings c } := by
  refine IsSeqClosed.isClosed fun cSeq c hcSeq hcLim z θ w₁ w₂ hw ↦ ?_
  have h1 := M.tendsto_apply_of_tendsto_candidatePolicy hcLim (w₁, z, θ)
  have h2 := M.tendsto_apply_of_tendsto_candidatePolicy hcLim (w₂, z, θ)
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub h1) (tendsto_const_nhds.sub h2)
    (Eventually.of_forall fun k ↦ hcSeq k z θ hw)

/-- Time iteration maps every candidate policy `c ∈ 𝒞` into the monotone-savings subspace `𝒞₀`
under `ExpectedMonotoneAssump`. -/
theorem isMonotoneSavings_timeIter_of_expected (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) :
    M.IsMonotoneSavings (M.timeIterOfExpected hfin c) := by
  intro z θ w₁ w₂ hw
  by_contra! hlt
  have h1 := M.timeIterRaw_spec_of_expected hfin c (w₁, z, θ)
  have h2 := M.timeIterRaw_spec_of_expected hfin c (w₂, z, θ)
  dsimp only at h1 h2
  set ξ₁ := M.timeIterRaw c (w₁, z, θ)
  set ξ₂ := M.timeIterRaw c (w₂, z, θ)
  change w₂.1 - ξ₂ < w₁.1 - ξ₁ at hlt
  have hξ1_lt_w1 : ξ₁ < w₁.1 := by linarith [h2.2.1]
  have hξ_lt : ξ₁ < ξ₂ := by linarith [show (w₁ : ℝ) ≤ w₂ from hw]
  have hm1_gt : M.u.marginal w₁.1 < M.u.marginal ξ₁ := M.marginal_lt_of_lt h1.1 hξ1_lt_w1
  have hm1_eq : M.u.marginal ξ₁ = min (M.expectedNextMarginal c ξ₁ w₁ z θ) M.u.marginalAtZero :=
    clamp_eq_min_of_lt h1.2.2 hm1_gt
  have hexp_le :
      M.expectedNextMarginal c ξ₁ w₁ z θ ≤ M.expectedNextMarginal c ξ₂ w₂ z θ :=
    M.expectedNextMarginal_antitone_wealth c z θ h2.2.1 (by linarith)
  have hle_rhs2 : M.u.marginal ξ₁ ≤ M.u.marginal ξ₂ := by
    rw [hm1_eq, h2.2.2, eulerRHS_def]
    exact min_le_min (hexp_le.trans (le_max_left _ _)) le_rfl
  exact (M.marginal_lt_of_lt h1.1 hξ_lt).not_ge hle_rhs2

/-- Time iteration maps every candidate policy `c ∈ 𝒞` into the monotone-savings subspace `𝒞₀`. -/
theorem isMonotoneSavings_timeIter (hfin : M.FiniteExpectationAssump) (c : M.CandidatePolicy) :
    M.IsMonotoneSavings (M.timeIter hfin c) :=
  M.isMonotoneSavings_timeIter_of_expected hfin.toExpectedMonotoneAssump c

/-- **Proposition 3.1 (wealth monotonicity of optimal consumption)** under
`ExpectedMonotoneAssump`. -/
theorem monotone_optimalPolicy_wealth_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Monotone (fun w : M.wealthDomain ↦ M.optimalPolicyOfExpected hfin hunif (w, z, θ)) :=
  fun _ _ hw ↦ (M.optimalPolicyOfExpected hfin hunif).monotone_wealth z θ hw

/-- **Proposition 3.1 (wealth monotonicity of optimal consumption)**:
for fixed `(z, θ)`, `w ↦ c*(w, z, θ)` is increasing on `M.wealthDomain`. -/
theorem monotone_optimalPolicy_wealth (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Monotone (fun w : M.wealthDomain ↦ M.optimalPolicy hfin hunif (w, z, θ)) :=
  M.monotone_optimalPolicy_wealth_of_expected hfin.toExpectedMonotoneAssump hunif z θ

/-- **Proposition 3.1 (wealth monotonicity of optimal savings)** under
`ExpectedMonotoneAssump`. -/
theorem monotone_optimalSavings_wealth_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Monotone (fun w : M.wealthDomain ↦ w.1 - M.optimalPolicyOfExpected hfin hunif (w, z, θ)) := by
  have hfix := M.optimalPolicy_fixedPoint_of_expected hfin hunif
  simpa only [hfix] using
    M.isMonotoneSavings_timeIter_of_expected hfin (M.optimalPolicyOfExpected hfin hunif) z θ

/-- **Proposition 3.1 (wealth monotonicity of optimal savings)**:
for fixed `(z, θ)`, `w ↦ w - c*(w, z, θ)` is increasing on `M.wealthDomain`. -/
theorem monotone_optimalSavings_wealth (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Monotone (fun w : M.wealthDomain ↦ w.1 - M.optimalPolicy hfin hunif (w, z, θ)) :=
  M.monotone_optimalSavings_wealth_of_expected hfin.toExpectedMonotoneAssump hunif z θ

end MonotoneWealth

/-! ## Proposition 3.2: Monotonicity with Respect to Income -/

section MonotoneIncome

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]

/-- Replace the nonfinancial income process `Y` of `M` while keeping `(P, π, u, β, R)` fixed,
preserving `wealthDomain`, `StateSpace`, and `CandidatePolicy` definitionally. -/
@[expose] def withIncome (M : SavingsModel Z N E) (Y' : Z → E → ℝ)
    (hY'_meas : ∀ z, Measurable (Y' z)) (hY'_nonneg : ∀ z ε, 0 ≤ Y' z ε) :
    SavingsModel Z N E :=
  { M with Y := Y', measurable_Y := hY'_meas, nonneg_Y := hY'_nonneg }

@[simp] lemma withIncome_P (M : SavingsModel Z N E) (Y' : Z → E → ℝ) (hm : ∀ z, Measurable (Y' z))
    (hn : ∀ z ε, 0 ≤ Y' z ε) : (M.withIncome Y' hm hn).P = M.P := rfl
@[simp] lemma withIncome_pi (M : SavingsModel Z N E) (Y' : Z → E → ℝ) (hm : ∀ z, Measurable (Y' z))
    (hn : ∀ z ε, 0 ≤ Y' z ε) : (M.withIncome Y' hm hn).π = M.π := rfl
@[simp] lemma withIncome_u (M : SavingsModel Z N E) (Y' : Z → E → ℝ) (hm : ∀ z, Measurable (Y' z))
    (hn : ∀ z ε, 0 ≤ Y' z ε) : (M.withIncome Y' hm hn).u = M.u := rfl
@[simp] lemma withIncome_beta (M : SavingsModel Z N E) (Y' : Z → E → ℝ)
    (hm : ∀ z, Measurable (Y' z)) (hn : ∀ z ε, 0 ≤ Y' z ε) :
    (M.withIncome Y' hm hn).β = M.β := rfl
@[simp] lemma withIncome_R (M : SavingsModel Z N E) (Y' : Z → E → ℝ) (hm : ∀ z, Measurable (Y' z))
    (hn : ∀ z ε, 0 ≤ Y' z ε) : (M.withIncome Y' hm hn).R = M.R := rfl
@[simp] lemma withIncome_Y (M : SavingsModel Z N E) (Y' : Z → E → ℝ) (hm : ∀ z, Measurable (Y' z))
    (hn : ∀ z ε, 0 ≤ Y' z ε) : (M.withIncome Y' hm hn).Y = Y' := rfl

/-- One-step comparison `T₁ c₁ ≤ T₂ c₂` when `M₂ = M₁.withIncome Y₂` has `Y₁ ≤ Y₂` and
`c₁ ≤ c₂` under `ExpectedMonotoneAssump`. -/
theorem timeIter_withIncome_le_of_expected (M : SavingsModel Z N E) {Y₂ : Z → E → ℝ}
    (hmY₂ : ∀ z, Measurable (Y₂ z)) (hnY₂ : ∀ z ε, 0 ≤ Y₂ z ε)
    (hY : ∀ z ε, M.Y z ε ≤ Y₂ z ε)
    (hfin₁ : M.ExpectedMonotoneAssump)
    (hfin₂ : (M.withIncome Y₂ hmY₂ hnY₂).ExpectedMonotoneAssump)
    {c₁ : M.CandidatePolicy} {c₂ : (M.withIncome Y₂ hmY₂ hnY₂).CandidatePolicy}
    (hc : ∀ s : M.StateSpace, c₁ s ≤ c₂ s) (s : M.StateSpace) :
    M.timeIterOfExpected hfin₁ c₁ s ≤
      (M.withIncome Y₂ hmY₂ hnY₂).timeIterOfExpected hfin₂ c₂ s := by
  let M₂ := M.withIncome Y₂ hmY₂ hnY₂
  by_contra! hlt
  rcases s with ⟨w, z, θ⟩
  have h1 := M.timeIterRaw_spec_of_expected hfin₁ c₁ (w, z, θ)
  have h2 := M₂.timeIterRaw_spec_of_expected hfin₂ c₂ (w, z, θ)
  change M₂.timeIterRaw c₂ (w, z, θ) < M.timeIterRaw c₁ (w, z, θ) at hlt
  set ξ₁ := M.timeIterRaw c₁ (w, z, θ)
  set ξ₂ := M₂.timeIterRaw c₂ (w, z, θ)
  have hξ1_pos : 0 < ξ₁ := lt_of_le_of_lt h2.1 hlt
  have hm1_lt_top : M.u.marginal ξ₁ < M.u.marginalAtZero := by
    rw [← M.u.marginal_zero]
    exact M.marginal_lt_of_lt le_rfl hξ1_pos
  have hm1_eq : M.u.marginal ξ₁ = max (M.expectedNextMarginal c₁ ξ₁ w z θ) (M.u.marginal w.1) :=
    clamp_eq_max_of_lt h1.2.2 hm1_lt_top
  have hexp_le : M₂.expectedNextMarginal c₂ ξ₂ w z θ ≤ M.expectedNextMarginal c₁ ξ₁ w z θ := by
    refine Finset.sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_left (lintegral_mono fun ε' ↦ ?_)
      bot_le
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    let θ' := bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z'
    have hev₁ : M₂.evalMarginalPolicy c₂ (M.R z' ε' * (w.1 - ξ₂) + Y₂ z' ε') z' θ' ≤
        M₂.evalMarginalPolicy c₂ (M.R z' ε' * (w.1 - ξ₁) + M.Y z' ε') z' θ' :=
      M₂.evalMarginalPolicy_antitone_real c₂ z' θ'
        (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (M.nonneg_R z' ε')) (hY z' ε'))
    have hev₂ : M₂.evalMarginalPolicy c₂ (M.R z' ε' * (w.1 - ξ₁) + M.Y z' ε') z' θ' ≤
        M.evalMarginalPolicy c₁ (M.R z' ε' * (w.1 - ξ₁) + M.Y z' ε') z' θ' := by
      by_cases hy : M.R z' ε' * (w.1 - ξ₁) + M.Y z' ε' ∈ M.wealthDomain
      · rw [M₂.evalMarginalPolicy_of_mem c₂ hy, M.evalMarginalPolicy_of_mem c₁ hy]
        exact M.u.marginal_antitone (hc _)
      · rw [M₂.evalMarginalPolicy_of_notMem c₂ hy, M.evalMarginalPolicy_of_notMem c₁ hy]
        exact le_rfl
    exact hev₁.trans hev₂
  have hm_le : M.u.marginal ξ₂ ≤ M.u.marginal ξ₁ := by
    change M₂.u.marginal ξ₂ ≤ M.u.marginal ξ₁
    rw [h2.2.2, eulerRHS_def, hm1_eq]
    exact (min_le_left _ _).trans (max_le_max hexp_le le_rfl)
  exact (M.marginal_lt_of_lt h2.1 hlt).not_ge hm_le

/-- One-step comparison `T₁ c₁ ≤ T₂ c₂` when `M₂ = M₁.withIncome Y₂` has `Y₁ ≤ Y₂` and
`c₁ ≤ c₂`. -/
theorem timeIter_withIncome_le (M : SavingsModel Z N E) {Y₂ : Z → E → ℝ}
    (hmY₂ : ∀ z, Measurable (Y₂ z)) (hnY₂ : ∀ z ε, 0 ≤ Y₂ z ε)
    (hY : ∀ z ε, M.Y z ε ≤ Y₂ z ε)
    (hfin₁ : M.FiniteExpectationAssump)
    (hfin₂ : (M.withIncome Y₂ hmY₂ hnY₂).FiniteExpectationAssump)
    {c₁ : M.CandidatePolicy} {c₂ : (M.withIncome Y₂ hmY₂ hnY₂).CandidatePolicy}
    (hc : ∀ s : M.StateSpace, c₁ s ≤ c₂ s) (s : M.StateSpace) :
    M.timeIter hfin₁ c₁ s ≤ (M.withIncome Y₂ hmY₂ hnY₂).timeIter hfin₂ c₂ s :=
  M.timeIter_withIncome_le_of_expected hmY₂ hnY₂ hY hfin₁.toExpectedMonotoneAssump
    hfin₂.toExpectedMonotoneAssump hc s

/-- Iterated comparison `T₁^k c₁ ≤ T₂^k c₂` under `Y₁ ≤ Y₂` and `c₁ ≤ c₂`
(`ExpectedMonotoneAssump`). -/
theorem timeIter_iterate_withIncome_le_of_expected (M : SavingsModel Z N E) {Y₂ : Z → E → ℝ}
    (hmY₂ : ∀ z, Measurable (Y₂ z)) (hnY₂ : ∀ z ε, 0 ≤ Y₂ z ε)
    (hY : ∀ z ε, M.Y z ε ≤ Y₂ z ε)
    (hfin₁ : M.ExpectedMonotoneAssump)
    (hfin₂ : (M.withIncome Y₂ hmY₂ hnY₂).ExpectedMonotoneAssump)
    {c₁ : M.CandidatePolicy} {c₂ : (M.withIncome Y₂ hmY₂ hnY₂).CandidatePolicy}
    (hc : ∀ s : M.StateSpace, c₁ s ≤ c₂ s) (k : ℕ) (s : M.StateSpace) :
    ((M.timeIterOfExpected hfin₁)^[k] c₁) s ≤
      (((M.withIncome Y₂ hmY₂ hnY₂).timeIterOfExpected hfin₂)^[k] c₂) s := by
  induction k generalizing s with
  | zero => exact hc s
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact M.timeIter_withIncome_le_of_expected hmY₂ hnY₂ hY hfin₁ hfin₂ ih s

/-- Iterated comparison `T₁^k c₁ ≤ T₂^k c₂` under `Y₁ ≤ Y₂` and `c₁ ≤ c₂`. -/
theorem timeIter_iterate_withIncome_le (M : SavingsModel Z N E) {Y₂ : Z → E → ℝ}
    (hmY₂ : ∀ z, Measurable (Y₂ z)) (hnY₂ : ∀ z ε, 0 ≤ Y₂ z ε)
    (hY : ∀ z ε, M.Y z ε ≤ Y₂ z ε)
    (hfin₁ : M.FiniteExpectationAssump)
    (hfin₂ : (M.withIncome Y₂ hmY₂ hnY₂).FiniteExpectationAssump)
    {c₁ : M.CandidatePolicy} {c₂ : (M.withIncome Y₂ hmY₂ hnY₂).CandidatePolicy}
    (hc : ∀ s : M.StateSpace, c₁ s ≤ c₂ s) (k : ℕ) (s : M.StateSpace) :
    ((M.timeIter hfin₁)^[k] c₁) s ≤ (((M.withIncome Y₂ hmY₂ hnY₂).timeIter hfin₂)^[k] c₂) s :=
  M.timeIter_iterate_withIncome_le_of_expected hmY₂ hnY₂ hY hfin₁.toExpectedMonotoneAssump
    hfin₂.toExpectedMonotoneAssump hc k s

/-- **Proposition 3.2 (income monotonicity, `withIncome` form)** under `ExpectedMonotoneAssump`.
-/
theorem optimalPolicy_withIncome_le_of_expected (M : SavingsModel Z N E) {Y₂ : Z → E → ℝ}
    (hmY₂ : ∀ z, Measurable (Y₂ z)) (hnY₂ : ∀ z ε, 0 ≤ Y₂ z ε)
    (hY : ∀ z ε, M.Y z ε ≤ Y₂ z ε)
    (hfin₁ : M.ExpectedMonotoneAssump) (hunif₁ : M.UniformSpectralAssump)
    (hfin₂ : (M.withIncome Y₂ hmY₂ hnY₂).ExpectedMonotoneAssump)
    (hunif₂ : (M.withIncome Y₂ hmY₂ hnY₂).UniformSpectralAssump)
    (s : M.StateSpace) :
    M.optimalPolicyOfExpected hfin₁ hunif₁ s ≤
      (M.withIncome Y₂ hmY₂ hnY₂).optimalPolicyOfExpected hfin₂ hunif₂ s :=
  le_of_tendsto_of_tendsto
    (M.tendsto_timeIter_iterate_apply_of_expected hfin₁ hunif₁ M.idPolicy s)
    ((M.withIncome Y₂ hmY₂ hnY₂).tendsto_timeIter_iterate_apply_of_expected hfin₂ hunif₂
      (M.withIncome Y₂ hmY₂ hnY₂).idPolicy s)
    (Eventually.of_forall fun k ↦
      M.timeIter_iterate_withIncome_le_of_expected hmY₂ hnY₂ hY hfin₁ hfin₂ (fun _ ↦ le_rfl) k s)

/-- **Proposition 3.2 (income monotonicity, `withIncome` form)**:
increasing the nonfinancial income process pointwise raises the optimal consumption policy. -/
theorem optimalPolicy_withIncome_le (M : SavingsModel Z N E) {Y₂ : Z → E → ℝ}
    (hmY₂ : ∀ z, Measurable (Y₂ z)) (hnY₂ : ∀ z ε, 0 ≤ Y₂ z ε)
    (hY : ∀ z ε, M.Y z ε ≤ Y₂ z ε)
    (hfin₁ : M.FiniteExpectationAssump) (hunif₁ : M.UniformSpectralAssump)
    (hfin₂ : (M.withIncome Y₂ hmY₂ hnY₂).FiniteExpectationAssump)
    (hunif₂ : (M.withIncome Y₂ hmY₂ hnY₂).UniformSpectralAssump)
    (s : M.StateSpace) :
    M.optimalPolicy hfin₁ hunif₁ s ≤
      (M.withIncome Y₂ hmY₂ hnY₂).optimalPolicy hfin₂ hunif₂ s :=
  M.optimalPolicy_withIncome_le_of_expected hmY₂ hnY₂ hY hfin₁.toExpectedMonotoneAssump hunif₁
    hfin₂.toExpectedMonotoneAssump hunif₂ s

/-- **Proposition 3.2 (income monotonicity, general form)** under `ExpectedMonotoneAssump`. -/
theorem optimalPolicy_le_of_income_le_of_expected {M₁ M₂ : SavingsModel Z N E}
    (hP : M₁.P = M₂.P) (hπ : M₁.π = M₂.π) (hu : M₁.u = M₂.u)
    (hβ : M₁.β = M₂.β) (hR : M₁.R = M₂.R)
    (hY : ∀ z ε, M₁.Y z ε ≤ M₂.Y z ε)
    (hfin₁ : M₁.ExpectedMonotoneAssump) (hunif₁ : M₁.UniformSpectralAssump)
    (hfin₂ : M₂.ExpectedMonotoneAssump) (hunif₂ : M₂.UniformSpectralAssump)
    {w : ℝ} (hw : w ∈ M₁.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M₁.evalPolicyAt (M₁.optimalPolicyOfExpected hfin₁ hunif₁) w z θ ≤
      M₂.evalPolicyAt (M₂.optimalPolicyOfExpected hfin₂ hunif₂) w z θ := by
  rcases M₁ with ⟨P₁, hst₁, π₁, hp₁, u₁, β₁, R₁, Y₁, hmβ₁, hmR₁, hmY₁, hnβ₁, hnR₁, hnY₁⟩
  rcases M₂ with ⟨P₂, hst₂, π₂, hp₂, u₂, β₂, R₂, Y₂, hmβ₂, hmR₂, hmY₂, hnβ₂, hnR₂, hnY₂⟩
  dsimp only at hP hπ hu hβ hR hY
  subst hP hπ hu hβ hR
  let M₁' : SavingsModel Z N E :=
    ⟨P₁, hst₁, π₁, hp₁, u₁, β₁, R₁, Y₁, hmβ₁, hmR₁, hmY₁, hnβ₁, hnR₁, hnY₁⟩
  change M₁'.evalPolicyAt (M₁'.optimalPolicyOfExpected hfin₁ hunif₁) w z θ ≤
    (M₁'.withIncome Y₂ hmY₂ hnY₂).evalPolicyAt
      ((M₁'.withIncome Y₂ hmY₂ hnY₂).optimalPolicyOfExpected hfin₂ hunif₂) w z θ
  rw [M₁'.evalPolicyAt_of_mem _ hw, (M₁'.withIncome Y₂ hmY₂ hnY₂).evalPolicyAt_of_mem _ hw]
  exact M₁'.optimalPolicy_withIncome_le_of_expected hmY₂ hnY₂ hY hfin₁ hunif₁ hfin₂ hunif₂
    (⟨w, hw⟩, z, θ)

/-- **Proposition 3.2 (income monotonicity, general form)**:
for two models `M₁, M₂` sharing `(P, π, u, β, R)` with `M₁.Y ≤ M₂.Y`, `c₁* ≤ c₂*` pointwise on
the state space. -/
theorem optimalPolicy_le_of_income_le {M₁ M₂ : SavingsModel Z N E}
    (hP : M₁.P = M₂.P) (hπ : M₁.π = M₂.π) (hu : M₁.u = M₂.u)
    (hβ : M₁.β = M₂.β) (hR : M₁.R = M₂.R)
    (hY : ∀ z ε, M₁.Y z ε ≤ M₂.Y z ε)
    (hfin₁ : M₁.FiniteExpectationAssump) (hunif₁ : M₁.UniformSpectralAssump)
    (hfin₂ : M₂.FiniteExpectationAssump) (hunif₂ : M₂.UniformSpectralAssump)
    {w : ℝ} (hw : w ∈ M₁.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M₁.evalPolicyAt (M₁.optimalPolicy hfin₁ hunif₁) w z θ ≤
      M₂.evalPolicyAt (M₂.optimalPolicy hfin₂ hunif₂) w z θ :=
  optimalPolicy_le_of_income_le_of_expected hP hπ hu hβ hR hY hfin₁.toExpectedMonotoneAssump
    hunif₁ hfin₂.toExpectedMonotoneAssump hunif₂ hw z θ

end MonotoneIncome

/-! ## Proposition 3.3: Threshold for Saving Decision -/

section BindingThreshold

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

/-- Expected next-period return-weighted marginal utility along zero savings `w - ξ = 0`, which is
independent of current wealth `w`. -/
lemma expectedNextMarginal_self_eq (c : M.StateSpace → ℝ) (w : M.wealthDomain) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) :
    M.expectedNextMarginal c w.1 w z θ =
      ∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.evalMarginalPolicy c (M.Y z' ε') z'
            (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') ∂M.π := by
  simp [expectedNextMarginal_def]

/-- Clamped marginal utility threshold `min(𝔼_{z,θ}[β̂ R̂ (u'_+ ∘ c)(Ŷ, Ẑ, θ̂)], u'_+(0))`. -/
@[expose] noncomputable def bindingThresholdMarginal (c : M.StateSpace → ℝ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) : ℝ≥0∞ :=
  min
    (∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
      ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
        M.evalMarginalPolicy c (M.Y z' ε') z'
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') ∂M.π)
    M.u.marginalAtZero

lemma bindingThresholdMarginal_def (c : M.StateSpace → ℝ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.bindingThresholdMarginal c z θ = min
      (∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') * M.evalMarginalPolicy c (M.Y z' ε') z'
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') ∂M.π)
      M.u.marginalAtZero := rfl

lemma bindingThresholdMarginal_eq_min_self (c : M.StateSpace → ℝ) (w : M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.bindingThresholdMarginal c z θ =
      min (M.expectedNextMarginal c w.1 w z θ) M.u.marginalAtZero := by
  rw [bindingThresholdMarginal_def, M.expectedNextMarginal_self_eq]

lemma bindingThresholdMarginal_le_marginalAtZero (c : M.StateSpace → ℝ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) :
    M.bindingThresholdMarginal c z θ ≤ M.u.marginalAtZero := min_le_right _ _

/-- Wealth threshold `w̄_c(z, θ)` below which the borrowing constraint binds
under `T c`. -/
@[expose] noncomputable def bindingThreshold (c : M.StateSpace → ℝ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) : ℝ := M.u.invMarginal (M.bindingThresholdMarginal c z θ)

lemma bindingThreshold_def (c : M.StateSpace → ℝ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.bindingThreshold c z θ = M.u.invMarginal (M.bindingThresholdMarginal c z θ) := rfl

lemma bindingThreshold_nonneg (c : M.StateSpace → ℝ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    0 ≤ M.bindingThreshold c z θ := M.u.invMarginal_nonneg _

/-- Under `ExpectedMonotoneAssump`, `𝔼_{z,θ}[β̂ R̂ (u'_+ ∘ c)(Ŷ, Ẑ, θ̂)] > 0` for every
candidate policy `c ∈ 𝒞`. -/
theorem zero_lt_expectedNextMarginal_self_of_expected (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    0 < M.expectedNextMarginal c w.1 w z θ := by
  let _ := M.prob_π
  have hst := isStochasticMatrix_subjectiveTransition M.P M.stochastic_P θ
  have hex : ∃ z' : Z, 0 < subjectiveTransition M.P θ z z' := by
    by_contra! hle
    have h0 : ∑ z' : Z, subjectiveTransition M.P θ z z' = 0 :=
      Finset.sum_eq_zero fun z' _ ↦ le_antisymm (hle z') (hst.1 z z')
    linarith [hst.2 z]
  obtain ⟨z', hz'⟩ := hex
  have hmeas : Measurable (fun ε' ↦ ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
      M.u.marginal (M.Y z' ε')) :=
    (ENNReal.continuous_ofReal.measurable.comp ((M.measurable_β z').mul (M.measurable_R z'))).mul
      (M.u.marginal_antitone.measurable.comp (M.measurable_Y z'))
  have hpos_int : 0 < ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
      M.u.marginal (M.Y z' ε') ∂M.π := by
    rw [lintegral_pos_iff_support hmeas]
    have hsupp : Function.support (fun ε' ↦ ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
        M.u.marginal (M.Y z' ε')) = Set.univ := by
      ext ε'
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, mul_eq_zero, not_or]
      exact ⟨(ENNReal.ofReal_pos.mpr (mul_pos (hfin.pos_β z' ε') (hfin.pos_R z' ε'))).ne',
        (M.u.marginal_pos _).ne'⟩
    simp [hsupp]
  have hterm_pos : 0 < ENNReal.ofReal (subjectiveTransition M.P θ z z') *
      ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
        M.evalMarginalPolicy c (M.Y z' ε') z'
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') ∂M.π := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hz').ne' ?_
    exact (hpos_int.trans_le (lintegral_mono fun ε' ↦
      mul_le_mul_of_nonneg_left (M.marginal_le_evalMarginalPolicy c (M.nonneg_Y z' ε') z' _)
        bot_le)).ne'
  rw [M.expectedNextMarginal_self_eq]
  refine hterm_pos.trans_le (Finset.single_le_sum (f := fun z'' ↦
    ENNReal.ofReal (subjectiveTransition M.P θ z z'') *
      ∫⁻ ε', ENNReal.ofReal (M.β z'' ε' * M.R z'' ε') *
        M.evalMarginalPolicy c (M.Y z'' ε') z''
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z'') ∂M.π)
    (fun _ _ ↦ bot_le) (Finset.mem_univ z'))

/-- Under `FiniteExpectationAssump`, `𝔼_{z,θ}[β̂ R̂ (u'_+ ∘ c)(Ŷ, Ẑ, θ̂)] > 0` for every candidate
policy `c ∈ 𝒞`. -/
theorem zero_lt_expectedNextMarginal_self (hfin : M.FiniteExpectationAssump)
    (c : M.CandidatePolicy) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    0 < M.expectedNextMarginal c w.1 w z θ :=
  M.zero_lt_expectedNextMarginal_self_of_expected hfin.toExpectedMonotoneAssump c w z θ

/-- Under `ExpectedMonotoneAssump`, `M.bindingThresholdMarginal c z θ > 0` for every candidate
policy `c ∈ 𝒞`. -/
theorem zero_lt_bindingThresholdMarginal_of_expected (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    0 < M.bindingThresholdMarginal c z θ := by
  rw [M.bindingThresholdMarginal_eq_min_self c ⟨1, M.mem_wealthDomain_of_pos zero_lt_one⟩]
  exact lt_min (M.zero_lt_expectedNextMarginal_self_of_expected hfin c _ z θ) M.u.marginalAtZero_pos

/-- Under `FiniteExpectationAssump`, `M.bindingThresholdMarginal c z θ > 0` for every candidate
policy `c ∈ 𝒞`. -/
theorem zero_lt_bindingThresholdMarginal (hfin : M.FiniteExpectationAssump)
    (c : M.CandidatePolicy) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    0 < M.bindingThresholdMarginal c z θ :=
  M.zero_lt_bindingThresholdMarginal_of_expected hfin.toExpectedMonotoneAssump c z θ

/-- **Proposition 3.3 (binding threshold for `T c`)** under `ExpectedMonotoneAssump`: whenever
`M.u.marginalInf < M.bindingThresholdMarginal c z θ`, `T c (w, z, θ) = w ↔ w ≤ w̄_c(z, θ)`. -/
theorem timeIter_eq_self_iff_of_expected (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy)
    (z : Z) (θ : StdSimplex ℝ (Fin N))
    (hlt : M.u.marginalInf < M.bindingThresholdMarginal c z θ) (w : M.wealthDomain) :
    M.timeIterOfExpected hfin c (w, z, θ) = w.1 ↔ w.1 ≤ M.bindingThreshold c z θ := by
  have hw0 := M.nonneg_of_mem_wealthDomain w.2
  have hw_le_zero : M.u.marginal w.1 ≤ M.u.marginalAtZero :=
    (M.u.marginal_antitone hw0).trans_eq M.u.marginal_zero
  rw [bindingThreshold_def,
    M.u.le_invMarginal_iff hw0 hlt (M.bindingThresholdMarginal_le_marginalAtZero c z θ),
    M.bindingThresholdMarginal_eq_min_self c w z θ]
  constructor
  · intro heq
    have hspec := (M.timeIter_eq_iff_of_expected hfin c (w, z, θ) w.1).mp heq
    rw [hspec.2.2, eulerRHS_def]
    exact min_le_min (le_max_left _ _) le_rfl
  · intro hmin
    refine (M.timeIter_eq_iff_of_expected hfin c (w, z, θ) w.1).mpr ⟨hw0, le_rfl, ?_⟩
    rw [eulerRHS_def]
    exact (min_max_eq_of_min_le hw_le_zero hmin).symm

/-- **Proposition 3.3 (binding threshold for `T c`)**: whenever
`M.u.marginalInf < M.bindingThresholdMarginal c z θ`, `T c (w, z, θ) = w ↔ w ≤ w̄_c(z, θ)`. -/
theorem timeIter_eq_self_iff (hfin : M.FiniteExpectationAssump) (c : M.CandidatePolicy)
    (z : Z) (θ : StdSimplex ℝ (Fin N))
    (hlt : M.u.marginalInf < M.bindingThresholdMarginal c z θ) (w : M.wealthDomain) :
    M.timeIter hfin c (w, z, θ) = w.1 ↔ w.1 ≤ M.bindingThreshold c z θ :=
  M.timeIter_eq_self_iff_of_expected hfin.toExpectedMonotoneAssump c z θ hlt w

/-- Boundary case of Proposition 3.3 under `ExpectedMonotoneAssump` when
`M.bindingThresholdMarginal c z θ ≤ M.u.marginalInf`. -/
theorem timeIter_eq_self_of_bindingThresholdMarginal_le_of_expected
    (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy) (z : Z) (θ : StdSimplex ℝ (Fin N))
    (hle : M.bindingThresholdMarginal c z θ ≤ M.u.marginalInf) (w : M.wealthDomain) :
    M.timeIterOfExpected hfin c (w, z, θ) = w.1 := by
  have hw0 := M.nonneg_of_mem_wealthDomain w.2
  have hw_le_zero : M.u.marginal w.1 ≤ M.u.marginalAtZero :=
    (M.u.marginal_antitone hw0).trans_eq M.u.marginal_zero
  have hmin : min (M.expectedNextMarginal c w.1 w z θ) M.u.marginalAtZero ≤ M.u.marginal w.1 := by
    rw [← M.bindingThresholdMarginal_eq_min_self c w z θ]
    exact hle.trans (M.marginalInf_lt_of_mem_wealthDomain).le
  refine (M.timeIter_eq_iff_of_expected hfin c (w, z, θ) w.1).mpr ⟨hw0, le_rfl, ?_⟩
  rw [eulerRHS_def]
  exact (min_max_eq_of_min_le hw_le_zero hmin).symm

/-- Boundary case of Proposition 3.3 when `M.bindingThresholdMarginal c z θ ≤ M.u.marginalInf`:
the borrowing constraint binds identically for every `w ∈ M.wealthDomain`. -/
theorem timeIter_eq_self_of_bindingThresholdMarginal_le (hfin : M.FiniteExpectationAssump)
    (c : M.CandidatePolicy) (z : Z) (θ : StdSimplex ℝ (Fin N))
    (hle : M.bindingThresholdMarginal c z θ ≤ M.u.marginalInf) (w : M.wealthDomain) :
    M.timeIter hfin c (w, z, θ) = w.1 :=
  M.timeIter_eq_self_of_bindingThresholdMarginal_le_of_expected
    hfin.toExpectedMonotoneAssump c z θ hle w

/-- Unconditional Proposition 3.3 threshold equivalence for `T c` whenever `u'_+(∞) = 0` under
`ExpectedMonotoneAssump`. -/
theorem timeIter_eq_self_iff_of_marginalInf_eq_zero_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hinf : M.u.marginalInf = 0) (c : M.CandidatePolicy) (w : M.wealthDomain) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) :
    M.timeIterOfExpected hfin c (w, z, θ) = w.1 ↔ w.1 ≤ M.bindingThreshold c z θ :=
  M.timeIter_eq_self_iff_of_expected hfin c z θ
    (hinf ▸ M.zero_lt_bindingThresholdMarginal_of_expected hfin c z θ) w

/-- Unconditional Proposition 3.3 threshold equivalence for `T c` whenever `u'_+(∞) = 0` (such as
CRRA or CARA utility). -/
theorem timeIter_eq_self_iff_of_marginalInf_eq_zero (hfin : M.FiniteExpectationAssump)
    (hinf : M.u.marginalInf = 0) (c : M.CandidatePolicy) (w : M.wealthDomain) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) :
    M.timeIter hfin c (w, z, θ) = w.1 ↔ w.1 ≤ M.bindingThreshold c z θ :=
  M.timeIter_eq_self_iff_of_marginalInf_eq_zero_of_expected
    hfin.toExpectedMonotoneAssump hinf c w z θ

/-- **Proposition 3.3 (binding threshold for `c*`)** under `ExpectedMonotoneAssump`. -/
theorem optimalPolicy_eq_self_iff_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N))
    (hlt : M.u.marginalInf < M.bindingThresholdMarginal
      (M.optimalPolicyOfExpected hfin hunif) z θ)
    (w : M.wealthDomain) :
    M.optimalPolicyOfExpected hfin hunif (w, z, θ) = w.1 ↔
      w.1 ≤ M.bindingThreshold (M.optimalPolicyOfExpected hfin hunif) z θ := by
  have hfix := M.optimalPolicy_fixedPoint_of_expected hfin hunif
  conv_lhs => rw [← hfix]
  exact M.timeIter_eq_self_iff_of_expected hfin (M.optimalPolicyOfExpected hfin hunif) z θ hlt w

/-- **Proposition 3.3 (binding threshold for `c*`)**: whenever
`M.u.marginalInf < M.bindingThresholdMarginal c* z θ`, `c*(w, z, θ) = w ↔ w ≤ w̄(z, θ)`. -/
theorem optimalPolicy_eq_self_iff (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N))
    (hlt : M.u.marginalInf < M.bindingThresholdMarginal (M.optimalPolicy hfin hunif) z θ)
    (w : M.wealthDomain) :
    M.optimalPolicy hfin hunif (w, z, θ) = w.1 ↔
      w.1 ≤ M.bindingThreshold (M.optimalPolicy hfin hunif) z θ :=
  M.optimalPolicy_eq_self_iff_of_expected hfin.toExpectedMonotoneAssump hunif z θ hlt w

/-- Boundary case of Proposition 3.3 for `c*` under `ExpectedMonotoneAssump` when
`M.bindingThresholdMarginal c* z θ ≤ u'_+(∞)`. -/
theorem optimalPolicy_eq_self_of_bindingThresholdMarginal_le_of_expected
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump) (z : Z)
    (θ : StdSimplex ℝ (Fin N))
    (hle : M.bindingThresholdMarginal (M.optimalPolicyOfExpected hfin hunif) z θ ≤
      M.u.marginalInf)
    (w : M.wealthDomain) :
    M.optimalPolicyOfExpected hfin hunif (w, z, θ) = w.1 := by
  have hfix := M.optimalPolicy_fixedPoint_of_expected hfin hunif
  conv_lhs => rw [← hfix]
  exact M.timeIter_eq_self_of_bindingThresholdMarginal_le_of_expected
    hfin (M.optimalPolicyOfExpected hfin hunif) z θ hle w

/-- Boundary case of Proposition 3.3 for `c*` when `M.bindingThresholdMarginal c* z θ ≤ u'_+(∞)`:
`c*(w, z, θ) = w` for every `w ∈ M.wealthDomain`. -/
theorem optimalPolicy_eq_self_of_bindingThresholdMarginal_le (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N))
    (hle : M.bindingThresholdMarginal (M.optimalPolicy hfin hunif) z θ ≤ M.u.marginalInf)
    (w : M.wealthDomain) :
    M.optimalPolicy hfin hunif (w, z, θ) = w.1 :=
  M.optimalPolicy_eq_self_of_bindingThresholdMarginal_le_of_expected
    hfin.toExpectedMonotoneAssump hunif z θ hle w

/-- Unconditional Proposition 3.3 threshold equivalence for `c*` whenever `u'_+(∞) = 0` under
`ExpectedMonotoneAssump`. -/
theorem optimalPolicy_eq_self_iff_of_marginalInf_eq_zero_of_expected
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump)
    (hinf : M.u.marginalInf = 0) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.optimalPolicyOfExpected hfin hunif (w, z, θ) = w.1 ↔
      w.1 ≤ M.bindingThreshold (M.optimalPolicyOfExpected hfin hunif) z θ :=
  M.optimalPolicy_eq_self_iff_of_expected hfin hunif z θ
    (hinf ▸ M.zero_lt_bindingThresholdMarginal_of_expected hfin
      (M.optimalPolicyOfExpected hfin hunif) z θ) w

/-- Unconditional Proposition 3.3 threshold equivalence for `c*` whenever `u'_+(∞) = 0` (such as
CRRA or CARA utility). -/
theorem optimalPolicy_eq_self_iff_of_marginalInf_eq_zero (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (hinf : M.u.marginalInf = 0) (w : M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.optimalPolicy hfin hunif (w, z, θ) = w.1 ↔
      w.1 ≤ M.bindingThreshold (M.optimalPolicy hfin hunif) z θ :=
  M.optimalPolicy_eq_self_iff_of_marginalInf_eq_zero_of_expected
    hfin.toExpectedMonotoneAssump hunif hinf w z θ

end BindingThreshold

/-! ## Proposition 3.4: Uniform Lower Bound on Consumption -/

section LowerBound

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

/-- Invariance of the uniform linear lower-bound set `𝒞₁` under `T` (`ExpectedMonotoneAssump`).
-/
theorem timeIter_ge_one_sub_mul_of_expected (hfin : M.ExpectedMonotoneAssump) {sBar : ℝ}
    (hsBar : sBar ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : ∀ (w : ℝ), 0 < w → ∀ z θ,
      (∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.u.marginal (sBar * M.R z' ε' * w) ∂M.π) ≤ M.u.marginal w)
    {c : M.CandidatePolicy} (hc : ∀ s : M.StateSpace, (1 - sBar) * s.1.1 ≤ c s)
    (s : M.StateSpace) :
    (1 - sBar) * s.1.1 ≤ M.timeIterOfExpected hfin c s := by
  by_contra! hlt
  rcases s with ⟨w, z, θ⟩
  have h1s_pos : 0 < 1 - sBar := sub_pos.mpr hsBar.2
  have hw_pos : 0 < w.1 := by
    by_contra! hw_np
    have hw0 : w.1 = 0 := le_antisymm hw_np (M.nonneg_of_mem_wealthDomain w.2)
    rw [hw0, mul_zero] at hlt
    exact hlt.not_ge ((M.timeIterOfExpected hfin c).nonneg (w, z, θ))
  have hlb_pos : 0 < (1 - sBar) * w.1 := mul_pos h1s_pos hw_pos
  have hlb_lt_w : (1 - sBar) * w.1 < w.1 := by nlinarith [hsBar.1]
  set ξ := M.timeIterOfExpected hfin c (w, z, θ)
  have hξ_nn : 0 ≤ ξ := (M.timeIterOfExpected hfin c).nonneg (w, z, θ)
  have hξ_lt_w : ξ < w.1 := hlt.trans hlb_lt_w
  have hspec := (M.timeIter_eq_iff_of_expected hfin c (w, z, θ) ξ).mp rfl
  have hm_eq : M.u.marginal ξ = min (M.expectedNextMarginal c ξ w z θ) M.u.marginalAtZero :=
    clamp_eq_min_of_lt hspec.2.2 (M.marginal_lt_of_lt hξ_nn hξ_lt_w)
  have hexp_le : M.expectedNextMarginal c ξ w z θ ≤ M.u.marginal ((1 - sBar) * w.1) := by
    refine le_trans (Finset.sum_le_sum fun z' _ ↦
      mul_le_mul_of_nonneg_left (lintegral_mono fun ε' ↦
        mul_le_mul_of_nonneg_left ?_ bot_le) bot_le) (hbound ((1 - sBar) * w.1) hlb_pos z θ)
    let y : ℝ := M.R z' ε' * (w.1 - ξ) + M.Y z' ε'
    have hy_mem : y ∈ M.wealthDomain := M.mem_wealthDomain_of_pos
      (add_pos_of_pos_of_nonneg (mul_pos (hfin.pos_R z' ε') (sub_pos.mpr hξ_lt_w))
        (M.nonneg_Y z' ε'))
    rw [M.evalMarginalPolicy_of_mem c hy_mem]
    have hc_lb : (1 - sBar) * y ≤
        c (⟨y, hy_mem⟩, z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') :=
      hc (⟨y, hy_mem⟩, z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z')
    have hy_arg : sBar * M.R z' ε' * ((1 - sBar) * w.1) ≤ (1 - sBar) * y := by
      dsimp only [y]
      have hdiff : sBar * w.1 ≤ w.1 - ξ := by linarith
      have hRY : sBar * M.R z' ε' * w.1 ≤ M.R z' ε' * (w.1 - ξ) := by
        nlinarith [M.nonneg_R z' ε']
      nlinarith [M.nonneg_Y z' ε']
    exact (M.u.marginal_antitone hc_lb).trans (M.u.marginal_antitone hy_arg)
  exact (M.marginal_lt_of_lt hξ_nn hlt).not_ge
    (hm_eq ▸ (min_le_left _ _).trans hexp_le)

/-- Invariance of the uniform linear lower-bound set `𝒞₁` under `T`. -/
theorem timeIter_ge_one_sub_mul (hfin : M.FiniteExpectationAssump) {sBar : ℝ}
    (hsBar : sBar ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : ∀ (w : ℝ), 0 < w → ∀ z θ,
      (∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.u.marginal (sBar * M.R z' ε' * w) ∂M.π) ≤ M.u.marginal w)
    {c : M.CandidatePolicy} (hc : ∀ s : M.StateSpace, (1 - sBar) * s.1.1 ≤ c s)
    (s : M.StateSpace) :
    (1 - sBar) * s.1.1 ≤ M.timeIter hfin c s :=
  M.timeIter_ge_one_sub_mul_of_expected hfin.toExpectedMonotoneAssump hsBar hbound hc s

/-- **Proposition 3.4 (uniform lower bound on optimal consumption)** under
`ExpectedMonotoneAssump`. -/
theorem optimalPolicy_ge_one_sub_mul_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) {sBar : ℝ} (hsBar : sBar ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : ∀ (w : ℝ), 0 < w → ∀ z θ,
      (∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.u.marginal (sBar * M.R z' ε' * w) ∂M.π) ≤ M.u.marginal w)
    (s : M.StateSpace) :
    (1 - sBar) * s.1.1 ≤ M.optimalPolicyOfExpected hfin hunif s := by
  have hiter : ∀ (k : ℕ) (s' : M.StateSpace),
      (1 - sBar) * s'.1.1 ≤ ((M.timeIterOfExpected hfin)^[k] M.idPolicy) s' := by
    intro k
    induction k with
    | zero =>
      intro s'
      simp only [Function.iterate_zero, id_eq, M.idPolicy_apply]
      nlinarith [hsBar.1, M.nonneg_of_mem_wealthDomain s'.1.2]
    | succ k ih =>
      intro s'
      rw [Function.iterate_succ_apply']
      exact M.timeIter_ge_one_sub_mul_of_expected hfin hsBar hbound ih s'
  exact ge_of_tendsto
    (M.tendsto_timeIter_iterate_apply_of_expected hfin hunif M.idPolicy s)
    (Eventually.of_forall fun k ↦ hiter k s)

/-- **Proposition 3.4 (uniform lower bound on optimal consumption)**: if `s̄ ∈ (0, 1)` satisfies
the uniform Euler bound (Eq. (11)), then `c*(w, z, θ) ≥ (1 - s̄) w` everywhere on `M.StateSpace`. -/
theorem optimalPolicy_ge_one_sub_mul (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) {sBar : ℝ} (hsBar : sBar ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : ∀ (w : ℝ), 0 < w → ∀ z θ,
      (∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.u.marginal (sBar * M.R z' ε' * w) ∂M.π) ≤ M.u.marginal w)
    (s : M.StateSpace) :
    (1 - sBar) * s.1.1 ≤ M.optimalPolicy hfin hunif s :=
  M.optimalPolicy_ge_one_sub_mul_of_expected
    hfin.toExpectedMonotoneAssump hunif hsBar hbound s

end LowerBound

/-! ## Proposition 3.5: Concavity and Asymptotic Linearity under CRRA -/

section CRRAConcavity

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]

private lemma wealthDomain_eq_Ioi_of_crra (M : SavingsModel Z N E) {γ : ℝ} (hγ : 0 < γ)
    (hu : M.u = crraUtility γ hγ) :
    M.wealthDomain = Set.Ioi 0 := by
  simp only [wealthDomain_def, hu, crraUtility_marginalAtZero hγ, ↓reduceIte]

private lemma marginal_of_pos_of_crra (M : SavingsModel Z N E) {γ : ℝ} (hγ : 0 < γ)
    (hu : M.u = crraUtility γ hγ) {x : ℝ} (hx : 0 < x) :
    M.u.marginal x = ENNReal.ofReal (x ^ (-γ)) := by
  rw [hu, UtilityFn.marginal_of_pos _ hx, crraUtility_deriv hγ hx]

private lemma measurable_prod_discrete_left {Z₀ E₀ : Type*} [Finite Z₀] [MeasurableSpace Z₀]
    [MeasurableSingletonClass Z₀] [MeasurableSpace E₀] {f : Z₀ × E₀ → ℝ}
    (hf : ∀ z, Measurable (fun ε ↦ f (z, ε))) : Measurable f := by
  classical
  have _ := Fintype.ofFinite Z₀
  have heq : f = fun p ↦ ∑ z₀ : Z₀,
      (Prod.fst ⁻¹' ({z₀} : Set Z₀)).indicator (fun q : Z₀ × E₀ ↦ f (z₀, q.2)) p := by
    ext ⟨z, ε⟩
    rw [Finset.sum_eq_single z]
    · exact (Set.indicator_of_mem (s := Prod.fst ⁻¹' ({z} : Set Z₀))
        (Set.mem_preimage.mpr (Set.mem_singleton z)) _).symm
    · intro z₀ _ hz₀
      exact Set.indicator_of_notMem (s := Prod.fst ⁻¹' ({z₀} : Set Z₀))
        (fun h ↦ hz₀ (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h)).symm) _
    · intro hz; exact absurd (Finset.mem_univ z) hz
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun z₀ _ ↦
    ((hf z₀).comp measurable_snd).indicator ((measurableSet_singleton z₀).preimage measurable_fst)

private lemma lintegral_crra_measure (M : SavingsModel Z N E) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) {Φ : Z × E → ℝ≥0∞} (hΦ : Measurable Φ) :
    let μ₀ : Measure Z := Measure.sum fun z' : Z ↦
      ENNReal.ofReal (subjectiveTransition M.P θ z z') • Measure.dirac z'
    let D : Z × E → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (M.β ω.1 ω.2 * M.R ω.1 ω.2)
    ∫⁻ ω, Φ ω ∂((μ₀.prod M.π).withDensity D) =
      ∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') * Φ (z', ε') ∂M.π := by
  intro μ₀ D
  let _ := M.prob_π
  have hD : Measurable D :=
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_prod_discrete_left fun z' ↦ (M.measurable_β z').mul (M.measurable_R z'))
  have _ : IsFiniteMeasure μ₀ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hΦ]
  change ∫⁻ ω, (D * Φ) ω ∂(μ₀.prod M.π) = _
  rw [lintegral_prod _ (hD.mul hΦ).aemeasurable, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' z' (hD.mul hΦ).lintegral_prod_right']
  rfl

private lemma evalPolicyAt_monotone_real (M : SavingsModel Z N E) (c : M.CandidatePolicy)
    (z' : Z) (θ' : StdSimplex ℝ (Fin N)) :
    Monotone (fun y : ℝ ↦ M.evalPolicyAt c y z' θ') := by
  intro y₁ y₂ hy
  dsimp only
  by_cases h1 : y₁ ∈ M.wealthDomain
  · have h2 : y₂ ∈ M.wealthDomain := by
      rw [wealthDomain_def] at h1 ⊢
      split_ifs at h1 ⊢
      · exact lt_of_lt_of_le h1 hy
      · exact le_trans h1 hy
    rw [M.evalPolicyAt_of_mem c h1, M.evalPolicyAt_of_mem c h2]
    exact c.monotone_wealth z' θ' (Subtype.mk_le_mk.mpr hy)
  · rw [M.evalPolicyAt_of_notMem c h1]
    by_cases h2 : y₂ ∈ M.wealthDomain
    · rw [M.evalPolicyAt_of_mem c h2]; exact c.nonneg _
    · rw [M.evalPolicyAt_of_notMem c h2]

private lemma timeIter_crra_concaveOn_tail (M : SavingsModel Z N E) {γ : ℝ} (hγ : 0 < γ)
    (hu : M.u = crraUtility γ hγ) (hfin : M.ExpectedMonotoneAssump)
    {c : M.CandidatePolicy}
    (hc : ∀ z' θ', ConcaveOn ℝ M.wealthDomain (fun w ↦ M.evalPolicyAt c w z' θ'))
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    ConcaveOn ℝ (Set.Ioi (M.bindingThreshold c z θ))
      (fun w ↦ M.evalPolicyAt (M.timeIterOfExpected hfin c) w z θ) := by
  set wbar := M.bindingThreshold c z θ
  have hwbar_nn : 0 ≤ wbar := M.bindingThreshold_nonneg c z θ
  have hdom : M.wealthDomain = Set.Ioi 0 := M.wealthDomain_eq_Ioi_of_crra hγ hu
  have hm_top : M.u.marginalAtZero = ⊤ := by rw [hu, crraUtility_marginalAtZero hγ]
  have hm_inf : M.u.marginalInf = 0 := by rw [hu, crraUtility_marginalInf hγ]
  refine ⟨convex_Ioi wbar, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioi, smul_eq_mul] at hw₁ hw₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
  set w := a * w₁ + b * w₂
  have hw_gt : wbar < w := by nlinarith
  have hw₁_mem : w₁ ∈ M.wealthDomain := hdom ▸ lt_of_le_of_lt hwbar_nn hw₁
  have hw₂_mem : w₂ ∈ M.wealthDomain := hdom ▸ lt_of_le_of_lt hwbar_nn hw₂
  have hw_mem : w ∈ M.wealthDomain := hdom ▸ lt_of_le_of_lt hwbar_nn hw_gt
  rw [M.evalPolicyAt_of_mem _ hw₁_mem, M.evalPolicyAt_of_mem _ hw₂_mem,
    M.evalPolicyAt_of_mem _ hw_mem]
  set ξ₁ := M.timeIterOfExpected hfin c (⟨w₁, hw₁_mem⟩, z, θ)
  set ξ₂ := M.timeIterOfExpected hfin c (⟨w₂, hw₂_mem⟩, z, θ)
  set ξw := M.timeIterOfExpected hfin c (⟨w, hw_mem⟩, z, θ)
  have hξ_lt_of : ∀ (x : M.wealthDomain), wbar < x.1 →
      M.timeIterOfExpected hfin c (x, z, θ) < x.1 :=
    fun x hx ↦ lt_of_le_of_ne ((M.timeIterOfExpected hfin c).le_wealth _) fun heq ↦
      not_le_of_gt hx
        ((M.timeIter_eq_self_iff_of_marginalInf_eq_zero_of_expected hfin hm_inf c x z θ).mp heq)
  have hξ₁_pos : 0 < ξ₁ := (M.timeIterOfExpected hfin c).pos_of_marginalAtZero_eq_top hm_top _
  have hξ₂_pos : 0 < ξ₂ := (M.timeIterOfExpected hfin c).pos_of_marginalAtZero_eq_top hm_top _
  have hξw_pos : 0 < ξw := (M.timeIterOfExpected hfin c).pos_of_marginalAtZero_eq_top hm_top _
  have hξ₁_lt : ξ₁ < w₁ := hξ_lt_of ⟨w₁, hw₁_mem⟩ hw₁
  have hξ₂_lt : ξ₂ < w₂ := hξ_lt_of ⟨w₂, hw₂_mem⟩ hw₂
  have hξw_lt : ξw < w := hξ_lt_of ⟨w, hw_mem⟩ hw_gt
  have heul : ∀ (x : M.wealthDomain) (hx : M.timeIterOfExpected hfin c (x, z, θ) < x.1),
      M.u.marginal (M.timeIterOfExpected hfin c (x, z, θ)) =
        M.expectedNextMarginal c (M.timeIterOfExpected hfin c (x, z, θ)) x z θ :=
    fun x hx ↦ by
      have hξ_pos :=
        (M.timeIterOfExpected hfin c).pos_of_marginalAtZero_eq_top hm_top (x, z, θ)
      have hspec := (M.timeIter_eq_iff_of_expected hfin c (x, z, θ)
        (M.timeIterOfExpected hfin c (x, z, θ))).mp rfl
      refine clamp_eq_of_lt_of_lt hspec.2.2 (M.marginal_lt_of_lt hξ_pos.le hx) ?_
      rw [← M.u.marginal_zero]; exact M.marginal_lt_of_lt le_rfl hξ_pos
  by_contra! hlt
  let θ' : Z → StdSimplex ℝ (Fin N) :=
    fun z' ↦ bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z'
  let wHat : ℝ → ℝ → Z × E → ℝ := fun x ξ ω ↦ M.R ω.1 ω.2 * (x - ξ) + M.Y ω.1 ω.2
  have hwHat_pos : ∀ {x ξ : ℝ}, ξ < x → ∀ ω, 0 < wHat x ξ ω := fun hlt' ω ↦
    add_pos_of_pos_of_nonneg (mul_pos (hfin.pos_R ω.1 ω.2) (sub_pos.mpr hlt')) (M.nonneg_Y ω.1 ω.2)
  have hwHat_ge : ∀ ω, a * wHat w₁ ξ₁ ω + b * wHat w₂ ξ₂ ω ≤ wHat w ξw ω := fun ω ↦ by
    have hdiff : a * (w₁ - ξ₁) + b * (w₂ - ξ₂) ≤ w - ξw := by dsimp only [w]; linarith
    calc a * wHat w₁ ξ₁ ω + b * wHat w₂ ξ₂ ω
        = M.R ω.1 ω.2 * (a * (w₁ - ξ₁) + b * (w₂ - ξ₂)) + (a + b) * M.Y ω.1 ω.2 := by
          dsimp only [wHat]; ring
      _ = M.R ω.1 ω.2 * (a * (w₁ - ξ₁) + b * (w₂ - ξ₂)) + M.Y ω.1 ω.2 := by rw [hab, one_mul]
      _ ≤ wHat w ξw ω := add_le_add (mul_le_mul_of_nonneg_left hdiff (M.nonneg_R ω.1 ω.2)) le_rfl
  let f : Z × E → ℝ := fun ω ↦ a * M.evalPolicyAt c (wHat w₁ ξ₁ ω) ω.1 (θ' ω.1)
  let g : Z × E → ℝ := fun ω ↦ b * M.evalPolicyAt c (wHat w₂ ξ₂ ω) ω.1 (θ' ω.1)
  let cHat : Z × E → ℝ := fun ω ↦ M.evalPolicyAt c (wHat w ξw ω) ω.1 (θ' ω.1)
  have hfg_pos : ∀ (r x ξ : ℝ), 0 < r → ξ < x →
      ∀ ω, 0 < r * M.evalPolicyAt c (wHat x ξ ω) ω.1 (θ' ω.1) := fun r x ξ hr hlt' ω ↦ by
    rw [M.evalPolicyAt_of_mem c (M.mem_wealthDomain_of_pos (hwHat_pos hlt' ω))]
    exact mul_pos hr (c.pos_of_marginalAtZero_eq_top hm_top _)
  have hf_pos : ∀ ω, 0 < f ω := hfg_pos a w₁ ξ₁ ha_pos hξ₁_lt
  have hg_pos : ∀ ω, 0 < g ω := hfg_pos b w₂ ξ₂ hb_pos hξ₂_lt
  have hfg_le : ∀ ω, f ω + g ω ≤ cHat ω := fun ω ↦ by
    have h1 := (hc ω.1 (θ' ω.1)).2 (M.mem_wealthDomain_of_pos (hwHat_pos hξ₁_lt ω))
      (M.mem_wealthDomain_of_pos (hwHat_pos hξ₂_lt ω)) ha hb hab
    simp only [smul_eq_mul] at h1
    exact h1.trans (M.evalPolicyAt_monotone_real c ω.1 (θ' ω.1) (hwHat_ge ω))
  have hmeas_c_rpow : ∀ (ξ x : ℝ), Measurable (fun ω : Z × E ↦
      ENNReal.ofReal (M.evalPolicyAt c (wHat x ξ ω) ω.1 (θ' ω.1) ^ (-γ))) := fun ξ x ↦
    ENNReal.continuous_ofReal.measurable.comp ((measurable_prod_discrete_left fun z' ↦
      (M.evalPolicyAt_monotone_real c z' (θ' z')).measurable.comp
        (((M.measurable_R z').mul measurable_const).add (M.measurable_Y z'))).pow_const (-γ))
  have hmeas_scale : ∀ (s x ξ : ℝ), Measurable (fun ω : Z × E ↦
      s * M.evalPolicyAt c (wHat x ξ ω) ω.1 (θ' ω.1)) := fun s x ξ ↦
    measurable_prod_discrete_left fun z' ↦
      ((M.evalPolicyAt_monotone_real c z' (θ' z')).measurable.comp
        (((M.measurable_R z').mul measurable_const).add (M.measurable_Y z'))).const_mul s
  let μ₀ : Measure Z := Measure.sum fun z' : Z ↦
    ENNReal.ofReal (subjectiveTransition M.P θ z z') • Measure.dirac z'
  let D : Z × E → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (M.β ω.1 ω.2 * M.R ω.1 ω.2)
  let μ : Measure (Z × E) := (μ₀.prod M.π).withDensity D
  have hint_c : ∀ (x : M.wealthDomain) (ξ : ℝ) (hξ_lt : ξ < x.1)
      (hm_eq : M.u.marginal ξ = M.expectedNextMarginal c ξ x z θ) (hξ_pos : 0 < ξ),
      ∫⁻ ω, ENNReal.ofReal (M.evalPolicyAt c (wHat x.1 ξ ω) ω.1 (θ' ω.1) ^ (-γ)) ∂μ =
        ENNReal.ofReal (ξ ^ (-γ)) := by
    intro x ξ hξ_lt hm_eq hξ_pos
    rw [M.lintegral_crra_measure z θ (hmeas_c_rpow ξ x.1),
      ← M.marginal_of_pos_of_crra hγ hu hξ_pos, hm_eq, expectedNextMarginal_def]
    refine Finset.sum_congr rfl fun z' _ ↦ congrArg _ (lintegral_congr fun ε' ↦ congrArg _ ?_)
    have hmem : wHat x.1 ξ (z', ε') ∈ M.wealthDomain :=
      M.mem_wealthDomain_of_pos (hwHat_pos hξ_lt (z', ε'))
    rw [M.evalMarginalPolicy_of_mem c hmem, M.evalPolicyAt_of_mem c hmem]
    exact (M.marginal_of_pos_of_crra hγ hu (c.pos_of_marginalAtZero_eq_top hm_top _)).symm
  have hI_scale : ∀ (r : ℝ) (x : M.wealthDomain) (ξ : ℝ), 0 < r → ξ < x.1 → 0 < ξ →
      M.u.marginal ξ = M.expectedNextMarginal c ξ x z θ →
      ∫⁻ ω, ENNReal.ofReal ((r * M.evalPolicyAt c (wHat x.1 ξ ω) ω.1 (θ' ω.1)) ^ (-γ)) ∂μ =
        ENNReal.ofReal ((r * ξ) ^ (-γ)) := by
    intro r x ξ hr hξ_lt hξ_pos hm_eq
    have heq : (fun ω ↦ ENNReal.ofReal
          ((r * M.evalPolicyAt c (wHat x.1 ξ ω) ω.1 (θ' ω.1)) ^ (-γ))) = fun ω ↦
        ENNReal.ofReal (r ^ (-γ)) *
          ENNReal.ofReal (M.evalPolicyAt c (wHat x.1 ξ ω) ω.1 (θ' ω.1) ^ (-γ)) := funext fun ω ↦ by
      have hcpos : 0 < M.evalPolicyAt c (wHat x.1 ξ ω) ω.1 (θ' ω.1) := by
        rw [M.evalPolicyAt_of_mem c (M.mem_wealthDomain_of_pos (hwHat_pos hξ_lt ω))]
        exact c.pos_of_marginalAtZero_eq_top hm_top _
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr (-γ)).le, Real.mul_rpow hr.le hcpos.le]
    rw [heq, lintegral_const_mul _ (hmeas_c_rpow ξ x.1), hint_c x ξ hξ_lt hm_eq hξ_pos,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr (-γ)).le, Real.mul_rpow hr.le hξ_pos.le]
  have hI_f := hI_scale a ⟨w₁, hw₁_mem⟩ ξ₁ ha_pos hξ₁_lt hξ₁_pos (heul ⟨w₁, hw₁_mem⟩ hξ₁_lt)
  have hI_g := hI_scale b ⟨w₂, hw₂_mem⟩ ξ₂ hb_pos hξ₂_lt hξ₂_pos (heul ⟨w₂, hw₂_mem⟩ hξ₂_lt)
  have hI_c := hint_c ⟨w, hw_mem⟩ ξw hξw_lt (heul ⟨w, hw_mem⟩ hξw_lt) hξw_pos
  have hf_int_lt : (∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ) < ⊤ := hI_f ▸ ENNReal.ofReal_lt_top
  have hmink := PaperLib.MeasureTheory.rpow_neg_inv_lintegral_ofReal_add_ge hγ
    (hmeas_scale a w₁ ξ₁).aemeasurable (hmeas_scale b w₂ ξ₂).aemeasurable
    (ae_of_all _ hf_pos) (ae_of_all _ hg_pos)
    (hI_f ▸ ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (mul_pos ha_pos hξ₁_pos) (-γ)))
    hf_int_lt
    (hI_g ▸ ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (mul_pos hb_pos hξ₂_pos) (-γ)))
    (hI_g ▸ ENNReal.ofReal_lt_top)
  have hpow_id : ∀ {x : ℝ}, 0 < x → ((x ^ (-γ)) ^ (-1 / γ)) = x := fun {x} hx ↦ by
    rw [← Real.rpow_mul hx.le, show -γ * (-1 / γ) = 1 by field_simp [hγ.ne'], Real.rpow_one]
  have hL1 : (∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ).toReal ^ (-1 / γ) = a * ξ₁ := by
    rw [hI_f, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (mul_pos ha_pos hξ₁_pos) (-γ)).le,
      hpow_id (mul_pos ha_pos hξ₁_pos)]
  have hL2 : (∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ).toReal ^ (-1 / γ) = b * ξ₂ := by
    rw [hI_g, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (mul_pos hb_pos hξ₂_pos) (-γ)).le,
      hpow_id (mul_pos hb_pos hξ₂_pos)]
  have hIfg_le : ∫⁻ ω, ENNReal.ofReal (cHat ω ^ (-γ)) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ :=
    lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (add_pos (hf_pos ω) (hg_pos ω)) (hfg_le ω) (neg_nonpos.2 hγ.le))
  have hIfg_top : ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ :=
    lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (hf_pos ω) (le_add_of_nonneg_right (hg_pos ω).le) (neg_nonpos.2 hγ.le))
  have hIfg_pos_real : 0 < (∫⁻ ω, ENNReal.ofReal (cHat ω ^ (-γ)) ∂μ).toReal := by
    rw [hI_c, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hξw_pos (-γ)).le]
    exact Real.rpow_pos_of_pos hξw_pos (-γ)
  have hR_le : (∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ).toReal ^ (-1 / γ) ≤ ξw := by
    have htoReal_le := ENNReal.toReal_mono (lt_of_le_of_lt hIfg_top hf_int_lt).ne hIfg_le
    refine (Real.rpow_le_rpow_of_nonpos hIfg_pos_real htoReal_le
      (div_neg_of_neg_of_pos neg_one_lt_zero hγ).le).trans_eq ?_
    rw [hI_c, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hξw_pos (-γ)).le, hpow_id hξw_pos]
  rw [hL1, hL2] at hmink
  linarith [hmink.trans hR_le]

private lemma concaveOn_Ioi_of_linear_below_and_tail {f : ℝ → ℝ} {wbar : ℝ}
    (hwbar : 0 < wbar)
    (hcont : ContinuousOn f (Set.Ioi 0)) (hlin : ∀ w, 0 < w → w ≤ wbar → f w = w)
    (hle : ∀ w, 0 < w → f w ≤ w) (htail : ConcaveOn ℝ (Set.Ioi wbar) f) :
    ConcaveOn ℝ (Set.Ioi 0) f := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioi, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
  have hsymm : ∀ {x₀ y₀ a₀ b₀ : ℝ}, 0 < x₀ → 0 < y₀ → x₀ ≤ y₀ → 0 < a₀ → 0 < b₀ → a₀ + b₀ = 1 →
      a₀ * f x₀ + b₀ * f y₀ ≤ f (a₀ * x₀ + b₀ * y₀) := by
    intro x₀ y₀ a₀ b₀ hx₀ hy₀ hxy ha₀ hb₀ hab₀
    set w := a₀ * x₀ + b₀ * y₀
    have hw_pos : 0 < w := by positivity
    rcases le_or_gt y₀ wbar with hy_le | hy_gt
    · have hw_le : w ≤ wbar := by dsimp only [w]; nlinarith
      rw [hlin x₀ hx₀ (hxy.trans hy_le), hlin y₀ hy₀ hy_le, hlin w hw_pos hw_le]
    · rcases lt_or_ge wbar x₀ with hx_gt | hx_le
      · simpa only [smul_eq_mul] using htail.2 hx_gt hy_gt ha₀.le hb₀.le hab₀
      · rcases le_or_gt w wbar with hw_le | hw_gt
        · rw [hlin w hw_pos hw_le, hlin x₀ hx₀ hx_le]; nlinarith [hle y₀ hy₀]
        · have hconv_u : ∀ u ∈ Set.Ioo wbar w,
              ((y₀ - w) / (y₀ - u)) * f u + ((w - u) / (y₀ - u)) * f y₀ ≤ f w := by
            intro u hu
            have huy : u < y₀ :=
              hu.2.trans (by dsimp only [w]; nlinarith [lt_of_le_of_lt hx_le hy_gt])
            have h1_nn : 0 ≤ (y₀ - w) / (y₀ - u) := div_nonneg
              (by dsimp only [w]; nlinarith [lt_of_le_of_lt hx_le hy_gt]) (sub_pos.mpr huy).le
            have h2_nn : 0 ≤ (w - u) / (y₀ - u) :=
              div_nonneg (sub_pos.mpr hu.2).le (sub_pos.mpr huy).le
            have hsum : (y₀ - w) / (y₀ - u) + (w - u) / (y₀ - u) = 1 := by
              field_simp [(sub_pos.mpr huy).ne']; ring
            have hpt : (y₀ - w) / (y₀ - u) * u + (w - u) / (y₀ - u) * y₀ = w := by
              field_simp [(sub_pos.mpr huy).ne']; ring
            simpa only [smul_eq_mul, hpt] using htail.2 hu.1 hy_gt h1_nn h2_nn hsum
          have hy_sub_ne : y₀ - wbar ≠ 0 := (sub_pos.mpr hy_gt).ne'
          have hcont_wbar : Tendsto f (𝓝[>] wbar) (𝓝 wbar) := by
            have h1 := (hcont.continuousAt (isOpen_Ioi.mem_nhds hwbar)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi wbar))
            rwa [hlin wbar hwbar le_rfl] at h1
          have hlim_lhs : Tendsto (fun u : ℝ ↦
                ((y₀ - w) / (y₀ - u)) * f u + ((w - u) / (y₀ - u)) * f y₀)
              (𝓝[>] wbar)
              (𝓝 (((y₀ - w) / (y₀ - wbar)) * wbar + ((w - wbar) / (y₀ - wbar)) * f y₀)) := by
            have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[>] wbar) (𝓝 wbar) :=
              tendsto_id.mono_left nhdsWithin_le_nhds
            exact (((tendsto_const_nhds.div (tendsto_const_nhds.sub hid) hy_sub_ne).mul
              hcont_wbar)).add (((tendsto_const_nhds.sub hid).div
              (tendsto_const_nhds.sub hid) hy_sub_ne).mul tendsto_const_nhds)
          have hstep1 := le_of_tendsto hlim_lhs
            (Eventually.mono (Ioo_mem_nhdsGT hw_gt) fun u hu ↦ hconv_u u hu)
          have hdiff_id : ((y₀ - w) / (y₀ - wbar)) * wbar + ((w - wbar) / (y₀ - wbar)) * f y₀ -
              (a₀ * f x₀ + b₀ * f y₀) = a₀ * (wbar - x₀) * (y₀ - f y₀) / (y₀ - wbar) := by
            rw [hlin x₀ hx₀ hx_le]; dsimp only [w]
            rw [show b₀ = 1 - a₀ by linarith]; field_simp [hy_sub_ne]; ring
          have hdiff_nn : 0 ≤ a₀ * (wbar - x₀) * (y₀ - f y₀) / (y₀ - wbar) :=
            div_nonneg (mul_nonneg (mul_nonneg ha₀.le (sub_nonneg.mpr hx_le))
              (sub_nonneg.mpr (hle y₀ hy₀))) (sub_pos.mpr hy_gt).le
          linarith
  rcases le_total x y with hxy | hyx
  · exact hsymm hx hy hxy ha_pos hb_pos hab
  · simpa only [add_comm] using hsymm hy hx hyx hb_pos ha_pos (by linarith)

/-- Time iteration preserves CRRA wealth concavity under `ExpectedMonotoneAssump`. -/
theorem concaveOn_timeIter_wealth_of_expected (M : SavingsModel Z N E) {γ : ℝ} (hγ : 0 < γ)
    (hu : M.u = crraUtility γ hγ) (hfin : M.ExpectedMonotoneAssump) {c : M.CandidatePolicy}
    (hc : ∀ z' θ', ConcaveOn ℝ M.wealthDomain (fun w ↦ M.evalPolicyAt c w z' θ'))
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    ConcaveOn ℝ M.wealthDomain (fun w ↦ M.evalPolicyAt (M.timeIterOfExpected hfin c) w z θ) := by
  have hdom : M.wealthDomain = Set.Ioi 0 := M.wealthDomain_eq_Ioi_of_crra hγ hu
  have hm_top : M.u.marginalAtZero = ⊤ := by rw [hu, crraUtility_marginalAtZero hγ]
  have hm_inf : M.u.marginalInf = 0 := by rw [hu, crraUtility_marginalInf hγ]
  set wbar := M.bindingThreshold c z θ
  have hwbar_pos : 0 < wbar := by
    have hlt_top : M.bindingThresholdMarginal c z θ < M.u.marginalAtZero := by
      rw [M.bindingThresholdMarginal_eq_min_self c ⟨1, M.mem_wealthDomain_of_pos zero_lt_one⟩,
        hm_top, min_top_right]
      obtain ⟨K, hK_lt, hK⟩ := M.expectedNextMarginal_le_bound_of_expected hfin c
      exact (hK _ 1 z θ le_rfl).trans_lt hK_lt
    exact M.u.invMarginal_pos_of_lt
      (hm_inf ▸ M.zero_lt_bindingThresholdMarginal_of_expected hfin c z θ) hlt_top
  have hcont : ContinuousOn (fun w ↦ M.evalPolicyAt (M.timeIterOfExpected hfin c) w z θ)
      (Set.Ioi 0) := by
    have hcont_sub :
        Continuous (fun w : M.wealthDomain ↦ M.timeIterOfExpected hfin c (w, z, θ)) :=
      (M.timeIterOfExpected hfin c).continuous_toFun.comp (continuous_id.prodMk continuous_const)
    refine hdom ▸ (continuousOn_iff_continuous_domRestrict.mpr
      (hcont_sub.congr fun w ↦ (M.evalPolicyAt_of_mem _ w.2 z θ).symm))
  have hlin : ∀ w, 0 < w → w ≤ wbar →
      M.evalPolicyAt (M.timeIterOfExpected hfin c) w z θ = w := fun w hw hle ↦ by
    have hmem : w ∈ M.wealthDomain := hdom ▸ hw
    rw [M.evalPolicyAt_of_mem _ hmem]
    exact (M.timeIter_eq_self_iff_of_marginalInf_eq_zero_of_expected hfin hm_inf c ⟨w, hmem⟩ z
      θ).mpr hle
  have hle : ∀ w, 0 < w → M.evalPolicyAt (M.timeIterOfExpected hfin c) w z θ ≤ w := fun w hw ↦ by
    have hmem : w ∈ M.wealthDomain := hdom ▸ hw
    rw [M.evalPolicyAt_of_mem _ hmem]; exact (M.timeIterOfExpected hfin c).le_wealth _
  rw [hdom]
  exact concaveOn_Ioi_of_linear_below_and_tail hwbar_pos hcont hlin hle
    (M.timeIter_crra_concaveOn_tail hγ hu hfin hc z θ)

/-- Time iteration preserves CRRA wealth concavity. -/
theorem concaveOn_timeIter_wealth (M : SavingsModel Z N E) {γ : ℝ} (hγ : 0 < γ)
    (hu : M.u = crraUtility γ hγ) (hfin : M.FiniteExpectationAssump) {c : M.CandidatePolicy}
    (hc : ∀ z' θ', ConcaveOn ℝ M.wealthDomain (fun w ↦ M.evalPolicyAt c w z' θ'))
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    ConcaveOn ℝ M.wealthDomain (fun w ↦ M.evalPolicyAt (M.timeIter hfin c) w z θ) :=
  M.concaveOn_timeIter_wealth_of_expected hγ hu hfin.toExpectedMonotoneAssump hc z θ

/-- **Proposition 3.5 (concavity of optimal consumption under CRRA)** under
`ExpectedMonotoneAssump`. -/
theorem concaveOn_optimalPolicy_wealth_of_expected (M : SavingsModel Z N E) {γ : ℝ} (hγ : 0 < γ)
    (hu : M.u = crraUtility γ hγ) (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    ConcaveOn ℝ M.wealthDomain
      (fun w ↦ M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w z θ) := by
  have hdom : M.wealthDomain = Set.Ioi 0 := M.wealthDomain_eq_Ioi_of_crra hγ hu
  have hiter : ∀ (k : ℕ) (z' : Z) (θ' : StdSimplex ℝ (Fin N)), ConcaveOn ℝ M.wealthDomain
      (fun w ↦ M.evalPolicyAt ((M.timeIterOfExpected hfin)^[k] M.idPolicy) w z' θ') := by
    intro k; induction k with
    | zero =>
      intro z' θ'; rw [hdom]
      refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hx' : x ∈ M.wealthDomain := hdom ▸ hx; have hy' : y ∈ M.wealthDomain := hdom ▸ hy
      have hxy' : a • x + b • y ∈ M.wealthDomain := hdom ▸ convex_Ioi (0 : ℝ) hx hy ha hb hab
      dsimp only; rw [M.evalPolicyAt_of_mem _ hx', M.evalPolicyAt_of_mem _ hy',
        M.evalPolicyAt_of_mem _ hxy']; simp [smul_eq_mul]
    | succ k ih =>
      intro z' θ'; rw [Function.iterate_succ_apply']
      exact M.concaveOn_timeIter_wealth_of_expected hγ hu hfin ih z' θ'
  refine ⟨hdom ▸ convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ M.wealthDomain :=
    hdom ▸ convex_Ioi (0 : ℝ) (hdom ▸ hx) (hdom ▸ hy) ha hb hab
  dsimp only; rw [M.evalPolicyAt_of_mem _ hx, M.evalPolicyAt_of_mem _ hy,
    M.evalPolicyAt_of_mem _ hxy]
  have hx_lim := M.tendsto_timeIter_iterate_apply_of_expected hfin hunif M.idPolicy (⟨x, hx⟩, z, θ)
  have hy_lim := M.tendsto_timeIter_iterate_apply_of_expected hfin hunif M.idPolicy (⟨y, hy⟩, z, θ)
  have hxy_lim := M.tendsto_timeIter_iterate_apply_of_expected hfin hunif M.idPolicy
    (⟨a • x + b • y, hxy⟩, z, θ)
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul hx_lim).add
    (tendsto_const_nhds.mul hy_lim)) hxy_lim (Eventually.of_forall fun k ↦ ?_)
  have hk := (hiter k z θ).2 hx hy ha hb hab; dsimp only at hk
  rw [M.evalPolicyAt_of_mem _ hx, M.evalPolicyAt_of_mem _ hy, M.evalPolicyAt_of_mem _ hxy,
    smul_eq_mul, smul_eq_mul] at hk; exact hk

/-- **Proposition 3.5 (concavity of optimal consumption under CRRA)**:
for CRRA preferences, `w ↦ c*(w, z, θ)` is concave on `M.wealthDomain = (0, ∞)`. -/
theorem concaveOn_optimalPolicy_wealth (M : SavingsModel Z N E) {γ : ℝ} (hγ : 0 < γ)
    (hu : M.u = crraUtility γ hγ) (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    ConcaveOn ℝ M.wealthDomain (fun w ↦ M.evalPolicyAt (M.optimalPolicy hfin hunif) w z θ) :=
  M.concaveOn_optimalPolicy_wealth_of_expected hγ hu hfin.toExpectedMonotoneAssump hunif z θ

/-- Under CRRA utility and `ExpectedMonotoneAssump`, the average propensity to consume
`w ↦ c*(w, z, θ) / w` is antitone on `M.wealthDomain = (0, ∞)`. -/
theorem antitoneOn_optimalPolicy_div_wealth_of_expected (M : SavingsModel Z N E) {γ : ℝ}
    (hγ : 0 < γ) (hu : M.u = crraUtility γ hγ) (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    AntitoneOn (fun w ↦ M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w z θ / w)
      M.wealthDomain := by
  have hdom : M.wealthDomain = Set.Ioi 0 := M.wealthDomain_eq_Ioi_of_crra hγ hu
  have hconc := M.concaveOn_optimalPolicy_wealth_of_expected hγ hu hfin hunif z θ
  intro w₁ hw₁ w₂ hw₂ hw
  rcases eq_or_lt_of_le hw with rfl | hlt; · exact le_rfl
  have hw₁_pos : 0 < w₁ := Set.mem_Ioi.mp (hdom ▸ hw₁)
  have hw₂_pos : 0 < w₂ := Set.mem_Ioi.mp (hdom ▸ hw₂)
  have hsec : ∀ x ∈ Set.Ioo (0 : ℝ) w₁,
      ((w₁ - x) / (w₂ - x)) * M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w₂ z θ ≤
        M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w₁ z θ := by
    intro x hx
    have hx_mem : x ∈ M.wealthDomain := hdom ▸ hx.1
    have hwx_pos : 0 < w₂ - x := sub_pos.mpr (hx.2.trans hlt)
    have h1_nn : 0 ≤ (w₂ - w₁) / (w₂ - x) := div_nonneg (sub_pos.mpr hlt).le hwx_pos.le
    have h2_nn : 0 ≤ (w₁ - x) / (w₂ - x) := div_nonneg (sub_pos.mpr hx.2).le hwx_pos.le
    have hsum : (w₂ - w₁) / (w₂ - x) + (w₁ - x) / (w₂ - x) = 1 := by field_simp [hwx_pos.ne']; ring
    have hpt : ((w₂ - w₁) / (w₂ - x)) * x + ((w₁ - x) / (w₂ - x)) * w₂ = w₁ := by
      field_simp [hwx_pos.ne']; ring
    have h2 := hconc.2 hx_mem hw₂ h1_nn h2_nn hsum; simp only [smul_eq_mul, hpt] at h2
    have hfx_nn : 0 ≤ M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) x z θ :=
      M.evalPolicyAt_of_mem _ hx_mem z θ ▸ (M.optimalPolicyOfExpected hfin hunif).nonneg _
    linarith [mul_nonneg h1_nn hfx_nn]
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ ↦
        ((w₁ - x) / (w₂ - x)) * M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w₂ z θ)
      (𝓝[>] 0)
      (𝓝 ((w₁ / w₂) * M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w₂ z θ)) :=
    ((by simpa using tendsto_const_nhds.sub hid : Tendsto (fun x ↦ w₁ - x) (𝓝[>] 0) (𝓝 w₁)).div
      (by simpa using tendsto_const_nhds.sub hid : Tendsto (fun x ↦ w₂ - x) (𝓝[>] 0) (𝓝 w₂))
      hw₂_pos.ne').mul tendsto_const_nhds
  have hmul_le : (w₁ / w₂) * M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w₂ z θ ≤
      M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w₁ z θ :=
    le_of_tendsto hlim (Eventually.mono (Ioo_mem_nhdsGT hw₁_pos) hsec)
  have hmul : w₁ * M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w₂ z θ ≤
      M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w₁ z θ * w₂ := by
    have h := mul_le_mul_of_nonneg_right hmul_le hw₂_pos.le
    rwa [mul_assoc, mul_comm _ w₂, ← mul_assoc, div_mul_cancel₀ _ hw₂_pos.ne'] at h
  exact (div_le_div_iff₀ hw₂_pos hw₁_pos).mpr (by linarith)

/-- Under CRRA utility, the average propensity to consume `w ↦ c*(w, z, θ) / w` is antitone on
`M.wealthDomain = (0, ∞)`. -/
theorem antitoneOn_optimalPolicy_div_wealth (M : SavingsModel Z N E) {γ : ℝ} (hγ : 0 < γ)
    (hu : M.u = crraUtility γ hγ) (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    AntitoneOn (fun w ↦ M.evalPolicyAt (M.optimalPolicy hfin hunif) w z θ / w)
      M.wealthDomain :=
  M.antitoneOn_optimalPolicy_div_wealth_of_expected hγ hu hfin.toExpectedMonotoneAssump hunif z θ

/-- **Proposition 3.5 (asymptotic linearity under CRRA)** under `ExpectedMonotoneAssump`. -/
theorem tendsto_optimalPolicy_div_wealth_of_expected (M : SavingsModel Z N E) {γ : ℝ} (hγ : 0 < γ)
    (hu : M.u = crraUtility γ hγ) (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun w ↦ M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w z θ / w)
        atTop (𝓝 α) := by
  have hdom : M.wealthDomain = Set.Ioi 0 := M.wealthDomain_eq_Ioi_of_crra hγ hu
  have hanti := M.antitoneOn_optimalPolicy_div_wealth_of_expected hγ hu hfin hunif z θ
  let q : ℝ → ℝ := fun w ↦ M.evalPolicyAt (M.optimalPolicyOfExpected hfin hunif) w z θ / w
  have hq_bounds : ∀ w, 0 < w → q w ∈ Set.Icc (0 : ℝ) 1 := fun w hw ↦ by
    have hw_mem : w ∈ M.wealthDomain := hdom ▸ hw
    dsimp only [q]; rw [M.evalPolicyAt_of_mem _ hw_mem]
    exact ⟨div_nonneg ((M.optimalPolicyOfExpected hfin hunif).nonneg _) hw.le,
      (div_le_one hw).mpr ((M.optimalPolicyOfExpected hfin hunif).le_wealth (⟨w, hw_mem⟩, z, θ))⟩
  set S : Set ℝ := q '' Set.Ioi 0; have hS_ne : S.Nonempty := ⟨q 1, 1, zero_lt_one, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact (hq_bounds w hw).1⟩
  set α : ℝ := sInf S
  refine ⟨α, ⟨le_csInf hS_ne (by rintro _ ⟨w, hw, rfl⟩; exact (hq_bounds w hw).1),
    (csInf_le hS_bdd ⟨1, zero_lt_one, rfl⟩).trans (hq_bounds 1 zero_lt_one).2⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨y, ⟨w₀, hw₀, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right α hε)
  refine ⟨w₀, fun w hw ↦ ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le hw₀ hw
  have hα_le_qw : α ≤ q w := csInf_le hS_bdd ⟨w, hw_pos, rfl⟩
  have hqw_le_qw0 : q w ≤ q w₀ := hanti (hdom ▸ hw₀) (hdom ▸ hw_pos) hw
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Proposition 3.5 (asymptotic linearity under CRRA)**: for CRRA
utility and every `(z, θ)`, there exists `α(z, θ) ∈ [0, 1]` such that
`c*(w, z, θ) / w → α(z, θ)` as `w → ∞`. -/
theorem tendsto_optimalPolicy_div_wealth (M : SavingsModel Z N E) {γ : ℝ} (hγ : 0 < γ)
    (hu : M.u = crraUtility γ hγ) (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun w ↦ M.evalPolicyAt (M.optimalPolicy hfin hunif) w z θ / w) atTop (𝓝 α) :=
  M.tendsto_optimalPolicy_div_wealth_of_expected hγ hu hfin.toExpectedMonotoneAssump hunif z θ

end CRRAConcavity

end SavingsModel

/-! ## Calibrated Bayesian Economy Non-Vacuity (`calibratedBayesianModel` &
`calibratedContinuousBayesianModel`) -/

section CalibratedNonVacuity

/-- Joint non-vacuity check (Proposition 3.1) on `calibratedBayesianModel`: optimal consumption
`c*(·, z, θ)` is monotone in wealth. -/
theorem calibratedBayesianModel_optimalPolicy_monotone_wealth
    (z : MacroRegime) (θ : StdSimplex ℝ (Fin 2)) :
    Monotone (fun w : calibratedBayesianModel.wealthDomain ↦
      calibratedBayesianModel.optimalPolicy calibratedBayesianModel_finiteExpectationAssump
        calibratedBayesianModel_uniformSpectralAssump (w, z, θ)) :=
  calibratedBayesianModel.monotone_optimalPolicy_wealth
    calibratedBayesianModel_finiteExpectationAssump
    calibratedBayesianModel_uniformSpectralAssump z θ

/-- Joint non-vacuity check (Proposition 3.1) on `calibratedBayesianModel`: optimal savings
`w ↦ w - c*(w, z, θ)` is monotone in wealth. -/
theorem calibratedBayesianModel_optimalSavings_monotone_wealth
    (z : MacroRegime) (θ : StdSimplex ℝ (Fin 2)) :
    Monotone (fun w : calibratedBayesianModel.wealthDomain ↦
      w.1 - calibratedBayesianModel.optimalPolicy calibratedBayesianModel_finiteExpectationAssump
        calibratedBayesianModel_uniformSpectralAssump (w, z, θ)) :=
  calibratedBayesianModel.monotone_optimalSavings_wealth
    calibratedBayesianModel_finiteExpectationAssump
    calibratedBayesianModel_uniformSpectralAssump z θ

lemma calibratedBayesianModel_withIncome_add_one_finiteExpectationAssump :
    SavingsModel.FiniteExpectationAssump
      (calibratedBayesianModel.withIncome (fun z b ↦ calibratedBayesianModel.Y z b + 1)
        (fun z ↦ (calibratedBayesianModel.measurable_Y z).add measurable_const)
        (fun z b ↦ add_nonneg (calibratedBayesianModel.nonneg_Y z b) zero_le_one)) := by
  let h := calibratedBayesianModel_finiteExpectationAssump; let _ := calibratedBayesianModel.prob_π
  refine ⟨h.pos_β, h.pos_R, h.mono_β, h.mono_R, h.integrable_β, h.integrable_βR,
    fun z ↦ by simp [SavingsModel.withIncome, mul_add], fun z ↦ ?_, fun z ↦ ?_⟩
  · exact (lintegral_mono fun _ ↦ mul_le_mul_of_nonneg_left
      (calibratedBayesianModel.u.marginal_antitone (le_add_of_nonneg_right zero_le_one))
      bot_le).trans_lt (h.lintegral_β_marginalY_lt_top z)
  · exact (lintegral_mono fun _ ↦ mul_le_mul_of_nonneg_left
      (calibratedBayesianModel.u.marginal_antitone (le_add_of_nonneg_right zero_le_one))
      bot_le).trans_lt (h.lintegral_βR_marginalY_lt_top z)

/-- Joint non-vacuity check (Proposition 3.2) on `calibratedBayesianModel`: shifting nonfinancial
income upward by `1` raises optimal consumption pointwise. -/
theorem calibratedBayesianModel_optimalPolicy_add_one_income_le
    (s : calibratedBayesianModel.StateSpace) :
    calibratedBayesianModel.optimalPolicy calibratedBayesianModel_finiteExpectationAssump
        calibratedBayesianModel_uniformSpectralAssump s ≤
      (calibratedBayesianModel.withIncome (fun z b ↦ calibratedBayesianModel.Y z b + 1)
        (fun z ↦ (calibratedBayesianModel.measurable_Y z).add measurable_const)
        (fun z b ↦ add_nonneg (calibratedBayesianModel.nonneg_Y z b) zero_le_one)).optimalPolicy
        calibratedBayesianModel_withIncome_add_one_finiteExpectationAssump
        calibratedBayesianModel_uniformSpectralAssump s :=
  calibratedBayesianModel.optimalPolicy_withIncome_le
    (fun z ↦ (calibratedBayesianModel.measurable_Y z).add measurable_const)
    (fun z b ↦ add_nonneg (calibratedBayesianModel.nonneg_Y z b) zero_le_one)
    (fun _ _ ↦ le_add_of_nonneg_right zero_le_one)
    calibratedBayesianModel_finiteExpectationAssump calibratedBayesianModel_uniformSpectralAssump
    calibratedBayesianModel_withIncome_add_one_finiteExpectationAssump
    calibratedBayesianModel_uniformSpectralAssump s

/-- Joint non-vacuity check (Proposition 3.3) on `calibratedBayesianModel`: exact borrowing
threshold characterization `c*(w, z, θ) = w ↔ w ≤ w̄(z, θ)`. -/
theorem calibratedBayesianModel_optimalPolicy_bindingThreshold
    (w : calibratedBayesianModel.wealthDomain) (z : MacroRegime) (θ : StdSimplex ℝ (Fin 2)) :
    calibratedBayesianModel.optimalPolicy calibratedBayesianModel_finiteExpectationAssump
        calibratedBayesianModel_uniformSpectralAssump (w, z, θ) = w.1 ↔
      w.1 ≤ calibratedBayesianModel.bindingThreshold
        (calibratedBayesianModel.optimalPolicy calibratedBayesianModel_finiteExpectationAssump
          calibratedBayesianModel_uniformSpectralAssump) z θ :=
  calibratedBayesianModel.optimalPolicy_eq_self_iff_of_marginalInf_eq_zero
    calibratedBayesianModel_finiteExpectationAssump calibratedBayesianModel_uniformSpectralAssump
    (by rw [calibratedBayesianModel_u, crraUtility_marginalInf zero_lt_two]) w z θ

/-- Joint non-vacuity check (Proposition 3.5) on `calibratedBayesianModel` under CRRA `γ = 2`. -/
theorem calibratedBayesianModel_optimalPolicy_concave_and_asymptotic
    (z : MacroRegime) (θ : StdSimplex ℝ (Fin 2)) :
    ConcaveOn ℝ calibratedBayesianModel.wealthDomain
        (fun w ↦ calibratedBayesianModel.evalPolicyAt
          (calibratedBayesianModel.optimalPolicy calibratedBayesianModel_finiteExpectationAssump
            calibratedBayesianModel_uniformSpectralAssump) w z θ) ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun w ↦ calibratedBayesianModel.evalPolicyAt
          (calibratedBayesianModel.optimalPolicy calibratedBayesianModel_finiteExpectationAssump
            calibratedBayesianModel_uniformSpectralAssump) w z θ / w) atTop (𝓝 α) :=
  ⟨calibratedBayesianModel.concaveOn_optimalPolicy_wealth zero_lt_two calibratedBayesianModel_u
      calibratedBayesianModel_finiteExpectationAssump
      calibratedBayesianModel_uniformSpectralAssump z θ,
    calibratedBayesianModel.tendsto_optimalPolicy_div_wealth zero_lt_two calibratedBayesianModel_u
      calibratedBayesianModel_finiteExpectationAssump
      calibratedBayesianModel_uniformSpectralAssump z θ⟩

/-- Joint non-vacuity check (Proposition 3.1) on continuous `calibratedContinuousBayesianModel`:
optimal consumption `c*(·, z, θ)` is monotone in wealth. -/
theorem calibratedContinuousBayesianModel_optimalPolicy_monotone_wealth
    (z : MacroRegime) (θ : StdSimplex ℝ (Fin 2)) :
    Monotone (fun w : calibratedContinuousBayesianModel.wealthDomain ↦
      calibratedContinuousBayesianModel.optimalPolicyOfExpected
        calibratedContinuousBayesianModel_expectedMonotoneAssump
        calibratedContinuousBayesianModel_uniformSpectralAssump (w, z, θ)) :=
  calibratedContinuousBayesianModel.monotone_optimalPolicy_wealth_of_expected
    calibratedContinuousBayesianModel_expectedMonotoneAssump
    calibratedContinuousBayesianModel_uniformSpectralAssump z θ

/-- Joint non-vacuity check (Proposition 3.1) on continuous `calibratedContinuousBayesianModel`:
optimal savings `w ↦ w - c*(w, z, θ)` is monotone in wealth. -/
theorem calibratedContinuousBayesianModel_optimalSavings_monotone_wealth
    (z : MacroRegime) (θ : StdSimplex ℝ (Fin 2)) :
    Monotone (fun w : calibratedContinuousBayesianModel.wealthDomain ↦
      w.1 - calibratedContinuousBayesianModel.optimalPolicyOfExpected
        calibratedContinuousBayesianModel_expectedMonotoneAssump
        calibratedContinuousBayesianModel_uniformSpectralAssump (w, z, θ)) :=
  calibratedContinuousBayesianModel.monotone_optimalSavings_wealth_of_expected
    calibratedContinuousBayesianModel_expectedMonotoneAssump
    calibratedContinuousBayesianModel_uniformSpectralAssump z θ

lemma calibratedContinuousBayesianModel_withIncome_add_one_expectedMonotoneAssump :
    SavingsModel.ExpectedMonotoneAssump
      (calibratedContinuousBayesianModel.withIncome
        (fun z ε ↦ calibratedContinuousBayesianModel.Y z ε + 1)
        (fun z ↦ (calibratedContinuousBayesianModel.measurable_Y z).add measurable_const)
        (fun z ε ↦ add_nonneg (calibratedContinuousBayesianModel.nonneg_Y z ε) zero_le_one)) := by
  let h := calibratedContinuousBayesianModel_expectedMonotoneAssump
  let _ := calibratedContinuousBayesianModel.prob_π
  refine ⟨h.pos_β, h.pos_R, h.diagEntry_mono, h.integrable_β, h.integrable_βR,
    fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hadd : (fun ε ↦ calibratedContinuousBayesianModel.β z ε *
        (calibratedContinuousBayesianModel.Y z ε + 1)) = fun ε ↦
        calibratedContinuousBayesianModel.β z ε * calibratedContinuousBayesianModel.Y z ε +
          calibratedContinuousBayesianModel.β z ε := funext fun ε ↦ by ring
    exact hadd ▸ (h.integrable_βY z).add (h.integrable_β z)
  · exact (lintegral_mono fun _ ↦ mul_le_mul_of_nonneg_left
      (calibratedContinuousBayesianModel.u.marginal_antitone (le_add_of_nonneg_right zero_le_one))
      bot_le).trans_lt (h.lintegral_β_marginalY_lt_top z)
  · exact (lintegral_mono fun _ ↦ mul_le_mul_of_nonneg_left
      (calibratedContinuousBayesianModel.u.marginal_antitone (le_add_of_nonneg_right zero_le_one))
      bot_le).trans_lt (h.lintegral_βR_marginalY_lt_top z)

/-- Joint non-vacuity check (Proposition 3.2) on `calibratedContinuousBayesianModel`. -/
theorem calibratedContinuousBayesianModel_optimalPolicy_add_one_income_le
    (s : calibratedContinuousBayesianModel.StateSpace) :
    calibratedContinuousBayesianModel.optimalPolicyOfExpected
        calibratedContinuousBayesianModel_expectedMonotoneAssump
        calibratedContinuousBayesianModel_uniformSpectralAssump s ≤
      (calibratedContinuousBayesianModel.withIncome
        (fun z ε ↦ calibratedContinuousBayesianModel.Y z ε + 1)
        (fun z ↦ (calibratedContinuousBayesianModel.measurable_Y z).add measurable_const)
        (fun z ε ↦ add_nonneg (calibratedContinuousBayesianModel.nonneg_Y z ε)
          zero_le_one)).optimalPolicyOfExpected
        calibratedContinuousBayesianModel_withIncome_add_one_expectedMonotoneAssump
        calibratedContinuousBayesianModel_uniformSpectralAssump s :=
  calibratedContinuousBayesianModel.optimalPolicy_withIncome_le_of_expected
    (fun z ↦ (calibratedContinuousBayesianModel.measurable_Y z).add measurable_const)
    (fun z ε ↦ add_nonneg (calibratedContinuousBayesianModel.nonneg_Y z ε) zero_le_one)
    (fun _ _ ↦ le_add_of_nonneg_right zero_le_one)
    calibratedContinuousBayesianModel_expectedMonotoneAssump
    calibratedContinuousBayesianModel_uniformSpectralAssump
    calibratedContinuousBayesianModel_withIncome_add_one_expectedMonotoneAssump
    calibratedContinuousBayesianModel_uniformSpectralAssump s

/-- Joint non-vacuity check (Proposition 3.3) on `calibratedContinuousBayesianModel`. -/
theorem calibratedContinuousBayesianModel_optimalPolicy_bindingThreshold
    (w : calibratedContinuousBayesianModel.wealthDomain) (z : MacroRegime)
    (θ : StdSimplex ℝ (Fin 2)) :
    calibratedContinuousBayesianModel.optimalPolicyOfExpected
        calibratedContinuousBayesianModel_expectedMonotoneAssump
        calibratedContinuousBayesianModel_uniformSpectralAssump (w, z, θ) = w.1 ↔
      w.1 ≤ calibratedContinuousBayesianModel.bindingThreshold
        (calibratedContinuousBayesianModel.optimalPolicyOfExpected
          calibratedContinuousBayesianModel_expectedMonotoneAssump
          calibratedContinuousBayesianModel_uniformSpectralAssump) z θ :=
  calibratedContinuousBayesianModel.optimalPolicy_eq_self_iff_of_marginalInf_eq_zero_of_expected
    calibratedContinuousBayesianModel_expectedMonotoneAssump
    calibratedContinuousBayesianModel_uniformSpectralAssump
    (by rw [calibratedContinuousBayesianModel_u, crraUtility_marginalInf zero_lt_two]) w z θ

/-- Joint non-vacuity check (Proposition 3.5) on `calibratedContinuousBayesianModel`. -/
theorem calibratedContinuousBayesianModel_optimalPolicy_concave_and_asymptotic
    (z : MacroRegime) (θ : StdSimplex ℝ (Fin 2)) :
    ConcaveOn ℝ calibratedContinuousBayesianModel.wealthDomain
        (fun w ↦ calibratedContinuousBayesianModel.evalPolicyAt
          (calibratedContinuousBayesianModel.optimalPolicyOfExpected
            calibratedContinuousBayesianModel_expectedMonotoneAssump
            calibratedContinuousBayesianModel_uniformSpectralAssump) w z θ) ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun w ↦ calibratedContinuousBayesianModel.evalPolicyAt
          (calibratedContinuousBayesianModel.optimalPolicyOfExpected
            calibratedContinuousBayesianModel_expectedMonotoneAssump
            calibratedContinuousBayesianModel_uniformSpectralAssump) w z θ / w) atTop (𝓝 α) :=
  ⟨calibratedContinuousBayesianModel.concaveOn_optimalPolicy_wealth_of_expected zero_lt_two
      calibratedContinuousBayesianModel_u calibratedContinuousBayesianModel_expectedMonotoneAssump
      calibratedContinuousBayesianModel_uniformSpectralAssump z θ,
    calibratedContinuousBayesianModel.tendsto_optimalPolicy_div_wealth_of_expected zero_lt_two
      calibratedContinuousBayesianModel_u calibratedContinuousBayesianModel_expectedMonotoneAssump
      calibratedContinuousBayesianModel_uniformSpectralAssump z θ⟩

end CalibratedNonVacuity

end Papers.arxiv_2603_08663

end
