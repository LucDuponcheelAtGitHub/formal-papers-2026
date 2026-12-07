module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nakamura, "The Privacy Subsidy: Kyle's
   $λ$ under Noise-Perturbed Order-Flow Observation", arXiv:2605.15746 (v5),
   https://arxiv.org/abs/2605.15746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15746.Setup
public import Papers.arxiv_2605_15746.Calculus

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Equilibrium Existence, Uniqueness, and Coarse-Signal Characterization

This module formalizes the linear equilibrium concept, equilibrium existence and uniqueness,
the no-privacy sanity check, the coarse-signal competitive pricing incompatibility, comparative
statics, and the conditional distribution of equilibrium prices for the single-period Kyle model
with additive Gaussian privacy noise, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_15746.IsLinearEquilibrium`: linear equilibrium predicate (positive
  coefficients, Bayesian-rational pricing on the noisy signal, and informed-trader best response
  over `σ(v)`-measurable `L²` strategies), with definitional unfolding, projections, and
  pointwise equivalence `isLinearEquilibrium_iff_pointwise`.
* `Papers.arxiv_2605_15746.informed_best_response_unique`,
  `Papers.arxiv_2605_15746.linearStrategy_bestResponse_iff`, and
  `Papers.arxiv_2605_15746.bayesian_rationality_iff`: uniqueness of the informed trader's
  best response and exact algebraic characterization of Bayesian rationality.
* `Papers.arxiv_2605_15746.isLinearEquilibrium_iff`,
  `Papers.arxiv_2605_15746.isLinearEquilibrium_eq`, and
  `Papers.arxiv_2605_15746.existsUnique_linearEquilibrium`: existence and uniqueness of the
  linear equilibrium `(eqBeta σv σu σε, eqLambda σv σu σε)`.
* No-privacy sanity check and coarse-signal competitive characterization:
  `eps_ae_eq_zero_of_sigmaE_eq_zero`, `isLinearEquilibrium_noPrivacy_iff`,
  `condExp_sub_eq_zero_iff_ae_eq_condExp`, `not_stronglyMeasurable_ae_eq_totalOrderFlow`,
  `not_measurable_totalOrderFlow_comap_noisySignal`, `mmProfit_eq_at_equilibrium`,
  `mmProfit_bestResponse`, `mmProfit_bestResponse_eq_zero_iff`,
  `no_zeroProfit_linearEquilibrium_of_pos`, `eqLambda_lt_noPrivacy_of_pos`, and
  `not_bayesian_rational_noPrivacy_of_pos`.
* Equilibrium comparative statics and price conditional distribution:
  `linearEquilibrium_half_revealing`, `linearEquilibrium_comp_statics`,
  `linearPrice_eq_half_revealing`, `condExp_eqPrice_given_value`, and
  `condExp_sq_eqPrice_sub_condMean_given_value`.

## Source correspondence

* Section "Equilibrium concept": `IsLinearEquilibrium` and `isLinearEquilibrium_iff_pointwise`.
* Section "Equilibrium under privacy-noisy observation": `isLinearEquilibrium_iff`,
  `isLinearEquilibrium_eq`, `existsUnique_linearEquilibrium`, the no-privacy limit lemmas, and
  the coarse-signal competitive results.
* Section "Comparative statics": `linearEquilibrium_half_revealing`,
  `linearEquilibrium_comp_statics`, `linearPrice_eq_half_revealing`,
  `condExp_eqPrice_given_value`, and `condExp_sq_eqPrice_sub_condMean_given_value`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2605_15746

/-! ### 1. Linear Equilibrium Definition and Pointwise Equivalence -/

/-- A pair `(β, lam)` forms a linear equilibrium for `(P, v, u, ε, p₀)` if `β > 0`, `lam > 0`,
the linear pricing rule `p₀ + lam * ỹ` equals the posterior mean `E[v | ỹ]` almost surely, and
the linear strategy `β * (v - p₀)` maximizes conditional expected informed profit given `v` over
all `σ(v)`-measurable `L²(P)` strategies. -/
@[expose] def IsLinearEquilibrium {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v u ε : Ω → ℝ) (p₀ β lam : ℝ) : Prop :=
  0 < β ∧ 0 < lam ∧
    linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε) =ᵐ[P]
      P[v | MeasurableSpace.comap (noisySignal (linearStrategy v p₀ β) u ε) inferInstance] ∧
    ∀ x : Ω → ℝ, StronglyMeasurable[MeasurableSpace.comap v inferInstance] x → MemLp x 2 P →
      P[informedPayoff v (linearPrice p₀ lam (noisySignal x u ε)) x |
          MeasurableSpace.comap v inferInstance] ≤ᵐ[P]
        P[informedPayoff v
            (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
            (linearStrategy v p₀ β) |
            MeasurableSpace.comap v inferInstance]

/-- Definitional unfolding of `IsLinearEquilibrium`. -/
theorem isLinearEquilibrium_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v u ε : Ω → ℝ) (p₀ β lam : ℝ) :
    IsLinearEquilibrium P v u ε p₀ β lam ↔
      0 < β ∧ 0 < lam ∧
        linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε) =ᵐ[P]
          P[v | MeasurableSpace.comap (noisySignal (linearStrategy v p₀ β) u ε) inferInstance] ∧
        ∀ x : Ω → ℝ, StronglyMeasurable[MeasurableSpace.comap v inferInstance] x → MemLp x 2 P →
          P[informedPayoff v (linearPrice p₀ lam (noisySignal x u ε)) x |
              MeasurableSpace.comap v inferInstance] ≤ᵐ[P]
            P[informedPayoff v
                (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
                (linearStrategy v p₀ β) |
                MeasurableSpace.comap v inferInstance] :=
  Iff.rfl

namespace IsLinearEquilibrium

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {v u ε : Ω → ℝ} {p₀ β lam : ℝ}

/-- Strict positivity of the equilibrium informed-trader coefficient `β`. -/
theorem beta_pos (heq : IsLinearEquilibrium P v u ε p₀ β lam) : 0 < β := heq.1

/-- Strict positivity of the equilibrium price-impact coefficient `lam`. -/
theorem lambda_pos (heq : IsLinearEquilibrium P v u ε p₀ β lam) : 0 < lam := heq.2.1

/-- Bayesian rationality of the linear price rule given the noisy order-flow signal. -/
theorem bayesian_rationality (heq : IsLinearEquilibrium P v u ε p₀ β lam) :
    linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε) =ᵐ[P]
      P[v | MeasurableSpace.comap (noisySignal (linearStrategy v p₀ β) u ε) inferInstance] :=
  heq.2.2.1

/-- Best-response optimality of `linearStrategy v p₀ β` over all `σ(v)`-measurable `L²`
strategies. -/
theorem best_response (heq : IsLinearEquilibrium P v u ε p₀ β lam) {x : Ω → ℝ}
    (hx_m : StronglyMeasurable[MeasurableSpace.comap v inferInstance] x)
    (hx_lp : MemLp x 2 P) :
    P[informedPayoff v (linearPrice p₀ lam (noisySignal x u ε)) x |
        MeasurableSpace.comap v inferInstance] ≤ᵐ[P]
      P[informedPayoff v
          (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
          (linearStrategy v p₀ β) |
          MeasurableSpace.comap v inferInstance] :=
  heq.2.2.2 x hx_m hx_lp

end IsLinearEquilibrium

/-- Every linear strategy `linearStrategy v p₀ β` is `σ(v)`-strongly measurable. -/
theorem stronglyMeasurable_linearStrategy_comap {Ω : Type*}
    (v : Ω → ℝ) (p₀ β : ℝ) :
    StronglyMeasurable[MeasurableSpace.comap v inferInstance] (linearStrategy v p₀ β) := by
  have hv_m : Measurable[MeasurableSpace.comap v inferInstance] v :=
    Measurable.of_comap_le le_rfl
  rw [linearStrategy_def]
  exact (measurable_const.mul (hv_m.sub_const p₀)).stronglyMeasurable

/-- Under `IsNoisyKylePrimitives`, testing the informed trader's best-response condition over all
`σ(v)`-measurable `L²` strategies is equivalent to testing deterministic orders `x₀ : ℝ`. -/
theorem isLinearEquilibrium_iff_pointwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (β lam : ℝ) :
    IsLinearEquilibrium P v u ε p₀ β lam ↔
      0 < β ∧ 0 < lam ∧
        linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε) =ᵐ[P]
          P[v | MeasurableSpace.comap (noisySignal (linearStrategy v p₀ β) u ε) inferInstance] ∧
        ∀ x₀ : ℝ,
          P[informedPayoff v (linearPrice p₀ lam (noisySignal (fun _ ↦ x₀) u ε))
              (fun _ ↦ x₀) | MeasurableSpace.comap v inferInstance] ≤ᵐ[P]
            P[informedPayoff v
                (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
                (linearStrategy v p₀ β) |
                MeasurableSpace.comap v inferInstance] := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  rw [isLinearEquilibrium_def]
  constructor
  · rintro ⟨hβ, hlam, hbr, hopt⟩
    refine ⟨hβ, hlam, hbr, fun x₀ ↦ ?_⟩
    exact hopt (fun _ ↦ x₀) stronglyMeasurable_const (memLp_const x₀)
  · rintro ⟨hβ, hlam, hbr, hpt⟩
    refine ⟨hβ, hlam, hbr, fun x hx_m hx_lp ↦ ?_⟩
    have hce_lin := condExp_informedPayoff_given_value h lam
      (stronglyMeasurable_linearStrategy_comap v p₀ β)
      (memLp_two_linearStrategy h.memLp_two_v p₀ β)
    have hce_x := condExp_informedPayoff_given_value h lam hx_m hx_lp
    have hq_ae : ∀ q : ℚ, ∀ᵐ ω ∂P,
        (v ω - p₀) * (q : ℝ) - lam * (q : ℝ) ^ 2 ≤
          (v ω - p₀) * linearStrategy v p₀ β ω - lam * linearStrategy v p₀ β ω ^ 2 := by
      intro q
      have hce_q := condExp_informedPayoff_given_value h lam
        stronglyMeasurable_const (memLp_const (q : ℝ))
      filter_upwards [hpt (q : ℝ), hce_q, hce_lin] with ω hle hq hlin
      rw [← hq, ← hlin]
      exact hle
    have hpt_all : ∀ᵐ ω ∂P, ∀ t : ℝ,
        (v ω - p₀) * t - lam * t ^ 2 ≤
          (v ω - p₀) * linearStrategy v p₀ β ω - lam * linearStrategy v p₀ β ω ^ 2 := by
      filter_upwards [ae_all_iff.mpr hq_ae] with ω hω
      have hcont : Continuous fun t : ℝ ↦ (v ω - p₀) * t - lam * t ^ 2 := by fun_prop
      have hclosed : IsClosed
          {t : ℝ | (v ω - p₀) * t - lam * t ^ 2 ≤
            (v ω - p₀) * linearStrategy v p₀ β ω - lam * linearStrategy v p₀ β ω ^ 2} :=
        isClosed_le hcont continuous_const
      have hsub : Set.range ((↑) : ℚ → ℝ) ⊆
          {t : ℝ | (v ω - p₀) * t - lam * t ^ 2 ≤
            (v ω - p₀) * linearStrategy v p₀ β ω - lam * linearStrategy v p₀ β ω ^ 2} := by
        rintro _ ⟨q, rfl⟩
        exact hω q
      have hclosure := hclosed.closure_subset_iff.mpr hsub
      rw [Rat.denseRange_cast.closure_range] at hclosure
      exact fun t ↦ hclosure (Set.mem_univ t)
    filter_upwards [hce_x, hce_lin, hpt_all] with ω hx hlin hall
    rw [hx, hlin]
    exact hall (x ω)

/-! ### 2. Best-Response Uniqueness and Equilibrium Characterization -/

section EquilibriumCharacterization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}

private lemma quad_payoff_sub_eq {lam : ℝ} (hlam : lam ≠ 0) (v₀ p₀ t : ℝ) :
    ((v₀ - p₀) * ((1 / (2 * lam)) * (v₀ - p₀)) -
        lam * ((1 / (2 * lam)) * (v₀ - p₀)) ^ 2) -
      ((v₀ - p₀) * t - lam * t ^ 2) =
      lam * (t - (1 / (2 * lam)) * (v₀ - p₀)) ^ 2 := by
  field_simp
  ring

/-- When `0 < lam`, the linear strategy `linearStrategy v p₀ (1 / (2 * lam))` is `σ(v)`-measurable
and `L²(P)`, maximizes conditional expected informed profit given `v`, and is the unique `L²(P)`
best response up to `P`-almost everywhere equality. -/
theorem informed_best_response_unique (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {lam : ℝ} (hlam : 0 < lam) :
    StronglyMeasurable[MeasurableSpace.comap v inferInstance]
        (linearStrategy v p₀ (1 / (2 * lam))) ∧
      MemLp (linearStrategy v p₀ (1 / (2 * lam))) 2 P ∧
      (∀ x : Ω → ℝ, StronglyMeasurable[MeasurableSpace.comap v inferInstance] x → MemLp x 2 P →
        P[informedPayoff v (linearPrice p₀ lam (noisySignal x u ε)) x |
            MeasurableSpace.comap v inferInstance] ≤ᵐ[P]
          P[informedPayoff v
              (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ (1 / (2 * lam))) u ε))
              (linearStrategy v p₀ (1 / (2 * lam))) |
              MeasurableSpace.comap v inferInstance]) ∧
      (∀ x : Ω → ℝ, StronglyMeasurable[MeasurableSpace.comap v inferInstance] x → MemLp x 2 P →
        P[informedPayoff v
            (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ (1 / (2 * lam))) u ε))
            (linearStrategy v p₀ (1 / (2 * lam))) |
            MeasurableSpace.comap v inferInstance] ≤ᵐ[P]
          P[informedPayoff v (linearPrice p₀ lam (noisySignal x u ε)) x |
              MeasurableSpace.comap v inferInstance] →
        x =ᵐ[P] linearStrategy v p₀ (1 / (2 * lam))) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  set βStar : ℝ := 1 / (2 * lam)
  set xStar : Ω → ℝ := linearStrategy v p₀ βStar
  have hxStar_m : StronglyMeasurable[MeasurableSpace.comap v inferInstance] xStar :=
    stronglyMeasurable_linearStrategy_comap v p₀ βStar
  have hxStar_lp : MemLp xStar 2 P := memLp_two_linearStrategy h.memLp_two_v p₀ βStar
  have hce_star := condExp_informedPayoff_given_value h lam hxStar_m hxStar_lp
  refine ⟨hxStar_m, hxStar_lp, fun x hx_m hx_lp ↦ ?_, fun x hx_m hx_lp hge ↦ ?_⟩
  · have hce_x := condExp_informedPayoff_given_value h lam hx_m hx_lp
    filter_upwards [hce_x, hce_star] with ω hx hstar
    rw [hx, hstar]
    have hdiff := quad_payoff_sub_eq hlam.ne' (v ω) p₀ (x ω)
    simp only [xStar, linearStrategy_apply, βStar] at hdiff ⊢
    have hnonneg : 0 ≤ lam * (x ω - 1 / (2 * lam) * (v ω - p₀)) ^ 2 := by positivity
    linarith
  · have hce_x := condExp_informedPayoff_given_value h lam hx_m hx_lp
    filter_upwards [hge, hce_x, hce_star] with ω hω hx hstar
    rw [hstar, hx] at hω
    have hdiff := quad_payoff_sub_eq hlam.ne' (v ω) p₀ (x ω)
    simp only [xStar, linearStrategy_apply, βStar] at hdiff hω ⊢
    have hle0 : lam * (x ω - 1 / (2 * lam) * (v ω - p₀)) ^ 2 ≤ 0 := by linarith
    have hsq0 : (x ω - 1 / (2 * lam) * (v ω - p₀)) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle0 hlam
    have heq0 : x ω - 1 / (2 * lam) * (v ω - p₀) = 0 := by
      nlinarith [sq_nonneg (x ω - 1 / (2 * lam) * (v ω - p₀))]
    linarith

/-- A linear strategy `linearStrategy v p₀ β` is a best response against `linearPrice p₀ lam`
(with `0 < lam`) if and only if `β = 1 / (2 * lam)`. -/
theorem linearStrategy_bestResponse_iff (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {lam : ℝ} (hlam : 0 < lam) (β : ℝ) :
    (∀ x : Ω → ℝ, StronglyMeasurable[MeasurableSpace.comap v inferInstance] x → MemLp x 2 P →
      P[informedPayoff v (linearPrice p₀ lam (noisySignal x u ε)) x |
          MeasurableSpace.comap v inferInstance] ≤ᵐ[P]
        P[informedPayoff v
            (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
            (linearStrategy v p₀ β) |
            MeasurableSpace.comap v inferInstance]) ↔
      β = 1 / (2 * lam) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have huniq := informed_best_response_unique h hlam
  constructor
  · intro hbest
    have hge := hbest (linearStrategy v p₀ (1 / (2 * lam))) huniq.1 huniq.2.1
    have hae := huniq.2.2.2 (linearStrategy v p₀ β)
      (stronglyMeasurable_linearStrategy_comap v p₀ β)
      (memLp_two_linearStrategy h.memLp_two_v p₀ β) hge
    have hsq_ae : (fun ω ↦ (β - 1 / (2 * lam)) ^ 2 * (v ω - p₀) ^ 2) =ᵐ[P] 0 := by
      filter_upwards [hae] with ω hω
      simp only [linearStrategy_apply, Pi.zero_apply] at hω ⊢
      have hdiff : (β - 1 / (2 * lam)) * (v ω - p₀) = 0 := by linarith
      calc (β - 1 / (2 * lam)) ^ 2 * (v ω - p₀) ^ 2
          = ((β - 1 / (2 * lam)) * (v ω - p₀)) ^ 2 := by ring
        _ = 0 ^ 2 := by rw [hdiff]
        _ = 0 := by norm_num
    have hint : ∫ ω, (β - 1 / (2 * lam)) ^ 2 * (v ω - p₀) ^ 2 ∂P = 0 := by
      rw [integral_congr_ae hsq_ae]
      simp
    rw [integral_const_mul, h.integral_sq_v_sub_prior] at hint
    have hσv2 : σv ^ 2 ≠ 0 := (sq_pos_of_pos h.sigmaV_pos).ne'
    have hc2 : (β - 1 / (2 * lam)) ^ 2 = 0 := (mul_eq_zero.mp hint).resolve_right hσv2
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hc2)
  · rintro rfl
    exact huniq.2.2.1

/-- Under `IsNoisyKylePrimitives`, the linear pricing rule `p₀ + lam * ỹ` satisfies Bayesian
rationality under `linearStrategy v p₀ β` if and only if `lam` equals the Gaussian projection
slope `β * σv ^ 2 / (β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2)`. -/
theorem bayesian_rationality_iff (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (β lam : ℝ) :
    linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε) =ᵐ[P]
        P[v | MeasurableSpace.comap (noisySignal (linearStrategy v p₀ β) u ε) inferInstance] ↔
      lam = β * σv ^ 2 / (β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  set yTilde := noisySignal (linearStrategy v p₀ β) u ε
  set c := β * σv ^ 2 / (β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2)
  have hproj := condExp_noisySignal_eq_projection h β
  constructor
  · intro hbr
    have hy_law := hasLaw_noisySignal h β
    have hy_sq : ∫ ω, yTilde ω ^ 2 ∂P = β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2 := by
      have hcomp : (fun ω ↦ yTilde ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ yTilde := rfl
      rw [hcomp, hy_law.integral_comp (by fun_prop), TauCeti.Probability.integral_sq_gaussianReal]
      simp
    have hsq_ae : (fun ω ↦ (lam - c) ^ 2 * yTilde ω ^ 2) =ᵐ[P] 0 := by
      filter_upwards [hbr, hproj] with ω h1 h2
      simp only [linearPrice_apply, Pi.zero_apply] at h1 ⊢
      have heq : p₀ + lam * yTilde ω = p₀ + c * yTilde ω := h1.trans h2
      have hdiff : (lam - c) * yTilde ω = 0 := by linarith
      calc (lam - c) ^ 2 * yTilde ω ^ 2
          = ((lam - c) * yTilde ω) ^ 2 := by ring
        _ = 0 ^ 2 := by rw [hdiff]
        _ = 0 := by norm_num
    have hint : ∫ ω, (lam - c) ^ 2 * yTilde ω ^ 2 ∂P = 0 := by
      rw [integral_congr_ae hsq_ae]
      simp
    rw [integral_const_mul, hy_sq] at hint
    have hd_pos : 0 < β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2 := by
      have hσu : 0 < σu ^ 2 := sq_pos_of_pos h.sigmaU_pos
      have h1 : 0 ≤ β ^ 2 * σv ^ 2 := by positivity
      have h2 : 0 ≤ σε ^ 2 := by positivity
      linarith
    have hc2 : (lam - c) ^ 2 = 0 := (mul_eq_zero.mp hint).resolve_right hd_pos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hc2)
  · intro hlam
    rw [hlam]
    filter_upwards [hproj] with ω hω
    dsimp only [yTilde, c]
    rw [linearPrice_apply]
    exact hω.symm

/-- Exact algebraic characterization of linear equilibria under `IsNoisyKylePrimitives`:
`(β, lam)` is a linear equilibrium if and only if `β = eqBeta σv σu σε` and
`lam = eqLambda σv σu σε`. -/
theorem isLinearEquilibrium_iff (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (β lam : ℝ) :
    IsLinearEquilibrium P v u ε p₀ β lam ↔
      β = eqBeta σv σu σε ∧ lam = eqLambda σv σu σε := by
  have hσv_pos : 0 < σv := h.sigmaV_pos
  have hσu_pos : 0 < σu := h.sigmaU_pos
  have hsum_pos : 0 < σu ^ 2 + σε ^ 2 := by positivity
  have hrt_pos : 0 < √(σu ^ 2 + σε ^ 2) := Real.sqrt_pos.2 hsum_pos
  have hrt_sq : √(σu ^ 2 + σε ^ 2) ^ 2 = σu ^ 2 + σε ^ 2 := Real.sq_sqrt hsum_pos.le
  constructor
  · intro heq
    have hβ_pos : 0 < β := heq.beta_pos
    have hlam_pos : 0 < lam := heq.lambda_pos
    have hbr := (bayesian_rationality_iff h β lam).1 heq.bayesian_rationality
    have hbest := (linearStrategy_bestResponse_iff h hlam_pos β).1 heq.2.2.2
    have hd_pos : 0 < β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2 := by positivity
    have hcross : lam * (β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2) = β * σv ^ 2 :=
      (eq_div_iff hd_pos.ne').1 hbr
    have hlam_sq : lam ^ 2 = eqLambda σv σu σε ^ 2 := by
      rw [hbest] at hcross
      have h1 : lam ^ 2 * (4 * (σu ^ 2 + σε ^ 2)) = σv ^ 2 := by
        have hlam_ne : lam ≠ 0 := hlam_pos.ne'
        field_simp at hcross
        linarith
      rw [eqLambda_def]
      field_simp
      rw [hrt_sq]
      linarith
    have hlam_eq : lam = eqLambda σv σu σε := by
      have heql_pos : 0 < eqLambda σv σu σε := eqLambda_pos hσv_pos hσu_pos
      nlinarith
    have hβ_eq : β = eqBeta σv σu σε := by
      rw [hbest, hlam_eq, eqLambda_def, eqBeta_def]
      field_simp
    exact ⟨hβ_eq, hlam_eq⟩
  · rintro ⟨rfl, rfl⟩
    have hβ_pos : 0 < eqBeta σv σu σε := eqBeta_pos hσv_pos hσu_pos
    have hlam_pos : 0 < eqLambda σv σu σε := eqLambda_pos hσv_pos hσu_pos
    have hbr : linearPrice p₀ (eqLambda σv σu σε)
        (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε) =ᵐ[P]
        P[v | MeasurableSpace.comap
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε) inferInstance] := by
      rw [bayesian_rationality_iff h]
      rw [eqLambda_def, eqBeta_def]
      have hden_ne : (√(σu ^ 2 + σε ^ 2) / σv) ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2 ≠ 0 := by
        positivity
      field_simp
      rw [hrt_sq]
      ring
    have hbest : ∀ x : Ω → ℝ, StronglyMeasurable[MeasurableSpace.comap v inferInstance] x →
        MemLp x 2 P →
        P[informedPayoff v (linearPrice p₀ (eqLambda σv σu σε) (noisySignal x u ε)) x |
            MeasurableSpace.comap v inferInstance] ≤ᵐ[P]
          P[informedPayoff v
              (linearPrice p₀ (eqLambda σv σu σε)
                (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
              (linearStrategy v p₀ (eqBeta σv σu σε)) |
              MeasurableSpace.comap v inferInstance] := by
      rw [linearStrategy_bestResponse_iff h hlam_pos]
      rw [eqBeta_def, eqLambda_def]
      field_simp
    exact ⟨hβ_pos, hlam_pos, hbr, hbest⟩

/-- The explicit closed-form pair `(eqBeta σv σu σε, eqLambda σv σu σε)` is a linear equilibrium
under `IsNoisyKylePrimitives`. -/
theorem isLinearEquilibrium_eq (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    IsLinearEquilibrium P v u ε p₀ (eqBeta σv σu σε) (eqLambda σv σu σε) :=
  (isLinearEquilibrium_iff h (eqBeta σv σu σε) (eqLambda σv σu σε)).2 ⟨rfl, rfl⟩

/-- Existence and uniqueness of the linear equilibrium under `IsNoisyKylePrimitives`. -/
theorem existsUnique_linearEquilibrium (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∃! p : ℝ × ℝ, IsLinearEquilibrium P v u ε p₀ p.1 p.2 := by
  refine ⟨(eqBeta σv σu σε, eqLambda σv σu σε), isLinearEquilibrium_eq h, fun p hp ↦ ?_⟩
  rcases (isLinearEquilibrium_iff h p.1 p.2).1 hp with ⟨h1, h2⟩
  exact Prod.ext h1 h2

end EquilibriumCharacterization

/-! ### 3. No-Privacy Limit and Coarse-Signal Competitive Remark -/

section Remarks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}

/-- When `σε = 0`, the exchange privacy noise vanishes `P`-almost everywhere. -/
theorem eps_ae_eq_zero_of_sigmaE_eq_zero (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    (hσε : σε = 0) : ε =ᵐ[P] 0 := by
  have hint : ∫ ω, ε ω ^ 2 ∂P = 0 := by
    rw [h.integral_sq_eps, hσε]
    norm_num
  have hsq : ∀ᵐ ω ∂P, ε ω ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (ε ω))
      h.memLp_two_eps.integrable_sq).1 hint
  filter_upwards [hsq] with ω hω
  exact sq_eq_zero_iff.mp hω

/-- When `σε = 0`, the noisy signal coincides `P`-almost everywhere with total executed order
flow. -/
theorem noisySignal_ae_eq_totalOrderFlow_of_sigmaE_eq_zero
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (hσε : σε = 0) (x : Ω → ℝ) :
    noisySignal x u ε =ᵐ[P] totalOrderFlow x u := by
  filter_upwards [eps_ae_eq_zero_of_sigmaE_eq_zero h hσε] with ω hω
  simp only [noisySignal_apply, totalOrderFlow_apply, Pi.zero_apply] at hω ⊢
  linarith

/-- In the no-privacy limit `σε = 0`, the unique linear equilibrium parameters recover classical
Kyle `(σu / σv, σv / (2 * σu))`. -/
theorem isLinearEquilibrium_noPrivacy_iff (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    (hσε : σε = 0) (β lam : ℝ) :
    IsLinearEquilibrium P v u ε p₀ β lam ↔ β = σu / σv ∧ lam = σv / (2 * σu) := by
  rw [isLinearEquilibrium_iff h, hσε, eqBeta_zero h.sigmaU_pos, eqLambda_zero h.sigmaU_pos]

/-- In the no-privacy limit `σε = 0`, `(σu / σv, σv / (2 * σu))` is a linear equilibrium. -/
theorem isLinearEquilibrium_noPrivacy (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    (hσε : σε = 0) :
    IsLinearEquilibrium P v u ε p₀ (σu / σv) (σv / (2 * σu)) :=
  (isLinearEquilibrium_noPrivacy_iff h hσε (σu / σv) (σv / (2 * σu))).2 ⟨rfl, rfl⟩

/-- Conditional zero profit given the signal `σ`-algebra `σ(ỹ)` characterizes the Bayesian
posterior price `P[v | ỹ]`. -/
theorem condExp_sub_eq_zero_iff_ae_eq_condExp [IsFiniteMeasure P] {yTilde p : Ω → ℝ}
    (hy : Measurable yTilde)
    (hp_sm : StronglyMeasurable[MeasurableSpace.comap yTilde inferInstance] p)
    (hp_int : Integrable p P) (hv_int : Integrable v P) :
    P[fun ω ↦ p ω - v ω | MeasurableSpace.comap yTilde inferInstance] =ᵐ[P] 0 ↔
      p =ᵐ[P] P[v | MeasurableSpace.comap yTilde inferInstance] := by
  have hm : MeasurableSpace.comap yTilde inferInstance ≤ ‹MeasurableSpace Ω› := hy.comap_le
  have hsub := condExp_sub hp_int hv_int (MeasurableSpace.comap yTilde inferInstance)
  have hp_ce : P[p | MeasurableSpace.comap yTilde inferInstance] = p :=
    condExp_of_stronglyMeasurable hm hp_sm hp_int
  constructor
  · intro h0
    filter_upwards [hsub, h0] with ω hω hω0
    rw [hp_ce] at hω
    simp only [Pi.sub_apply, Pi.zero_apply] at hω hω0
    change P[fun ω ↦ p ω - v ω | MeasurableSpace.comap yTilde inferInstance] ω =
      p ω - P[v | MeasurableSpace.comap yTilde inferInstance] ω at hω
    linarith
  · intro hpv
    filter_upwards [hsub, hpv] with ω hω hωpv
    rw [hp_ce] at hω
    simp only [Pi.sub_apply, Pi.zero_apply] at hω ⊢
    change P[fun ω ↦ p ω - v ω | MeasurableSpace.comap yTilde inferInstance] ω =
      p ω - P[v | MeasurableSpace.comap yTilde inferInstance] ω at hω
    linarith

/-- If `p =ᵐ[P] P[v | ỹ]`, then the market maker earns zero conditional expected profit given `ỹ`
on `ỹ` itself. -/
theorem condExp_sub_mul_eq_zero_of_ae_eq_condExp [IsFiniteMeasure P] {yTilde p : Ω → ℝ}
    (hy : Measurable yTilde) (hv_lp : MemLp v 2 P) (hy_lp : MemLp yTilde 2 P)
    (hp : p =ᵐ[P] P[v | MeasurableSpace.comap yTilde inferInstance]) :
    P[fun ω ↦ (p ω - v ω) * yTilde ω | MeasurableSpace.comap yTilde inferInstance] =ᵐ[P] 0 := by
  have hm : MeasurableSpace.comap yTilde inferInstance ≤ ‹MeasurableSpace Ω› := hy.comap_le
  have hp_lp : MemLp p 2 P := (hv_lp.condExp (by norm_num)).ae_eq hp.symm
  have hpv_lp : MemLp (fun ω ↦ p ω - v ω) 2 P := hp_lp.sub hv_lp
  have hpv_int : Integrable (fun ω ↦ p ω - v ω) P := hpv_lp.integrable one_le_two
  have hpvy_int : Integrable (fun ω ↦ (p ω - v ω) * yTilde ω) P := hpv_lp.integrable_mul hy_lp
  have hy_sm : StronglyMeasurable[MeasurableSpace.comap yTilde inferInstance] yTilde :=
    (@Measurable.of_comap_le _ _
      (MeasurableSpace.comap yTilde inferInstance) _ yTilde le_rfl).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_right hy_sm hpvy_int hpv_int
  have hsub := condExp_sub (hp_lp.integrable one_le_two) (hv_lp.integrable one_le_two)
    (MeasurableSpace.comap yTilde inferInstance)
  have hp_ce : P[p | MeasurableSpace.comap yTilde inferInstance] =ᵐ[P]
      P[v | MeasurableSpace.comap yTilde inferInstance] := by
    have h1 := condExp_congr_ae (m := MeasurableSpace.comap yTilde inferInstance) hp
    have h2 : P[P[v | MeasurableSpace.comap yTilde inferInstance] |
        MeasurableSpace.comap yTilde inferInstance] =
        P[v | MeasurableSpace.comap yTilde inferInstance] :=
      condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
    filter_upwards [h1] with ω hω
    rw [hω, h2]
  filter_upwards [hpull, hsub, hp_ce] with ω hp1 hs1 hpc
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply] at hp1 hs1 hpc ⊢
  change P[(fun ω ↦ p ω - v ω) * yTilde | MeasurableSpace.comap yTilde inferInstance] ω = 0
  rw [hp1]
  have hzero : P[fun ω' ↦ p ω' - v ω' | MeasurableSpace.comap yTilde inferInstance] ω = 0 := by
    change P[p - v | MeasurableSpace.comap yTilde inferInstance] ω = 0
    rw [hs1]
    exact sub_eq_zero.mpr hpc
  rw [hzero, zero_mul]

/-- When `0 < σε`, for every `β : ℝ`, no `σ(ỹ)`-strongly measurable random variable agrees
`P`-almost everywhere with total executed order flow `y = x + u`. -/
theorem not_stronglyMeasurable_ae_eq_totalOrderFlow
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (hσε : 0 < σε) (β : ℝ) :
    ¬ ∃ Z : Ω → ℝ,
        StronglyMeasurable[MeasurableSpace.comap
          (noisySignal (linearStrategy v p₀ β) u ε) inferInstance] Z ∧
          Z =ᵐ[P] totalOrderFlow (linearStrategy v p₀ β) u := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  rintro ⟨Z, hZ_sm, hZ_ae⟩
  set y := totalOrderFlow (linearStrategy v p₀ β) u
  set yTilde := noisySignal (linearStrategy v p₀ β) u ε
  set dy := β ^ 2 * σv ^ 2 + σu ^ 2
  set d := dy + σε ^ 2
  have hdy_pos : 0 < dy := by
    have hσu : 0 < σu ^ 2 := sq_pos_of_pos h.sigmaU_pos
    have h1 : 0 ≤ β ^ 2 * σv ^ 2 := by positivity
    linarith
  have hd_pos : 0 < d := by
    have hσε2 : 0 < σε ^ 2 := sq_pos_of_pos hσε
    linarith
  set cy : ℝ := dy / d
  set Ry : Ω → ℝ := fun ω ↦ y ω - cy * yTilde ω
  let π₁ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let π₂ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let π₃ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let Ly : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := β • π₁ + π₂
  let LyTilde : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := Ly + π₃
  let LR : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := Ly - cy • LyTilde
  let L : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) := LR.prod LyTilde
  have hL : (fun ω ↦ L ((v ω - p₀, u ω), ε ω)) = fun ω ↦ (Ry ω, yTilde ω) := by
    ext ω
    · simp [L, LR, LyTilde, Ly, π₁, π₂, π₃, Ry, y, yTilde, smul_eq_mul]
      ring
    · simp [L, LyTilde, Ly, π₁, π₂, π₃, yTilde, smul_eq_mul]
  have hRY_law : HasGaussianLaw (fun ω ↦ (Ry ω, yTilde ω)) P := by
    rw [← hL]
    exact h.hasGaussianLaw_triple.map_fun L
  have hy_lp : MemLp y 2 P :=
    memLp_two_totalOrderFlow (memLp_two_linearStrategy h.memLp_two_v p₀ β) h.memLp_two_u
  have hyT_law : HasLaw yTilde (gaussianReal 0 (NNReal.mk d hd_pos.le)) P := by
    convert hasLaw_noisySignal h β using 3
  have hyT_mean : ∫ ω, yTilde ω ∂P = 0 := by
    rw [hyT_law.integral_eq, integral_id_gaussianReal]
  have hyT_sq : ∫ ω, yTilde ω ^ 2 ∂P = d := by
    have hcomp : (fun ω ↦ yTilde ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ yTilde := rfl
    rw [hcomp, hyT_law.integral_comp (by fun_prop), TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have hy_mean : ∫ ω, y ω ∂P = 0 := by
    have hexp : y = fun ω ↦ β * (v ω - p₀) + u ω := by
      ext ω
      simp [y]
    rw [hexp, integral_add (h.integrable_v_sub_prior.const_mul β) h.integrable_u,
      integral_const_mul, h.integral_v_sub_prior, h.integral_u, mul_zero, add_zero]
  have hy_sq : ∫ ω, y ω ^ 2 ∂P = dy := by
    have hexp : (fun ω ↦ y ω ^ 2) =
        fun ω ↦ (β ^ 2 * (v ω - p₀) ^ 2 + 2 * β * ((v ω - p₀) * u ω)) + u ω ^ 2 := by
      ext ω
      simp only [y, totalOrderFlow_apply, linearStrategy_apply]
      ring
    have hi1 : Integrable (fun ω ↦ β ^ 2 * (v ω - p₀) ^ 2) P :=
      h.memLp_two_v_sub_prior.integrable_sq.const_mul (β ^ 2)
    have hi2 : Integrable (fun ω ↦ 2 * β * ((v ω - p₀) * u ω)) P :=
      (h.memLp_two_v_sub_prior.integrable_mul h.memLp_two_u).const_mul (2 * β)
    have hi12 : Integrable (fun ω ↦ β ^ 2 * (v ω - p₀) ^ 2 + 2 * β * ((v ω - p₀) * u ω)) P :=
      hi1.add hi2
    have hi3 : Integrable (fun ω ↦ u ω ^ 2) P := h.memLp_two_u.integrable_sq
    rw [hexp, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, h.integral_sq_v_sub_prior, h.integral_v_sub_prior_mul_u,
      h.integral_sq_u]
    dsimp only [dy]
    ring
  have hy_eps : ∫ ω, y ω * ε ω ∂P = 0 := by
    have hind : IndepFun y ε P :=
      h.indepFun_eps_vu.symm.comp
        ((measurable_const.mul (measurable_fst.sub_const p₀)).add measurable_snd) measurable_id
    have hy_m : Measurable y :=
      measurable_totalOrderFlow (measurable_linearStrategy h.measurable_v p₀ β) h.measurable_u
    rw [hind.integral_fun_mul_eq_mul_integral hy_m.aestronglyMeasurable
      h.measurable_eps.aestronglyMeasurable, hy_mean, h.integral_eps, mul_zero]
  have hy_yT : ∫ ω, y ω * yTilde ω ∂P = dy := by
    have hexp : (fun ω ↦ y ω * yTilde ω) = fun ω ↦ y ω ^ 2 + y ω * ε ω := by
      ext ω
      simp only [y, yTilde, totalOrderFlow_apply, noisySignal_apply]
      ring
    have hi1 : Integrable (fun ω ↦ y ω ^ 2) P := hy_lp.integrable_sq
    have hi2 : Integrable (fun ω ↦ y ω * ε ω) P := hy_lp.integrable_mul h.memLp_two_eps
    rw [hexp, integral_add hi1 hi2, hy_sq, hy_eps, add_zero]
  have hcov : cov[Ry, yTilde; P] = 0 := by
    rw [covariance_eq_sub hRY_law.fst.memLp_two hRY_law.snd.memLp_two, hyT_mean, mul_zero, sub_zero]
    have hmul : (fun ω ↦ (Ry * yTilde) ω) = fun ω ↦ y ω * yTilde ω - cy * yTilde ω ^ 2 := by
      ext ω
      simp only [Pi.mul_apply, Ry]
      ring
    have hi1 : Integrable (fun ω ↦ y ω * yTilde ω) P :=
      hy_lp.integrable_mul hRY_law.snd.memLp_two
    have hi2 : Integrable (fun ω ↦ cy * yTilde ω ^ 2) P :=
      hRY_law.snd.memLp_two.integrable_sq.const_mul cy
    rw [show P[Ry * yTilde] = ∫ ω, (Ry * yTilde) ω ∂P from rfl, hmul,
      integral_sub hi1 hi2, integral_const_mul, hy_yT, hyT_sq]
    dsimp only [cy]
    have hd_ne : d ≠ 0 := hd_pos.ne'
    field_simp
    ring
  have hR_ind : IndepFun Ry yTilde P := hRY_law.indepFun_of_covariance_eq_zero hcov
  have hR_mean : ∫ ω, Ry ω ∂P = 0 := by
    rw [integral_sub (hy_lp.integrable one_le_two) (hRY_law.snd.integrable.const_mul cy),
      integral_const_mul, hy_mean, hyT_mean, mul_zero, sub_zero]
  have hR_sq : ∫ ω, Ry ω ^ 2 ∂P = dy * σε ^ 2 / d := by
    have hexp : (fun ω ↦ Ry ω ^ 2) =
        fun ω ↦ (y ω ^ 2 - 2 * cy * (y ω * yTilde ω)) + cy ^ 2 * yTilde ω ^ 2 := by
      ext ω
      simp only [Ry]
      ring
    have hi1 : Integrable (fun ω ↦ y ω ^ 2) P := hy_lp.integrable_sq
    have hi2 : Integrable (fun ω ↦ 2 * cy * (y ω * yTilde ω)) P :=
      (hy_lp.integrable_mul hRY_law.snd.memLp_two).const_mul (2 * cy)
    have hi12 : Integrable (fun ω ↦ y ω ^ 2 - 2 * cy * (y ω * yTilde ω)) P := hi1.sub hi2
    have hi3 : Integrable (fun ω ↦ cy ^ 2 * yTilde ω ^ 2) P :=
      hRY_law.snd.memLp_two.integrable_sq.const_mul (cy ^ 2)
    rw [hexp, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
      integral_const_mul, hy_sq, hy_yT, hyT_sq]
    dsimp only [cy]
    have hd_ne : d ≠ 0 := hd_pos.ne'
    field_simp
    dsimp only [d]
    ring
  obtain ⟨g, hg_m, hg_eq⟩ := hZ_sm.exists_eq_measurable_comp
  set W : Ω → ℝ := fun ω ↦ cy * yTilde ω - Z ω
  have hZ_lp : MemLp Z 2 P := hy_lp.ae_eq hZ_ae.symm
  have hW_lp : MemLp W 2 P := (hRY_law.snd.memLp_two.const_mul cy).sub hZ_lp
  have hW_comp : W = (fun t : ℝ ↦ cy * t - g t) ∘ yTilde := by
    ext ω
    simp only [W, Function.comp_apply, hg_eq]
  have hRW_ind : IndepFun Ry W P := by
    rw [hW_comp]
    exact hR_ind.comp measurable_id ((measurable_const.mul measurable_id).sub hg_m.measurable)
  have hy_m : Measurable y :=
    measurable_totalOrderFlow (measurable_linearStrategy h.measurable_v p₀ β) h.measurable_u
  have hyT_m : Measurable yTilde :=
    measurable_noisySignal (measurable_linearStrategy h.measurable_v p₀ β) h.measurable_u
      h.measurable_eps
  have hR_m : Measurable Ry := hy_m.sub (measurable_const.mul hyT_m)
  have hW_m : Measurable W := by
    rw [hW_comp]
    exact ((measurable_const.mul hyT_m).sub (hg_m.measurable.comp hyT_m))
  have hRW_int0 : ∫ ω, Ry ω * W ω ∂P = 0 := by
    rw [hRW_ind.integral_fun_mul_eq_mul_integral hR_m.aestronglyMeasurable
      hW_m.aestronglyMeasurable, hR_mean, zero_mul]
  have hdiff_ae : (fun ω ↦ (y ω - Z ω) ^ 2) =ᵐ[P] 0 := by
    filter_upwards [hZ_ae] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    rw [hω, sub_self, sq_eq_zero_iff]
  have h0_eq : ∫ ω, (y ω - Z ω) ^ 2 ∂P = 0 := by
    rw [integral_congr_ae hdiff_ae]
    simp
  have hexp_yz : (fun ω ↦ (y ω - Z ω) ^ 2) =
      fun ω ↦ (Ry ω ^ 2 + 2 * (Ry ω * W ω)) + W ω ^ 2 := by
    ext ω
    simp only [Ry, W]
    ring
  have hiR : Integrable (fun ω ↦ Ry ω ^ 2) P := hRY_law.fst.memLp_two.integrable_sq
  have hiRW : Integrable (fun ω ↦ 2 * (Ry ω * W ω)) P :=
    (hRY_law.fst.memLp_two.integrable_mul hW_lp).const_mul 2
  have hiRRW : Integrable (fun ω ↦ Ry ω ^ 2 + 2 * (Ry ω * W ω)) P := hiR.add hiRW
  have hiW : Integrable (fun ω ↦ W ω ^ 2) P := hW_lp.integrable_sq
  rw [hexp_yz, integral_add hiRRW hiW, integral_add hiR hiRW, integral_const_mul,
    hR_sq, hRW_int0, mul_zero, add_zero] at h0_eq
  have hW_nonneg : 0 ≤ ∫ ω, W ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (W ω)
  have hR_pos : 0 < dy * σε ^ 2 / d := by positivity
  linarith

/-- When `0 < σε`, for every `β : ℝ`, total executed order flow `y = x + u` is not
`σ(ỹ)`-measurable. -/
theorem not_measurable_totalOrderFlow_comap_noisySignal
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (hσε : 0 < σε) (β : ℝ) :
    ¬ Measurable[MeasurableSpace.comap
        (noisySignal (linearStrategy v p₀ β) u ε) inferInstance]
        (totalOrderFlow (linearStrategy v p₀ β) u) := by
  intro hm
  exact not_stronglyMeasurable_ae_eq_totalOrderFlow h hσε β
    ⟨totalOrderFlow (linearStrategy v p₀ β) u, hm.stronglyMeasurable, Filter.EventuallyEq.rfl⟩

/-- Closed-form expected market-maker profit for any linear strategy `β` and linear pricing slope
`lam`. -/
theorem integral_mmPayoff_linear (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    (β lam : ℝ) :
    ∫ ω, mmPayoff v (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u ω ∂P =
      (lam * β - 1) * β * σv ^ 2 + lam * σu ^ 2 := by
  have hexp :
      mmPayoff v (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u =
      fun ω ↦ ((lam * β - 1) * β * (v ω - p₀) ^ 2 +
          ((2 * lam * β - 1) * ((v ω - p₀) * u ω) + lam * β * ((v ω - p₀) * ε ω))) +
        (lam * u ω ^ 2 + lam * (u ω * ε ω)) := by
    ext ω
    simp only [mmPayoff_apply, linearPrice_apply, noisySignal_apply, linearStrategy_apply]
    ring
  have h1 : Integrable (fun ω ↦ (lam * β - 1) * β * (v ω - p₀) ^ 2) P :=
    h.memLp_two_v_sub_prior.integrable_sq.const_mul _
  have h2a : Integrable (fun ω ↦ (2 * lam * β - 1) * ((v ω - p₀) * u ω)) P :=
    (h.memLp_two_v_sub_prior.integrable_mul h.memLp_two_u).const_mul _
  have h2b : Integrable (fun ω ↦ lam * β * ((v ω - p₀) * ε ω)) P :=
    (h.memLp_two_v_sub_prior.integrable_mul h.memLp_two_eps).const_mul _
  have h2 : Integrable (fun ω ↦ (2 * lam * β - 1) * ((v ω - p₀) * u ω) +
      lam * β * ((v ω - p₀) * ε ω)) P :=
    h2a.add h2b
  have h12 : Integrable (fun ω ↦ (lam * β - 1) * β * (v ω - p₀) ^ 2 +
      ((2 * lam * β - 1) * ((v ω - p₀) * u ω) + lam * β * ((v ω - p₀) * ε ω))) P :=
    h1.add h2
  have h3a : Integrable (fun ω ↦ lam * u ω ^ 2) P := h.memLp_two_u.integrable_sq.const_mul _
  have h3b : Integrable (fun ω ↦ lam * (u ω * ε ω)) P :=
    (h.memLp_two_u.integrable_mul h.memLp_two_eps).const_mul _
  have h3 : Integrable (fun ω ↦ lam * u ω ^ 2 + lam * (u ω * ε ω)) P := h3a.add h3b
  rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_add h2a h2b, integral_add h3a h3b,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, h.integral_sq_v_sub_prior, h.integral_v_sub_prior_mul_u,
    h.integral_v_sub_prior_mul_eps, h.integral_sq_u, h.integral_u_mul_eps]
  ring

/-- At the linear equilibrium `(eqBeta σv σu σε, eqLambda σv σu σε)`, expected market-maker
profit against true executed order flow equals `-(eqLambda σv σu σε * σε ^ 2)`. -/
theorem mmProfit_eq_at_equilibrium (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, mmPayoff v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u ω ∂P =
      -(eqLambda σv σu σε * σε ^ 2) := by
  rw [integral_mmPayoff_linear h]
  have hσv : σv ≠ 0 := h.sigmaV_pos.ne'
  have hσu : 0 < σu := h.sigmaU_pos
  have hsum_pos : 0 < σu ^ 2 + σε ^ 2 := by positivity
  have hrt_pos : 0 < √(σu ^ 2 + σε ^ 2) := Real.sqrt_pos.2 hsum_pos
  have hrt_sq : √(σu ^ 2 + σε ^ 2) ^ 2 = σu ^ 2 + σε ^ 2 := Real.sq_sqrt hsum_pos.le
  rw [eqLambda_mul_eqBeta hσv hσu, eqLambda_def, eqBeta_def]
  field_simp
  rw [hrt_sq]
  ring

/-- At the linear equilibrium, expected market-maker profit equals `-privacySubsidy σv σu σε`. -/
theorem mmProfit_eq_neg_privacySubsidy (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, mmPayoff v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u ω ∂P =
      -privacySubsidy σv σu σε := by
  rw [mmProfit_eq_at_equilibrium h, privacySubsidy_eq_eqLambda_mul_sq]

/-- In the no-privacy limit `σε = 0`, equilibrium expected market-maker profit vanishes. -/
theorem mmProfit_eq_zero_of_sigmaE_eq_zero (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    (hσε : σε = 0) :
    ∫ ω, mmPayoff v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u ω ∂P = 0 := by
  rw [mmProfit_eq_at_equilibrium h, hσε]
  ring

/-- Expected market-maker profit when the informed trader plays the best response
`linearStrategy v p₀ (1 / (2 * lam))` against `linearPrice p₀ lam` (`0 < lam`). -/
theorem mmProfit_bestResponse (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, mmPayoff v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ (1 / (2 * lam))) u ε))
        (linearStrategy v p₀ (1 / (2 * lam))) u ω ∂P =
      lam * σu ^ 2 - σv ^ 2 / (4 * lam) := by
  rw [integral_mmPayoff_linear h]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp
  ring

/-- Under informed best response, unconditional zero profit for the market maker holds if and only
if `lam = σv / (2 * σu)`. -/
theorem mmProfit_bestResponse_eq_zero_iff (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, mmPayoff v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ (1 / (2 * lam))) u ε))
        (linearStrategy v p₀ (1 / (2 * lam))) u ω ∂P = 0 ↔
      lam = σv / (2 * σu) := by
  rw [mmProfit_bestResponse h hlam, sub_eq_zero]
  have hσv : 0 < σv := h.sigmaV_pos
  have hσu : 0 < σu := h.sigmaU_pos
  constructor
  · intro heq
    have hsq : (2 * lam * σu) ^ 2 = σv ^ 2 := by
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp at heq
      linarith
    have hprod_pos : 0 < 2 * lam * σu := by positivity
    have h2 : 2 * lam * σu = σv := by nlinarith
    have hσu_ne : σu ≠ 0 := hσu.ne'
    field_simp
    linarith
  · intro hval
    subst hval
    have hσv_ne : σv ≠ 0 := hσv.ne'
    have hσu_ne : σu ≠ 0 := hσu.ne'
    field_simp
    ring

/-- When `0 < σε`, no pair `(β, lam)` simultaneously satisfies `IsLinearEquilibrium` and
unconditional zero expected profit against the true executed order flow. -/
theorem no_zeroProfit_linearEquilibrium_of_pos
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (hσε : 0 < σε) :
    ¬ ∃ β lam : ℝ, IsLinearEquilibrium P v u ε p₀ β lam ∧
      ∫ ω, mmPayoff v (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
          (linearStrategy v p₀ β) u ω ∂P = 0 := by
  rintro ⟨β, lam, heq, hzero⟩
  rcases (isLinearEquilibrium_iff h β lam).1 heq with ⟨rfl, rfl⟩
  rw [mmProfit_eq_at_equilibrium h] at hzero
  have hlam_pos : 0 < eqLambda σv σu σε := eqLambda_pos h.sigmaV_pos h.sigmaU_pos
  have hneg : -(eqLambda σv σu σε * σε ^ 2) < 0 :=
    neg_lt_zero.mpr (mul_pos hlam_pos (sq_pos_of_pos hσε))
  linarith

/-- Whenever `0 < σv`, `0 < σu`, and `0 < σε`, the equilibrium price-impact coefficient is
strictly smaller than the zero-profit no-privacy benchmark `σv / (2 * σu)`. -/
theorem eqLambda_lt_noPrivacy_of_pos {σv σu σε : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hσε : 0 < σε) :
    eqLambda σv σu σε < σv / (2 * σu) := by
  rw [← eqLambda_zero (σv := σv) hσu]
  exact strictAntiOn_eqLambda hσv hσu (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hσε.le) hσε

/-- When `0 < σε`, the zero-profit pricing slope `σv / (2 * σu)` fails Bayesian rationality
for every linear informed-trader strategy `β`. -/
theorem not_bayesian_rational_noPrivacy_of_pos
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (hσε : 0 < σε) (β : ℝ) :
    ¬ (linearPrice p₀ (σv / (2 * σu)) (noisySignal (linearStrategy v p₀ β) u ε) =ᵐ[P]
        P[v | MeasurableSpace.comap (noisySignal (linearStrategy v p₀ β) u ε) inferInstance]) := by
  rw [bayesian_rationality_iff h]
  intro heq
  have hσv : 0 < σv := h.sigmaV_pos
  have hσu : 0 < σu := h.sigmaU_pos
  have hd_pos : 0 < β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2 := by positivity
  have hcross : σv * (β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2) = 2 * σu * (β * σv ^ 2) := by
    have h1 := (div_eq_div_iff (mul_ne_zero two_ne_zero hσu.ne') hd_pos.ne').1 heq
    linarith
  have hfac : σv * ((β * σv - σu) ^ 2 + σε ^ 2) = 0 := by linarith
  have hpos : 0 < σv * ((β * σv - σu) ^ 2 + σε ^ 2) := by positivity
  linarith

end Remarks

/-! ### 4. Equilibrium Comparative Statics and Price Conditional Distribution -/

section PriceDistribution

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}

/-- Every linear equilibrium under `IsNoisyKylePrimitives` satisfies the exact half-revealing
identity `lam * β = 1 / 2`. -/
theorem linearEquilibrium_half_revealing (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {β lam : ℝ} (heq : IsLinearEquilibrium P v u ε p₀ β lam) :
    lam * β = 1 / 2 := by
  rcases (isLinearEquilibrium_iff h β lam).1 heq with ⟨rfl, rfl⟩
  exact eqLambda_mul_eqBeta h.sigmaV_pos.ne' h.sigmaU_pos

/-- Across two models sharing `(σv, σu)` with `0 ≤ σε₁ < σε₂`, the equilibrium price-impact
coefficient strictly decreases and the equilibrium informed-trader coefficient strictly
increases. -/
theorem linearEquilibrium_comp_statics {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {v₁ u₁ ε₁ : Ω₁ → ℝ} {v₂ u₂ ε₂ : Ω₂ → ℝ} {p₁ p₂ σv σu σε₁ σε₂ β₁ lam₁ β₂ lam₂ : ℝ}
    (h₁ : IsNoisyKylePrimitives P₁ v₁ u₁ ε₁ p₁ σv σu σε₁)
    (heq₁ : IsLinearEquilibrium P₁ v₁ u₁ ε₁ p₁ β₁ lam₁)
    (h₂ : IsNoisyKylePrimitives P₂ v₂ u₂ ε₂ p₂ σv σu σε₂)
    (heq₂ : IsLinearEquilibrium P₂ v₂ u₂ ε₂ p₂ β₂ lam₂)
    (hlt : σε₁ < σε₂) :
    lam₂ < lam₁ ∧ β₁ < β₂ := by
  rcases (isLinearEquilibrium_iff h₁ β₁ lam₁).1 heq₁ with ⟨rfl, rfl⟩
  rcases (isLinearEquilibrium_iff h₂ β₂ lam₂).1 heq₂ with ⟨rfl, rfl⟩
  exact ⟨strictAntiOn_eqLambda h₁.sigmaV_pos h₁.sigmaU_pos
      (Set.mem_Ici.2 h₁.sigmaE_nonneg) (Set.mem_Ici.2 h₂.sigmaE_nonneg) hlt,
    strictMonoOn_eqBeta h₁.sigmaV_pos h₁.sigmaU_pos
      (Set.mem_Ici.2 h₁.sigmaE_nonneg) (Set.mem_Ici.2 h₂.sigmaE_nonneg) hlt⟩

/-- Closed-form decomposition of the equilibrium price into the half-revealing mean `(p₀ + v) / 2`
and the scaled aggregate noise `eqLambda * (u + ε)`. -/
theorem linearPrice_eq_half_revealing (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (ω : Ω) :
    linearPrice p₀ (eqLambda σv σu σε)
        (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε) ω =
      (p₀ + v ω) / 2 + eqLambda σv σu σε * (u ω + ε ω) := by
  have hhalf := eqLambda_mul_eqBeta (σε := σε) h.sigmaV_pos.ne' h.sigmaU_pos
  simp only [linearPrice_apply, noisySignal_apply, linearStrategy_apply]
  calc p₀ + eqLambda σv σu σε * (eqBeta σv σu σε * (v ω - p₀) + u ω + ε ω)
      = p₀ + (eqLambda σv σu σε * eqBeta σv σu σε) * (v ω - p₀) +
          eqLambda σv σu σε * (u ω + ε ω) := by ring
    _ = p₀ + (1 / 2) * (v ω - p₀) + eqLambda σv σu σε * (u ω + ε ω) := by rw [hhalf]
    _ = (p₀ + v ω) / 2 + eqLambda σv σu σε * (u ω + ε ω) := by ring

/-- Conditional expectation of the equilibrium price given terminal value `v` equals
`(p₀ + v) / 2`, independently of `σε`. -/
theorem condExp_eqPrice_given_value (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    P[linearPrice p₀ (eqLambda σv σu σε)
        (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε) |
        MeasurableSpace.comap v inferInstance] =ᵐ[P]
      fun ω ↦ (p₀ + v ω) / 2 := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hm : MeasurableSpace.comap v inferInstance ≤ ‹MeasurableSpace Ω› :=
    h.measurable_v.comap_le
  let f₁ : Ω → ℝ := fun ω ↦ (p₀ + v ω) / 2
  let f₂ : Ω → ℝ := fun ω ↦ eqLambda σv σu σε * (u ω + ε ω)
  have hv_m : Measurable[MeasurableSpace.comap v inferInstance] v :=
    Measurable.of_comap_le le_rfl
  have hf₁_sm : StronglyMeasurable[MeasurableSpace.comap v inferInstance] f₁ :=
    ((measurable_const.add hv_m).div_const 2).stronglyMeasurable
  have hf₁_int : Integrable f₁ P := ((integrable_const p₀).add h.integrable_v).div_const 2
  have hf₂_m : Measurable f₂ :=
    measurable_const.mul (h.measurable_u.add h.measurable_eps)
  have hf₂_sm : StronglyMeasurable[MeasurableSpace.comap f₂ inferInstance] f₂ :=
    (@Measurable.of_comap_le _ _
      (MeasurableSpace.comap f₂ inferInstance) _ f₂ le_rfl).stronglyMeasurable
  have hf₂_int : Integrable f₂ P := (h.integrable_u.add h.integrable_eps).const_mul _
  have hf₂_ind : Indep (MeasurableSpace.comap f₂ inferInstance)
      (MeasurableSpace.comap v inferInstance) P :=
    (IndepFun_iff_Indep _ _ P).mp
      (h.indepFun_ue_v.comp (measurable_const.mul (measurable_fst.add measurable_snd))
        measurable_id)
  have hf₂_mean : ∫ ω, f₂ ω ∂P = 0 := by
    change ∫ ω, eqLambda σv σu σε * (u ω + ε ω) ∂P = 0
    rw [integral_const_mul, integral_add h.integrable_u h.integrable_eps,
      h.integral_u, h.integral_eps, add_zero, mul_zero]
  have hce_f₂ : P[f₂ | MeasurableSpace.comap v inferInstance] =ᵐ[P] 0 := by
    have hce := MeasureTheory.condExp_indep_eq hf₂_m.comap_le hm hf₂_sm hf₂_ind
    filter_upwards [hce] with ω hω
    simpa [hf₂_mean] using hω
  have hsplit : linearPrice p₀ (eqLambda σv σu σε)
      (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε) = f₁ + f₂ := by
    ext ω
    exact linearPrice_eq_half_revealing h ω
  rw [hsplit]
  filter_upwards [condExp_add hf₁_int hf₂_int (MeasurableSpace.comap v inferInstance),
    hce_f₂] with ω hadd hf₂0
  rw [hadd, Pi.add_apply, condExp_of_stronglyMeasurable hm hf₁_sm hf₁_int, hf₂0, Pi.zero_apply,
    add_zero]

/-- Conditional variance of the equilibrium price given terminal value `v` equals `σv ^ 2 / 4`,
independently of `σε`. -/
theorem condExp_sq_eqPrice_sub_condMean_given_value
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    P[fun ω ↦
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε) ω -
          (p₀ + v ω) / 2) ^ 2 |
        MeasurableSpace.comap v inferInstance] =ᵐ[P]
      fun _ ↦ σv ^ 2 / 4 := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hm : MeasurableSpace.comap v inferInstance ≤ ‹MeasurableSpace Ω› :=
    h.measurable_v.comap_le
  let Z : Ω → ℝ := fun ω ↦ (eqLambda σv σu σε * (u ω + ε ω)) ^ 2
  have hZ_eq : (fun ω ↦
      (linearPrice p₀ (eqLambda σv σu σε)
        (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε) ω -
        (p₀ + v ω) / 2) ^ 2) = Z := by
    ext ω
    rw [linearPrice_eq_half_revealing h ω]
    simp only [Z]
    ring
  have hZ_m : Measurable Z :=
    (measurable_const.mul (h.measurable_u.add h.measurable_eps)).pow_const 2
  have hZ_sm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] Z :=
    (@Measurable.of_comap_le _ _
      (MeasurableSpace.comap Z inferInstance) _ Z le_rfl).stronglyMeasurable
  have hZ_ind : Indep (MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap v inferInstance) P :=
    (IndepFun_iff_Indep _ _ P).mp
      (h.indepFun_ue_v.comp
        ((measurable_const.mul (measurable_fst.add measurable_snd)).pow_const 2) measurable_id)
  have hZ_mean : ∫ ω, Z ω ∂P = σv ^ 2 / 4 := by
    have hexp : Z = fun ω ↦ eqLambda σv σu σε ^ 2 * (u ω ^ 2 + 2 * (u ω * ε ω) + ε ω ^ 2) := by
      ext ω
      simp only [Z]
      ring
    have hi1 : Integrable (fun ω ↦ u ω ^ 2) P := h.memLp_two_u.integrable_sq
    have hi2 : Integrable (fun ω ↦ 2 * (u ω * ε ω)) P :=
      (h.memLp_two_u.integrable_mul h.memLp_two_eps).const_mul 2
    have hi12 : Integrable (fun ω ↦ u ω ^ 2 + 2 * (u ω * ε ω)) P := hi1.add hi2
    have hi3 : Integrable (fun ω ↦ ε ω ^ 2) P := h.memLp_two_eps.integrable_sq
    rw [hexp, integral_const_mul, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, h.integral_sq_u, h.integral_u_mul_eps, h.integral_sq_eps, eqLambda_def]
    have hσu : 0 < σu := h.sigmaU_pos
    have hsum_pos : 0 < σu ^ 2 + σε ^ 2 := by positivity
    have hrt_sq : √(σu ^ 2 + σε ^ 2) ^ 2 = σu ^ 2 + σε ^ 2 := Real.sq_sqrt hsum_pos.le
    field_simp
    rw [hrt_sq]
    ring
  rw [hZ_eq]
  have hce := MeasureTheory.condExp_indep_eq hZ_m.comap_le hm hZ_sm hZ_ind
  filter_upwards [hce] with ω hω
  rw [hω, hZ_mean]

end PriceDistribution

end Papers.arxiv_2605_15746

end
