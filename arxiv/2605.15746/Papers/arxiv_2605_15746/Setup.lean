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

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.CondExp

/-!
# Model Primitives and Gaussian Conditioning

This module formalizes the single-period Kyle market-microstructure model with additive Gaussian
privacy noise on order-flow observations.

## Main declarations

* `Papers.arxiv_2605_15746.IsNoisyKylePrimitives`: predicate characterizing a probability space
  carrying independent Gaussian terminal value `v ~ N(p₀, σv²)`, aggregate noise-trader flow
  `u ~ N(0, σu²)`, and exchange privacy noise `ε ~ N(0, σε²)`.
* `Papers.arxiv_2605_15746.canonicalKyleMeasure` and
  `Papers.arxiv_2605_15746.canonicalKylePrimitives`: canonical product-space witness inhabiting
  `IsNoisyKylePrimitives` for any valid parameter tuple `(p₀, σv, σu, σε)`.
* Market observables `linearStrategy`, `totalOrderFlow`, `noisySignal`, `linearPrice`,
  `informedPayoff`, `noisePayoff`, `mmPayoff`, with definitional, application, measurability,
  integrability/`L²`, and zero-sum payoff identities.
* `Papers.arxiv_2605_15746.hasLaw_noisySignal`,
  `Papers.arxiv_2605_15746.condExp_noisySignal_eq_projection`, and
  `Papers.arxiv_2605_15746.condExp_informedPayoff_given_value`: Gaussian law of the noisy
  order-flow signal, Bayesian posterior expectation of terminal value given the noisy signal, and
  conditional expected payoff of the informed trader given terminal value.

## Source correspondence

* Section "Model setup": `IsNoisyKylePrimitives`, market observables, and the zero-sum payoff
  decomposition `informedPayoff_add_noisePayoff_add_mmPayoff`.
* Section "Equilibrium under privacy-noisy observation": `hasLaw_noisySignal`,
  `condExp_noisySignal_eq_projection`, and `condExp_informedPayoff_given_value`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2605_15746

/-! ### 1. Model Primitives and Projections -/

/-- Primitives of the single-period Kyle model with additive Gaussian privacy noise: independent
terminal asset value `v ~ N(p₀, σv²)`, noise-trader flow `u ~ N(0, σu²)`, and exchange privacy
noise `ε ~ N(0, σε²)`. -/
def IsNoisyKylePrimitives {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v u ε : Ω → ℝ) (p₀ σv σu σε : ℝ) : Prop :=
  0 < σv ∧ 0 < σu ∧ 0 ≤ σε ∧
    Measurable v ∧ Measurable u ∧ Measurable ε ∧
    HasLaw v (gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))) P ∧
    HasLaw u (gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))) P ∧
    HasLaw ε (gaussianReal 0 (NNReal.mk (σε ^ 2) (sq_nonneg σε))) P ∧
    IndepFun u v P ∧ IndepFun ε (fun ω ↦ (v ω, u ω)) P

/-- Definitional unfolding of `IsNoisyKylePrimitives`. -/
theorem isNoisyKylePrimitives_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v u ε : Ω → ℝ) (p₀ σv σu σε : ℝ) :
    IsNoisyKylePrimitives P v u ε p₀ σv σu σε ↔
      0 < σv ∧ 0 < σu ∧ 0 ≤ σε ∧
        Measurable v ∧ Measurable u ∧ Measurable ε ∧
        HasLaw v (gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))) P ∧
        HasLaw u (gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))) P ∧
        HasLaw ε (gaussianReal 0 (NNReal.mk (σε ^ 2) (sq_nonneg σε))) P ∧
        IndepFun u v P ∧ IndepFun ε (fun ω ↦ (v ω, u ω)) P :=
  Iff.rfl

namespace IsNoisyKylePrimitives

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}

/-- Strict positivity of the asset-value standard deviation `σv`. -/
theorem sigmaV_pos (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) : 0 < σv := h.1

/-- Strict positivity of the noise-trader flow standard deviation `σu`. -/
theorem sigmaU_pos (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) : 0 < σu := h.2.1

/-- Nonnegativity of the privacy-noise standard deviation `σε`. -/
theorem sigmaE_nonneg (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) : 0 ≤ σε := h.2.2.1

/-- Measurability of the terminal asset value `v`. -/
theorem measurable_v (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) : Measurable v :=
  h.2.2.2.1

/-- Measurability of the aggregate noise-trader flow `u`. -/
theorem measurable_u (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) : Measurable u :=
  h.2.2.2.2.1

/-- Measurability of the privacy noise `ε`. -/
theorem measurable_eps (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) : Measurable ε :=
  h.2.2.2.2.2.1

/-- Law `v ~ N(p₀, σv²)` under `P`. -/
theorem hasLaw_v (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    HasLaw v (gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))) P :=
  h.2.2.2.2.2.2.1

/-- Law `u ~ N(0, σu²)` under `P`. -/
theorem hasLaw_u (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    HasLaw u (gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))) P :=
  h.2.2.2.2.2.2.2.1

/-- Law `ε ~ N(0, σε²)` under `P`. -/
theorem hasLaw_eps (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    HasLaw ε (gaussianReal 0 (NNReal.mk (σε ^ 2) (sq_nonneg σε))) P :=
  h.2.2.2.2.2.2.2.2.1

/-- Independence of `u` and `v` under `P`. -/
theorem indepFun_uv (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    IndepFun u v P :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Independence of `ε` and `(v, u)` under `P`. -/
theorem indepFun_eps_vu (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    IndepFun ε (fun ω ↦ (v ω, u ω)) P :=
  h.2.2.2.2.2.2.2.2.2.2

/-- The ambient measure `P` is a probability measure. -/
theorem isProbabilityMeasure (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    IsProbabilityMeasure P :=
  h.hasLaw_v.isProbabilityMeasure

/-! ### 2. Derived Independence, Gaussianity, Integrability, and Moments -/

/-- Centered terminal value `v - p₀` has law `N(0, σv²)` under `P`. -/
theorem hasLaw_v_sub_prior (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    HasLaw (fun ω ↦ v ω - p₀) (gaussianReal 0 (NNReal.mk (σv ^ 2) (sq_nonneg σv))) P := by
  simpa only [sub_self] using gaussianReal_sub_const h.hasLaw_v p₀

/-- `v` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_v (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    HasGaussianLaw v P :=
  h.hasLaw_v.hasGaussianLaw

/-- `v - p₀` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_v_sub_prior (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    HasGaussianLaw (fun ω ↦ v ω - p₀) P :=
  h.hasLaw_v_sub_prior.hasGaussianLaw

/-- `u` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_u (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    HasGaussianLaw u P :=
  h.hasLaw_u.hasGaussianLaw

/-- `ε` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_eps (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    HasGaussianLaw ε P :=
  h.hasLaw_eps.hasGaussianLaw

/-- Independence of `ε` and `v` under `P`. -/
theorem indepFun_eps_v (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    IndepFun ε v P :=
  h.indepFun_eps_vu.comp measurable_id measurable_fst

/-- Independence of `ε` and `u` under `P`. -/
theorem indepFun_eps_u (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    IndepFun ε u P :=
  h.indepFun_eps_vu.comp measurable_id measurable_snd

/-- Independence of `v` and `(u, ε)` under `P`. -/
theorem indepFun_v_ue (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    IndepFun v (fun ω ↦ (u ω, ε ω)) P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hv_m : Measurable v := h.measurable_v
  have hu_m : Measurable u := h.measurable_u
  have hε_m : Measurable ε := h.measurable_eps
  have hue_m : Measurable (fun ω ↦ (u ω, ε ω)) := hu_m.prodMk hε_m
  have hvu_m : Measurable (fun ω ↦ (v ω, u ω)) := hv_m.prodMk hu_m
  refine (indepFun_iff_map_prod_eq_prod_map_map hv_m.aemeasurable hue_m.aemeasurable).2 ?_
  have heq : (fun ω ↦ (v ω, (u ω, ε ω))) =
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) ∘
        (fun ω ↦ ((v ω, u ω), ε ω)) := rfl
  have hvu_map : P.map (fun ω ↦ (v ω, u ω)) = (P.map v).prod (P.map u) :=
    h.indepFun_uv.symm.map_prod_eq_prod_map_map hv_m.aemeasurable hu_m.aemeasurable
  have hue_map : P.map (fun ω ↦ (u ω, ε ω)) = (P.map u).prod (P.map ε) :=
    h.indepFun_eps_u.symm.map_prod_eq_prod_map_map hu_m.aemeasurable hε_m.aemeasurable
  have hvue_map : P.map (fun ω ↦ ((v ω, u ω), ε ω)) =
      (P.map (fun ω ↦ (v ω, u ω))).prod (P.map ε) :=
    h.indepFun_eps_vu.symm.map_prod_eq_prod_map_map hvu_m.aemeasurable hε_m.aemeasurable
  rw [heq, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hvu_m.prodMk hε_m),
    hvue_map, hvu_map, hue_map, Measure.prodAssoc_prod]

/-- Independence of `(u, ε)` and `v` under `P`. -/
theorem indepFun_ue_v (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    IndepFun (fun ω ↦ (u ω, ε ω)) v P :=
  h.indepFun_v_ue.symm

/-- Joint Gaussianity of the centered primitive triple `((v - p₀, u), ε)` under `P`. -/
theorem hasGaussianLaw_triple (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    HasGaussianLaw (fun ω ↦ ((v ω - p₀, u ω), ε ω)) P := by
  have hvu : IndepFun (fun ω ↦ v ω - p₀) u P :=
    h.indepFun_uv.symm.comp (measurable_id.sub_const p₀) measurable_id
  have h12 : HasGaussianLaw (fun ω ↦ (v ω - p₀, u ω)) P :=
    hvu.hasGaussianLaw h.hasGaussianLaw_v_sub_prior h.hasGaussianLaw_u
  have hvu_e : IndepFun (fun ω ↦ (v ω - p₀, u ω)) ε P :=
    h.indepFun_eps_vu.symm.comp ((measurable_fst.sub_const p₀).prodMk measurable_snd) measurable_id
  exact hvu_e.hasGaussianLaw h12 h.hasGaussianLaw_eps

/-- Finite `L^p` membership of `v` for all `p : ℝ≥0`. -/
theorem memLp_v (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (p : ℝ≥0) :
    MemLp v p P :=
  h.hasGaussianLaw_v.memLp ENNReal.coe_ne_top

/-- Square-integrability of `v`. -/
theorem memLp_two_v (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    MemLp v 2 P :=
  h.hasGaussianLaw_v.memLp_two

/-- Finite `L^p` membership of `v - p₀` for all `p : ℝ≥0`. -/
theorem memLp_v_sub_prior (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (p : ℝ≥0) :
    MemLp (fun ω ↦ v ω - p₀) p P :=
  h.hasGaussianLaw_v_sub_prior.memLp ENNReal.coe_ne_top

/-- Square-integrability of `v - p₀`. -/
theorem memLp_two_v_sub_prior (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    MemLp (fun ω ↦ v ω - p₀) 2 P :=
  h.hasGaussianLaw_v_sub_prior.memLp_two

/-- Finite `L^p` membership of `u` for all `p : ℝ≥0`. -/
theorem memLp_u (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (p : ℝ≥0) :
    MemLp u p P :=
  h.hasGaussianLaw_u.memLp ENNReal.coe_ne_top

/-- Square-integrability of `u`. -/
theorem memLp_two_u (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    MemLp u 2 P :=
  h.hasGaussianLaw_u.memLp_two

/-- Finite `L^p` membership of `ε` for all `p : ℝ≥0`. -/
theorem memLp_eps (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (p : ℝ≥0) :
    MemLp ε p P :=
  h.hasGaussianLaw_eps.memLp ENNReal.coe_ne_top

/-- Square-integrability of `ε`. -/
theorem memLp_two_eps (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    MemLp ε 2 P :=
  h.hasGaussianLaw_eps.memLp_two

/-- Integrability of `v`. -/
theorem integrable_v (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    Integrable v P :=
  h.hasGaussianLaw_v.integrable

/-- Integrability of `v - p₀`. -/
theorem integrable_v_sub_prior (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    Integrable (fun ω ↦ v ω - p₀) P :=
  h.hasGaussianLaw_v_sub_prior.integrable

/-- Integrability of `u`. -/
theorem integrable_u (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    Integrable u P :=
  h.hasGaussianLaw_u.integrable

/-- Integrability of `ε`. -/
theorem integrable_eps (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    Integrable ε P :=
  h.hasGaussianLaw_eps.integrable

/-- Mean `E[v] = p₀`. -/
theorem integral_v (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, v ω ∂P = p₀ := by
  rw [h.hasLaw_v.integral_eq, integral_id_gaussianReal]

/-- Centered mean `E[v - p₀] = 0`. -/
theorem integral_v_sub_prior (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, (v ω - p₀) ∂P = 0 := by
  rw [h.hasLaw_v_sub_prior.integral_eq, integral_id_gaussianReal]

/-- Mean `E[u] = 0`. -/
theorem integral_u (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, u ω ∂P = 0 := by
  rw [h.hasLaw_u.integral_eq, integral_id_gaussianReal]

/-- Mean `E[ε] = 0`. -/
theorem integral_eps (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, ε ω ∂P = 0 := by
  rw [h.hasLaw_eps.integral_eq, integral_id_gaussianReal]

/-- Variance moment `E[(v - p₀)²] = σv²`. -/
theorem integral_sq_v_sub_prior (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, (v ω - p₀) ^ 2 ∂P = σv ^ 2 := by
  have hcomp : (fun ω ↦ (v ω - p₀) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (fun ω ↦ v ω - p₀) := rfl
  rw [hcomp, h.hasLaw_v_sub_prior.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal]
  simp

/-- Second moment `E[u²] = σu²`. -/
theorem integral_sq_u (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, u ω ^ 2 ∂P = σu ^ 2 := by
  have hcomp : (fun ω ↦ u ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ u := rfl
  rw [hcomp, h.hasLaw_u.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal]
  simp

/-- Second moment `E[ε²] = σε²`. -/
theorem integral_sq_eps (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, ε ω ^ 2 ∂P = σε ^ 2 := by
  have hcomp : (fun ω ↦ ε ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ ε := rfl
  rw [hcomp, h.hasLaw_eps.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal]
  simp

/-- Zero cross-moment `E[(v - p₀) * u] = 0`. -/
theorem integral_v_sub_prior_mul_u (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, (v ω - p₀) * u ω ∂P = 0 := by
  have hind : IndepFun (fun ω ↦ v ω - p₀) u P :=
    h.indepFun_uv.symm.comp (measurable_id.sub_const p₀) measurable_id
  rw [hind.integral_fun_mul_eq_mul_integral
    (h.measurable_v.sub_const p₀).aestronglyMeasurable h.measurable_u.aestronglyMeasurable,
    h.integral_v_sub_prior, h.integral_u, mul_zero]

/-- Zero cross-moment `E[(v - p₀) * ε] = 0`. -/
theorem integral_v_sub_prior_mul_eps (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, (v ω - p₀) * ε ω ∂P = 0 := by
  have hind : IndepFun (fun ω ↦ v ω - p₀) ε P :=
    h.indepFun_eps_v.symm.comp (measurable_id.sub_const p₀) measurable_id
  rw [hind.integral_fun_mul_eq_mul_integral
    (h.measurable_v.sub_const p₀).aestronglyMeasurable h.measurable_eps.aestronglyMeasurable,
    h.integral_v_sub_prior, h.integral_eps, mul_zero]

/-- Zero cross-moment `E[u * ε] = 0`. -/
theorem integral_u_mul_eps (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, u ω * ε ω ∂P = 0 := by
  rw [h.indepFun_eps_u.symm.integral_fun_mul_eq_mul_integral
    h.measurable_u.aestronglyMeasurable h.measurable_eps.aestronglyMeasurable,
    h.integral_u, h.integral_eps, mul_zero]

end IsNoisyKylePrimitives

/-! ### 3. Canonical Product-Space Witness -/

/-- Canonical product probability measure on `ℝ × ℝ × ℝ` supporting `(v, (u, ε))` with laws
`N(p₀, σv²)`, `N(0, σu²)`, and `N(0, σε²)`. -/
def canonicalKyleMeasure (p₀ σv σu σε : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))).prod
    ((gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))).prod
      (gaussianReal 0 (NNReal.mk (σε ^ 2) (sq_nonneg σε))))

/-- Definitional unfolding of `canonicalKyleMeasure`. -/
theorem canonicalKyleMeasure_def (p₀ σv σu σε : ℝ) :
    canonicalKyleMeasure p₀ σv σu σε =
      (gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))).prod
        ((gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))).prod
          (gaussianReal 0 (NNReal.mk (σε ^ 2) (sq_nonneg σε)))) :=
  rfl

/-- The coordinate projections on `(ℝ × ℝ × ℝ, canonicalKyleMeasure p₀ σv σu σε)` satisfy
`IsNoisyKylePrimitives` for every valid parameter tuple. -/
theorem canonicalKylePrimitives (p₀ : ℝ) {σv σu σε : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hσε : 0 ≤ σε) :
    IsNoisyKylePrimitives (canonicalKyleMeasure p₀ σv σu σε)
      (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) p₀ σv σu σε := by
  rw [canonicalKyleMeasure_def]
  set μv := gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))
  set μu := gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))
  set με := gaussianReal 0 (NNReal.mk (σε ^ 2) (sq_nonneg σε))
  have hlaw_v : HasLaw (fun ω : ℝ × ℝ × ℝ ↦ ω.1) μv (μv.prod (μu.prod με)) :=
    (measurePreserving_fst (μ := μv) (ν := μu.prod με)).hasLaw
  have hlaw_u : HasLaw (fun ω : ℝ × ℝ × ℝ ↦ ω.2.1) μu (μv.prod (μu.prod με)) :=
    ((measurePreserving_fst (μ := μu) (ν := με)).comp
      (measurePreserving_snd (μ := μv) (ν := μu.prod με))).hasLaw
  have hlaw_ε : HasLaw (fun ω : ℝ × ℝ × ℝ ↦ ω.2.2) με (μv.prod (μu.prod με)) :=
    ((measurePreserving_snd (μ := μu) (ν := με)).comp
      (measurePreserving_snd (μ := μv) (ν := μu.prod με))).hasLaw
  have hvu_ind : IndepFun (fun ω : ℝ × ℝ × ℝ ↦ ω.2.1) (fun ω ↦ ω.1) (μv.prod (μu.prod με)) :=
    (indepFun_prod (μ := μv) (ν := μu.prod με) measurable_id measurable_fst).symm
  have he_vu_ind : IndepFun (fun ω : ℝ × ℝ × ℝ ↦ ω.2.2) (fun ω ↦ (ω.1, ω.2.1))
      (μv.prod (μu.prod με)) := by
    refine IndepFun.symm ?_
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.prodMk measurable_snd.fst).aemeasurable
      measurable_snd.snd.aemeasurable).2 ?_
    have hlhs : (μv.prod (μu.prod με)).map (fun ω : ℝ × ℝ × ℝ ↦ ((ω.1, ω.2.1), ω.2.2)) =
        (μv.prod μu).prod με := by
      have hassoc : (μv.prod (μu.prod με)) =
          ((μv.prod μu).prod με).map (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) :=
        (Measure.prodAssoc_prod (μ := μv) (ν := μu) (τ := με)).symm
      rw [hassoc, Measure.map_map (by fun_prop) (by fun_prop)]
      have hid : ((fun ω : ℝ × ℝ × ℝ ↦ ((ω.1, ω.2.1), ω.2.2)) ∘
          (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)) = id := by
        ext ⟨⟨a, b⟩, c⟩ <;> rfl
      rw [hid, Measure.map_id]
    have hrhs1 : (μv.prod (μu.prod με)).map (fun ω : ℝ × ℝ × ℝ ↦ (ω.1, ω.2.1)) = μv.prod μu := by
      have hpm : (fun ω : ℝ × ℝ × ℝ ↦ (ω.1, ω.2.1)) = Prod.map id Prod.fst := rfl
      rw [hpm, ← Measure.map_prod_map μv (μu.prod με) measurable_id measurable_fst,
        Measure.map_id, (measurePreserving_fst (μ := μu) (ν := με)).map_eq]
    rw [hlhs, hrhs1, hlaw_ε.map_eq]
  exact ⟨hσv, hσu, hσε, measurable_fst, measurable_fst.comp measurable_snd,
    measurable_snd.comp measurable_snd, hlaw_v, hlaw_u, hlaw_ε, hvu_ind, he_vu_ind⟩

/-! ### 4. Market Observables and Payoff Decomposition -/

section Observables

variable {Ω : Type*}

/-- Linear informed-trader order strategy `x(v) = β (v - p₀)`. -/
def linearStrategy (v : Ω → ℝ) (p₀ β : ℝ) (ω : Ω) : ℝ := β * (v ω - p₀)

/-- Definitional unfolding of `linearStrategy`. -/
theorem linearStrategy_def (v : Ω → ℝ) (p₀ β : ℝ) :
    linearStrategy v p₀ β = fun ω ↦ β * (v ω - p₀) := rfl

/-- Pointwise evaluation of `linearStrategy`. -/
@[simp, grind =]
theorem linearStrategy_apply (v : Ω → ℝ) (p₀ β : ℝ) (ω : Ω) :
    linearStrategy v p₀ β ω = β * (v ω - p₀) := rfl

/-- Total executed order flow `y = x + u`. -/
def totalOrderFlow (x u : Ω → ℝ) (ω : Ω) : ℝ := x ω + u ω

/-- Definitional unfolding of `totalOrderFlow`. -/
theorem totalOrderFlow_def (x u : Ω → ℝ) :
    totalOrderFlow x u = fun ω ↦ x ω + u ω := rfl

/-- Pointwise evaluation of `totalOrderFlow`. -/
@[simp, grind =]
theorem totalOrderFlow_apply (x u : Ω → ℝ) (ω : Ω) :
    totalOrderFlow x u ω = x ω + u ω := rfl

/-- Privacy-perturbed order-flow signal `ỹ = x + u + ε`. -/
def noisySignal (x u ε : Ω → ℝ) (ω : Ω) : ℝ := x ω + u ω + ε ω

/-- Definitional unfolding of `noisySignal`. -/
theorem noisySignal_def (x u ε : Ω → ℝ) :
    noisySignal x u ε = fun ω ↦ x ω + u ω + ε ω := rfl

/-- Pointwise evaluation of `noisySignal`. -/
@[simp, grind =]
theorem noisySignal_apply (x u ε : Ω → ℝ) (ω : Ω) :
    noisySignal x u ε ω = x ω + u ω + ε ω := rfl

/-- Linear market-maker pricing rule `p(ỹ) = p₀ + λ ỹ`. -/
def linearPrice (p₀ lam : ℝ) (yTilde : Ω → ℝ) (ω : Ω) : ℝ := p₀ + lam * yTilde ω

/-- Definitional unfolding of `linearPrice`. -/
theorem linearPrice_def (p₀ lam : ℝ) (yTilde : Ω → ℝ) :
    linearPrice p₀ lam yTilde = fun ω ↦ p₀ + lam * yTilde ω := rfl

/-- Pointwise evaluation of `linearPrice`. -/
@[simp, grind =]
theorem linearPrice_apply (p₀ lam : ℝ) (yTilde : Ω → ℝ) (ω : Ω) :
    linearPrice p₀ lam yTilde ω = p₀ + lam * yTilde ω := rfl

/-- Informed trader's realized profit `(v - p) x`. -/
def informedPayoff (v p x : Ω → ℝ) (ω : Ω) : ℝ := (v ω - p ω) * x ω

/-- Definitional unfolding of `informedPayoff`. -/
theorem informedPayoff_def (v p x : Ω → ℝ) :
    informedPayoff v p x = fun ω ↦ (v ω - p ω) * x ω := rfl

/-- Pointwise evaluation of `informedPayoff`. -/
@[simp, grind =]
theorem informedPayoff_apply (v p x : Ω → ℝ) (ω : Ω) :
    informedPayoff v p x ω = (v ω - p ω) * x ω := rfl

/-- Noise traders' aggregate realized P&L `(v - p) u`. -/
def noisePayoff (v p u : Ω → ℝ) (ω : Ω) : ℝ := (v ω - p ω) * u ω

/-- Definitional unfolding of `noisePayoff`. -/
theorem noisePayoff_def (v p u : Ω → ℝ) :
    noisePayoff v p u = fun ω ↦ (v ω - p ω) * u ω := rfl

/-- Pointwise evaluation of `noisePayoff`. -/
@[simp, grind =]
theorem noisePayoff_apply (v p u : Ω → ℝ) (ω : Ω) :
    noisePayoff v p u ω = (v ω - p ω) * u ω := rfl

/-- Market maker / protocol realized profit `(p - v) (x + u)` against true executed flow. -/
def mmPayoff (v p x u : Ω → ℝ) (ω : Ω) : ℝ := (p ω - v ω) * (x ω + u ω)

/-- Definitional unfolding of `mmPayoff`. -/
theorem mmPayoff_def (v p x u : Ω → ℝ) :
    mmPayoff v p x u = fun ω ↦ (p ω - v ω) * (x ω + u ω) := rfl

/-- Pointwise evaluation of `mmPayoff`. -/
@[simp, grind =]
theorem mmPayoff_apply (v p x u : Ω → ℝ) (ω : Ω) :
    mmPayoff v p x u ω = (p ω - v ω) * (x ω + u ω) := rfl

/-- Pointwise zero-sum payoff decomposition across informed trader, noise traders, and market
maker. -/
theorem informedPayoff_add_noisePayoff_add_mmPayoff (v p x u : Ω → ℝ) (ω : Ω) :
    informedPayoff v p x ω + noisePayoff v p u ω + mmPayoff v p x u ω = 0 := by
  simp only [informedPayoff_apply, noisePayoff_apply, mmPayoff_apply]
  ring

section Regularity

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Measurability of `linearStrategy`. -/
theorem measurable_linearStrategy {v : Ω → ℝ} (hv : Measurable v) (p₀ β : ℝ) :
    Measurable (linearStrategy v p₀ β) :=
  measurable_const.mul (hv.sub_const p₀)

/-- Measurability of `totalOrderFlow`. -/
theorem measurable_totalOrderFlow {x u : Ω → ℝ} (hx : Measurable x) (hu : Measurable u) :
    Measurable (totalOrderFlow x u) :=
  hx.add hu

/-- Measurability of `noisySignal`. -/
theorem measurable_noisySignal {x u ε : Ω → ℝ} (hx : Measurable x) (hu : Measurable u)
    (hε : Measurable ε) : Measurable (noisySignal x u ε) :=
  (hx.add hu).add hε

/-- Measurability of `linearPrice`. -/
theorem measurable_linearPrice (p₀ lam : ℝ) {yTilde : Ω → ℝ} (hy : Measurable yTilde) :
    Measurable (linearPrice p₀ lam yTilde) :=
  measurable_const.add (measurable_const.mul hy)

/-- Measurability of `informedPayoff`. -/
theorem measurable_informedPayoff {v p x : Ω → ℝ} (hv : Measurable v) (hp : Measurable p)
    (hx : Measurable x) : Measurable (informedPayoff v p x) :=
  (hv.sub hp).mul hx

/-- Measurability of `noisePayoff`. -/
theorem measurable_noisePayoff {v p u : Ω → ℝ} (hv : Measurable v) (hp : Measurable p)
    (hu : Measurable u) : Measurable (noisePayoff v p u) :=
  (hv.sub hp).mul hu

/-- Measurability of `mmPayoff`. -/
theorem measurable_mmPayoff {v p x u : Ω → ℝ} (hv : Measurable v) (hp : Measurable p)
    (hx : Measurable x) (hu : Measurable u) : Measurable (mmPayoff v p x u) :=
  (hp.sub hv).mul (hx.add hu)

/-- `L^q` membership of `linearStrategy`. -/
theorem memLp_linearStrategy [IsFiniteMeasure P] {v : Ω → ℝ} {q : ℝ≥0∞}
    (hv : MemLp v q P) (p₀ β : ℝ) : MemLp (linearStrategy v p₀ β) q P :=
  (hv.sub (memLp_const p₀)).const_mul β

/-- `L²` membership of `linearStrategy`. -/
theorem memLp_two_linearStrategy [IsFiniteMeasure P] {v : Ω → ℝ}
    (hv : MemLp v 2 P) (p₀ β : ℝ) : MemLp (linearStrategy v p₀ β) 2 P :=
  memLp_linearStrategy hv p₀ β

/-- `L^q` membership of `totalOrderFlow`. -/
theorem memLp_totalOrderFlow {x u : Ω → ℝ} {q : ℝ≥0∞} (hx : MemLp x q P) (hu : MemLp u q P) :
    MemLp (totalOrderFlow x u) q P :=
  hx.add hu

/-- `L²` membership of `totalOrderFlow`. -/
theorem memLp_two_totalOrderFlow {x u : Ω → ℝ} (hx : MemLp x 2 P) (hu : MemLp u 2 P) :
    MemLp (totalOrderFlow x u) 2 P :=
  memLp_totalOrderFlow hx hu

/-- `L^q` membership of `noisySignal`. -/
theorem memLp_noisySignal {x u ε : Ω → ℝ} {q : ℝ≥0∞} (hx : MemLp x q P) (hu : MemLp u q P)
    (hε : MemLp ε q P) : MemLp (noisySignal x u ε) q P :=
  (hx.add hu).add hε

/-- `L²` membership of `noisySignal`. -/
theorem memLp_two_noisySignal {x u ε : Ω → ℝ} (hx : MemLp x 2 P) (hu : MemLp u 2 P)
    (hε : MemLp ε 2 P) : MemLp (noisySignal x u ε) 2 P :=
  memLp_noisySignal hx hu hε

/-- `L^q` membership of `linearPrice`. -/
theorem memLp_linearPrice [IsFiniteMeasure P] (p₀ lam : ℝ) {yTilde : Ω → ℝ} {q : ℝ≥0∞}
    (hy : MemLp yTilde q P) : MemLp (linearPrice p₀ lam yTilde) q P :=
  (memLp_const p₀).add (hy.const_mul lam)

/-- `L²` membership of `linearPrice`. -/
theorem memLp_two_linearPrice [IsFiniteMeasure P] (p₀ lam : ℝ) {yTilde : Ω → ℝ}
    (hy : MemLp yTilde 2 P) : MemLp (linearPrice p₀ lam yTilde) 2 P :=
  memLp_linearPrice p₀ lam hy

/-- Integrability of `informedPayoff` when `v`, `p`, and `x` lie in `L²(P)`. -/
theorem integrable_informedPayoff {v p x : Ω → ℝ} (hv : MemLp v 2 P) (hp : MemLp p 2 P)
    (hx : MemLp x 2 P) : Integrable (informedPayoff v p x) P :=
  (hv.sub hp).integrable_mul hx

/-- Integrability of `noisePayoff` when `v`, `p`, and `u` lie in `L²(P)`. -/
theorem integrable_noisePayoff {v p u : Ω → ℝ} (hv : MemLp v 2 P) (hp : MemLp p 2 P)
    (hu : MemLp u 2 P) : Integrable (noisePayoff v p u) P :=
  (hv.sub hp).integrable_mul hu

/-- Integrability of `mmPayoff` when `v`, `p`, `x`, and `u` lie in `L²(P)`. -/
theorem integrable_mmPayoff {v p x u : Ω → ℝ} (hv : MemLp v 2 P) (hp : MemLp p 2 P)
    (hx : MemLp x 2 P) (hu : MemLp u 2 P) : Integrable (mmPayoff v p x u) P :=
  (hp.sub hv).integrable_mul (hx.add hu)

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    norm_num

/-- `L²` membership of `informedPayoff` when `v`, `p`, and `x` lie in `L⁴(P)`. -/
theorem memLp_two_informedPayoff {v p x : Ω → ℝ} (hv : MemLp v 4 P) (hp : MemLp p 4 P)
    (hx : MemLp x 4 P) : MemLp (informedPayoff v p x) 2 P :=
  (hv.sub hp).fun_mul hx (hpqr := holderTriple_four_four_two)

/-- `L²` membership of `noisePayoff` when `v`, `p`, and `u` lie in `L⁴(P)`. -/
theorem memLp_two_noisePayoff {v p u : Ω → ℝ} (hv : MemLp v 4 P) (hp : MemLp p 4 P)
    (hu : MemLp u 4 P) : MemLp (noisePayoff v p u) 2 P :=
  (hv.sub hp).fun_mul hu (hpqr := holderTriple_four_four_two)

/-- `L²` membership of `mmPayoff` when `v`, `p`, `x`, and `u` lie in `L⁴(P)`. -/
theorem memLp_two_mmPayoff {v p x u : Ω → ℝ} (hv : MemLp v 4 P) (hp : MemLp p 4 P)
    (hx : MemLp x 4 P) (hu : MemLp u 4 P) : MemLp (mmPayoff v p x u) 2 P :=
  (hp.sub hv).fun_mul (hx.add hu) (hpqr := holderTriple_four_four_two)

end Regularity

end Observables

/-! ### 5. Gaussian Conditioning and Informed Best-Response Objective -/

section Conditioning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}

/-- Under linear strategy `x = β (v - p₀)`, the noisy signal `ỹ = x + u + ε` has centered
Gaussian law `N(0, β² σv² + σu² + σε²)`. -/
theorem hasLaw_noisySignal (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (β : ℝ) :
    HasLaw (noisySignal (linearStrategy v p₀ β) u ε)
      (gaussianReal 0 (NNReal.mk (β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2) (by positivity))) P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hx_law : HasLaw (linearStrategy v p₀ β)
      (gaussianReal 0 (NNReal.mk (β ^ 2) (sq_nonneg β) *
        NNReal.mk (σv ^ 2) (sq_nonneg σv))) P := by
    rw [linearStrategy_def]
    simpa only [mul_zero] using gaussianReal_const_mul h.hasLaw_v_sub_prior β
  have hxu_ind : IndepFun (linearStrategy v p₀ β) u P :=
    h.indepFun_uv.symm.comp (measurable_const.mul (measurable_id.sub_const p₀)) measurable_id
  have hxy_law : HasLaw (totalOrderFlow (linearStrategy v p₀ β) u)
      ((gaussianReal 0 (NNReal.mk (β ^ 2) (sq_nonneg β) * NNReal.mk (σv ^ 2) (sq_nonneg σv))) ∗
        (gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu)))) P :=
    hxu_ind.hasLaw_fun_add hx_law h.hasLaw_u
  have hxy_eps_ind : IndepFun (totalOrderFlow (linearStrategy v p₀ β) u) ε P :=
    h.indepFun_eps_vu.symm.comp
      ((measurable_const.mul (measurable_fst.sub_const p₀)).add measurable_snd) measurable_id
  have hy_law : HasLaw (noisySignal (linearStrategy v p₀ β) u ε)
      (((gaussianReal 0 (NNReal.mk (β ^ 2) (sq_nonneg β) *
          NNReal.mk (σv ^ 2) (sq_nonneg σv))) ∗
        (gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu)))) ∗
        (gaussianReal 0 (NNReal.mk (σε ^ 2) (sq_nonneg σε)))) P :=
    hxy_eps_ind.hasLaw_fun_add hxy_law h.hasLaw_eps
  rw [gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal, zero_add, zero_add] at hy_law
  convert hy_law using 2
  ext
  push_cast
  ring

/-- Gaussian projection formula for `E[v | ỹ]` under linear strategy `x = β (v - p₀)`. -/
theorem condExp_noisySignal_eq_projection (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    (β : ℝ) :
    P[v | MeasurableSpace.comap (noisySignal (linearStrategy v p₀ β) u ε) inferInstance] =ᵐ[P]
      fun ω ↦ p₀ + (β * σv ^ 2 / (β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2)) *
        noisySignal (linearStrategy v p₀ β) u ε ω := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  set yTilde := noisySignal (linearStrategy v p₀ β) u ε
  set d := β ^ 2 * σv ^ 2 + σu ^ 2 + σε ^ 2
  have hd_pos : 0 < d := by
    have hσu : 0 < σu ^ 2 := sq_pos_of_pos h.sigmaU_pos
    have h1 : 0 ≤ β ^ 2 * σv ^ 2 := by positivity
    have h2 : 0 ≤ σε ^ 2 := by positivity
    linarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  set c := β * σv ^ 2 / d
  set R : Ω → ℝ := fun ω ↦ (v ω - p₀) - c * yTilde ω
  let π₁ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let π₂ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let π₃ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let Ly : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := β • π₁ + π₂ + π₃
  let LR : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := π₁ - c • Ly
  let L : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) := LR.prod Ly
  have hL : (fun ω ↦ L ((v ω - p₀, u ω), ε ω)) = fun ω ↦ (R ω, yTilde ω) := by
    ext ω
    · simp [L, LR, Ly, π₁, π₂, π₃, R, yTilde, smul_eq_mul]
      ring
    · simp [L, LR, Ly, π₁, π₂, π₃, yTilde, smul_eq_mul]
  have hRY : HasGaussianLaw (fun ω ↦ (R ω, yTilde ω)) P := by
    rw [← hL]
    exact h.hasGaussianLaw_triple.map_fun L
  have hy_law : HasLaw yTilde (gaussianReal 0 (NNReal.mk d hd_pos.le)) P :=
    hasLaw_noisySignal h β
  have hy_mean : ∫ ω, yTilde ω ∂P = 0 := by
    rw [hy_law.integral_eq, integral_id_gaussianReal]
  have hy_sq : ∫ ω, yTilde ω ^ 2 ∂P = d := by
    have hcomp : (fun ω ↦ yTilde ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ yTilde := rfl
    rw [hcomp, hy_law.integral_comp (by fun_prop),
      TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have hvy_int : Integrable (fun ω ↦ (v ω - p₀) * yTilde ω) P :=
    h.memLp_two_v_sub_prior.integrable_mul hRY.snd.memLp_two
  have hy2_int : Integrable (fun ω ↦ c * yTilde ω ^ 2) P :=
    hRY.snd.memLp_two.integrable_sq.const_mul c
  have hvy : ∫ ω, (v ω - p₀) * yTilde ω ∂P = β * σv ^ 2 := by
    have hexp : (fun ω ↦ (v ω - p₀) * yTilde ω) =
        fun ω ↦ (β * (v ω - p₀) ^ 2 + (v ω - p₀) * u ω) + (v ω - p₀) * ε ω := by
      ext ω
      simp only [yTilde, noisySignal_apply, linearStrategy_apply]
      ring
    have hi1 : Integrable (fun ω ↦ β * (v ω - p₀) ^ 2) P :=
      h.memLp_two_v_sub_prior.integrable_sq.const_mul β
    have hi2 : Integrable (fun ω ↦ (v ω - p₀) * u ω) P :=
      h.memLp_two_v_sub_prior.integrable_mul h.memLp_two_u
    have hi12 : Integrable (fun ω ↦ β * (v ω - p₀) ^ 2 + (v ω - p₀) * u ω) P :=
      hi1.add hi2
    have hi3 : Integrable (fun ω ↦ (v ω - p₀) * ε ω) P :=
      h.memLp_two_v_sub_prior.integrable_mul h.memLp_two_eps
    rw [hexp, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      h.integral_sq_v_sub_prior, h.integral_v_sub_prior_mul_u, h.integral_v_sub_prior_mul_eps]
    ring
  have hcov : cov[R, yTilde; P] = 0 := by
    rw [covariance_eq_sub hRY.fst.memLp_two hRY.snd.memLp_two, hy_mean, mul_zero, sub_zero]
    have hmul : (R * yTilde) = fun ω ↦ (v ω - p₀) * yTilde ω - c * yTilde ω ^ 2 := by
      ext ω
      simp only [Pi.mul_apply, R]
      ring
    rw [show P[R * yTilde] = ∫ ω, (R * yTilde) ω ∂P from rfl, hmul, integral_sub hvy_int hy2_int,
      integral_const_mul, hvy, hy_sq]
    dsimp only [c]
    field_simp [hd_ne]
    ring
  have hR_ind : IndepFun R yTilde P := hRY.indepFun_of_covariance_eq_zero hcov
  have hR_mean : ∫ ω, R ω ∂P = 0 := by
    rw [integral_sub h.integrable_v_sub_prior (hRY.snd.integrable.const_mul c),
      integral_const_mul, h.integral_v_sub_prior, hy_mean, mul_zero, sub_zero]
  have hy_meas : Measurable yTilde :=
    measurable_noisySignal (measurable_linearStrategy h.measurable_v p₀ β)
      h.measurable_u h.measurable_eps
  have hR_meas : Measurable R :=
    (h.measurable_v.sub_const p₀).sub (measurable_const.mul hy_meas)
  have hm_le : MeasurableSpace.comap yTilde inferInstance ≤ ‹MeasurableSpace Ω› := hy_meas.comap_le
  have hmR_le : MeasurableSpace.comap R inferInstance ≤ ‹MeasurableSpace Ω› := hR_meas.comap_le
  have hR_sm : StronglyMeasurable[MeasurableSpace.comap R inferInstance] R :=
    (@Measurable.of_comap_le _ _
      (MeasurableSpace.comap R inferInstance) _ R le_rfl).stronglyMeasurable
  have hce_R : P[R | MeasurableSpace.comap yTilde inferInstance] =ᵐ[P] 0 := by
    have hce := MeasureTheory.condExp_indep_eq hmR_le hm_le hR_sm
      ((IndepFun_iff_Indep R yTilde P).mp hR_ind)
    filter_upwards [hce] with ω hω
    simpa [hR_mean] using hω
  have hproj_sm : StronglyMeasurable[MeasurableSpace.comap yTilde inferInstance]
      (fun ω ↦ p₀ + c * yTilde ω) :=
    (measurable_const.add (measurable_const.mul
      (Measurable.of_comap_le le_rfl))).stronglyMeasurable
  have hproj_int : Integrable (fun ω ↦ p₀ + c * yTilde ω) P :=
    (integrable_const p₀).add (hRY.snd.integrable.const_mul c)
  have hce_proj : P[fun ω ↦ p₀ + c * yTilde ω | MeasurableSpace.comap yTilde inferInstance] =
      fun ω ↦ p₀ + c * yTilde ω :=
    condExp_of_stronglyMeasurable hm_le hproj_sm hproj_int
  have hv_eq : v = (fun ω ↦ p₀ + c * yTilde ω) + R := by
    ext ω
    simp only [Pi.add_apply, R]
    ring
  rw [hv_eq]
  filter_upwards [condExp_add hproj_int hRY.fst.integrable
    (MeasurableSpace.comap yTilde inferInstance), hce_R] with ω hadd hR0
  rw [hadd, Pi.add_apply, hce_proj, hR0, Pi.zero_apply, add_zero]

/-- Conditional expected payoff of an informed trader using a `σ(v)`-measurable `L²` strategy
`x` against a linear price rule `p(ỹ) = p₀ + λ ỹ`. -/
theorem condExp_informedPayoff_given_value (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    (lam : ℝ) {x : Ω → ℝ}
    (hx_m : StronglyMeasurable[MeasurableSpace.comap v inferInstance] x) (hx_lp : MemLp x 2 P) :
    P[informedPayoff v (linearPrice p₀ lam (noisySignal x u ε)) x |
        MeasurableSpace.comap v inferInstance] =ᵐ[P]
      fun ω ↦ (v ω - p₀) * x ω - lam * x ω ^ 2 := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hm_le : MeasurableSpace.comap v inferInstance ≤ ‹MeasurableSpace Ω› :=
    h.measurable_v.comap_le
  let f₁ : Ω → ℝ := fun ω ↦ (v ω - p₀) * x ω - lam * x ω ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ -lam * x ω * (u ω + ε ω)
  have hv_m : Measurable[MeasurableSpace.comap v inferInstance] v :=
    Measurable.of_comap_le le_rfl
  have hx_m' : Measurable[MeasurableSpace.comap v inferInstance] x := hx_m.measurable
  have hf₁_sm : StronglyMeasurable[MeasurableSpace.comap v inferInstance] f₁ :=
    (((hv_m.sub_const p₀).mul hx_m').sub
      (measurable_const.mul (hx_m'.pow_const 2))).stronglyMeasurable
  have hf₁_int : Integrable f₁ P :=
    (h.memLp_two_v_sub_prior.integrable_mul hx_lp).sub (hx_lp.integrable_sq.const_mul lam)
  have hY_m : Measurable (fun ω ↦ u ω + ε ω) := h.measurable_u.add h.measurable_eps
  have hY_ind : Indep (MeasurableSpace.comap (fun ω ↦ u ω + ε ω) inferInstance)
      (MeasurableSpace.comap v inferInstance) P :=
    (IndepFun_iff_Indep _ _ P).mp
      (h.indepFun_ue_v.comp (measurable_fst.add measurable_snd) measurable_id)
  have hf₂_int : Integrable f₂ P := by
    have h1 : MemLp (fun ω ↦ -lam * x ω) 2 P := hx_lp.const_mul (-lam)
    have h2 : MemLp (fun ω ↦ u ω + ε ω) 2 P := h.memLp_two_u.add h.memLp_two_eps
    exact h1.integrable_mul h2
  have hY_mean : ∫ y, y ∂(P.map (fun ω ↦ u ω + ε ω)) = 0 := by
    rw [show (fun y : ℝ ↦ y) = id from rfl,
      integral_map hY_m.aemeasurable aestronglyMeasurable_id]
    simp_rw [id_eq]
    rw [integral_add h.integrable_u h.integrable_eps, h.integral_u, h.integral_eps, add_zero]
  have hce_f₂ : P[f₂ | MeasurableSpace.comap v inferInstance] =ᵐ[P] 0 := by
    have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm_le hx_m' hY_m
      hY_ind (f := fun q : ℝ × ℝ ↦ -lam * q.1 * q.2)
      ((continuous_const.mul continuous_fst).mul continuous_snd).stronglyMeasurable hf₂_int
    filter_upwards [hce] with ω hω
    dsimp only [Pi.zero_apply]
    change P[fun ω ↦ -lam * x ω * (u ω + ε ω) | MeasurableSpace.comap v inferInstance] ω = 0
    rw [hω, integral_const_mul (-lam * x ω) (fun y : ℝ ↦ y), hY_mean, mul_zero]
  have hsplit : informedPayoff v (linearPrice p₀ lam (noisySignal x u ε)) x = f₁ + f₂ := by
    ext ω
    simp only [informedPayoff_apply, linearPrice_apply, noisySignal_apply, Pi.add_apply, f₁, f₂]
    ring
  rw [hsplit]
  filter_upwards [condExp_add hf₁_int hf₂_int (MeasurableSpace.comap v inferInstance),
    hce_f₂] with ω hadd hf₂0
  rw [hadd, Pi.add_apply, condExp_of_stronglyMeasurable hm_le hf₁_sm hf₁_int, hf₂0, Pi.zero_apply,
    add_zero]

end Conditioning

end Papers.arxiv_2605_15746
