module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor,
   "Kolmogorov-Type Maximal Inequalities for Independent and Dependent Negative Binomial Random
   Variables: Sharp Bounds, Sub-Exponential Refinements, and Applications to Overdispersed Count
   Data", arXiv:2602.18184 (v2), https://arxiv.org/abs/2602.18184. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2602_18184.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Moments, Correlations, and Kolmogorov Bound for Poisson-Gamma Mixtures

This module formalizes the marginal negative-binomial moments, pairwise covariances and
correlations, the hierarchical partial-sum decomposition, and the basic Kolmogorov-type maximal
inequality for the dependent Poisson-Gamma mixture model of Doumas and Spektor
(`arXiv:2602.18184v2`).

## Main declarations

* `hasLaw_lam_of_hasPoissonGammaLaw`, `ae_pos_lam_of_hasPoissonGammaLaw`,
  `memLp_lam_of_hasPoissonGammaLaw`, `integral_lam_of_hasPoissonGammaLaw`,
  `variance_lam_of_hasPoissonGammaLaw`: law, positivity, `L²` integrability, mean, and variance of
  the Gamma mixing variable `Λ`.
* `hasLaw_coord_of_hasPoissonGammaLaw`, `memLp_coord_of_hasPoissonGammaLaw`,
  `integral_coord_of_hasPoissonGammaLaw`, `variance_coord_of_hasPoissonGammaLaw`,
  `integral_mul_coord_of_hasPoissonGammaLaw`, `covariance_coord_of_hasPoissonGammaLaw`,
  `correlation_coord_of_hasPoissonGammaLaw`: marginal NB2 laws, moments, covariances, and
  correlations of the coordinates `X_i`.
* `poissonGamma_decomp`, `centeredPartialSum_poissonGamma_decomp`: hierarchical decomposition of
  centered partial sums into conditional Poisson fluctuations and shared mixing deviations.
* `prefixWeightSum`, `totalWeightSum`, `maxPrefixWeightSum`: partial and total mixing weights.
* `kolmogorov_poissonProdKernel_real`, `kolmogorov_poisson_gamma_dep`: conditional product-Poisson
  Kolmogorov maximal bound and the unconditional Poisson-Gamma Kolmogorov maximal inequality.

## Source correspondence

* `paper_corrected_final_version.tex` Section 4.1 (L382–454):
  - Marginal NB2 formulas, expectation, variance, correlation (`L382–389`).
  - Hierarchical decomposition (`\label{eq:decomp}`, `L391–399`).
  - Theorem 4.1 (`\label{thm:kolmogorov_dep}`, `\label{eq:kolmogorov_dep}`, `L403–425`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2602_18184

section MarginalStructure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n : ℕ} {Λ : Ω → ℝ} {X : Fin n → Ω → ℕ} {α β : ℝ} {θ : Fin n → ℝ≥0}

/-- A probability space carrying a Poisson-Gamma mixture with positive shape and rate is a
probability measure. -/
theorem isProbabilityMeasure_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P) :
    IsProbabilityMeasure P := by
  have := isProbabilityMeasure_poissonGammaJointMeasure hα hβ θ
  rw [hasPoissonGammaLaw_def] at hLaw
  exact hLaw.isProbabilityMeasure

/-- The latent mixing variable `Λ` in a Poisson-Gamma mixture has law `Gamma(α, β)`. -/
theorem hasLaw_lam_of_hasPoissonGammaLaw
    (hLaw : HasPoissonGammaLaw Λ X α β θ P) :
    HasLaw Λ (gammaMeasure α β) P := by
  rw [hasPoissonGammaLaw_def, poissonGammaJointMeasure_def] at hLaw
  have hfst : HasLaw (Prod.fst : ℝ × (Fin n → ℕ) → ℝ) (gammaMeasure α β)
      (gammaMeasure α β ⊗ₘ poissonProdKernel θ) := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [← Measure.fst, Measure.fst_compProd]
  exact hfst.fun_comp hLaw

/-- The latent mixing variable `Λ` is almost surely strictly positive. -/
theorem ae_pos_lam_of_hasPoissonGammaLaw
    (hLaw : HasPoissonGammaLaw Λ X α β θ P) :
    ∀ᵐ ω ∂P, 0 < Λ ω :=
  (hasLaw_lam_of_hasPoissonGammaLaw hLaw).ae_iff (measurable_const.lt measurable_id) |>.mpr
    (TauCeti.Probability.ae_pos_gammaMeasure α β)

/-- The latent mixing variable `Λ` is square-integrable when `0 < α` and `0 < β`. -/
theorem memLp_lam_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P) :
    MemLp Λ 2 P :=
  (hasLaw_lam_of_hasPoissonGammaLaw hLaw).memLp (TauCeti.Probability.memLp_id_gammaMeasure hα hβ)

/-- The expectation of the latent mixing variable `Λ` is `α / β`. -/
theorem integral_lam_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P) :
    P[Λ] = α / β := by
  rw [(hasLaw_lam_of_hasPoissonGammaLaw hLaw).integral_eq,
    TauCeti.Probability.integral_id_gammaMeasure hα hβ]

/-- The variance of the latent mixing variable `Λ` is `α / β ^ 2`. -/
theorem variance_lam_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P) :
    variance Λ P = α / β ^ 2 := by
  rw [(hasLaw_lam_of_hasPoissonGammaLaw hLaw).variance_eq,
    TauCeti.Probability.variance_id_gammaMeasure hα hβ]

/-- Each coordinate `X i` of a Poisson-Gamma mixture has marginal negative-binomial distribution
`NB(α, β / (β + θ i))`. -/
theorem hasLaw_coord_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P) (i : Fin n) :
    HasLaw (X i) (negativeBinomialMeasure α (β / (β + θ i))) P := by
  rw [hasPoissonGammaLaw_def] at hLaw
  have hcoord : HasLaw (fun p : ℝ × (Fin n → ℕ) ↦ p.2 i)
      (negativeBinomialMeasure α (β / (β + θ i))) (poissonGammaJointMeasure α β θ) := by
    have hmeas : Measurable (fun p : ℝ × (Fin n → ℕ) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    refine ⟨hmeas.aemeasurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas hs, poissonGammaJointMeasure_def,
      Measure.compProd_apply (hmeas hs)]
    have hslice (x : ℝ) :
        (poissonProdKernel θ x) (Prod.mk x ⁻¹' ((fun p : ℝ × (Fin n → ℕ) ↦ p.2 i) ⁻¹' s)) =
          poissonMeasure (θ i * Real.toNNReal x) s := by
      rw [poissonProdKernel_apply]
      have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × (Fin n → ℕ) ↦ p.2 i) ⁻¹' s) =
          (Function.eval i) ⁻¹' s := rfl
      rw [hpre]
      exact (measurePreserving_eval
        (fun j ↦ poissonMeasure (θ j * Real.toNNReal x)) i).measure_preimage
        hs.nullMeasurableSet
    simp_rw [hslice]
    have hker : AEMeasurable (fun x : ℝ ↦ poissonMeasure (θ i * Real.toNNReal x))
        (gammaMeasure α β) :=
      (TauCeti.Probability.measurable_poissonMeasure.comp
        (measurable_const.mul measurable_real_toNNReal)).aemeasurable
    change (∫⁻ x, poissonMeasure (θ i * Real.toNNReal x) s ∂gammaMeasure α β) = _
    rw [← Measure.bind_apply hs hker,
      TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal hα hβ (θ i)]
  exact hcoord.fun_comp hLaw

private lemma hasLaw_cast_coord_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P) (i : Fin n) :
    HasLaw (fun ω ↦ (X i ω : ℝ))
      ((negativeBinomialMeasure α (β / (β + θ i))).map (Nat.cast : ℕ → ℝ)) P := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      ((negativeBinomialMeasure α (β / (β + θ i))).map (Nat.cast : ℕ → ℝ))
      (negativeBinomialMeasure α (β / (β + θ i))) :=
    hasLaw_map measurable_from_nat.aemeasurable
  exact hcast.fun_comp (hasLaw_coord_of_hasPoissonGammaLaw hα hβ hLaw i)

private lemma succProb_pos (hβ : 0 < β) (c : ℝ≥0) : 0 < β / (β + c) :=
  div_pos hβ (add_pos_of_pos_of_nonneg hβ c.coe_nonneg)

private lemma succProb_le_one (hβ : 0 < β) (c : ℝ≥0) : β / (β + c) ≤ 1 :=
  (div_le_one (add_pos_of_pos_of_nonneg hβ c.coe_nonneg)).mpr
    (le_add_of_nonneg_right c.coe_nonneg)

/-- Each real-cast coordinate `X i` is square-integrable. -/
theorem memLp_coord_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P) (i : Fin n) :
    MemLp (fun ω ↦ (X i ω : ℝ)) 2 P :=
  (hasLaw_cast_coord_of_hasPoissonGammaLaw hα hβ hLaw i).memLp
    (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2)

/-- The expectation of coordinate `X i` is `α * θ i / β`. -/
theorem integral_coord_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P) (i : Fin n) :
    P[fun ω ↦ (X i ω : ℝ)] = α * (θ i : ℝ) / β := by
  rw [TauCeti.Probability.integral_of_hasLaw_map_cast_negativeBinomialMeasure
    (hasLaw_cast_coord_of_hasPoissonGammaLaw hα hβ hLaw i)
    hα.le (succProb_pos hβ (θ i)) (succProb_le_one hβ (θ i))]
  have hden : β + (θ i : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hβ (θ i).coe_nonneg).ne'
  field_simp [hβ.ne', hden]
  ring

/-- The variance of coordinate `X i` is `α * θ i * (β + θ i) / β ^ 2`. -/
theorem variance_coord_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P) (i : Fin n) :
    variance (fun ω ↦ (X i ω : ℝ)) P = α * (θ i : ℝ) * (β + θ i) / β ^ 2 := by
  rw [TauCeti.Probability.variance_of_hasLaw_map_cast_negativeBinomialMeasure
    (hasLaw_cast_coord_of_hasPoissonGammaLaw hα hβ hLaw i)
    hα.le (succProb_pos hβ (θ i)) (succProb_le_one hβ (θ i))]
  have hden : β + (θ i : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hβ (θ i).coe_nonneg).ne'
  field_simp [hβ.ne', hden]
  ring

private lemma integral_mul_poissonProdKernel
    (θ : Fin n → ℝ≥0) {x : ℝ} (hx : 0 ≤ x) {i j : Fin n} (hij : i ≠ j) :
    ∫ y, (y i : ℝ) * (y j : ℝ) ∂poissonProdKernel θ x = (θ i : ℝ) * (θ j : ℝ) * x ^ 2 := by
  rw [poissonProdKernel_apply]
  let μ : Fin n → Measure ℕ := fun k ↦ poissonMeasure (θ k * Real.toNNReal x)
  have hind : IndepFun (fun y : Fin n → ℕ ↦ (y i : ℝ)) (fun y : Fin n → ℕ ↦ (y j : ℝ))
      (Measure.pi μ) :=
    (iIndepFun_pi (X := fun _ (m : ℕ) ↦ (m : ℝ))
      (fun _ ↦ measurable_from_nat.aemeasurable)).indepFun hij
  rw [hind.integral_fun_mul_eq_mul_integral
    ((measurable_from_nat.comp (measurable_pi_apply i)).aestronglyMeasurable)
    ((measurable_from_nat.comp (measurable_pi_apply j)).aestronglyMeasurable)]
  have hcoord (k : Fin n) :
      ∫ y : Fin n → ℕ, (y k : ℝ) ∂(Measure.pi μ) = (θ k : ℝ) * x := by
    have hmp := (measurePreserving_eval μ k).hasLaw
    change (Measure.pi μ)[(fun m : ℕ ↦ (m : ℝ)) ∘ Function.eval k] = _
    rw [hmp.integral_comp measurable_from_nat.aestronglyMeasurable,
      TauCeti.Probability.integral_natCast_poissonMeasure, NNReal.coe_mul,
      Real.coe_toNNReal x hx]
  rw [hcoord i, hcoord j]
  ring

/-- The mixed second moment `E[X_i * X_j]` for `i ≠ j` equals
`θ_i * θ_j * α * (α + 1) / β ^ 2`. -/
theorem integral_mul_coord_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P)
    {i j : Fin n} (hij : i ≠ j) :
    P[fun ω ↦ (X i ω : ℝ) * (X j ω : ℝ)] =
      (θ i : ℝ) * (θ j : ℝ) * (α * (α + 1) / β ^ 2) := by
  have hLaw_canon := hasPoissonGammaLaw_canonical hα hβ θ
  have hint_canon :
      Integrable (fun p : ℝ × (Fin n → ℕ) ↦ (p.2 i : ℝ) * (p.2 j : ℝ))
        (poissonGammaJointMeasure α β θ) :=
    (memLp_coord_of_hasPoissonGammaLaw hα hβ hLaw_canon i).integrable_mul
      (memLp_coord_of_hasPoissonGammaLaw hα hβ hLaw_canon j)
  rw [hasPoissonGammaLaw_def] at hLaw
  have hmeas : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℕ) ↦ (p.2 i : ℝ) * (p.2 j : ℝ))
      (poissonGammaJointMeasure α β θ) :=
    ((measurable_from_nat.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      (measurable_from_nat.comp
        ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
  change P[(fun p : ℝ × (Fin n → ℕ) ↦ (p.2 i : ℝ) * (p.2 j : ℝ)) ∘
      (fun ω ↦ (Λ ω, fun k ↦ X k ω))] = _
  rw [hLaw.integral_comp hmeas, poissonGammaJointMeasure_def]
  rw [poissonGammaJointMeasure_def] at hint_canon
  rw [Measure.integral_compProd hint_canon]
  have hae : (fun x ↦ ∫ y, (y i : ℝ) * (y j : ℝ) ∂poissonProdKernel θ x) =ᵐ[gammaMeasure α β]
      fun x ↦ (θ i : ℝ) * (θ j : ℝ) * x ^ 2 := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α β] with x hx
    exact integral_mul_poissonProdKernel θ hx.le hij
  rw [integral_congr_ae hae, integral_const_mul,
    TauCeti.Probability.integral_sq_gammaMeasure hα hβ]

/-- For distinct indices `i ≠ j`, the covariance `cov(X_i, X_j)` equals
`α * θ_i * θ_j / β ^ 2`. -/
theorem covariance_coord_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P)
    {i j : Fin n} (hij : i ≠ j) :
    cov[fun ω ↦ (X i ω : ℝ), fun ω ↦ (X j ω : ℝ); P] =
      α * (θ i : ℝ) * (θ j : ℝ) / β ^ 2 := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasPoissonGammaLaw hα hβ hLaw
  rw [covariance_eq_sub (memLp_coord_of_hasPoissonGammaLaw hα hβ hLaw i)
    (memLp_coord_of_hasPoissonGammaLaw hα hβ hLaw j)]
  change P[fun ω ↦ (X i ω : ℝ) * (X j ω : ℝ)] -
    P[fun ω ↦ (X i ω : ℝ)] * P[fun ω ↦ (X j ω : ℝ)] = _
  rw [integral_mul_coord_of_hasPoissonGammaLaw hα hβ hLaw hij,
    integral_coord_of_hasPoissonGammaLaw hα hβ hLaw i,
    integral_coord_of_hasPoissonGammaLaw hα hβ hLaw j]
  field_simp [hβ.ne']
  ring

/-- For distinct indices `i ≠ j` with positive weights `0 < θ i` and `0 < θ j`, the correlation
between `X_i` and `X_j` is `√(θ_i * θ_j) / √((β + θ_i) * (β + θ_j))`. -/
theorem correlation_coord_of_hasPoissonGammaLaw
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P)
    {i j : Fin n} (hij : i ≠ j) (hi : 0 < θ i) (hj : 0 < θ j) :
    cov[fun ω ↦ (X i ω : ℝ), fun ω ↦ (X j ω : ℝ); P] /
        Real.sqrt (variance (fun ω ↦ (X i ω : ℝ)) P *
          variance (fun ω ↦ (X j ω : ℝ)) P) =
      Real.sqrt ((θ i : ℝ) * (θ j : ℝ)) / Real.sqrt ((β + θ i) * (β + θ j)) := by
  rw [covariance_coord_of_hasPoissonGammaLaw hα hβ hLaw hij,
    variance_coord_of_hasPoissonGammaLaw hα hβ hLaw i,
    variance_coord_of_hasPoissonGammaLaw hα hβ hLaw j]
  have hiR : (0 : ℝ) < θ i := hi
  have hjR : (0 : ℝ) < θ j := hj
  have hden1 : (0 : ℝ) < β + θ i := add_pos hβ hiR
  have hden2 : (0 : ℝ) < β + θ j := add_pos hβ hjR
  have hprod :
      (α * (θ i : ℝ) * (β + θ i) / β ^ 2) * (α * (θ j : ℝ) * (β + θ j) / β ^ 2) =
        (α / β ^ 2) ^ 2 * ((θ i : ℝ) * (θ j : ℝ) * ((β + θ i) * (β + θ j))) := by
    ring
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hα (sq_pos_of_pos hβ)).le,
    Real.sqrt_mul (mul_pos hiR hjR).le]
  have hsqrt_num : Real.sqrt ((θ i : ℝ) * (θ j : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hiR hjR)).ne'
  have hsqrt_den : Real.sqrt ((β + θ i) * (β + θ j)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hden1 hden2)).ne'
  have hsq_num : (θ i : ℝ) * (θ j : ℝ) =
      Real.sqrt ((θ i : ℝ) * (θ j : ℝ)) * Real.sqrt ((θ i : ℝ) * (θ j : ℝ)) :=
    (Real.mul_self_sqrt (mul_pos hiR hjR).le).symm
  calc
    α * (θ i : ℝ) * (θ j : ℝ) / β ^ 2 /
        (α / β ^ 2 * (Real.sqrt ((θ i : ℝ) * (θ j : ℝ)) *
          Real.sqrt ((β + θ i) * (β + θ j))))
      = (α / β ^ 2 * (Real.sqrt ((θ i : ℝ) * (θ j : ℝ)) *
          Real.sqrt ((θ i : ℝ) * (θ j : ℝ)))) /
        (α / β ^ 2 * (Real.sqrt ((θ i : ℝ) * (θ j : ℝ)) *
          Real.sqrt ((β + θ i) * (β + θ j)))) := by
        rw [← hsq_num]; ring
    _ = Real.sqrt ((θ i : ℝ) * (θ j : ℝ)) / Real.sqrt ((β + θ i) * (β + θ j)) := by
        field_simp [hα.ne', hβ.ne', hsqrt_num, hsqrt_den]

end MarginalStructure

section Decomposition

/-- Pointwise hierarchical decomposition of a centered Poisson-Gamma count variable:
`X_i - α θ_i / β = (X_i - Λ θ_i) + (Λ - α / β) θ_i`. -/
theorem poissonGamma_decomp {Ω : Type*} {n : ℕ} (Λ : Ω → ℝ) (X : Fin n → Ω → ℕ)
    (α β : ℝ) (θ : Fin n → ℝ≥0) (i : Fin n) (ω : Ω) :
    (X i ω : ℝ) - α * (θ i : ℝ) / β =
      ((X i ω : ℝ) - Λ ω * (θ i : ℝ)) + (Λ ω - α / β) * (θ i : ℝ) := by
  ring

/-- Partial-sum hierarchical decomposition: the centered partial sum splits into the conditional
Poisson fluctuation sum plus the mixing fluctuation scaled by the prefix weight sum. -/
theorem centeredPartialSum_poissonGamma_decomp {Ω : Type*} {n : ℕ}
    (Λ : Ω → ℝ) (X : Fin n → Ω → ℕ) (α β : ℝ) (θ : Fin n → ℝ≥0) (k : Fin n) (ω : Ω) :
    centeredPartialSum X (fun i ↦ α * (θ i : ℝ) / β) k ω =
      (∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - Λ ω * (θ i : ℝ))) +
        (Λ ω - α / β) * (∑ i ∈ Finset.Iic k, (θ i : ℝ)) := by
  rw [centeredPartialSum_apply]
  simp_rw [poissonGamma_decomp Λ X α β θ _ ω, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Prefix weight sum `Θ_k = ∑_{i ≤ k} θ_i`. -/
def prefixWeightSum {n : ℕ} (θ : Fin n → ℝ≥0) (k : Fin n) : ℝ :=
  ∑ i ∈ Finset.Iic k, (θ i : ℝ)

@[simp]
theorem prefixWeightSum_apply {n : ℕ} (θ : Fin n → ℝ≥0) (k : Fin n) :
    prefixWeightSum θ k = ∑ i ∈ Finset.Iic k, (θ i : ℝ) := by
  unfold prefixWeightSum; rfl

theorem prefixWeightSum_nonneg {n : ℕ} (θ : Fin n → ℝ≥0) (k : Fin n) :
    0 ≤ prefixWeightSum θ k := by
  rw [prefixWeightSum_apply]
  exact Finset.sum_nonneg fun i _ ↦ (θ i).coe_nonneg

/-- Total mixing weight sum `Θ_n = ∑_{i} θ_i`. -/
def totalWeightSum {n : ℕ} (θ : Fin n → ℝ≥0) : ℝ :=
  ∑ i : Fin n, (θ i : ℝ)

theorem totalWeightSum_def {n : ℕ} (θ : Fin n → ℝ≥0) :
    totalWeightSum θ = ∑ i : Fin n, (θ i : ℝ) := by
  unfold totalWeightSum; rfl

theorem totalWeightSum_nonneg {n : ℕ} (θ : Fin n → ℝ≥0) :
    0 ≤ totalWeightSum θ := by
  rw [totalWeightSum_def]
  exact Finset.sum_nonneg fun i _ ↦ (θ i).coe_nonneg

theorem prefixWeightSum_le_totalWeightSum {n : ℕ} (θ : Fin n → ℝ≥0) (k : Fin n) :
    prefixWeightSum θ k ≤ totalWeightSum θ := by
  rw [prefixWeightSum_apply, totalWeightSum_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ (θ i).coe_nonneg

/-- Maximum prefix weight sum `M = max_{0 ≤ k < n} Θ_k`. -/
def maxPrefixWeightSum {n : ℕ} [NeZero n] (θ : Fin n → ℝ≥0) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (prefixWeightSum θ)

theorem maxPrefixWeightSum_def {n : ℕ} [NeZero n] (θ : Fin n → ℝ≥0) :
    maxPrefixWeightSum θ = Finset.univ.sup' Finset.univ_nonempty (prefixWeightSum θ) := by
  unfold maxPrefixWeightSum; rfl

/-- Because all weights `θ_i` are nonnegative, `max_{k} Θ_k` equals the total sum `Θ_n`. -/
theorem maxPrefixWeightSum_eq_totalWeightSum {n : ℕ} [NeZero n] (θ : Fin n → ℝ≥0) :
    maxPrefixWeightSum θ = totalWeightSum θ := by
  refine le_antisymm ?_ ?_
  · rw [maxPrefixWeightSum_def]
    exact Finset.sup'_le _ _ fun k _ ↦ prefixWeightSum_le_totalWeightSum θ k
  · let kMax : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) one_pos⟩
    have hIic : Finset.Iic kMax = Finset.univ := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, kMax]
      exact Nat.le_pred_of_lt i.isLt
    calc
      totalWeightSum θ = prefixWeightSum θ kMax := by
        rw [totalWeightSum_def, prefixWeightSum_apply, hIic]
      _ ≤ maxPrefixWeightSum θ := by
        rw [maxPrefixWeightSum_def]
        exact Finset.le_sup' (prefixWeightSum θ) (Finset.mem_univ kMax)

end Decomposition

section Kolmogorov

private lemma sum_range_lt_eq_sum_Iic {α : Type*} [AddCommMonoid α] {n : ℕ}
    (g : Fin n → α) (k : Fin n) :
    (∑ j ∈ Finset.range (k.1 + 1), if hj : j < n then g ⟨j, hj⟩ else 0) =
      ∑ i ∈ Finset.Iic k, g i := by
  refine Finset.sum_bij (fun j hj ↦ ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) k.isLt⟩)
    (fun j hj ↦ by
      simp only [Finset.mem_Iic, Fin.le_def]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    (fun j₁ _ j₂ _ h ↦ by simpa [Fin.ext_iff] using h)
    (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))), by ext; rfl⟩)
    (fun j hj ↦ by
      have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) k.isLt
      simp [hjn])

private lemma iIndepFun_liftNat_pi {n : ℕ} (μ : Fin n → Measure ℕ)
    [∀ i, IsProbabilityMeasure (μ i)] (Z : Fin n → ℕ → EuclideanSpace ℝ (Fin 1))
    (hZ : ∀ i, Measurable (Z i)) :
    iIndepFun (fun (k : ℕ) (y : Fin n → ℕ) ↦
      if hk : k < n then Z ⟨k, hk⟩ (y ⟨k, hk⟩) else 0) (Measure.pi μ) := by
  classical
  let Y : ℕ → (Fin n → ℕ) → EuclideanSpace ℝ (Fin 1) :=
    fun k y ↦ if hk : k < n then Z ⟨k, hk⟩ (y ⟨k, hk⟩) else 0
  have hpi : iIndepFun (fun (i : Fin n) (y : Fin n → ℕ) ↦ Z i (y i)) (Measure.pi μ) :=
    iIndepFun_pi (X := Z) fun i ↦ (hZ i).aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hzero : ∃ k ∈ S, ¬ k < n ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∉ sets k
  · obtain ⟨k, hkS, hkn, hk0⟩ := hzero
    have hemp : Y k ⁻¹' sets k = ∅ := by
      ext y
      simp [Y, hkn, hk0]
    have hinter : (⋂ j ∈ S, Y j ⁻¹' sets j) = ∅ :=
      Set.eq_empty_of_subset (Set.biInter_subset_of_mem hkS) hemp
    rw [hinter, measure_empty, Finset.prod_eq_zero hkS (by rw [hemp, measure_empty])]
  · push Not at hzero
    let S' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∈ S
    have hinter : (⋂ k ∈ S, Y k ⁻¹' sets k) =
        ⋂ i ∈ S', (fun y : Fin n → ℕ ↦ Z i (y i)) ⁻¹' sets i := by
      ext y
      simp only [Set.mem_iInter, Set.mem_preimage, Y]
      constructor
      · intro hy i hiS
        have hi' : (i : ℕ) ∈ S := (Finset.mem_filter.mp hiS).2
        simpa [i.isLt] using hy i hi'
      · intro hy k hkS
        by_cases hk : k < n
        · have hk' : (⟨k, hk⟩ : Fin n) ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkS⟩
          simpa [hk] using hy ⟨k, hk⟩ hk'
        · have hk0 := hzero k hkS (Nat.not_lt.mp hk)
          simpa [hk] using hk0
    have hprod :
        (∏ k ∈ S, Measure.pi μ (Y k ⁻¹' sets k)) =
          ∏ i ∈ S', Measure.pi μ ((fun y : Fin n → ℕ ↦ Z i (y i)) ⁻¹' sets i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (· < n)]
      have hone : (∏ k ∈ S.filter (fun k ↦ ¬ k < n), Measure.pi μ (Y k ⁻¹' sets k)) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hk' := Finset.mem_filter.mp hk
        have huniv : Y k ⁻¹' sets k = Set.univ := by
          ext y
          simp [Y, hk'.2, hzero k hk'.1 (Nat.not_lt.mp hk'.2)]
        rw [huniv, measure_univ]
      rw [hone, mul_one]
      refine Finset.prod_bij' (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
        (fun i _ ↦ i.1)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).1⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ by ext; rfl)
        (fun k hk ↦ by
          have hk' := Finset.mem_filter.mp hk
          congr 1
          ext y
          simp [Y, hk'.2])
    rw [hinter, hprod]
    exact hpi.measure_inter_preimage_eq_mul S' fun i hi ↦ hsets i (Finset.mem_filter.mp hi).2

/-- Conditional Kolmogorov maximal inequality for the product-Poisson kernel
`poissonProdKernel θ x` at any nonnegative mixing level `0 ≤ x`. -/
theorem kolmogorov_poissonProdKernel_real {n : ℕ} (θ : Fin n → ℝ≥0)
    {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    (poissonProdKernel θ x).real
        {y : Fin n → ℕ | ∃ k : Fin n, ε ≤ |∑ i ∈ Finset.Iic k, ((y i : ℝ) - (θ i : ℝ) * x)|} ≤
      x * totalWeightSum θ / ε ^ 2 := by
  rw [poissonProdKernel_apply]
  let μ : Fin n → Measure ℕ := fun i ↦ poissonMeasure (θ i * Real.toNNReal x)
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (ι := Fin 1) (𝕜 := ℝ)).1 0
  let Z : Fin n → ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun i m ↦ ((m : ℝ) - (θ i : ℝ) * x) • e
  let Y : ℕ → (Fin n → ℕ) → EuclideanSpace ℝ (Fin 1) :=
    fun k y ↦ if hk : k < n then Z ⟨k, hk⟩ (y ⟨k, hk⟩) else 0
  have hZ_meas (i : Fin n) : Measurable (Z i) :=
    ((measurable_from_nat.sub measurable_const).smul_const e)
  have hind : iIndepFun Y (Measure.pi μ) := iIndepFun_liftNat_pi μ Z hZ_meas
  have hcoord_Lp (i : Fin n) :
      MemLp (fun m : ℕ ↦ (m : ℝ) - (θ i : ℝ) * x) 2 (μ i) := by
    have hnat : MemLp (fun m : ℕ ↦ (m : ℝ)) 2 (μ i) := by
      have hcast := TauCeti.Probability.memLp_id_map_cast_poissonMeasure (θ i * Real.toNNReal x) 2
      exact (memLp_map_measure_iff hcast.aestronglyMeasurable
        measurable_from_nat.aemeasurable).mp hcast
    exact hnat.sub (memLp_const _)
  have hLp (k : ℕ) : MemLp (Y k) 2 (Measure.pi μ) := by
    by_cases hk : k < n
    · have hcomp : MemLp (fun y : Fin n → ℕ ↦ (y ⟨k, hk⟩ : ℝ) - (θ ⟨k, hk⟩ : ℝ) * x) 2
          (Measure.pi μ) :=
        (hcoord_Lp ⟨k, hk⟩).comp_measurePreserving (measurePreserving_eval μ ⟨k, hk⟩)
      have hY : Y k = fun y ↦ ((y ⟨k, hk⟩ : ℝ) - (θ ⟨k, hk⟩ : ℝ) * x) • e := by
        ext y; simp [Y, hk, Z]
      rw [hY]
      exact ((ContinuousLinearMap.id ℝ ℝ).smulRight e).comp_memLp' hcomp
    · have hY : Y k = 0 := by ext y; simp [Y, hk]
      rw [hY]
      exact MemLp.zero
  have hmean (k : ℕ) : ∫ y, Y k y ∂(Measure.pi μ) = 0 := by
    by_cases hk : k < n
    · have hY : Y k = fun y ↦ ((y ⟨k, hk⟩ : ℝ) - (θ ⟨k, hk⟩ : ℝ) * x) • e := by
        ext y; simp [Y, hk, Z]
      rw [hY, integral_smul_const]
      have hint :
          ∫ y : Fin n → ℕ, ((y ⟨k, hk⟩ : ℝ) - (θ ⟨k, hk⟩ : ℝ) * x) ∂(Measure.pi μ) = 0 := by
        have hmp : HasLaw (fun y : Fin n → ℕ ↦ y ⟨k, hk⟩) (μ ⟨k, hk⟩) (Measure.pi μ) :=
          (measurePreserving_eval μ ⟨k, hk⟩).hasLaw
        have hint_eval := hmp.integral_comp (f := fun m : ℕ ↦ (m : ℝ) - (θ ⟨k, hk⟩ : ℝ) * x)
          (measurable_from_nat.sub measurable_const).aestronglyMeasurable
        have hi : Integrable (fun m : ℕ ↦ (m : ℝ)) (μ ⟨k, hk⟩) := by
          have hcast := TauCeti.Probability.memLp_id_map_cast_poissonMeasure
            (θ ⟨k, hk⟩ * Real.toNNReal x) 1
          exact ((memLp_map_measure_iff hcast.aestronglyMeasurable
            measurable_from_nat.aemeasurable).mp hcast).integrable le_rfl
        refine hint_eval.trans ?_
        rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
          one_mul, TauCeti.Probability.integral_natCast_poissonMeasure, NNReal.coe_mul,
          Real.coe_toNNReal x hx, sub_self]
      rw [hint, zero_smul]
    · simp [Y, hk]
  have hkolm := ProbabilityTheory.measureReal_exists_le_norm_sum_range_le hind hLp hmean n hε
  have hset : {y : Fin n → ℕ | ∃ k : Fin n,
        ε ≤ |∑ i ∈ Finset.Iic k, ((y i : ℝ) - (θ i : ℝ) * x)|} ⊆
      {y : Fin n → ℕ | ∃ m ≤ n, ε ≤ ‖∑ j ∈ Finset.range m, Y j y‖} := by
    rintro y ⟨k, hk⟩
    refine ⟨k.1 + 1, k.isLt, ?_⟩
    have hsum : ∑ j ∈ Finset.range (k.1 + 1), Y j y =
        (∑ j ∈ Finset.range (k.1 + 1),
          if hj : j < n then (y ⟨j, hj⟩ : ℝ) - (θ ⟨j, hj⟩ : ℝ) * x else 0) • e := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j < n <;> simp [Y, Z, hj]
    rw [hsum, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
      sum_range_lt_eq_sum_Iic (fun i ↦ (y i : ℝ) - (θ i : ℝ) * x) k]
    exact hk
  have hvar (k : ℕ) (hk : k < n) :
      ∫ y, ‖Y k y‖ ^ 2 ∂(Measure.pi μ) = (θ ⟨k, hk⟩ : ℝ) * x := by
    have hnorm : (fun y : Fin n → ℕ ↦ ‖Y k y‖ ^ 2) =
        fun y ↦ ((y ⟨k, hk⟩ : ℝ) - (θ ⟨k, hk⟩ : ℝ) * x) ^ 2 := by
      ext y
      simp only [Y, Z, hk, ↓reduceDIte, norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs]
    rw [hnorm]
    have hmp : HasLaw (fun y : Fin n → ℕ ↦ y ⟨k, hk⟩) (μ ⟨k, hk⟩) (Measure.pi μ) :=
      (measurePreserving_eval μ ⟨k, hk⟩).hasLaw
    have hint_eval := hmp.integral_comp
      (f := fun m : ℕ ↦ ((m : ℝ) - (θ ⟨k, hk⟩ : ℝ) * x) ^ 2)
      ((measurable_from_nat.sub measurable_const).pow_const 2).aestronglyMeasurable
    refine hint_eval.trans ?_
    have hmean_i : ∫ m : ℕ, (m : ℝ) ∂(μ ⟨k, hk⟩) = (θ ⟨k, hk⟩ : ℝ) * x := by
      rw [TauCeti.Probability.integral_natCast_poissonMeasure, NNReal.coe_mul,
        Real.coe_toNNReal x hx]
    calc
      ∫ m : ℕ, ((m : ℝ) - (θ ⟨k, hk⟩ : ℝ) * x) ^ 2 ∂(μ ⟨k, hk⟩)
        = ∫ m : ℕ, ((m : ℝ) - ∫ m' : ℕ, (m' : ℝ) ∂(μ ⟨k, hk⟩)) ^ 2 ∂(μ ⟨k, hk⟩) := by
          rw [hmean_i]
      _ = variance (fun m : ℕ ↦ (m : ℝ)) (μ ⟨k, hk⟩) :=
          (variance_eq_integral measurable_from_nat.aemeasurable).symm
      _ = (θ ⟨k, hk⟩ : ℝ) * x := by
          rw [TauCeti.Probability.variance_natCast_poissonMeasure, NNReal.coe_mul,
            Real.coe_toNNReal x hx]
  have hsum_var :
      ∑ k ∈ Finset.range n, ∫ y, ‖Y k y‖ ^ 2 ∂(Measure.pi μ) = x * totalWeightSum θ := by
    have h1 :
        ∑ k ∈ Finset.range n, ∫ y, ‖Y k y‖ ^ 2 ∂(Measure.pi μ) =
          ∑ k ∈ Finset.range n, if hk : k < n then (θ ⟨k, hk⟩ : ℝ) * x else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [hvar k hkn]
      simp [hkn]
    rw [h1, ← Finset.sum_fin_eq_sum_range (fun i : Fin n ↦ (θ i : ℝ) * x),
      ← Finset.sum_mul, totalWeightSum_def, mul_comm]
  have hbound := (measureReal_mono hset).trans hkolm
  rw [hsum_var, inv_pow, ← div_eq_inv_mul] at hbound
  exact hbound

/-- Kolmogorov-type maximal inequality for dependent counts arising from a Poisson-Gamma mixture
`HasPoissonGammaLaw Λ X α β θ P`. -/
theorem kolmogorov_poisson_gamma_dep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {Λ : Ω → ℝ} {X : Fin n → Ω → ℕ} {α β : ℝ} {θ : Fin n → ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P)
    {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω} ≤
      (4 * α / β) * (totalWeightSum θ / lam ^ 2) +
        4 * maxPrefixWeightSum θ ^ 2 * α / (β ^ 2 * lam ^ 2) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasPoissonGammaLaw hα hβ hLaw
  set M : ℝ := maxPrefixWeightSum θ
  have hM_nonneg : 0 ≤ M := by
    change 0 ≤ maxPrefixWeightSum θ
    rw [maxPrefixWeightSum_eq_totalWeightSum]
    exact totalWeightSum_nonneg θ
  rcases hM_nonneg.eq_or_lt with hM0 | hMpos
  · have htot0 : totalWeightSum θ = 0 := by
      simpa only [M, maxPrefixWeightSum_eq_totalWeightSum] using hM0.symm
    have hθ0 : ∀ i : Fin n, θ i = 0 := by
      have hsum0 : ∑ i : Fin n, (θ i : ℝ) = 0 := by
        rw [← totalWeightSum_def]; exact htot0
      have hcoe0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (θ i).coe_nonneg).mp hsum0
      intro i
      exact NNReal.coe_eq_zero.mp (hcoe0 i (Finset.mem_univ i))
    have hae_zero : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = 0 := by
      rw [ae_all_iff]
      intro i
      have hXi := hasLaw_coord_of_hasPoissonGammaLaw hα hβ hLaw i
      rw [hθ0 i, NNReal.coe_zero, add_zero, div_self hβ.ne',
        TauCeti.Probability.negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hα.le]
        at hXi
      exact hXi.ae_eq_of_dirac
    have hae_out : ∀ᵐ ω ∂P,
        ¬ (lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω) := by
      filter_upwards [hae_zero] with ω hω
      have hmax0 : maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω = 0 := by
        rw [maxAbsPartialSum_apply]
        have hzero : (fun k : Fin n ↦
            |centeredPartialSum X (fun i ↦ α * (θ i : ℝ) / β) k ω|) = 0 := by
          ext k
          rw [Pi.zero_apply, centeredPartialSum_apply]
          simp [hω, hθ0]
        rw [hzero]
        simp
      rw [hmax0]
      exact not_le.mpr hlam
    have hnull : P {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω} = 0 := by
      simpa only [not_not] using ae_iff.mp hae_out
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  · let A : Set Ω := {ω | ∃ k : Fin n,
      lam / 2 ≤ |∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - Λ ω * (θ i : ℝ))|}
    let B : Set Ω := {ω | lam / (2 * M) ≤ |Λ ω - α / β|}
    have hsub : {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω} ⊆ A ∪ B := by
      intro ω hω
      obtain ⟨k, hk⟩ := (le_maxAbsPartialSum_iff X _ ω lam).mp hω
      rw [centeredPartialSum_poissonGamma_decomp Λ X α β θ k ω] at hk
      have htri := hk.trans (abs_add_le _ _)
      have hkM : |Λ ω - α / β| * ∑ i ∈ Finset.Iic k, (θ i : ℝ) ≤ |Λ ω - α / β| * M := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        change prefixWeightSum θ k ≤ maxPrefixWeightSum θ
        rw [maxPrefixWeightSum_def]
        exact Finset.le_sup' (prefixWeightSum θ) (Finset.mem_univ k)
      rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ (θ i).coe_nonneg)] at htri
      by_cases hA : ω ∈ A
      · exact Or.inl hA
      · right
        have hlt : |∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - Λ ω * (θ i : ℝ))| < lam / 2 := by
          by_contra hge
          exact hA ⟨k, le_of_not_gt hge⟩
        have hM_lt : lam < |Λ ω - α / β| * (2 * M) := by linarith
        exact ((div_lt_iff₀ (mul_pos zero_lt_two hMpos)).mpr hM_lt).le
    have hA_bound : P.real A ≤ (4 * α / β) * (totalWeightSum θ / lam ^ 2) := by
      let S : Set (ℝ × (Fin n → ℕ)) :=
        {z | ∃ k : Fin n, lam / 2 ≤ |∑ i ∈ Finset.Iic k, ((z.2 i : ℝ) - z.1 * (θ i : ℝ))|}
      have hS_meas : MeasurableSet S := by
        have hS_eq : S = ⋃ k : Fin n,
            {z : ℝ × (Fin n → ℕ) |
              lam / 2 ≤ |∑ i ∈ Finset.Iic k, ((z.2 i : ℝ) - z.1 * (θ i : ℝ))|} := by
          ext z; simp [S]
        rw [hS_eq]
        refine MeasurableSet.iUnion fun k ↦ ?_
        have hmeas_k : Measurable (fun z : ℝ × (Fin n → ℕ) ↦
            |∑ i ∈ Finset.Iic k, ((z.2 i : ℝ) - z.1 * (θ i : ℝ))|) :=
          continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦
            (measurable_from_nat.comp ((measurable_pi_apply i).comp measurable_snd)).sub
              (measurable_fst.mul measurable_const))
        exact hmeas_k measurableSet_Ici
      have hA_eq : P.real A = (poissonGammaJointMeasure α β θ).real S := by
        rw [hasPoissonGammaLaw_def] at hLaw
        exact hLaw.measureReal_eq hS_meas
      have hlam2 : 0 < lam / 2 := by positivity
      have hcomp_prod :
          (poissonGammaJointMeasure α β θ) S ≤
            ENNReal.ofReal ((α / β) * (totalWeightSum θ / (lam / 2) ^ 2)) := by
        rw [poissonGammaJointMeasure_def, Measure.compProd_apply hS_meas]
        have hae_le : (fun x : ℝ ↦ (poissonProdKernel θ x) (Prod.mk x ⁻¹' S)) ≤ᵐ[gammaMeasure α β]
            fun x ↦ ENNReal.ofReal (x * totalWeightSum θ / (lam / 2) ^ 2) := by
          filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α β] with x hx
          have hslice : Prod.mk x ⁻¹' S = {y : Fin n → ℕ | ∃ k : Fin n,
              lam / 2 ≤ |∑ i ∈ Finset.Iic k, ((y i : ℝ) - (θ i : ℝ) * x)|} := by
            ext y
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
            simp_rw [mul_comm x (θ _ : ℝ)]
          rw [hslice, ← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (kolmogorov_poissonProdKernel_real θ hx.le hlam2)
        have hint : Integrable (fun x : ℝ ↦ x * totalWeightSum θ / (lam / 2) ^ 2)
            (gammaMeasure α β) := by
          have hpow : Integrable (fun x : ℝ ↦ x ^ 1) (gammaMeasure α β) :=
            TauCeti.Probability.integrable_pow_gammaMeasure hα hβ 1
          simp only [pow_one] at hpow
          exact (hpow.mul_const _).div_const _
        have hae_nonneg : 0 ≤ᵐ[gammaMeasure α β]
            fun x : ℝ ↦ x * totalWeightSum θ / (lam / 2) ^ 2 := by
          filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α β] with x hx
          exact div_nonneg (mul_nonneg hx.le (totalWeightSum_nonneg θ)) (sq_nonneg _)
        calc
          ∫⁻ x, (poissonProdKernel θ x) (Prod.mk x ⁻¹' S) ∂gammaMeasure α β
            ≤ ∫⁻ x, ENNReal.ofReal (x * totalWeightSum θ / (lam / 2) ^ 2) ∂gammaMeasure α β :=
              lintegral_mono_ae hae_le
          _ = ENNReal.ofReal (∫ x, x * totalWeightSum θ / (lam / 2) ^ 2 ∂gammaMeasure α β) :=
              (ofReal_integral_eq_lintegral_ofReal hint hae_nonneg).symm
          _ = ENNReal.ofReal ((α / β) * (totalWeightSum θ / (lam / 2) ^ 2)) := by
              congr 1
              simp_rw [div_eq_mul_inv, mul_assoc]
              rw [integral_mul_const, TauCeti.Probability.integral_id_gammaMeasure hα hβ]
              ring
      rw [hA_eq, measureReal_def]
      have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp_prod).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hα.le hβ.le)
          (div_nonneg (totalWeightSum_nonneg θ) (sq_nonneg _))))
      refine hreal.trans_eq ?_
      ring
    have hB_bound : P.real B ≤ 4 * M ^ 2 * α / (β ^ 2 * lam ^ 2) := by
      have hcheb := meas_ge_le_variance_div_sq (memLp_lam_of_hasPoissonGammaLaw hα hβ hLaw)
        (div_pos hlam (by positivity : 0 < 2 * M))
      rw [integral_lam_of_hasPoissonGammaLaw hα hβ hLaw,
        variance_lam_of_hasPoissonGammaLaw hα hβ hLaw] at hcheb
      have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (div_nonneg hα.le (sq_nonneg β)) (sq_nonneg _)))
      change P.real B ≤ _ at hreal
      refine hreal.trans_eq ?_
      field_simp [hβ.ne', hlam.ne', hMpos.ne']
      ring
    exact ((measureReal_mono hsub).trans (measureReal_union_le A B)).trans
      (add_le_add hA_bound hB_bound)

end Kolmogorov

end Papers.arxiv_2602_18184
