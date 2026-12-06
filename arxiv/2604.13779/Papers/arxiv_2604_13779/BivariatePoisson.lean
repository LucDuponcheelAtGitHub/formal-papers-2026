

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelika Silbernagel, Christian H. Weiß,
   "The Integer-valued Moving-Average Random Field", arXiv:2604.13779,
   https://arxiv.org/abs/2604.13779, DOI: https://doi.org/10.1007/s11009-026-10321-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Skellam.Basic

import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate

/-!
# The Bivariate Poisson Distribution and Symmetric Skellam–Bessel Identities

This module develops the trivariate-reduction bivariate Poisson distribution on `ℕ × ℕ` together
with its bivariate probability-generating function, Laplace-determinacy uniqueness theorem,
covariance structure, Poisson–binomial conditional distribution and conditional moments, and
signed-difference Skellam–Bessel jump laws. These results formalize the distributional core used in
the dependence analysis of stationary Poisson integer-valued moving-average random fields.

## Main declarations

- **Trivariate-reduction law and marginals**:
  - `Papers.arxiv_2604_13779.bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.bivariatePoissonMeasure_def`,
    `Papers.arxiv_2604_13779.instIsProbabilityMeasureBivariatePoissonMeasure`.
  - `Papers.arxiv_2604_13779.map_swap_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.map_fst_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.map_snd_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.bivariatePoissonMeasure_zero_cov`,
    `Papers.arxiv_2604_13779.iIndepFun.hasLaw_bivariatePoissonMeasure`.
- **Bivariate PGF, Laplace uniqueness, and covariance**:
  - `Papers.arxiv_2604_13779.integrable_pow_mul_pow_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.pgf_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.pgf_bivariatePoissonMeasure_factored`.
  - `Papers.arxiv_2604_13779.eq_bivariatePoissonMeasure_of_pgf_eqOn`,
    `Papers.arxiv_2604_13779.hasLaw_bivariatePoissonMeasure_of_pgf`,
    `Papers.arxiv_2604_13779.hasLaw_bivariatePoissonMeasure_of_pgf_factored`.
  - `Papers.arxiv_2604_13779.HasLaw.fst_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.snd_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.memLp_two_fst_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.memLp_two_snd_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.covariance_fst_snd_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.covariance_bivariatePoissonMeasure`.
- **Conditional distribution and conditional moments**:
  - `Papers.arxiv_2604_13779.bivPoissonCondParam`,
    `Papers.arxiv_2604_13779.bivPoissonCondParam_def`,
    `Papers.arxiv_2604_13779.coe_bivPoissonCondParam`.
  - `Papers.arxiv_2604_13779.bivariatePoissonMeasure_preimage_snd_ne_zero`,
    `Papers.arxiv_2604_13779.map_fst_cond_snd_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.preimage_snd_ne_zero_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.cond_snd_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.integral_cond_snd_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.variance_cond_snd_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.integral_cond_snd_bivariatePoissonMeasure_self`,
    `Papers.arxiv_2604_13779.HasLaw.variance_cond_snd_bivariatePoissonMeasure_self`.
- **Signed difference and symmetric Skellam–Bessel identities**:
  - `Papers.arxiv_2604_13779.map_sub_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.sub_bivariatePoissonMeasure`.
  - `Papers.arxiv_2604_13779.skellamMeasure_real_singleton_natCast_self`,
    `Papers.arxiv_2604_13779.skellamMeasure_real_singleton_self`,
    `Papers.arxiv_2604_13779.skellamMeasure_real_Iio_zero_self`,
    `Papers.arxiv_2604_13779.skellamMeasure_real_Ioi_zero_self`.
  - `Papers.arxiv_2604_13779.HasLaw.measureReal_sub_eq_bivariatePoissonMeasure_self`,
    `Papers.arxiv_2604_13779.HasLaw.measureReal_lt_bivariatePoissonMeasure_self`,
    `Papers.arxiv_2604_13779.HasLaw.measureReal_gt_bivariatePoissonMeasure_self`.

## Source correspondence

- Section 4, Corollary 4.2 (parts (ii)–(iv)) and Appendix A.3:
  - Part (ii) (bivariate PGF and characterization):
    `Papers.arxiv_2604_13779.pgf_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.pgf_bivariatePoissonMeasure_factored`,
    `Papers.arxiv_2604_13779.eq_bivariatePoissonMeasure_of_pgf_eqOn`,
    `Papers.arxiv_2604_13779.hasLaw_bivariatePoissonMeasure_of_pgf`,
    `Papers.arxiv_2604_13779.hasLaw_bivariatePoissonMeasure_of_pgf_factored`,
    `Papers.arxiv_2604_13779.HasLaw.covariance_bivariatePoissonMeasure`.
  - Part (iii) (conditional law, conditional mean, and conditional variance):
    `Papers.arxiv_2604_13779.map_fst_cond_snd_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.cond_snd_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.HasLaw.integral_cond_snd_bivariatePoissonMeasure_self`,
    `Papers.arxiv_2604_13779.HasLaw.variance_cond_snd_bivariatePoissonMeasure_self`.
  - Part (iv) (Skellam–Bessel jump probabilities and strict-inequality tails):
    `Papers.arxiv_2604_13779.map_sub_bivariatePoissonMeasure`,
    `Papers.arxiv_2604_13779.skellamMeasure_real_singleton_natCast_self`,
    `Papers.arxiv_2604_13779.skellamMeasure_real_singleton_self`,
    `Papers.arxiv_2604_13779.skellamMeasure_real_Iio_zero_self`,
    `Papers.arxiv_2604_13779.skellamMeasure_real_Ioi_zero_self`,
    `Papers.arxiv_2604_13779.HasLaw.measureReal_sub_eq_bivariatePoissonMeasure_self`,
    `Papers.arxiv_2604_13779.HasLaw.measureReal_lt_bivariatePoissonMeasure_self`,
    `Papers.arxiv_2604_13779.HasLaw.measureReal_gt_bivariatePoissonMeasure_self`.

-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat ProbabilityTheory unitInterval

namespace Papers.arxiv_2604_13779

/-! ### Trivariate-reduction bivariate Poisson measure -/

/-- The bivariate Poisson distribution on `ℕ × ℕ` with excess rates `r₁, r₂ : ℝ≥0` and common-shock
rate `r₀ : ℝ≥0`, constructed by pushing the product of independent Poisson laws of rates `r₁`, `r₂`,
and `r₀` forward along `((u₁, u₂), u₀) ↦ (u₁ + u₀, u₂ + u₀)`. -/
@[nolint defsWithUnderscore]
def bivariatePoissonMeasure (r₁ r₂ r₀ : ℝ≥0) : Measure (ℕ × ℕ) :=
  (((poissonMeasure r₁).prod (poissonMeasure r₂)).prod (poissonMeasure r₀)).map
    (fun u ↦ (u.1.1 + u.2, u.1.2 + u.2))

/-- The defining trivariate-reduction formula for `bivariatePoissonMeasure`. -/
theorem bivariatePoissonMeasure_def (r₁ r₂ r₀ : ℝ≥0) :
    bivariatePoissonMeasure r₁ r₂ r₀ =
      (((poissonMeasure r₁).prod (poissonMeasure r₂)).prod (poissonMeasure r₀)).map
        (fun u ↦ (u.1.1 + u.2, u.1.2 + u.2)) :=
  (rfl)

/-- Every triple of nonnegative rates defines a bivariate Poisson probability measure. -/
instance instIsProbabilityMeasureBivariatePoissonMeasure (r₁ r₂ r₀ : ℝ≥0) :
    IsProbabilityMeasure (bivariatePoissonMeasure r₁ r₂ r₀) :=
  ⟨by rw [bivariatePoissonMeasure_def, Measure.map_apply .of_discrete MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- Swapping the two coordinates of a bivariate Poisson law exchanges the two excess rates. -/
theorem map_swap_bivariatePoissonMeasure (r₁ r₂ r₀ : ℝ≥0) :
    (bivariatePoissonMeasure r₁ r₂ r₀).map Prod.swap = bivariatePoissonMeasure r₂ r₁ r₀ := by
  have hswap : (poissonMeasure r₂).prod (poissonMeasure r₁) =
      ((poissonMeasure r₁).prod (poissonMeasure r₂)).map Prod.swap := Measure.prod_swap.symm
  rw [bivariatePoissonMeasure_def, Measure.map_map (by fun_prop) .of_discrete]
  conv_rhs =>
    rw [bivariatePoissonMeasure_def, hswap, ← Measure.map_id (μ := poissonMeasure r₀),
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map .of_discrete (by fun_prop)]
  rfl

/-- The first marginal of `bivariatePoissonMeasure r₁ r₂ r₀` is Poisson with rate `r₁ + r₀`. -/
@[simp]
theorem map_fst_bivariatePoissonMeasure (r₁ r₂ r₀ : ℝ≥0) :
    (bivariatePoissonMeasure r₁ r₂ r₀).map Prod.fst = poissonMeasure (r₁ + r₀) := by
  have hfst : ((poissonMeasure r₁).prod (poissonMeasure r₂)).map Prod.fst = poissonMeasure r₁ := by
    simp
  rw [bivariatePoissonMeasure_def, Measure.map_map (by fun_prop) .of_discrete]
  conv_rhs =>
    rw [← poissonMeasure_conv_poissonMeasure, Measure.conv, ← hfst,
      ← Measure.map_id (μ := poissonMeasure r₀),
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map .of_discrete (by fun_prop)]
  rfl

/-- The second marginal of `bivariatePoissonMeasure r₁ r₂ r₀` is Poisson with rate `r₂ + r₀`. -/
@[simp]
theorem map_snd_bivariatePoissonMeasure (r₁ r₂ r₀ : ℝ≥0) :
    (bivariatePoissonMeasure r₁ r₂ r₀).map Prod.snd = poissonMeasure (r₂ + r₀) := by
  have hsnd : (Prod.snd : ℕ × ℕ → ℕ) = Prod.fst ∘ Prod.swap := rfl
  rw [hsnd, ← Measure.map_map (by fun_prop) (by fun_prop), map_swap_bivariatePoissonMeasure,
    map_fst_bivariatePoissonMeasure]

/-- With zero common-shock rate, `bivariatePoissonMeasure` reduces to the product of independent
Poisson marginals. -/
@[simp]
theorem bivariatePoissonMeasure_zero_cov (r₁ r₂ : ℝ≥0) :
    bivariatePoissonMeasure r₁ r₂ 0 = (poissonMeasure r₁).prod (poissonMeasure r₂) := by
  rw [bivariatePoissonMeasure_def, TauCeti.Probability.poissonMeasure_zero, Measure.prod_dirac,
    Measure.map_map .of_discrete measurable_prodMk_right]
  have hid : (fun u : (ℕ × ℕ) × ℕ ↦ (u.1.1 + u.2, u.1.2 + u.2)) ∘ (fun x : ℕ × ℕ ↦ (x, 0)) = id :=
    funext fun x ↦ by simp
  rw [hid, Measure.map_id]

private lemma map_pi_finThree_poissonMeasure (r₁ r₂ r₀ : ℝ≥0) :
    (Measure.pi ![poissonMeasure r₁, poissonMeasure r₂, poissonMeasure r₀]).map
        (fun k : Fin 3 → ℕ ↦ ((k 0, k 1), k 2)) =
      ((poissonMeasure r₁).prod (poissonMeasure r₂)).prod (poissonMeasure r₀) := by
  have _ : ∀ i : Fin 3,
      SigmaFinite (![poissonMeasure r₁, poissonMeasure r₂, poissonMeasure r₀] i) :=
    fun i ↦ by fin_cases i <;> dsimp <;> infer_instance
  apply Measure.ext_of_singleton
  rintro ⟨⟨a, b⟩, c⟩
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _)]
  have hpre : (fun k : Fin 3 → ℕ ↦ ((k 0, k 1), k 2)) ⁻¹' {((a, b), c)} = {![a, b, c]} := by
    ext k
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, funext_iff]
    constructor
    · rintro ⟨⟨h₀, h₁⟩, h₂⟩ i
      fin_cases i <;> assumption
    · intro hk
      exact ⟨⟨hk 0, hk 1⟩, hk 2⟩
  have hsng : ({((a, b), c)} : Set ((ℕ × ℕ) × ℕ)) = ({a} ×ˢ {b}) ×ˢ {c} := by
    ext ⟨⟨x, y⟩, z⟩
    simp
  rw [hpre, Measure.pi_singleton, Fin.prod_univ_three, hsng, Measure.prod_prod, Measure.prod_prod]
  simp [mul_assoc]

/-- **Trivariate reduction**: if `U₁`, `U₂`, and `U₀` are mutually independent Poisson random
variables with rates `r₁`, `r₂`, and `r₀`, then `(U₁ + U₀, U₂ + U₀)` has law
`bivariatePoissonMeasure r₁ r₂ r₀`. -/
theorem iIndepFun.hasLaw_bivariatePoissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U₁ U₂ U₀ : Ω → ℕ} {r₁ r₂ r₀ : ℝ≥0}
    (hIndep : iIndepFun ![U₁, U₂, U₀] P)
    (hU₁ : HasLaw U₁ (poissonMeasure r₁) P)
    (hU₂ : HasLaw U₂ (poissonMeasure r₂) P)
    (hU₀ : HasLaw U₀ (poissonMeasure r₀) P) :
    HasLaw (fun ω ↦ (U₁ ω + U₀ ω, U₂ ω + U₀ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P := by
  have hlaw : ∀ i : Fin 3,
      HasLaw (![U₁, U₂, U₀] i) (![poissonMeasure r₁, poissonMeasure r₂, poissonMeasure r₀] i) P :=
    fun i ↦ by fin_cases i <;> assumption
  have hpi := hIndep.hasLaw_pi hlaw
  have hpush : HasLaw (fun k : Fin 3 → ℕ ↦ (k 0 + k 2, k 1 + k 2))
      (bivariatePoissonMeasure r₁ r₂ r₀)
      (Measure.pi ![poissonMeasure r₁, poissonMeasure r₂, poissonMeasure r₀]) := by
    refine ⟨.of_discrete, ?_⟩
    rw [bivariatePoissonMeasure_def, ← map_pi_finThree_poissonMeasure,
      Measure.map_map .of_discrete .of_discrete]
    rfl
  simpa [Function.comp_def] using hpush.comp hpi

/-! ### Bivariate probability-generating function, Laplace uniqueness, and covariance -/

private lemma integrable_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    Integrable (fun n : ℕ ↦ z ^ n) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa [Real.norm_eq_abs, abs_pow] using
    (TauCeti.Probability.hasSum_pow_poissonMeasure r |z|).summable

/-- Every monomial `u₁ ^ p.1 * u₂ ^ p.2` is integrable against `bivariatePoissonMeasure r₁ r₂ r₀`
for all real arguments `u₁, u₂ : ℝ`. -/
theorem integrable_pow_mul_pow_bivariatePoissonMeasure (r₁ r₂ r₀ : ℝ≥0) (u₁ u₂ : ℝ) :
    Integrable (fun p : ℕ × ℕ ↦ u₁ ^ p.1 * u₂ ^ p.2) (bivariatePoissonMeasure r₁ r₂ r₀) := by
  rw [bivariatePoissonMeasure_def, integrable_map_measure .of_discrete .of_discrete]
  have h := ((integrable_pow_poissonMeasure r₁ u₁).mul_prod
    (integrable_pow_poissonMeasure r₂ u₂)).mul_prod
    (integrable_pow_poissonMeasure r₀ (u₁ * u₂))
  refine h.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [pow_add, pow_add, mul_pow]
  ring

/-- The bivariate probability-generating function of `bivariatePoissonMeasure r₁ r₂ r₀` evaluated
at any `(u₁, u₂) ∈ ℝ × ℝ`. -/
theorem pgf_bivariatePoissonMeasure (r₁ r₂ r₀ : ℝ≥0) (u₁ u₂ : ℝ) :
    ∫ p, u₁ ^ p.1 * u₂ ^ p.2 ∂bivariatePoissonMeasure r₁ r₂ r₀ =
      Real.exp ((r₁ : ℝ) * (u₁ - 1) + (r₂ : ℝ) * (u₂ - 1) + (r₀ : ℝ) * (u₁ * u₂ - 1)) := by
  have hpgf (r : ℝ≥0) (z : ℝ) :
      ∫ n : ℕ, z ^ n ∂poissonMeasure r = Real.exp ((r : ℝ) * (z - 1)) := by
    simpa [TauCeti.Probability.pgf_def] using TauCeti.Probability.pgf_poissonMeasure r z
  rw [bivariatePoissonMeasure_def, integral_map .of_discrete .of_discrete]
  have hfun : (fun u : (ℕ × ℕ) × ℕ ↦ u₁ ^ (u.1.1 + u.2) * u₂ ^ (u.1.2 + u.2)) =
      fun u ↦ (u₁ ^ u.1.1 * u₂ ^ u.1.2) * (u₁ * u₂) ^ u.2 := by
    funext u
    rw [pow_add, pow_add, mul_pow]
    ring
  rw [hfun, integral_prod_mul (fun q : ℕ × ℕ ↦ u₁ ^ q.1 * u₂ ^ q.2)
    (fun n : ℕ ↦ (u₁ * u₂) ^ n),
    integral_prod_mul (fun n : ℕ ↦ u₁ ^ n) (fun n : ℕ ↦ u₂ ^ n),
    hpgf, hpgf, hpgf, ← Real.exp_add, ← Real.exp_add]

/-- Factored marginal-and-covariance form of the bivariate probability-generating function of
`bivariatePoissonMeasure r₁ r₂ r₀` at any `(u₁, u₂) ∈ ℝ × ℝ`. -/
theorem pgf_bivariatePoissonMeasure_factored (r₁ r₂ r₀ : ℝ≥0) (u₁ u₂ : ℝ) :
    ∫ p, u₁ ^ p.1 * u₂ ^ p.2 ∂bivariatePoissonMeasure r₁ r₂ r₀ =
      Real.exp ((r₁ + r₀ : ℝ) * (u₁ - 1) + (r₂ + r₀ : ℝ) * (u₂ - 1) +
        (r₀ : ℝ) * (u₁ - 1) * (u₂ - 1)) := by
  rw [pgf_bivariatePoissonMeasure]
  congr 1
  ring

private lemma lintegral_exp_neg_pow_map_pair {ρ : Measure (ℕ × ℕ)} [IsFiniteMeasure ρ]
    (n : Fin 2 → ℕ) :
    ∫⁻ x, ∏ i : Fin 2, EReal.exp (-(x i : EReal)) ^ n i
        ∂ρ.map (fun p : ℕ × ℕ ↦ ![((p.1 : ℕ) : ℝ≥0∞), ((p.2 : ℕ) : ℝ≥0∞)]) =
      ENNReal.ofReal
        (∫ p, Real.exp (-(n 0 : ℝ)) ^ p.1 * Real.exp (-(n 1 : ℝ)) ^ p.2 ∂ρ) := by
  let e : ℕ × ℕ → Fin 2 → ℝ≥0∞ := fun p ↦ ![((p.1 : ℕ) : ℝ≥0∞), ((p.2 : ℕ) : ℝ≥0∞)]
  have he : Measurable e := .of_discrete
  have hm : Measurable (fun x : Fin 2 → ℝ≥0∞ ↦ ∏ i : Fin 2, EReal.exp (-(x i : EReal)) ^ n i) := by
    fun_prop
  rw [lintegral_map' hm.aemeasurable he.aemeasurable]
  have hterm (k m : ℕ) :
      EReal.exp (-(((k : ℕ) : ℝ≥0∞) : EReal)) ^ m =
        ENNReal.ofReal (Real.exp (-(m : ℝ)) ^ k) := by
    have hcast : -(((k : ℕ) : ℝ≥0∞) : EReal) = ((-(k : ℝ) : ℝ) : EReal) := by simp
    rw [hcast, EReal.exp_coe, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
    congr 2
    ring
  have hprod (p : ℕ × ℕ) :
      (∏ i : Fin 2, EReal.exp (-((e p i : ℝ≥0∞) : EReal)) ^ n i) =
        ENNReal.ofReal (Real.exp (-(n 0 : ℝ)) ^ p.1 * Real.exp (-(n 1 : ℝ)) ^ p.2) := by
    rw [Fin.prod_univ_two]
    dsimp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hterm, hterm, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hprod]
  have hu₀ : Real.exp (-(n 0 : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (n 0)])
  have hu₁ : Real.exp (-(n 1 : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (n 1)])
  have hint : Integrable (fun p : ℕ × ℕ ↦
      Real.exp (-(n 0 : ℝ)) ^ p.1 * Real.exp (-(n 1 : ℝ)) ^ p.2) ρ := by
    refine (integrable_const (1 : ℝ)).mono' .of_discrete (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa only [mul_one] using mul_le_mul (pow_le_one₀ (by positivity) hu₀)
      (pow_le_one₀ (by positivity) hu₁) (by positivity) zero_le_one
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)).symm

/-- A finite measure on `ℕ × ℕ` whose bivariate probability-generating function on
`(0, 1] × (0, 1]` agrees with that of `bivariatePoissonMeasure r₁ r₂ r₀` is equal to
`bivariatePoissonMeasure r₁ r₂ r₀`. -/
theorem eq_bivariatePoissonMeasure_of_pgf_eqOn {μ : Measure (ℕ × ℕ)} [IsFiniteMeasure μ]
    {r₁ r₂ r₀ : ℝ≥0}
    (h : ∀ u₁ ∈ Ioc (0 : ℝ) 1, ∀ u₂ ∈ Ioc (0 : ℝ) 1,
      ∫ p, u₁ ^ p.1 * u₂ ^ p.2 ∂μ =
        Real.exp ((r₁ : ℝ) * (u₁ - 1) + (r₂ : ℝ) * (u₂ - 1) + (r₀ : ℝ) * (u₁ * u₂ - 1))) :
    μ = bivariatePoissonMeasure r₁ r₂ r₀ := by
  let e : ℕ × ℕ → Fin 2 → ℝ≥0∞ := fun p ↦ ![((p.1 : ℕ) : ℝ≥0∞), ((p.2 : ℕ) : ℝ≥0∞)]
  have he_meas : Measurable e := .of_discrete
  have he_inj : Function.Injective e := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    have h₀ : ((a₁ : ℕ) : ℝ≥0∞) = ((a₂ : ℕ) : ℝ≥0∞) := congrFun hab 0
    have h₁ : ((b₁ : ℕ) : ℝ≥0∞) = ((b₂ : ℕ) : ℝ≥0∞) := congrFun hab 1
    exact Prod.ext (Nat.cast_injective h₀) (Nat.cast_injective h₁)
  have hmap : μ.map e = (bivariatePoissonMeasure r₁ r₂ r₀).map e := by
    have _ : IsFiniteMeasure (μ.map e) := μ.isFiniteMeasure_map e
    have _ : IsFiniteMeasure ((bivariatePoissonMeasure r₁ r₂ r₀).map e) :=
      (bivariatePoissonMeasure r₁ r₂ r₀).isFiniteMeasure_map e
    refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun n ↦ ?_
    rw [lintegral_exp_neg_pow_map_pair, lintegral_exp_neg_pow_map_pair]
    have hu₁ : Real.exp (-(n 0 : ℝ)) ∈ Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (n 0)])⟩
    have hu₂ : Real.exp (-(n 1 : ℝ)) ∈ Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (n 1)])⟩
    rw [h _ hu₁ _ hu₂, pgf_bivariatePoissonMeasure]
  apply Measure.ext_of_singleton
  intro p
  have hs : MeasurableSet ({e p} : Set (Fin 2 → ℝ≥0∞)) := by
    have hpi : ({e p} : Set (Fin 2 → ℝ≥0∞)) = Set.univ.pi fun i ↦ {e p i} := by
      ext x
      simp [funext_iff]
    rw [hpi]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton _
  have hpre : e ⁻¹' {e p} = {p} := by
    ext q
    simp [he_inj.eq_iff]
  have hp := congrArg (fun ν : Measure (Fin 2 → ℝ≥0∞) ↦ ν {e p}) hmap
  simpa only [Measure.map_apply he_meas hs, hpre] using hp

/-- Two almost-everywhere measurable count random variables whose joint probability-generating
function on `(0, 1] × (0, 1]` matches the trivariate-reduction formula have joint law
`bivariatePoissonMeasure r₁ r₂ r₀`. -/
theorem hasLaw_bivariatePoissonMeasure_of_pgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X₁ X₂ : Ω → ℕ} {r₁ r₂ r₀ : ℝ≥0}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (h : ∀ u₁ ∈ Ioc (0 : ℝ) 1, ∀ u₂ ∈ Ioc (0 : ℝ) 1,
      ∫ ω, u₁ ^ X₁ ω * u₂ ^ X₂ ω ∂P =
        Real.exp ((r₁ : ℝ) * (u₁ - 1) + (r₂ : ℝ) * (u₂ - 1) + (r₀ : ℝ) * (u₁ * u₂ - 1))) :
    HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P := by
  have hpair : AEMeasurable (fun ω ↦ (X₁ ω, X₂ ω)) P := hX₁.prodMk hX₂
  have _ : IsFiniteMeasure (P.map (fun ω ↦ (X₁ ω, X₂ ω))) := P.isFiniteMeasure_map _
  refine ⟨hpair, eq_bivariatePoissonMeasure_of_pgf_eqOn fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  rw [integral_map hpair .of_discrete]
  exact h u₁ hu₁ u₂ hu₂

/-- Factored form of `hasLaw_bivariatePoissonMeasure_of_pgf` matching the marginal-and-covariance
bivariate PGF parameterization. -/
theorem hasLaw_bivariatePoissonMeasure_of_pgf_factored {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X₁ X₂ : Ω → ℕ} {r₁ r₂ r₀ : ℝ≥0}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (h : ∀ u₁ ∈ Ioc (0 : ℝ) 1, ∀ u₂ ∈ Ioc (0 : ℝ) 1,
      ∫ ω, u₁ ^ X₁ ω * u₂ ^ X₂ ω ∂P =
        Real.exp ((r₁ + r₀ : ℝ) * (u₁ - 1) + (r₂ + r₀ : ℝ) * (u₂ - 1) +
          (r₀ : ℝ) * (u₁ - 1) * (u₂ - 1))) :
    HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P := by
  refine hasLaw_bivariatePoissonMeasure_of_pgf hX₁ hX₂ fun u₁ hu₁ u₂ hu₂ ↦ ?_
  rw [h u₁ hu₁ u₂ hu₂]
  congr 1
  ring

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {r₁ r₂ r₀ : ℝ≥0}

/-- If `(X₁, X₂)` has law `bivariatePoissonMeasure r₁ r₂ r₀`, then `X₁` has marginal law
`poissonMeasure (r₁ + r₀)`. -/
theorem HasLaw.fst_bivariatePoissonMeasure
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P) :
    HasLaw X₁ (poissonMeasure (r₁ + r₀)) P :=
  (⟨by fun_prop, map_fst_bivariatePoissonMeasure r₁ r₂ r₀⟩ :
    HasLaw Prod.fst (poissonMeasure (r₁ + r₀)) (bivariatePoissonMeasure r₁ r₂ r₀)).fun_comp h

/-- If `(X₁, X₂)` has law `bivariatePoissonMeasure r₁ r₂ r₀`, then `X₂` has marginal law
`poissonMeasure (r₂ + r₀)`. -/
theorem HasLaw.snd_bivariatePoissonMeasure
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P) :
    HasLaw X₂ (poissonMeasure (r₂ + r₀)) P :=
  (⟨by fun_prop, map_snd_bivariatePoissonMeasure r₁ r₂ r₀⟩ :
    HasLaw Prod.snd (poissonMeasure (r₂ + r₀)) (bivariatePoissonMeasure r₁ r₂ r₀)).fun_comp h

/-- The real cast of the first coordinate of a bivariate Poisson pair belongs to `L²`. -/
theorem HasLaw.memLp_two_fst_bivariatePoissonMeasure
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P) :
    MemLp (fun ω ↦ (X₁ ω : ℝ)) 2 P := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, r₁ + r₀) (poissonMeasure (r₁ + r₀)) :=
    ⟨.of_discrete, rfl⟩
  exact (hcast.fun_comp (HasLaw.fst_bivariatePoissonMeasure h)).memLp
    (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (r₁ + r₀) 2)

/-- The real cast of the second coordinate of a bivariate Poisson pair belongs to `L²`. -/
theorem HasLaw.memLp_two_snd_bivariatePoissonMeasure
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P) :
    MemLp (fun ω ↦ (X₂ ω : ℝ)) 2 P := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, r₂ + r₀) (poissonMeasure (r₂ + r₀)) :=
    ⟨.of_discrete, rfl⟩
  exact (hcast.fun_comp (HasLaw.snd_bivariatePoissonMeasure h)).memLp
    (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (r₂ + r₀) 2)

/-- The covariance between the two coordinates under `bivariatePoissonMeasure r₁ r₂ r₀` equals the
common-shock rate `r₀`. -/
theorem covariance_fst_snd_bivariatePoissonMeasure (r₁ r₂ r₀ : ℝ≥0) :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
      bivariatePoissonMeasure r₁ r₂ r₀] = (r₀ : ℝ) := by
  let ν := ((poissonMeasure r₁).prod (poissonMeasure r₂)).prod (poissonMeasure r₀)
  have hcastLp (r : ℝ≥0) : MemLp (Nat.cast : ℕ → ℝ) 2 (poissonMeasure r) :=
    (⟨.of_discrete, rfl⟩ : HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, r) (poissonMeasure r)).memLp
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2)
  have hL₁₂ : HasLaw (Prod.fst : (ℕ × ℕ) × ℕ → ℕ × ℕ)
      ((poissonMeasure r₁).prod (poissonMeasure r₂)) ν := measurePreserving_fst.hasLaw
  have hL₁ : MemLp (fun u : (ℕ × ℕ) × ℕ ↦ (u.1.1 : ℝ)) 2 ν :=
    ((hcastLp r₁).comp_fst (poissonMeasure r₂)).comp_fst (poissonMeasure r₀)
  have hL₂ : MemLp (fun u : (ℕ × ℕ) × ℕ ↦ (u.1.2 : ℝ)) 2 ν :=
    ((hcastLp r₂).comp_snd (poissonMeasure r₁)).comp_fst (poissonMeasure r₀)
  have hL₀ : MemLp (fun u : (ℕ × ℕ) × ℕ ↦ (u.2 : ℝ)) 2 ν :=
    (hcastLp r₀).comp_snd ((poissonMeasure r₁).prod (poissonMeasure r₂))
  rw [bivariatePoissonMeasure_def, covariance_map_fun .of_discrete .of_discrete .of_discrete]
  have hsum₁ : (fun u : (ℕ × ℕ) × ℕ ↦ ((u.1.1 + u.2 : ℕ) : ℝ)) =
      (fun u ↦ (u.1.1 : ℝ)) + (fun u ↦ (u.2 : ℝ)) := by
    funext u
    simp
  have hsum₂ : (fun u : (ℕ × ℕ) × ℕ ↦ ((u.1.2 + u.2 : ℕ) : ℝ)) =
      (fun u ↦ (u.1.2 : ℝ)) + (fun u ↦ (u.2 : ℝ)) := by
    funext u
    simp
  rw [hsum₁, hsum₂, covariance_add_left hL₁ hL₀ (hL₂.add hL₀),
    covariance_add_right hL₁ hL₂ hL₀, covariance_add_right hL₀ hL₂ hL₀]
  have hc₁₂ : cov[fun u : (ℕ × ℕ) × ℕ ↦ (u.1.1 : ℝ), fun u ↦ (u.1.2 : ℝ); ν] = 0 := by
    rw [hL₁₂.covariance_fun_comp (f := fun q : ℕ × ℕ ↦ (q.1 : ℝ))
      (g := fun q : ℕ × ℕ ↦ (q.2 : ℝ)) .of_discrete .of_discrete]
    exact covariance_fst_snd_prod (hcastLp r₁) (hcastLp r₂)
  have hc₁₀ : cov[fun u : (ℕ × ℕ) × ℕ ↦ (u.1.1 : ℝ), fun u ↦ (u.2 : ℝ); ν] = 0 :=
    covariance_fst_snd_prod ((hcastLp r₁).comp_fst (poissonMeasure r₂)) (hcastLp r₀)
  have hc₀₂ : cov[fun u : (ℕ × ℕ) × ℕ ↦ (u.2 : ℝ), fun u ↦ (u.1.2 : ℝ); ν] = 0 := by
    rw [covariance_comm]
    exact covariance_fst_snd_prod ((hcastLp r₂).comp_snd (poissonMeasure r₁)) (hcastLp r₀)
  have hc₀₀ : cov[fun u : (ℕ × ℕ) × ℕ ↦ (u.2 : ℝ), fun u ↦ (u.2 : ℝ); ν] = (r₀ : ℝ) := by
    rw [covariance_self hL₀.aemeasurable]
    have hlaw₀ : HasLaw (fun u : (ℕ × ℕ) × ℕ ↦ (u.2 : ℝ)) Po(ℝ, r₀) ν :=
      (⟨.of_discrete, rfl⟩ : HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, r₀) (poissonMeasure r₀)).fun_comp
        measurePreserving_snd.hasLaw
    exact TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hlaw₀
  rw [hc₁₂, hc₁₀, hc₀₂, hc₀₀]
  ring

/-- If `(X₁, X₂)` has law `bivariatePoissonMeasure r₁ r₂ r₀`, then `cov[X₁, X₂; P] = r₀`. -/
theorem HasLaw.covariance_bivariatePoissonMeasure
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P) :
    cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] = (r₀ : ℝ) := by
  rw [h.covariance_fun_comp (f := fun p : ℕ × ℕ ↦ (p.1 : ℝ))
    (g := fun p : ℕ × ℕ ↦ (p.2 : ℝ)) .of_discrete .of_discrete]
  exact covariance_fst_snd_bivariatePoissonMeasure r₁ r₂ r₀

end Moments

/-! ### Conditional distribution, conditional mean, and conditional variance -/

/-- The binomial success-probability parameter `r₀ / (r₂ + r₀) ∈ [0, 1]` governing the conditional
distribution of the common shock given the second coordinate of `bivariatePoissonMeasure r₁ r₂ r₀`.
At `r₂ = r₀ = 0`, division totalization evaluates to `0 ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
def bivPoissonCondParam (r₂ r₀ : ℝ≥0) : unitInterval :=
  ⟨(r₀ : ℝ) / (r₂ + r₀ : ℝ),
    div_nonneg r₀.coe_nonneg (by positivity),
    div_le_one_of_le₀ (by linarith [r₂.coe_nonneg]) (by positivity)⟩

/-- Defining subtype formula for `bivPoissonCondParam`. -/
theorem bivPoissonCondParam_def (r₂ r₀ : ℝ≥0) :
    bivPoissonCondParam r₂ r₀ =
      ⟨(r₀ : ℝ) / (r₂ + r₀ : ℝ),
        div_nonneg r₀.coe_nonneg (by positivity),
        div_le_one_of_le₀ (by linarith [r₂.coe_nonneg]) (by positivity)⟩ :=
  (rfl)

/-- Real coercion of `bivPoissonCondParam r₂ r₀`. -/
@[simp]
theorem coe_bivPoissonCondParam (r₂ r₀ : ℝ≥0) :
    (bivPoissonCondParam r₂ r₀ : ℝ) = (r₀ : ℝ) / (r₂ + r₀ : ℝ) :=
  (rfl)

/-- When the second marginal rate `r₂ + r₀` is positive, every fibre `Prod.snd ⁻¹' {x}` has
nonzero mass under `bivariatePoissonMeasure r₁ r₂ r₀`. -/
theorem bivariatePoissonMeasure_preimage_snd_ne_zero (r₁ : ℝ≥0) {r₂ r₀ : ℝ≥0}
    (hr : 0 < r₂ + r₀) (x : ℕ) :
    bivariatePoissonMeasure r₁ r₂ r₀ (Prod.snd ⁻¹' {x}) ≠ 0 := by
  rw [← Measure.map_apply measurable_snd (measurableSet_singleton x),
    map_snd_bivariatePoissonMeasure, TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff]
  exact Or.inl hr.ne'

private lemma cond_prod_univ_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] [SFinite μ] (ν : Measure β) [SFinite ν] (s : Set β) :
    (μ.prod ν)[|Set.univ ×ˢ s] = μ.prod (ν[|s]) := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_prod, measure_univ, one_mul,
    ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_smul_right]

private lemma map_snd_cond_add_poissonMeasure {r₂ r₀ : ℝ≥0} (hr : 0 < r₂ + r₀) (x : ℕ) :
    (((poissonMeasure r₂).prod (poissonMeasure r₀))[|{q : ℕ × ℕ | q.1 + q.2 = x}]).map Prod.snd =
      Bin(x, bivPoissonCondParam r₂ r₀) := by
  let w : Fin 2 →₀ ℝ≥0 := Finsupp.equivFunOnFinite.symm ![r₂ / (r₂ + r₀), r₀ / (r₂ + r₀)]
  have hw_tot : w.sum (fun _ a ↦ a) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp [w, ← add_div, div_self hr.ne']
  let p : StdSimplex ℝ≥0 (Fin 2) := ⟨w, zero_le, hw_tot⟩
  have hp : ∀ i : Fin 2, p.weights i = (![r₂, r₀] i) / ∑ j : Fin 2, ![r₂, r₀] j := by
    rw [Fin.forall_fin_two]
    simp [p, w, Fin.sum_univ_two]
  have hpi_eq : (![poissonMeasure r₂, poissonMeasure r₀] : Fin 2 → Measure ℕ) =
      fun i ↦ poissonMeasure (![r₂, r₀] i) := by
    ext i
    fin_cases i <;> rfl
  have hfin : HasLaw MeasurableEquiv.finTwoArrow
      ((poissonMeasure r₂).prod (poissonMeasure r₀))
      (Measure.pi fun i ↦ poissonMeasure (![r₂, r₀] i)) := by
    rw [← hpi_eq]
    exact (measurePreserving_finTwoArrow_vec (poissonMeasure r₂) (poissonMeasure r₀)).hasLaw
  have hcond := hfin.cond (s := {q : ℕ × ℕ | q.1 + q.2 = x}) .of_discrete
  have hpre : MeasurableEquiv.finTwoArrow ⁻¹' {q : ℕ × ℕ | q.1 + q.2 = x} =
      {k : Fin 2 → ℕ | ∑ i : Fin 2, k i = x} := by
    ext k
    simp [Fin.sum_univ_two]
  rw [hpre, TauCeti.Probability.cond_pi_poissonMeasure p hp x] at hcond
  rw [← hcond.map_eq, Measure.map_map measurable_snd (MeasurableEquiv.measurable _)]
  have hcomp : Prod.snd ∘ (MeasurableEquiv.finTwoArrow : (Fin 2 → ℕ) ≃ᵐ ℕ × ℕ) =
      fun k : Fin 2 → ℕ ↦ k 1 := rfl
  rw [hcomp, TauCeti.Probability.map_eval_multinomialMeasure]
  congr 1
  ext
  simp [p, w, NNReal.coe_div, NNReal.coe_add]

/-- Conditioning `bivariatePoissonMeasure r₁ r₂ r₀` on the second coordinate taking value `x`
(when `0 < r₂ + r₀`) and projecting onto the first coordinate yields the convolution
`Po(r₁) ∗ Bin(x, r₀ / (r₂ + r₀))`. -/
theorem map_fst_cond_snd_bivariatePoissonMeasure (r₁ : ℝ≥0) {r₂ r₀ : ℝ≥0}
    (hr : 0 < r₂ + r₀) (x : ℕ) :
    ((bivariatePoissonMeasure r₁ r₂ r₀)[|Prod.snd ⁻¹' {x}]).map Prod.fst =
      poissonMeasure r₁ ∗ Bin(x, bivPoissonCondParam r₂ r₀) := by
  let μ₁ := poissonMeasure r₁
  let μ₂₀ := (poissonMeasure r₂).prod (poissonMeasure r₀)
  let f : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun z ↦ (z.1 + z.2.2, z.2.1 + z.2.2)
  have hf_law : HasLaw f (bivariatePoissonMeasure r₁ r₂ r₀) (μ₁.prod μ₂₀) := by
    refine ⟨.of_discrete, ?_⟩
    rw [bivariatePoissonMeasure_def, ← Measure.prodAssoc_prod,
      Measure.map_map .of_discrete (MeasurableEquiv.measurable _)]
    rfl
  have hcond := hf_law.cond (s := Prod.snd ⁻¹' {x}) .of_discrete
  have hpre : f ⁻¹' (Prod.snd ⁻¹' {x}) = Set.univ ×ˢ {q : ℕ × ℕ | q.1 + q.2 = x} := by
    ext ⟨a, b, c⟩
    simp [f]
  rw [hpre, cond_prod_univ_left] at hcond
  rw [← hcond.map_eq, Measure.map_map measurable_fst .of_discrete]
  have hdecomp : Prod.fst ∘ f = (fun q : ℕ × ℕ ↦ q.1 + q.2) ∘ Prod.map id Prod.snd := rfl
  rw [hdecomp, ← Measure.map_map .of_discrete (measurable_id.prodMap measurable_snd),
    ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
    map_snd_cond_add_poissonMeasure hr x, Measure.conv]

section ConditionalRV

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {r₁ r₂ r₀ : ℝ≥0}

/-- If `(X₁, X₂)` has law `bivariatePoissonMeasure r₁ r₂ r₀` with `0 < r₂ + r₀`, then every event
`{X₂ = x}` has nonzero probability. -/
theorem HasLaw.preimage_snd_ne_zero_bivariatePoissonMeasure
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P)
    (hr : 0 < r₂ + r₀) (x : ℕ) :
    P (X₂ ⁻¹' {x}) ≠ 0 := by
  have heq := h.measure_eq (p := fun p : ℕ × ℕ ↦ p.2 = x) .of_discrete
  simpa only [Set.preimage_singleton] using
    heq.trans_ne (bivariatePoissonMeasure_preimage_snd_ne_zero r₁ hr x)

/-- Conditional law of `X₁` given `X₂ = x` for a bivariate Poisson pair `(X₁, X₂)` when
`0 < r₂ + r₀`: `X₁ | X₂ = x` follows `Po(r₁) ∗ Bin(x, r₀ / (r₂ + r₀))`. -/
theorem HasLaw.cond_snd_bivariatePoissonMeasure
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P)
    (hr : 0 < r₂ + r₀) (x : ℕ) :
    HasLaw X₁ (poissonMeasure r₁ ∗ Bin(x, bivPoissonCondParam r₂ r₀)) P[|X₂ ← x] := by
  have hcond := h.cond (s := Prod.snd ⁻¹' {x}) .of_discrete
  have hfst : HasLaw (Prod.fst : ℕ × ℕ → ℕ)
      (poissonMeasure r₁ ∗ Bin(x, bivPoissonCondParam r₂ r₀))
      ((bivariatePoissonMeasure r₁ r₂ r₀)[|Prod.snd ⁻¹' {x}]) :=
    ⟨by fun_prop, map_fst_cond_snd_bivariatePoissonMeasure r₁ hr x⟩
  exact hfst.fun_comp hcond

private lemma integral_natCast_poisson_conv_binomial (r₁ : ℝ≥0) (x : ℕ) (p : unitInterval) :
    ∫ n : ℕ, (n : ℝ) ∂(poissonMeasure r₁ ∗ Bin(x, p)) = (r₁ : ℝ) + (p : ℝ) * (x : ℝ) := by
  let ν := (poissonMeasure r₁).prod Bin(x, p)
  rw [Measure.conv, integral_map .of_discrete .of_discrete]
  have hlaw₁ : HasLaw (fun q : ℕ × ℕ ↦ (q.1 : ℝ)) Po(ℝ, r₁) ν :=
    (⟨.of_discrete, rfl⟩ : HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, r₁) (poissonMeasure r₁)).fun_comp
      measurePreserving_fst.hasLaw
  have hlaw₂ : HasLaw (fun q : ℕ × ℕ ↦ (q.2 : ℝ)) Bin(ℝ, x, p) ν :=
    (⟨.of_discrete, rfl⟩ : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, x, p) Bin(x, p)).fun_comp
      measurePreserving_snd.hasLaw
  have hU : Integrable (fun q : ℕ × ℕ ↦ (q.1 : ℝ)) ν :=
    (hlaw₁.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure r₁ 2)).integrable one_le_two
  have hV : Integrable (fun q : ℕ × ℕ ↦ (q.2 : ℝ)) ν :=
    hlaw₂.integrable (integrable_map_cast_binomial _)
  simp_rw [Nat.cast_add]
  rw [integral_add hU hV,
    TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw₁,
    integral_of_hasLaw_binomial hlaw₂]

private lemma variance_natCast_poisson_conv_binomial (r₁ : ℝ≥0) (x : ℕ) (p : unitInterval) :
    Var[fun n : ℕ ↦ (n : ℝ); poissonMeasure r₁ ∗ Bin(x, p)] =
      (r₁ : ℝ) + (p : ℝ) * (1 - (p : ℝ)) * (x : ℝ) := by
  let ν := (poissonMeasure r₁).prod Bin(x, p)
  rw [Measure.conv, variance_map .of_discrete .of_discrete]
  have hlaw₁ : HasLaw (fun q : ℕ × ℕ ↦ (q.1 : ℝ)) Po(ℝ, r₁) ν :=
    (⟨.of_discrete, rfl⟩ : HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, r₁) (poissonMeasure r₁)).fun_comp
      measurePreserving_fst.hasLaw
  have hlaw₂ : HasLaw (fun q : ℕ × ℕ ↦ (q.2 : ℝ)) Bin(ℝ, x, p) ν :=
    (⟨.of_discrete, rfl⟩ : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, x, p) Bin(x, p)).fun_comp
      measurePreserving_snd.hasLaw
  have hLp₁ : MemLp (fun q : ℕ × ℕ ↦ (q.1 : ℝ)) 2 ν :=
    hlaw₁.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure r₁ 2)
  have hLp₂ : MemLp (fun q : ℕ × ℕ ↦ (q.2 : ℝ)) 2 ν :=
    hlaw₂.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_map_cast_binomial _))
  have hind : (fun q : ℕ × ℕ ↦ (q.1 : ℝ)) ⟂ᵢ[ν] (fun q : ℕ × ℕ ↦ (q.2 : ℝ)) :=
    indepFun_prod₀ (X := (Nat.cast : ℕ → ℝ)) (Y := (Nat.cast : ℕ → ℝ)) .of_discrete .of_discrete
  have hadd : ((Nat.cast : ℕ → ℝ) ∘ fun q : ℕ × ℕ ↦ q.1 + q.2) =
      (fun q ↦ (q.1 : ℝ)) + (fun q ↦ (q.2 : ℝ)) := by
    funext q
    simp
  rw [hadd, hind.variance_add hLp₁ hLp₂,
    TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hlaw₁,
    TauCeti.Probability.variance_of_hasLaw_binomial hlaw₂]

/-- Conditional expectation of `X₁` given `X₂ = x` for a bivariate Poisson pair `(X₁, X₂)` when
`0 < r₂ + r₀`. -/
theorem HasLaw.integral_cond_snd_bivariatePoissonMeasure
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P)
    (hr : 0 < r₂ + r₀) (x : ℕ) :
    ∫ ω, (X₁ ω : ℝ) ∂P[|X₂ ← x] = (r₁ : ℝ) + ((r₀ : ℝ) / (r₂ + r₀ : ℝ)) * (x : ℝ) := by
  have hcond := HasLaw.cond_snd_bivariatePoissonMeasure h hr x
  rw [← Function.comp_def (Nat.cast : ℕ → ℝ) X₁, hcond.integral_comp .of_discrete,
    integral_natCast_poisson_conv_binomial, coe_bivPoissonCondParam]

/-- Conditional variance of `X₁` given `X₂ = x` for a bivariate Poisson pair `(X₁, X₂)` when
`0 < r₂ + r₀`. -/
theorem HasLaw.variance_cond_snd_bivariatePoissonMeasure
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P)
    (hr : 0 < r₂ + r₀) (x : ℕ) :
    Var[fun ω ↦ (X₁ ω : ℝ); P[|X₂ ← x]] =
      (r₁ : ℝ) + ((r₀ : ℝ) / (r₂ + r₀ : ℝ)) * (1 - (r₀ : ℝ) / (r₂ + r₀ : ℝ)) * (x : ℝ) := by
  have hcond := HasLaw.cond_snd_bivariatePoissonMeasure h hr x
  have hvar : Var[fun ω ↦ (X₁ ω : ℝ); P[|X₂ ← x]] =
      Var[fun n : ℕ ↦ (n : ℝ); poissonMeasure r₁ ∗ Bin(x, bivPoissonCondParam r₂ r₀)] := by
    rw [← hcond.map_eq, variance_map .of_discrete hcond.aemeasurable]
    rfl
  rw [hvar, variance_natCast_poisson_conv_binomial, coe_bivPoissonCondParam]

end ConditionalRV

section ConditionalSymmetric

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {r r₀ : ℝ≥0}

/-- Symmetric-marginal conditional expectation formula for a bivariate Poisson pair `(X₁, X₂)`
with common excess rate `r` and positive marginal rate `r + r₀`, expressed in terms of the
marginal mean `r + r₀` and correlation `r₀ / (r + r₀)`. -/
theorem HasLaw.integral_cond_snd_bivariatePoissonMeasure_self
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r r r₀) P)
    (hr : 0 < r + r₀) (x : ℕ) :
    ∫ ω, (X₁ ω : ℝ) ∂P[|X₂ ← x] =
      (r + r₀ : ℝ) * (1 - (r₀ : ℝ) / (r + r₀ : ℝ)) + ((r₀ : ℝ) / (r + r₀ : ℝ)) * (x : ℝ) := by
  rw [HasLaw.integral_cond_snd_bivariatePoissonMeasure h hr x]
  have hne : ((r : ℝ) + (r₀ : ℝ)) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

/-- Symmetric-marginal conditional variance formula for a bivariate Poisson pair `(X₁, X₂)` with
common excess rate `r` and positive marginal rate `r + r₀`, expressed in terms of the marginal
mean `r + r₀` and correlation `r₀ / (r + r₀)`. -/
theorem HasLaw.variance_cond_snd_bivariatePoissonMeasure_self
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r r r₀) P)
    (hr : 0 < r + r₀) (x : ℕ) :
    Var[fun ω ↦ (X₁ ω : ℝ); P[|X₂ ← x]] =
      (1 - (r₀ : ℝ) / (r + r₀ : ℝ)) * ((r + r₀ : ℝ) + ((r₀ : ℝ) / (r + r₀ : ℝ)) * (x : ℝ)) := by
  rw [HasLaw.variance_cond_snd_bivariatePoissonMeasure h hr x]
  have hne : ((r : ℝ) + (r₀ : ℝ)) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

end ConditionalSymmetric

/-! ### Signed difference law and symmetric Skellam–Bessel identities -/

/-- Pushing `bivariatePoissonMeasure r₁ r₂ r₀` forward along the signed difference `(p.1 : ℤ) - p.2`
cancels the common shock and yields `skellamMeasure r₁ r₂`. -/
@[simp]
theorem map_sub_bivariatePoissonMeasure (r₁ r₂ r₀ : ℝ≥0) :
    (bivariatePoissonMeasure r₁ r₂ r₀).map (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ)) =
      TauCeti.Probability.skellamMeasure r₁ r₂ := by
  have hfst : (((poissonMeasure r₁).prod (poissonMeasure r₂)).prod (poissonMeasure r₀)).map
      Prod.fst = (poissonMeasure r₁).prod (poissonMeasure r₂) := by
    simp
  rw [bivariatePoissonMeasure_def, Measure.map_map .of_discrete .of_discrete]
  conv_rhs =>
    rw [TauCeti.Probability.skellamMeasure_def, ← hfst,
      Measure.map_map .of_discrete measurable_fst]
  congr 1
  funext u
  dsimp only [Function.comp_apply]
  push_cast
  ring

/-- If `(X₁, X₂)` has law `bivariatePoissonMeasure r₁ r₂ r₀`, then the signed difference
`(X₁ : ℤ) - (X₂ : ℤ)` has law `skellamMeasure r₁ r₂`. -/
theorem HasLaw.sub_bivariatePoissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℕ} {r₁ r₂ r₀ : ℝ≥0}
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r₁ r₂ r₀) P) :
    HasLaw (fun ω ↦ (X₁ ω : ℤ) - (X₂ ω : ℤ)) (TauCeti.Probability.skellamMeasure r₁ r₂) P :=
  (⟨.of_discrete, map_sub_bivariatePoissonMeasure r₁ r₂ r₀⟩ :
    HasLaw (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ))
      (TauCeti.Probability.skellamMeasure r₁ r₂)
      (bivariatePoissonMeasure r₁ r₂ r₀)).fun_comp h

/-- For every nonnegative rate `r : ℝ≥0` and natural offset `j : ℕ`, the singleton mass of the
symmetric Skellam law `skellamMeasure r r` at `j` equals `exp (-2 r) * I_j(2 r)`. -/
theorem skellamMeasure_real_singleton_natCast_self (r : ℝ≥0) (j : ℕ) :
    (TauCeti.Probability.skellamMeasure r r).real {(j : ℤ)} =
      Real.exp (-2 * (r : ℝ)) * Real.besselI (j : ℝ) (2 * (r : ℝ)) := by
  have hskel := TauCeti.Probability.hasSum_skellamMeasure_mass r r j
  have hbes := (Real.hasSum_besselI_natCast j (2 * (r : ℝ))).mul_left (Real.exp (-2 * (r : ℝ)))
  refine hskel.unique (hbes.congr_fun fun k ↦ ?_)
  have hexp : Real.exp (-2 * (r : ℝ)) = Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpow : (2 * (r : ℝ) / 2) ^ (2 * k + j) = (r : ℝ) ^ (k + j) * (r : ℝ) ^ k := by
    have htwo : 2 * (r : ℝ) / 2 = (r : ℝ) := by ring
    have hexp_nat : 2 * k + j = (k + j) + k := by omega
    rw [htwo, hexp_nat, pow_add]
  rw [hexp, hpow]
  ring

/-- For every nonnegative rate `r : ℝ≥0` and integer `z : ℤ`, the singleton mass of the symmetric
Skellam law `skellamMeasure r r` at `z` equals `exp (-2 r) * I_{|z|}(2 r)`. -/
theorem skellamMeasure_real_singleton_self (r : ℝ≥0) (z : ℤ) :
    (TauCeti.Probability.skellamMeasure r r).real {z} =
      Real.exp (-2 * (r : ℝ)) * Real.besselI (z.natAbs : ℝ) (2 * (r : ℝ)) := by
  cases z with
  | ofNat j => exact skellamMeasure_real_singleton_natCast_self r j
  | negSucc j =>
    have hneg : (TauCeti.Probability.skellamMeasure r r).real {Int.negSucc j} =
        (TauCeti.Probability.skellamMeasure r r).real {((j + 1 : ℕ) : ℤ)} := by
      simp only [measureReal_def, Int.negSucc_eq, TauCeti.Probability.skellamMeasure_singleton_neg,
        Nat.cast_add, Nat.cast_one]
    rw [hneg, Int.natAbs_negSucc]
    exact skellamMeasure_real_singleton_natCast_self r (j + 1)

private lemma skellamMeasure_real_Ioi_eq_Iio_self (r : ℝ≥0) :
    (TauCeti.Probability.skellamMeasure r r).real (Ioi 0) =
      (TauCeti.Probability.skellamMeasure r r).real (Iio 0) := by
  conv_lhs => rw [← TauCeti.Probability.map_neg_skellamMeasure r r]
  rw [map_measureReal_apply .of_discrete measurableSet_Ioi]
  congr 1
  ext z
  simp only [mem_preimage, mem_Ioi, mem_Iio]
  omega

/-- Negative strict-inequality tail mass of the symmetric Skellam law `skellamMeasure r r` in terms
of the zero-order modified Bessel function `I_0(2 r)`, valid for all `r : ℝ≥0`. -/
theorem skellamMeasure_real_Iio_zero_self (r : ℝ≥0) :
    (TauCeti.Probability.skellamMeasure r r).real (Iio 0) =
      (1 - Real.exp (-2 * (r : ℝ)) * Real.besselI 0 (2 * (r : ℝ))) / 2 := by
  let μ := TauCeti.Probability.skellamMeasure r r
  have hcompl : μ.real (Ioi 0) = 1 - μ.real (Iic 0) := by
    have hc : (Iic (0 : ℤ))ᶜ = Ioi 0 := Set.compl_Iic
    rw [← hc, measureReal_compl measurableSet_Iic, probReal_univ]
  have hiic : μ.real (Iic 0) = μ.real (Iio 0) + μ.real {0} := by
    have hu : Iic (0 : ℤ) = Iio 0 ∪ {0} := by
      ext z
      simp only [mem_Iic, mem_union, mem_Iio, mem_singleton_iff]
      omega
    rw [hu, measureReal_union (by simp) (measurableSet_singleton 0)]
  have hsym : μ.real (Ioi 0) = μ.real (Iio 0) := skellamMeasure_real_Ioi_eq_Iio_self r
  have hzero : μ.real {0} = Real.exp (-2 * (r : ℝ)) * Real.besselI 0 (2 * (r : ℝ)) := by
    simpa using skellamMeasure_real_singleton_natCast_self r 0
  linarith

/-- Positive strict-inequality tail mass of the symmetric Skellam law `skellamMeasure r r` in terms
of the zero-order modified Bessel function `I_0(2 r)`, valid for all `r : ℝ≥0`. -/
theorem skellamMeasure_real_Ioi_zero_self (r : ℝ≥0) :
    (TauCeti.Probability.skellamMeasure r r).real (Ioi 0) =
      (1 - Real.exp (-2 * (r : ℝ)) * Real.besselI 0 (2 * (r : ℝ))) / 2 := by
  rw [skellamMeasure_real_Ioi_eq_Iio_self, skellamMeasure_real_Iio_zero_self]

section SymmetricJumpRV

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {r r₀ : ℝ≥0}

/-- For a symmetric-marginal bivariate Poisson pair `(X₁, X₂)` with excess rate `r` and common-shock
rate `r₀`, the jump probability `P((X₁ : ℤ) - X₂ = z)` equals `exp (-2 r) * I_{|z|}(2 r)`. -/
theorem HasLaw.measureReal_sub_eq_bivariatePoissonMeasure_self
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r r r₀) P) (z : ℤ) :
    P.real {ω | (X₁ ω : ℤ) - (X₂ ω : ℤ) = z} =
      Real.exp (-2 * (r : ℝ)) * Real.besselI (z.natAbs : ℝ) (2 * (r : ℝ)) := by
  rw [(HasLaw.sub_bivariatePoissonMeasure h).measureReal_eq (p := (· = z))
    (measurableSet_singleton z)]
  simpa only [Set.ofPred_eq_eq_singleton] using skellamMeasure_real_singleton_self r z

/-- For a symmetric-marginal bivariate Poisson pair `(X₁, X₂)` with excess rate `r` and common-shock
rate `r₀`, `P(X₁ < X₂) = (1 - exp (-2 r) * I_0(2 r)) / 2`. -/
theorem HasLaw.measureReal_lt_bivariatePoissonMeasure_self
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r r r₀) P) :
    P.real {ω | X₁ ω < X₂ ω} =
      (1 - Real.exp (-2 * (r : ℝ)) * Real.besselI 0 (2 * (r : ℝ))) / 2 := by
  have hev : {ω | X₁ ω < X₂ ω} = {ω | (X₁ ω : ℤ) - (X₂ ω : ℤ) < 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hev, (HasLaw.sub_bivariatePoissonMeasure h).measureReal_eq (p := (· < 0)) measurableSet_Iio]
  exact skellamMeasure_real_Iio_zero_self r

/-- For a symmetric-marginal bivariate Poisson pair `(X₁, X₂)` with excess rate `r` and common-shock
rate `r₀`, `P(X₂ < X₁) = (1 - exp (-2 r) * I_0(2 r)) / 2`. -/
theorem HasLaw.measureReal_gt_bivariatePoissonMeasure_self
    (h : HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (bivariatePoissonMeasure r r r₀) P) :
    P.real {ω | X₂ ω < X₁ ω} =
      (1 - Real.exp (-2 * (r : ℝ)) * Real.besselI 0 (2 * (r : ℝ))) / 2 := by
  have hev : {ω | X₂ ω < X₁ ω} = {ω | 0 < (X₁ ω : ℤ) - (X₂ ω : ℤ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hev, (HasLaw.sub_bivariatePoissonMeasure h).measureReal_eq (p := (0 < ·)) measurableSet_Ioi]
  exact skellamMeasure_real_Ioi_zero_self r

end SymmetricJumpRV

end Papers.arxiv_2604_13779
