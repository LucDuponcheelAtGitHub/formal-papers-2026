module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentinian Lungu, Anish Dhir, Mark van der
   Wilk, Ioannis Kontoyiannis, "The relative value of interventional and observational samples
   in Bayesian Causal Linear Gaussian Models", arXiv:2603.26460,
   https://arxiv.org/abs/2603.26460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2603_26460.ChiSquaredAsymptotics
public import Papers.arxiv_2603_26460.ConnectedConcentration
public import Papers.arxiv_2603_26460.IndependenceConcentration
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Mixed-Data Independence Concentration and BGe Specializations (`arXiv:2603.26460`)

Lean 4 formalization (under standard Lean axioms, without `sorry`) of the mixed
observational-interventional $O_p(N^{-1/2})$ posterior concentration theorem under the
independence model `S3` (Theorem 4.2), the exact $\chi_1^2$ distributional
asymptotics of shifted mixed log-posterior odds, unconditional BGe specializations of Theorem 3.2,
Remark 4, and Theorem 4.2, and formalization-note counterexamples for `arXiv:2603.26460`.

## Main declarations

- **Mixed-data Bayes factor & $O_p(N^{-1/2})$ concentration (Theorem 4.2)**:
  `boundedInProbability_sqrt_mul_mixMarginalLik_S1_div_S3`,
  `boundedInProbability_sqrt_mul_mixMarginalLik_S2_div_S3`,
  `boundedInProbability_sqrt_mul_one_sub_mixPosterior_S3`.
- **Mixed-data log-posterior odds $\chi_1^2$ limits**:
  `tendstoInDistribution_log_mixPosterior_odds_S1_S3`,
  `tendstoInDistribution_log_mixPosterior_odds_S2_S3`.
- **Unconditional BGe specializations**:
  `boundedInProbability_bge_sqrt_mul_one_sub_obsPosterior_S3`,
  `tendstoInDistribution_bge_log_obsPosterior_odds_S1_S3`,
  `tendstoInDistribution_bge_log_obsPosterior_odds_S2_S3`,
  `boundedInProbability_bge_sqrt_mul_one_sub_mixPosterior_S3`.
- **Formalization-note counterexamples**:
  `not_tendstoInDistribution_remark34_literal_bge`,
  `mixLogLik_S3_sub_S1_at_MLE_ne_appendix_eq`,
  `two_mul_mixLogLik_S3_sub_S2_at_MLE_ne_appendix_eq`,
  `not_boundedInProbability_sqrt_mul_log_mixMarginalLik_S3_div_S1`,
  `bge_obsMarginalLik_S1_ne_sqrt_eta_formula`,
  `bge_mixMarginalLik_S1_ne_appendix_formula`,
  `bge_scoreEquiv_ne_two_beta_eq_lam`,
  `bge_obsPosterior_scoreEquiv_ne_missing_sqrt_lam`.

## Source correspondence

Corresponds to `arXiv:2603.26460`:
- Section 4, Theorem 4.2 (`uai2026-template.tex:320–324`) and Appendix F
  (`uai2026-template.tex:1044–1115`):
  `boundedInProbability_sqrt_mul_mixMarginalLik_S1_div_S3`,
  `boundedInProbability_sqrt_mul_mixMarginalLik_S2_div_S3`,
  `boundedInProbability_sqrt_mul_one_sub_mixPosterior_S3`.
- Section 3.2 (Theorem 3.2, Remark 4 Eq. (4)) and Section 5.2
  (BGe hierarchical priors Eq. (11)): BGe specializations and score-equivalence / normalization
  counterexamples.

## Formalization Notes

- Remark 4 (Eq. (4), `uai2026-template.tex:238`): omits the factor $2$, reverses the constant
  sign, and omits $\log(2\pi) + \log(\tau_1^{*2}/\tau_2^{*2})$; refuted by
  `not_tendstoInDistribution_remark34_literal_bge`.
- Appendix F (Eqs. (58)–(59), `uai2026-template.tex:1095, 1106, 1111`):
  `mixLogLik .S3 - mixLogLik .S1` has no extra observational log-ratio term
  (`mixLogLik_S3_sub_S1_at_MLE_ne_appendix_eq`), `2 * (mixLogLik .S3 - mixLogLik .S2)` carries
  coefficient $n_N$ rather than $n_N / 2$ (`two_mul_mixLogLik_S3_sub_S2_at_MLE_ne_appendix_eq`),
  and $\sqrt{N}\log(f(\mathcal{D}_{\mathrm{mix}}\mid S^3)/f(\mathcal{D}_{\mathrm{mix}}\mid S^1))$
  diverges rather than being $O_p(1)$
  (`not_boundedInProbability_sqrt_mul_log_mixMarginalLik_S3_div_S1`).
- Section 5.2.1 & Appendix G (Remark 7, Theorem G.1, Theorem G.2): score equivalence holds at
  $2\beta\lambda = 1$ rather than $2\beta = \lambda$ (`bge_scoreEquiv_ne_two_beta_eq_lam`), Eq. (12)
  requires the $\sqrt{\lambda}$ factor on the third component
  (`bge_obsPosterior_scoreEquiv_ne_missing_sqrt_lam`), and the marginal likelihood denominators use
  $\sqrt{\lambda}$ and $\pi^{n + m/2}$ rather than $\sqrt{\eta}$ and $\pi^{n + (m+1)/2}$
  (`bge_obsMarginalLik_S1_ne_sqrt_eta_formula`, `bge_mixMarginalLik_S1_ne_appendix_formula`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2603_26460

/-! ### 1. Measurability and Mixed-Data Laplace Ratios under `S3` -/

private lemma mixMLE1Lim_S3_eq (τ₁Sq τ₂Sq η y : ℝ) :
    mixMLE1Lim .S3 0 τ₁Sq τ₂Sq η y = (0, τ₁Sq, τ₂Sq) := by rfl

private lemma mixMLE2Lim_S3_eq (τ₁Sq τ₂Sq η y : ℝ) :
    mixMLE2Lim .S3 0 τ₁Sq τ₂Sq η y = (0, τ₁Sq, τ₂Sq) := by rfl

private lemma mixMLE3Lim_S3_eq (τ₁Sq τ₂Sq η y : ℝ) :
    mixMLE3Lim .S3 0 τ₁Sq τ₂Sq η y = (τ₁Sq, τ₂Sq) := by rfl

private lemma mem3Prod {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    θ ∈ paramDomain3Prod := (mem_paramDomain3Prod _).mpr ⟨h₁, h₂⟩

private lemma mem2Prod {θ : ℝ × ℝ} (h₁ : 0 < θ.1) (h₂ : 0 < θ.2) :
    θ ∈ paramDomain2Prod := (mem_paramDomain2Prod _).mpr ⟨h₁, h₂⟩

private lemma measurable_suffS1X_prod (n : ℕ) :
    Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦ suffS1X ω.1 n := by
  simp only [suffS1X_def]
  exact Finset.measurable_sum _ fun j _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
      ((measurable_pi_apply j).comp measurable_fst)).pow_const 2

private lemma measurable_suffS2X_prod (n : ℕ) :
    Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦ suffS2X ω.1 n := by
  simp only [suffS2X_def]
  exact Finset.measurable_sum _ fun j _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp
      ((measurable_pi_apply j).comp measurable_fst)).pow_const 2

private lemma measurable_suffS12X_prod (n : ℕ) :
    Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦ suffS12X ω.1 n := by
  simp only [suffS12X_def]
  exact Finset.measurable_sum _ fun j _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
      ((measurable_pi_apply j).comp measurable_fst)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp
        ((measurable_pi_apply j).comp measurable_fst))

private lemma measurable_suffS1Y_prod (m : ℕ) :
    Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦ suffS1Y ω.2 m := by
  simp only [suffS1Y_def]
  exact Finset.measurable_sum _ fun j _ ↦
    ((measurable_pi_apply j).comp measurable_snd).pow_const 2

private lemma measurable_suffS12Y_prod (y : ℝ) (m : ℕ) :
    Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦ suffS12Y ω.2 y m := by
  simp only [suffS12Y_def]
  exact (Finset.measurable_sum _ fun j _ ↦
    (measurable_pi_apply j).comp measurable_snd).const_mul y

private lemma measurable_obsDensity_4 (S : CausalStructure) :
    Measurable fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      obsDensity S p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have heq : (fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      obsDensity S p.1 p.2.1 p.2.2.1 p.2.2.2) = fun p ↦
        (2 * π) ^ (-(2 : ℝ) / 2) * (p.2.1 * p.2.2.1) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((p.2.1 * p.2.2.1)⁻¹ *
            (p.2.2.2 0 * (obsCov S p.1 p.2.1 p.2.2.1 1 1 * p.2.2.2 0 -
                obsCov S p.1 p.2.1 p.2.2.1 0 1 * p.2.2.2 1) +
              p.2.2.2 1 * (-obsCov S p.1 p.2.1 p.2.2.1 1 0 * p.2.2.2 0 +
                obsCov S p.1 p.2.1 p.2.2.1 0 0 * p.2.2.2 1))) / 2) := by
    ext ⟨w, t1, t2, z⟩
    rw [obsDensity_def, multivariateGaussianPDFReal_def]
    simp only [sub_zero, Fintype.card_fin, Nat.cast_ofNat, obsCov_det]
    congr 2
    rw [Matrix.inv_def, Ring.inverse_eq_inv', obsCov_det, Matrix.adjugate_fin_two,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]; ring
  rw [heq]
  have hz0 : Measurable fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2.2.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hz1 : Measurable fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2.2.2 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hcov (i j : Fin 2) : Measurable fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      obsCov S p.1 p.2.1 p.2.2.1 i j := by
    cases S
    · simp_rw [obsCov_S1]; fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
    · simp_rw [obsCov_S2]; fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
    · simp_rw [obsCov_S3]; fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
  have hdet : Measurable fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2.1 * p.2.2.1 :=
    (measurable_fst.comp measurable_snd).mul
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  refine ((measurable_const.mul (hdet.pow_const _)).mul (Real.measurable_exp.comp ?_))
  exact ((hdet.inv.mul ((hz0.mul ((hcov 1 1).mul hz0 |>.sub ((hcov 0 1).mul hz1))).add
    (hz1.mul (((hcov 1 0).neg.mul hz0).add ((hcov 0 0).mul hz1))))).neg).div_const 2

private lemma measurable_intervDensity_3 (S : CausalStructure) (y : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ intervDensity S p.1 p.2.1 y p.2.2 := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ intervDensity S p.1 p.2.1 y p.2.2) = fun p ↦
      (√(2 * π * max p.2.1 0))⁻¹ *
        Real.exp (-(p.2.2 - (if S = .S1 then p.1 * y else 0)) ^ 2 / (2 * max p.2.1 0)) := by
    ext ⟨w, t1, z⟩
    cases S <;> simp [intervDensity_S1, intervDensity_S2, intervDensity_S3, gaussianPDFReal_def]
  rw [heq]
  have hmu : Measurable fun p : ℝ × ℝ × ℝ ↦ if S = .S1 then p.1 * y else 0 := by
    split_ifs <;> fun_prop
  have hv : Measurable fun p : ℝ × ℝ × ℝ ↦ max p.2.1 0 :=
    (measurable_fst.comp measurable_snd).max measurable_const
  exact ((Real.continuous_sqrt.measurable.comp (hv.const_mul (2 * π))).inv).mul
    (Real.measurable_exp.comp
      ((((measurable_snd.comp measurable_snd).sub hmu).pow_const 2).neg.div (hv.const_mul 2)))

private lemma measurable_mixLogLik_params (S : CausalStructure) (y : ℝ) (n m : ℕ)
    {w t1 t2 : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) → ℝ}
    (hw : Measurable w) (ht1 : Measurable t1) (ht2 : Measurable t2) :
    Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixLogLik S (w ω) (t1 ω) (t2 ω) y ω.1 n ω.2 m := by
  simp only [mixLogLik_def, obsLogLik_def, intLogLik_def]
  have hobs : Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      ∑ i ∈ Finset.range n, Real.log (obsDensity S (w ω) (t1 ω) (t2 ω) (ω.1 i)) :=
    Finset.measurable_sum _ fun i _ ↦ Real.measurable_log.comp
      ((measurable_obsDensity_4 S).comp
        (hw.prodMk (ht1.prodMk (ht2.prodMk ((measurable_pi_apply i).comp measurable_fst)))))
  have hint : Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      ∑ j ∈ Finset.range m, Real.log (intervDensity S (w ω) (t1 ω) y (ω.2 j)) :=
    Finset.measurable_sum _ fun j _ ↦ Real.measurable_log.comp
      ((measurable_intervDensity_3 S y).comp
        (hw.prodMk (ht1.prodMk ((measurable_pi_apply j).comp measurable_snd))))
  exact hobs.add hint

private lemma measurable_mixLogLik_mle1 (y : ℝ) (n m : ℕ) :
    Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixLogLik .S1 (mixMLE1 ω.1 n ω.2 y m).1 (mixMLE1 ω.1 n ω.2 y m).2.1
        (mixMLE1 ω.1 n ω.2 y m).2.2 y ω.1 n ω.2 m := by
  simp only [mixMLE1_def]
  have hs1 := (measurable_suffS1X_prod n).add (measurable_suffS1Y_prod m)
  have hs2 := (measurable_suffS2X_prod n).add (measurable_const (a := suffS2Y y m))
  have hs12 := (measurable_suffS12X_prod n).add (measurable_suffS12Y_prod y m)
  exact measurable_mixLogLik_params .S1 y n m (hs12.div hs2)
    (((hs1.mul hs2).sub (hs12.pow_const 2)).div (hs2.const_mul ((n : ℝ) + m)))
    ((measurable_suffS2X_prod n).div_const (n : ℝ))

private lemma measurable_mixLogLik_mle2 (y : ℝ) (n m : ℕ) :
    Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixLogLik .S2 (mixMLE2 ω.1 n ω.2 m).1 (mixMLE2 ω.1 n ω.2 m).2.1
        (mixMLE2 ω.1 n ω.2 m).2.2 y ω.1 n ω.2 m := by
  simp only [mixMLE2_def]
  have hm1 := measurable_suffS1X_prod n
  have hm2 := measurable_suffS2X_prod n
  have hm12 := measurable_suffS12X_prod n
  exact measurable_mixLogLik_params .S2 y n m (hm12.div hm1)
    ((hm1.add (measurable_suffS1Y_prod m)).div_const ((n : ℝ) + m))
    (((hm1.mul hm2).sub (hm12.pow_const 2)).div (hm1.const_mul (n : ℝ)))

private lemma measurable_mixLogLik_mle3 (y : ℝ) (n m : ℕ) :
    Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixLogLik .S3 0 (mixMLE3 ω.1 n ω.2 m).1 (mixMLE3 ω.1 n ω.2 m).2 y ω.1 n ω.2 m := by
  simp only [mixMLE3_def]
  exact measurable_mixLogLik_params .S3 y n m measurable_const
    (((measurable_suffS1X_prod n).add (measurable_suffS1Y_prod m)).div_const ((n : ℝ) + m))
    ((measurable_suffS2X_prod n).div_const (n : ℝ))

private def mixLaplace1 (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (y : ℝ) (n m : ℕ → ℕ) (k : ℕ) (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) : ℝ :=
  ((n k : ℝ) + m k) ^ ((3 : ℝ) / 2) *
    Real.exp (-mixLogLik .S1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).1
      (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.2
      y ω.1 (n k) ω.2 (m k)) *
    mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1

private def mixLaplace2 (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (y : ℝ) (n m : ℕ → ℕ) (k : ℕ) (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) : ℝ :=
  ((n k : ℝ) + m k) ^ ((3 : ℝ) / 2) *
    Real.exp (-mixLogLik .S2 (mixMLE2 ω.1 (n k) ω.2 (m k)).1
      (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1 (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2
      y ω.1 (n k) ω.2 (m k)) *
    mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2

private def mixLaplace3 (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (y : ℝ) (n m : ℕ → ℕ) (k : ℕ) (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) : ℝ :=
  ((n k : ℝ) + m k) *
    Real.exp (-mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1
      (mixMLE3 ω.1 (n k) ω.2 (m k)).2 y ω.1 (n k) ω.2 (m k)) *
    mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3

private lemma measurable_mixLaplace1 {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ}
    (prior3 : ℝ × ℝ → ℝ) (h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod)
    (y : ℝ) (n m : ℕ → ℕ) (k : ℕ) :
    Measurable (mixLaplace1 prior12 prior3 y n m k) :=
  ((measurable_const.mul
      (Real.measurable_exp.comp (measurable_mixLogLik_mle1 y (n k) (m k)).neg)).mul
    (measurable_mixMarginalLik_S1 prior3 h_cont1 (n k) y (m k)))

private lemma measurable_mixLaplace2 {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ}
    (prior3 : ℝ × ℝ → ℝ) (h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod)
    (y : ℝ) (n m : ℕ → ℕ) (k : ℕ) :
    Measurable (mixLaplace2 prior12 prior3 y n m k) :=
  ((measurable_const.mul
      (Real.measurable_exp.comp (measurable_mixLogLik_mle2 y (n k) (m k)).neg)).mul
    (measurable_mixMarginalLik_S2 prior3 h_cont2 (n k) y (m k)))

private lemma measurable_mixLaplace3 (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    {prior3 : ℝ × ℝ → ℝ} (h_cont3 : ContinuousOn prior3 paramDomain2Prod)
    (y : ℝ) (n m : ℕ → ℕ) (k : ℕ) :
    Measurable (mixLaplace3 prior12 prior3 y n m k) :=
  ((measurable_const.mul
      (Real.measurable_exp.comp (measurable_mixLogLik_mle3 y (n k) (m k)).neg)).mul
    (measurable_mixMarginalLik_S3 prior12 h_cont3 (n k) y (m k)))

private lemma mixLaplace_ratio_eq {N : ℝ} (hN : 0 < N) (f1 f3 ℓ1 ℓ3 : ℝ) :
    √N * (f1 / f3) =
      Real.exp (ℓ1 - ℓ3) *
        ((N ^ ((3 : ℝ) / 2) * Real.exp (-ℓ1) * f1) / (N * Real.exp (-ℓ3) * f3)) := by
  have hpow : N ^ ((3 : ℝ) / 2) = N * √N := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hN, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsN : √N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  rw [Real.exp_sub, Real.exp_neg, Real.exp_neg, hpow]
  by_cases hf3 : f3 = 0
  · simp [hf3]
  · field_simp [hN.ne', hsN, (Real.exp_pos ℓ1).ne', (Real.exp_pos ℓ3).ne', hf3]

private lemma two_pi_three_halves_div :
    (2 * Real.pi) ^ ((3 : ℝ) / 2) / (2 * Real.pi) = √(2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.sqrt_eq_rpow, div_eq_iff h2pi.ne',
    show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add h2pi, Real.rpow_one]

private lemma mix_laplace_const_ratio_S1 {τ₁Sq τ₂Sq η y p1 p3 : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
        (fisherMix1 η y (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p1) /
      ((2 * Real.pi) * (fisherMix3 η (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p3) =
      √(2 * Real.pi) * √(τ₁Sq / (η * τ₂Sq + (1 - η) * y ^ 2)) * (p1 / p3) := by
  have hd1 := (fisherMix1_posDef hη₀ hη₁ y (θ := (0, τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
  have hd3 := (fisherMix3_posDef hη₀ (θ := (τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
  have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  have hden : 0 < η * τ₂Sq + (1 - η) * y ^ 2 := by positivity
  have hrat : (fisherMix3 η (τ₁Sq, τ₂Sq)).det / (fisherMix1 η y (0, τ₁Sq, τ₂Sq)).det =
      τ₁Sq / (η * τ₂Sq + (1 - η) * y ^ 2) := by
    rw [det_fisherMix3, det_fisherMix1]; dsimp only
    field_simp [hη₀.ne', hτ₁.ne', hτ₂.ne', hden.ne']
  have hdet : (fisherMix1 η y (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) /
      (fisherMix3 η (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) =
      √(τ₁Sq / (η * τ₂Sq + (1 - η) * y ^ 2)) := by
    rw [← hrat, Real.sqrt_eq_rpow, Real.div_rpow hd3.le hd1.le, neg_div, one_div,
      Real.rpow_neg hd1.le, Real.rpow_neg hd3.le, inv_div_inv]
  calc
    ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
        (fisherMix1 η y (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p1) /
      ((2 * Real.pi) * (fisherMix3 η (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p3)
      = ((2 * Real.pi) ^ ((3 : ℝ) / 2) / (2 * Real.pi)) *
          ((fisherMix1 η y (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) /
            (fisherMix3 η (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2)) * (p1 / p3) := by ring
    _ = √(2 * Real.pi) * √(τ₁Sq / (η * τ₂Sq + (1 - η) * y ^ 2)) * (p1 / p3) := by
      rw [two_pi_three_halves_div, hdet]

private lemma mix_laplace_const_ratio_S2 {τ₁Sq τ₂Sq η p2 p3 : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 < η) :
    ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
        (fisherMix2 η (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p2) /
      ((2 * Real.pi) * (fisherMix3 η (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p3) =
      √(2 * Real.pi) * √(τ₂Sq / (η * τ₁Sq)) * (p2 / p3) := by
  have hd2 := (fisherMix2_posDef hη₀ (θ := (0, τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
  have hd3 := (fisherMix3_posDef hη₀ (θ := (τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
  have hrat : (fisherMix3 η (τ₁Sq, τ₂Sq)).det / (fisherMix2 η (0, τ₁Sq, τ₂Sq)).det =
      τ₂Sq / (η * τ₁Sq) := by
    rw [det_fisherMix3, det_fisherMix2]; dsimp only
    field_simp [hη₀.ne', hτ₁.ne', hτ₂.ne']
  have hdet : (fisherMix2 η (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) /
      (fisherMix3 η (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) = √(τ₂Sq / (η * τ₁Sq)) := by
    rw [← hrat, Real.sqrt_eq_rpow, Real.div_rpow hd3.le hd2.le, neg_div, one_div,
      Real.rpow_neg hd2.le, Real.rpow_neg hd3.le, inv_div_inv]
  calc
    ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
        (fisherMix2 η (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p2) /
      ((2 * Real.pi) * (fisherMix3 η (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p3)
      = ((2 * Real.pi) ^ ((3 : ℝ) / 2) / (2 * Real.pi)) *
          ((fisherMix2 η (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) /
            (fisherMix3 η (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2)) * (p2 / p3) := by ring
    _ = √(2 * Real.pi) * √(τ₂Sq / (η * τ₁Sq)) * (p2 / p3) := by
      rw [two_pi_three_halves_div, hdet]

private lemma ae_tendsto_mixLaplace1_div_mixLaplace3_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod)
    (h_cont3 : ContinuousOn prior3 paramDomain2Prod)
    (h_int1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ ω ∂mixProductLaw .S3 0 τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ mixLaplace1 prior12 prior3 y n m k ω /
          mixLaplace3 prior12 prior3 y n m k ω) atTop
        (𝓝 (√(2 * Real.pi) * √(τ₁Sq / (η * τ₂Sq + (1 - η) * y ^ 2)) *
          (prior12 .S1 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq)))) := by
  have hcat1 : ContinuousAt (prior12 .S1) (mixMLE1Lim .S3 0 τ₁Sq τ₂Sq η y) := by
    rw [mixMLE1Lim_S3_eq]
    exact h_cont1.continuousAt (isOpen_paramDomain3Prod.mem_nhds (mem3Prod hτ₁ hτ₂))
  have hcat3 : ContinuousAt prior3 (mixMLE3Lim .S3 0 τ₁Sq τ₂Sq η y) := by
    rw [mixMLE3Lim_S3_eq]
    exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds (mem2Prod hτ₁ hτ₂))
  have hlap1 := ae_tendsto_mixMarginalLik_laplace_S1 .S3 0 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_int1 hcat1
  have hlap3 := ae_tendsto_mixMarginalLik_laplace_S3 .S3 0 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_int3 hcat3
  have hL3_pos : 0 < (2 * Real.pi) * (fisherMix3 η (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
      prior3 (τ₁Sq, τ₂Sq) := by
    have hd3 := (fisherMix3_posDef hη₀ (θ := (τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
    have hp3 := h_pos3 (τ₁Sq, τ₂Sq) (mem2Prod hτ₁ hτ₂)
    positivity
  rw [← mix_laplace_const_ratio_S1 hτ₁ hτ₂ hη₀ hη₁]
  filter_upwards [hlap1, hlap3] with ω hx1 hx3
  rw [mixMLE1Lim_S3_eq] at hx1
  rw [mixMLE3Lim_S3_eq] at hx3
  exact hx1.div hx3 hL3_pos.ne'

private lemma ae_tendsto_mixLaplace2_div_mixLaplace3_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod)
    (h_cont3 : ContinuousOn prior3 paramDomain2Prod)
    (h_int2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ ω ∂mixProductLaw .S3 0 τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ mixLaplace2 prior12 prior3 y n m k ω /
          mixLaplace3 prior12 prior3 y n m k ω) atTop
        (𝓝 (√(2 * Real.pi) * √(τ₂Sq / (η * τ₁Sq)) *
          (prior12 .S2 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq)))) := by
  have hcat2 : ContinuousAt (prior12 .S2) (mixMLE2Lim .S3 0 τ₁Sq τ₂Sq η y) := by
    rw [mixMLE2Lim_S3_eq]
    exact h_cont2.continuousAt (isOpen_paramDomain3Prod.mem_nhds (mem3Prod hτ₁ hτ₂))
  have hcat3 : ContinuousAt prior3 (mixMLE3Lim .S3 0 τ₁Sq τ₂Sq η y) := by
    rw [mixMLE3Lim_S3_eq]
    exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds (mem2Prod hτ₁ hτ₂))
  have hlap2 := ae_tendsto_mixMarginalLik_laplace_S2 .S3 0 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_int2 hcat2
  have hlap3 := ae_tendsto_mixMarginalLik_laplace_S3 .S3 0 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_int3 hcat3
  have hcov : obsCov .S3 0 τ₁Sq τ₂Sq 0 0 = τ₁Sq := by
    simp [obsCov_S3]
  have hhess : hessianMix2Lim (η * obsCov .S3 0 τ₁Sq τ₂Sq 0 0) η (0, τ₁Sq, τ₂Sq) =
      fisherMix2 η (0, τ₁Sq, τ₂Sq) := by
    rw [hcov]; exact (fisherMix2_eq_hessianMix2Lim η (0, τ₁Sq, τ₂Sq)).symm
  have hL3_pos : 0 < (2 * Real.pi) * (fisherMix3 η (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
      prior3 (τ₁Sq, τ₂Sq) := by
    have hd3 := (fisherMix3_posDef hη₀ (θ := (τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
    have hp3 := h_pos3 (τ₁Sq, τ₂Sq) (mem2Prod hτ₁ hτ₂)
    positivity
  rw [← mix_laplace_const_ratio_S2 hτ₁ hτ₂ hη₀]
  filter_upwards [hlap2, hlap3] with ω hx2 hx3
  rw [mixMLE2Lim_S3_eq, hhess] at hx2
  rw [mixMLE3Lim_S3_eq] at hx3
  exact hx2.div hx3 hL3_pos.ne'

private lemma mixMarginalLik_nonneg_S1 {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ}
    (prior3 : ℝ × ℝ → ℝ) (h_pos1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    0 ≤ mixMarginalLik prior12 prior3 x n y₁ y m .S1 := by
  rw [mixMarginalLik_S1_def]
  exact setIntegral_nonneg measurableSet_paramDomain3 fun θ hθ ↦
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ obsDensity_nonneg _ _ _ _ _)
        (Finset.prod_nonneg fun _ _ ↦ intervDensity_nonneg _ _ _ _ _))
      (h_pos1 _ (mem3Prod ((mem_paramDomain3 θ).mp hθ).1 ((mem_paramDomain3 θ).mp hθ).2)).le

private lemma mixMarginalLik_nonneg_S2 {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ}
    (prior3 : ℝ × ℝ → ℝ) (h_pos2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    0 ≤ mixMarginalLik prior12 prior3 x n y₁ y m .S2 := by
  rw [mixMarginalLik_S2_def]
  exact setIntegral_nonneg measurableSet_paramDomain3 fun θ hθ ↦
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ obsDensity_nonneg _ _ _ _ _)
        (Finset.prod_nonneg fun _ _ ↦ intervDensity_nonneg _ _ _ _ _))
      (h_pos2 _ (mem3Prod ((mem_paramDomain3 θ).mp hθ).1 ((mem_paramDomain3 θ).mp hθ).2)).le

private lemma mixMarginalLik_nonneg_S3 (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    {prior3 : ℝ × ℝ → ℝ} (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    0 ≤ mixMarginalLik prior12 prior3 x n y₁ y m .S3 := by
  rw [mixMarginalLik_S3_def]
  exact setIntegral_nonneg measurableSet_paramDomain2 fun θ hθ ↦
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ obsDensity_nonneg _ _ _ _ _)
        (Finset.prod_nonneg fun _ _ ↦ intervDensity_nonneg _ _ _ _ _))
      (h_pos3 _ (mem2Prod ((mem_paramDomain2 θ).mp hθ).1 ((mem_paramDomain2 θ).mp hθ).2)).le

/-! ### 2. Mixed-Data Independence Concentration (Theorem 4.2) & Log-Odds Limits -/

/-- **Mixed-data Bayes factor rate (`S1` vs `S3` under `S3`)**: under
`mixProductLaw .S3 0 τ₁Sq τ₂Sq y`, `√(n_k + m_k) * (f(D_mix | S1) / f(D_mix | S3))` is `O_p(1)`.
-/
theorem boundedInProbability_sqrt_mul_mixMarginalLik_S1_div_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_smooth1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (h_smooth3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (h_int1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    BoundedInProbability
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        √((n k : ℝ) + m k) * (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 /
          mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := by
  have h_cont1 := h_smooth1.continuousOn
  have h_cont3 := h_smooth3.continuousOn
  have hmA1 := measurable_mixLaplace1 prior3 h_cont1 y n m
  have hmA3 := measurable_mixLaplace3 prior12 h_cont3 y n m
  have hRatio_meas (k : ℕ) : AEMeasurable
      (fun ω ↦ mixLaplace1 prior12 prior3 y n m k ω / mixLaplace3 prior12 prior3 y n m k ω)
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := ((hmA1 k).div (hmA3 k)).aemeasurable
  have hRatio_ae := ae_tendsto_mixLaplace1_div_mixLaplace3_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_cont1 h_cont3 h_int1 h_int3 h_pos3
  have hRatio_op := boundedInProbability_of_ae_tendsto_const hRatio_meas hRatio_ae
  have hProd_op :=
    (boundedInProbability_exp_mixLogLik_S1_sub_S3_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη).mul hRatio_op
  have hProd_meas (k : ℕ) : AEMeasurable (fun ω ↦
      Real.exp (mixLogLik .S1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).1
          (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.2
          y ω.1 (n k) ω.2 (m k) -
        mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
          y ω.1 (n k) ω.2 (m k)) *
        (mixLaplace1 prior12 prior3 y n m k ω / mixLaplace3 prior12 prior3 y n m k ω))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) :=
    ((Real.measurable_exp.comp ((measurable_mixLogLik_mle1 y (n k) (m k)).sub
      (measurable_mixLogLik_mle3 y (n k) (m k)))).mul ((hmA1 k).div (hmA3 k))).aemeasurable
  have hTarget_meas (k : ℕ) : AEMeasurable (fun ω ↦
      √((n k : ℝ) + m k) * (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 /
        mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) :=
    (((measurable_mixMarginalLik_S1 prior3 h_cont1 (n k) y (m k)).div
      (measurable_mixMarginalLik_S3 prior12 h_cont3 (n k) y (m k))).const_mul _).aemeasurable
  refine (BoundedInProbability.congr_ae hTarget_meas hProd_meas ?_).mpr hProd_op
  filter_upwards with ω
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  exact mixLaplace_ratio_eq (by positivity : (0 : ℝ) < (n k : ℝ) + m k) _ _ _ _

/-- **Mixed-data Bayes factor rate (`S2` vs `S3` under `S3`)**: under
`mixProductLaw .S3 0 τ₁Sq τ₂Sq y`, `√(n_k + m_k) * (f(D_mix | S2) / f(D_mix | S3))` is `O_p(1)`.
-/
theorem boundedInProbability_sqrt_mul_mixMarginalLik_S2_div_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_smooth2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (h_smooth3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (h_int2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    BoundedInProbability
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        √((n k : ℝ) + m k) * (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 /
          mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := by
  have h_cont2 := h_smooth2.continuousOn
  have h_cont3 := h_smooth3.continuousOn
  have hmA2 := measurable_mixLaplace2 prior3 h_cont2 y n m
  have hmA3 := measurable_mixLaplace3 prior12 h_cont3 y n m
  have hRatio_meas (k : ℕ) : AEMeasurable
      (fun ω ↦ mixLaplace2 prior12 prior3 y n m k ω / mixLaplace3 prior12 prior3 y n m k ω)
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := ((hmA2 k).div (hmA3 k)).aemeasurable
  have hRatio_ae := ae_tendsto_mixLaplace2_div_mixLaplace3_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_cont2 h_cont3 h_int2 h_int3 h_pos3
  have hRatio_op := boundedInProbability_of_ae_tendsto_const hRatio_meas hRatio_ae
  have hProd_op :=
    (boundedInProbability_exp_mixLogLik_S2_sub_S3_S3 hτ₁ hτ₂ y hn m).mul hRatio_op
  have hProd_meas (k : ℕ) : AEMeasurable (fun ω ↦
      Real.exp (mixLogLik .S2 (mixMLE2 ω.1 (n k) ω.2 (m k)).1
          (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1 (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2
          y ω.1 (n k) ω.2 (m k) -
        mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
          y ω.1 (n k) ω.2 (m k)) *
        (mixLaplace2 prior12 prior3 y n m k ω / mixLaplace3 prior12 prior3 y n m k ω))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) :=
    ((Real.measurable_exp.comp ((measurable_mixLogLik_mle2 y (n k) (m k)).sub
      (measurable_mixLogLik_mle3 y (n k) (m k)))).mul ((hmA2 k).div (hmA3 k))).aemeasurable
  have hTarget_meas (k : ℕ) : AEMeasurable (fun ω ↦
      √((n k : ℝ) + m k) * (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 /
        mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) :=
    (((measurable_mixMarginalLik_S2 prior3 h_cont2 (n k) y (m k)).div
      (measurable_mixMarginalLik_S3 prior12 h_cont3 (n k) y (m k))).const_mul _).aemeasurable
  refine (BoundedInProbability.congr_ae hTarget_meas hProd_meas ?_).mpr hProd_op
  filter_upwards with ω
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  exact mixLaplace_ratio_eq (by positivity : (0 : ℝ) < (n k : ℝ) + m k) _ _ _ _

/-- **Mixed-data independence posterior concentration (Theorem 4.2)**: under
`mixProductLaw .S3 0 τ₁Sq τ₂Sq y` with `0 < τ₁Sq, τ₂Sq`, `0 < η ≤ 1`, `(n_k, m_k) → ∞`,
`n_k / (n_k + m_k) → η`, and $C^4$, integrable, strictly positive priors,
`√(n_k + m_k) * (1 - mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3)` is `O_p(1)`. -/
theorem boundedInProbability_sqrt_mul_one_sub_mixPosterior_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_smooth1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (h_smooth2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (h_smooth3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (h_int1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (h_int2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_pos1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (h_pos2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    BoundedInProbability
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        √((n k : ℝ) + m k) * (1 - mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := by
  have h_cont1 := h_smooth1.continuousOn
  have h_cont2 := h_smooth2.continuousOn
  have h_cont3 := h_smooth3.continuousOn
  have hcat3 : ContinuousAt prior3 (mixMLE3Lim .S3 0 τ₁Sq τ₂Sq η y) := by
    rw [mixMLE3Lim_S3_eq]
    exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds (mem2Prod hτ₁ hτ₂))
  have hpos_f3 := ae_eventually_mixMarginalLik_S3_pos .S3 0 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_int3 hcat3 (by rw [mixMLE3Lim_S3_eq]; exact h_pos3 _ (mem2Prod hτ₁ hτ₂))
  let C : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) → ℝ := fun k ω ↦
    mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 /
      mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3 +
    mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 /
      mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3
  have hB1 := boundedInProbability_sqrt_mul_mixMarginalLik_S1_div_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_smooth1 h_smooth3 h_int1 h_int3 h_pos3
  have hB2 := boundedInProbability_sqrt_mul_mixMarginalLik_S2_div_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_smooth2 h_smooth3 h_int2 h_int3 h_pos3
  have hC_op : BoundedInProbability (fun k ω ↦ √((n k : ℝ) + m k) * C k ω)
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := by
    have heq : (fun k ω ↦ √((n k : ℝ) + m k) * C k ω) = fun k ω ↦
        √((n k : ℝ) + m k) * (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 /
          mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3) +
        √((n k : ℝ) + m k) * (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 /
          mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3) := by
      ext k ω; dsimp [C]; ring
    rw [heq]; exact hB1.add hB2
  have hC_nn : ∀ᶠ k in atTop, ∀ᵐ ω ∂mixProductLaw .S3 0 τ₁Sq τ₂Sq y, 0 ≤ C k ω :=
    Eventually.of_forall fun k ↦ Eventually.of_forall fun ω ↦
      add_nonneg
        (div_nonneg (mixMarginalLik_nonneg_S1 prior3 h_pos1 ω.1 (n k) ω.2 y (m k))
          (mixMarginalLik_nonneg_S3 prior12 h_pos3 ω.1 (n k) ω.2 y (m k)))
        (div_nonneg (mixMarginalLik_nonneg_S2 prior3 h_pos2 ω.1 (n k) ω.2 y (m k))
          (mixMarginalLik_nonneg_S3 prior12 h_pos3 ω.1 (n k) ω.2 y (m k)))
  have hDiv := BoundedInProbability.div_one_add_of_nonneg hC_nn hC_op
  have hDiv_meas (k : ℕ) : AEMeasurable (fun ω ↦ √((n k : ℝ) + m k) * (1 - (1 + C k ω)⁻¹))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := by
    have hmC : Measurable (C k) :=
      ((measurable_mixMarginalLik_S1 prior3 h_cont1 (n k) y (m k)).div
        (measurable_mixMarginalLik_S3 prior12 h_cont3 (n k) y (m k))).add
        ((measurable_mixMarginalLik_S2 prior3 h_cont2 (n k) y (m k)).div
          (measurable_mixMarginalLik_S3 prior12 h_cont3 (n k) y (m k)))
    exact ((measurable_const.sub ((measurable_const.add hmC).inv)).const_mul _).aemeasurable
  have hPost_meas (k : ℕ) : AEMeasurable
      (fun ω ↦ √((n k : ℝ) + m k) * (1 - mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) :=
    ((measurable_const.sub (measurable_mixPosterior h_cont1 h_cont2 h_cont3 (n k) y (m k)
      .S3)).const_mul _).aemeasurable
  refine (BoundedInProbability.congr_ae hPost_meas hDiv_meas ?_).mpr hDiv
  filter_upwards [hpos_f3] with ω hω
  filter_upwards [hω] with k h3
  congr 1; rw [mixPosterior_def]; dsimp [C]; field_simp [h3.ne']; ring

private lemma two_mul_log_const_ratio_mix {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 * Real.log (√a * √b * c) = Real.log a + Real.log b + 2 * Real.log c := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  rw [Real.log_mul (mul_pos hsa hsb).ne' hc.ne', Real.log_mul hsa.ne' hsb.ne',
    Real.log_sqrt ha.le, Real.log_sqrt hb.le]
  ring

private lemma tendstoInMeasure_two_mul_log_div_sub_zero_gen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B : ℕ → Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (hmA : ∀ k, Measurable (A k)) (hmB : ∀ k, Measurable (B k))
    (hdiv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ A k ω / B k ω) atTop (𝓝 L)) :
    TendstoInMeasure P (fun k ω ↦ 2 * Real.log (A k ω / B k ω) - 2 * Real.log L)
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hmY (k : ℕ) : Measurable (fun ω ↦ 2 * Real.log (A k ω / B k ω) - 2 * Real.log L) :=
    ((Real.measurable_log.comp ((hmA k).div (hmB k))).const_mul 2).sub measurable_const
  refine tendstoInMeasure_of_tendsto_ae (fun k ↦ (hmY k).aestronglyMeasurable) ?_
  filter_upwards [hdiv] with ω hω
  have hlog := ((Real.continuousAt_log hL.ne').tendsto.comp hω).const_mul 2
  simpa [sub_self] using hlog.sub (tendsto_const_nhds (x := 2 * Real.log L))

private lemma two_mul_log_mixLaplace_ratio {N : ℝ} (hN : 0 < N) {f1 f3 ℓ1 ℓ3 : ℝ}
    (hf1 : 0 < f1) (hf3 : 0 < f3) :
    2 * Real.log (√N * (f1 / f3)) =
      2 * (ℓ1 - ℓ3) +
        2 * Real.log ((N ^ ((3 : ℝ) / 2) * Real.exp (-ℓ1) * f1) /
          (N * Real.exp (-ℓ3) * f3)) := by
  have hA1 : 0 < N ^ ((3 : ℝ) / 2) * Real.exp (-ℓ1) * f1 :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hN _) (Real.exp_pos _)) hf1
  have hA3 : 0 < N * Real.exp (-ℓ3) * f3 :=
    mul_pos (mul_pos hN (Real.exp_pos _)) hf3
  rw [mixLaplace_ratio_eq hN f1 f3 ℓ1 ℓ3,
    Real.log_mul (Real.exp_pos _).ne' (div_pos hA1 hA3).ne', Real.log_exp]
  ring

/-- **Shifted mixed log-posterior odds $\chi_1^2$ limit (`S1` vs `S3` under `S3`)**: under
`mixProductLaw .S3 0 τ₁Sq τ₂Sq y`, subtracting
`log (2π) + log (τ₁² / (η * τ₂² + (1 - η) * y²)) + 2 * log (π(θ* | S1) / π(θ* | S3))`
yields convergence in distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_log_mixPosterior_odds_S1_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_smooth1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (h_smooth2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (h_smooth3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (h_int1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_pos1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (h_pos2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    TendstoInDistribution
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        2 * Real.log (√((n k : ℝ) + m k) *
            (mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 /
              mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3)) -
          (Real.log (2 * Real.pi) + Real.log (τ₁Sq / (η * τ₂Sq + (1 - η) * y ^ 2)) +
            2 * Real.log (prior12 .S1 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ mixProductLaw .S3 0 τ₁Sq τ₂Sq y) (chiSquaredMeasure 1) := by
  have h_cont1 := h_smooth1.continuousOn
  have h_cont2 := h_smooth2.continuousOn
  have h_cont3 := h_smooth3.continuousOn
  have hcat1 : ContinuousAt (prior12 .S1) (mixMLE1Lim .S3 0 τ₁Sq τ₂Sq η y) := by
    rw [mixMLE1Lim_S3_eq]
    exact h_cont1.continuousAt (isOpen_paramDomain3Prod.mem_nhds (mem3Prod hτ₁ hτ₂))
  have hcat3 : ContinuousAt prior3 (mixMLE3Lim .S3 0 τ₁Sq τ₂Sq η y) := by
    rw [mixMLE3Lim_S3_eq]
    exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds (mem2Prod hτ₁ hτ₂))
  have hpos_f1 := ae_eventually_mixMarginalLik_S1_pos .S3 0 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_int1 hcat1 (by rw [mixMLE1Lim_S3_eq]; exact h_pos1 _ (mem3Prod hτ₁ hτ₂))
  have hpos_f3 := ae_eventually_mixMarginalLik_S3_pos .S3 0 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_int3 hcat3 (by rw [mixMLE3Lim_S3_eq]; exact h_pos3 _ (mem2Prod hτ₁ hτ₂))
  have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  have hvar : 0 < τ₁Sq / (η * τ₂Sq + (1 - η) * y ^ 2) := div_pos hτ₁ (by positivity)
  have hpr : 0 < prior12 .S1 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq) :=
    div_pos (h_pos1 _ (mem3Prod hτ₁ hτ₂)) (h_pos3 _ (mem2Prod hτ₁ hτ₂))
  let P := mixProductLaw .S3 0 τ₁Sq τ₂Sq y
  let A1 := mixLaplace1 prior12 prior3 y n m
  let A3 := mixLaplace3 prior12 prior3 y n m
  let L : ℝ := √(2 * Real.pi) * √(τ₁Sq / (η * τ₂Sq + (1 - η) * y ^ 2)) *
    (prior12 .S1 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))
  let c : ℝ := Real.log (2 * Real.pi) + Real.log (τ₁Sq / (η * τ₂Sq + (1 - η) * y ^ 2)) +
    2 * Real.log (prior12 .S1 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))
  have hL_pos : 0 < L := by
    dsimp [L]; positivity
  have hc_eq : 2 * Real.log L = c := two_mul_log_const_ratio_mix (by positivity) hvar hpr
  have hmA1 := measurable_mixLaplace1 prior3 h_cont1 y n m
  have hmA3 := measurable_mixLaplace3 prior12 h_cont3 y n m
  have hdiv_ae := ae_tendsto_mixLaplace1_div_mixLaplace3_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_cont1 h_cont3 h_int1 h_int3 h_pos3
  have hY_prob := tendstoInMeasure_two_mul_log_div_sub_zero_gen hL_pos hmA1 hmA3 hdiv_ae
  rw [hc_eq] at hY_prob
  have hmY (k : ℕ) : AEMeasurable (fun ω ↦ 2 * Real.log (A1 k ω / A3 k ω) - c) P :=
    (((Real.measurable_log.comp ((hmA1 k).div (hmA3 k))).const_mul 2).sub
      measurable_const).aemeasurable
  have hadd :=
    (tendstoInDistribution_two_mul_mixLogLik_S1_sub_S3_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm
      hη).add_of_tendstoInMeasure_const hY_prob hmY
  have hadd_id : (fun ω : ℝ ↦ id ω + (0 : ℝ)) = id := by ext ω; simp
  rw [hadd_id] at hadd
  have hmTarget (k : ℕ) : AEMeasurable (fun ω ↦
      2 * Real.log (√((n k : ℝ) + m k) *
        (mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 /
          mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3)) - c) P := by
    have hp1 := measurable_mixPosterior h_cont1 h_cont2 h_cont3 (n k) y (m k) .S1
    have hp3 := measurable_mixPosterior h_cont1 h_cont2 h_cont3 (n k) y (m k) .S3
    exact (((Real.measurable_log.comp ((hp1.div hp3).const_mul _)).const_mul 2).sub
      measurable_const).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae hadd hmTarget ?_
  filter_upwards [hpos_f1, hpos_f3] with ω hx1 hx3
  filter_upwards [hx1, hx3, hn.eventually_gt_atTop 0] with k h1 h3 hnk
  have hpost_div : mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 /
        mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3 =
      mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 /
        mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3 := by
    have hden_pos : 0 < mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 +
        mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 +
        mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3 := by
      have h2 := mixMarginalLik_nonneg_S2 prior3 h_pos2 ω.1 (n k) ω.2 y (m k)
      linarith
    simp only [mixPosterior_def]
    exact div_div_div_cancel_right₀ hden_pos.ne' _ _
  rw [hpost_div, two_mul_log_mixLaplace_ratio (by positivity : (0 : ℝ) < (n k : ℝ) + m k)
    (ℓ1 := mixLogLik .S1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).1
      (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.2
      y ω.1 (n k) ω.2 (m k))
    (ℓ3 := mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
      y ω.1 (n k) ω.2 (m k)) h1 h3]
  dsimp [A1, A3, mixLaplace1, mixLaplace3]; ring

/-- **Shifted mixed log-posterior odds $\chi_1^2$ limit (`S2` vs `S3` under `S3`)**: under
`mixProductLaw .S3 0 τ₁Sq τ₂Sq y`, subtracting
`log (2π) + log (τ₂² / (η * τ₁²)) + 2 * log (π(θ* | S2) / π(θ* | S3))` yields convergence in
distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_log_mixPosterior_odds_S2_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_smooth1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (h_smooth2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (h_smooth3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (h_int2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_pos1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (h_pos2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    TendstoInDistribution
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        2 * Real.log (√((n k : ℝ) + m k) *
            (mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 /
              mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3)) -
          (Real.log (2 * Real.pi) + Real.log (τ₂Sq / (η * τ₁Sq)) +
            2 * Real.log (prior12 .S2 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ mixProductLaw .S3 0 τ₁Sq τ₂Sq y) (chiSquaredMeasure 1) := by
  have h_cont1 := h_smooth1.continuousOn
  have h_cont2 := h_smooth2.continuousOn
  have h_cont3 := h_smooth3.continuousOn
  have hcat2 : ContinuousAt (prior12 .S2) (mixMLE2Lim .S3 0 τ₁Sq τ₂Sq η y) := by
    rw [mixMLE2Lim_S3_eq]
    exact h_cont2.continuousAt (isOpen_paramDomain3Prod.mem_nhds (mem3Prod hτ₁ hτ₂))
  have hcat3 : ContinuousAt prior3 (mixMLE3Lim .S3 0 τ₁Sq τ₂Sq η y) := by
    rw [mixMLE3Lim_S3_eq]
    exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds (mem2Prod hτ₁ hτ₂))
  have hpos_f2 := ae_eventually_mixMarginalLik_S2_pos .S3 0 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_int2 hcat2 (by rw [mixMLE2Lim_S3_eq]; exact h_pos2 _ (mem3Prod hτ₁ hτ₂))
  have hpos_f3 := ae_eventually_mixMarginalLik_S3_pos .S3 0 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_int3 hcat3 (by rw [mixMLE3Lim_S3_eq]; exact h_pos3 _ (mem2Prod hτ₁ hτ₂))
  have hvar : 0 < τ₂Sq / (η * τ₁Sq) := div_pos hτ₂ (mul_pos hη₀ hτ₁)
  have hpr : 0 < prior12 .S2 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq) :=
    div_pos (h_pos2 _ (mem3Prod hτ₁ hτ₂)) (h_pos3 _ (mem2Prod hτ₁ hτ₂))
  let P := mixProductLaw .S3 0 τ₁Sq τ₂Sq y
  let A2 := mixLaplace2 prior12 prior3 y n m
  let A3 := mixLaplace3 prior12 prior3 y n m
  let L : ℝ := √(2 * Real.pi) * √(τ₂Sq / (η * τ₁Sq)) *
    (prior12 .S2 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))
  let c : ℝ := Real.log (2 * Real.pi) + Real.log (τ₂Sq / (η * τ₁Sq)) +
    2 * Real.log (prior12 .S2 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))
  have hL_pos : 0 < L := by
    dsimp [L]; positivity
  have hc_eq : 2 * Real.log L = c := two_mul_log_const_ratio_mix (by positivity) hvar hpr
  have hmA2 := measurable_mixLaplace2 prior3 h_cont2 y n m
  have hmA3 := measurable_mixLaplace3 prior12 h_cont3 y n m
  have hdiv_ae := ae_tendsto_mixLaplace2_div_mixLaplace3_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
    prior12 prior3 h_cont2 h_cont3 h_int2 h_int3 h_pos3
  have hY_prob := tendstoInMeasure_two_mul_log_div_sub_zero_gen hL_pos hmA2 hmA3 hdiv_ae
  rw [hc_eq] at hY_prob
  have hmY (k : ℕ) : AEMeasurable (fun ω ↦ 2 * Real.log (A2 k ω / A3 k ω) - c) P :=
    (((Real.measurable_log.comp ((hmA2 k).div (hmA3 k))).const_mul 2).sub
      measurable_const).aemeasurable
  have hadd :=
    (tendstoInDistribution_two_mul_mixLogLik_S2_sub_S3_S3 hτ₁ hτ₂ y hn
      m).add_of_tendstoInMeasure_const hY_prob hmY
  have hadd_id : (fun ω : ℝ ↦ id ω + (0 : ℝ)) = id := by ext ω; simp
  rw [hadd_id] at hadd
  have hmTarget (k : ℕ) : AEMeasurable (fun ω ↦
      2 * Real.log (√((n k : ℝ) + m k) *
        (mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 /
          mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3)) - c) P := by
    have hp2 := measurable_mixPosterior h_cont1 h_cont2 h_cont3 (n k) y (m k) .S2
    have hp3 := measurable_mixPosterior h_cont1 h_cont2 h_cont3 (n k) y (m k) .S3
    exact (((Real.measurable_log.comp ((hp2.div hp3).const_mul _)).const_mul 2).sub
      measurable_const).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae hadd hmTarget ?_
  filter_upwards [hpos_f2, hpos_f3] with ω hx2 hx3
  filter_upwards [hx2, hx3, hn.eventually_gt_atTop 0] with k h2 h3 hnk
  have hpost_div : mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 /
        mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3 =
      mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 /
        mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3 := by
    have hden_pos : 0 < mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 +
        mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 +
        mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3 := by
      have h1 := mixMarginalLik_nonneg_S1 prior3 h_pos1 ω.1 (n k) ω.2 y (m k)
      linarith
    simp only [mixPosterior_def]
    exact div_div_div_cancel_right₀ hden_pos.ne' _ _
  rw [hpost_div, two_mul_log_mixLaplace_ratio (by positivity : (0 : ℝ) < (n k : ℝ) + m k)
    (ℓ1 := mixLogLik .S2 (mixMLE2 ω.1 (n k) ω.2 (m k)).1
      (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1 (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2
      y ω.1 (n k) ω.2 (m k))
    (ℓ3 := mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
      y ω.1 (n k) ω.2 (m k)) h2 h3]
  dsimp [A2, A3, mixLaplace2, mixLaplace3]; ring

/-! ### 3. Unconditional BGe Conjugate Specializations for `S3` -/

/-- **Unconditional BGe specialization of Theorem 3.2**: for any valid BGe
hyperparameters `α₁, ..., α₆, β, lam > 0` and `τ₁Sq, τ₂Sq > 0`,
`√n * (1 - obsPosterior (bgePrior12 ...) (bgePrior3 ...) x n .S3)` is `O_p(1)` under
`obsProductLaw .S3 0 τ₁Sq τ₂Sq`. -/
theorem boundedInProbability_bge_sqrt_mul_one_sub_obsPosterior_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hα₄ : 0 < α₄) (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam) :
    BoundedInProbability
      (fun n (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        √(n : ℝ) *
          (1 - obsPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n .S3))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) :=
  boundedInProbability_sqrt_mul_one_sub_obsPosterior_S3 hτ₁ hτ₂ _ _
    (contDiffOn_bgePrior12_S1 _ _ _ _ _ _) (contDiffOn_bgePrior12_S2 _ _ _ _ _ _)
    (contDiffOn_bgePrior3 _ _ _) (integrableOn_bgePrior12_S1 hα₁ hα₂ hβ hlam)
    (integrableOn_bgePrior12_S2 hα₃ hα₄ hβ hlam) (integrableOn_bgePrior3 hα₅ hα₆ hβ)
    (fun _ hθ ↦ bgePrior12_pos_S1 _ _ hα₁ hα₂ hβ hlam hθ)
    (fun _ hθ ↦ bgePrior12_pos_S2 _ _ hα₃ hα₄ hβ hlam hθ)
    (fun _ hθ ↦ bgePrior3_pos hα₅ hα₆ hβ hθ)

/-- **Unconditional BGe specialization of Remark 4 (`S1` vs `S3`)**: for any valid BGe
hyperparameters, the properly shifted observational log-posterior odds converges in distribution to
`chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_bge_log_obsPosterior_odds_S1_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hα₄ : 0 < α₄) (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        2 * Real.log (√(n : ℝ) *
            (obsPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n .S1 /
              obsPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n .S3)) -
          (Real.log (2 * Real.pi) + Real.log (τ₁Sq / τ₂Sq) +
            2 * Real.log (bgePrior12 α₁ α₂ α₃ α₄ β lam .S1 (0, τ₁Sq, τ₂Sq) /
              bgePrior3 α₅ α₆ β (τ₁Sq, τ₂Sq))))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (chiSquaredMeasure 1) :=
  tendstoInDistribution_log_obsPosterior_odds_S1_S3 hτ₁ hτ₂ _ _
    (contDiffOn_bgePrior12_S1 _ _ _ _ _ _) (contDiffOn_bgePrior12_S2 _ _ _ _ _ _)
    (contDiffOn_bgePrior3 _ _ _) (integrableOn_bgePrior12_S1 hα₁ hα₂ hβ hlam)
    (integrableOn_bgePrior3 hα₅ hα₆ hβ)
    (fun _ hθ ↦ bgePrior12_pos_S1 _ _ hα₁ hα₂ hβ hlam hθ)
    (fun _ hθ ↦ bgePrior12_pos_S2 _ _ hα₃ hα₄ hβ hlam hθ)
    (fun _ hθ ↦ bgePrior3_pos hα₅ hα₆ hβ hθ)

/-- **Unconditional BGe specialization of Remark 4 (`S2` vs `S3`)**: for any valid BGe
hyperparameters, the properly shifted observational log-posterior odds converges in distribution to
`chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_bge_log_obsPosterior_odds_S2_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hα₄ : 0 < α₄) (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        2 * Real.log (√(n : ℝ) *
            (obsPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n .S2 /
              obsPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n .S3)) -
          (Real.log (2 * Real.pi) + Real.log (τ₂Sq / τ₁Sq) +
            2 * Real.log (bgePrior12 α₁ α₂ α₃ α₄ β lam .S2 (0, τ₁Sq, τ₂Sq) /
              bgePrior3 α₅ α₆ β (τ₁Sq, τ₂Sq))))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (chiSquaredMeasure 1) :=
  tendstoInDistribution_log_obsPosterior_odds_S2_S3 hτ₁ hτ₂ _ _
    (contDiffOn_bgePrior12_S1 _ _ _ _ _ _) (contDiffOn_bgePrior12_S2 _ _ _ _ _ _)
    (contDiffOn_bgePrior3 _ _ _) (integrableOn_bgePrior12_S2 hα₃ hα₄ hβ hlam)
    (integrableOn_bgePrior3 hα₅ hα₆ hβ)
    (fun _ hθ ↦ bgePrior12_pos_S1 _ _ hα₁ hα₂ hβ hlam hθ)
    (fun _ hθ ↦ bgePrior12_pos_S2 _ _ hα₃ hα₄ hβ hlam hθ)
    (fun _ hθ ↦ bgePrior3_pos hα₅ hα₆ hβ hθ)

/-- **Unconditional BGe specialization of Theorem 4.2**: for any valid BGe
hyperparameters `α₁, ..., α₆, β, lam > 0`, `τ₁Sq, τ₂Sq > 0`, `y : ℝ`, and `0 < η ≤ 1`,
`√(n_k + m_k) * (1 - mixPosterior (bgePrior12 ...) (bgePrior3 ...) ω.1 (n k) ω.2 y (m k) .S3)` is
`O_p(1)` under `mixProductLaw .S3 0 τ₁Sq τ₂Sq y`. -/
theorem boundedInProbability_bge_sqrt_mul_one_sub_mixPosterior_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hα₄ : 0 < α₄) (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam) :
    BoundedInProbability
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        √((n k : ℝ) + m k) *
          (1 - mixPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β)
            ω.1 (n k) ω.2 y (m k) .S3))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) :=
  boundedInProbability_sqrt_mul_one_sub_mixPosterior_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη _ _
    (contDiffOn_bgePrior12_S1 _ _ _ _ _ _) (contDiffOn_bgePrior12_S2 _ _ _ _ _ _)
    (contDiffOn_bgePrior3 _ _ _) (integrableOn_bgePrior12_S1 hα₁ hα₂ hβ hlam)
    (integrableOn_bgePrior12_S2 hα₃ hα₄ hβ hlam) (integrableOn_bgePrior3 hα₅ hα₆ hβ)
    (fun _ hθ ↦ bgePrior12_pos_S1 _ _ hα₁ hα₂ hβ hlam hθ)
    (fun _ hθ ↦ bgePrior12_pos_S2 _ _ hα₃ hα₄ hβ hlam hθ)
    (fun _ hθ ↦ bgePrior3_pos hα₅ hα₆ hβ hθ)

/-! ### 4. Formalization-Note Counterexamples -/

/-- **Formalization-note counterexample** for Remark 4 (Eq. (4), `uai2026-template.tex:238`):
under `obsProductLaw .S3 0 1 1` with score-equivalent BGe priors (`α = 3, β = 1/2, lam = 1`), the
exact constant shift is `0` (`log(2π) + 0 + 2 * log((2π)^(-1/2)) = 0`), whereas the literal Remark 4
expression adds `log (prior12 .S1 (0, 1, 1) / prior3 (1, 1)) = -(1/2) log(2π) ≠ 0`, shifting the
limiting mean from `1` to `1 - (1/2) log(2π)`. -/
theorem not_tendstoInDistribution_remark34_literal_bge :
    let prior12 := bgePrior12 3 (3 - 1 / 2) (3 - 1 / 2) 3 (1 / 2) 1
    let prior3 := bgePrior3 (3 - 1 / 2) 3 (1 / 2)
    ¬ TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        2 * Real.log (√(n : ℝ) * (obsPosterior prior12 prior3 x n .S1 /
            obsPosterior prior12 prior3 x n .S3)) +
          Real.log (prior12 .S1 (0, 1, 1) / prior3 (1, 1)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 1 1) (chiSquaredMeasure 1) := by
  intro prior12 prior3 h_lit
  let c₀ : ℝ := Real.log (prior12 .S1 (0, 1, 1) / prior3 (1, 1))
  have hpr : prior12 .S1 (0, 1, 1) / prior3 (1, 1) = (√(2 * Real.pi))⁻¹ := by
    have h12 : 0 < inverseGammaPDFReal (3 - 1 / 2) (1 / 2) 1 := by
      rw [inverseGammaPDFReal_of_pos (by norm_num) (by norm_num) one_pos]
      have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 - 1 / 2)
      positivity
    have h3 : 0 < inverseGammaPDFReal 3 (1 / 2) 1 := by
      rw [inverseGammaPDFReal_of_pos (by norm_num) (by norm_num) one_pos]
      have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3)
      positivity
    dsimp [prior12, prior3]
    rw [bgePrior12_S1, bgePrior3_def]
    have hg : gaussianPDFReal 0 (Real.toNNReal (1 * 1)) 0 = (√(2 * Real.pi))⁻¹ := by
      simp
    rw [hg]; field_simp [h12.ne', h3.ne']
  have hshift_zero : Real.log (2 * Real.pi) + Real.log ((1 : ℝ) / 1) + 2 * c₀ = 0 := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    dsimp [c₀]; rw [hpr, div_one, Real.log_one, Real.log_inv, Real.log_sqrt h2pi.le]; ring
  have hc₀_neg : c₀ < 0 := by
    have h1lt : (1 : ℝ) < √(2 * Real.pi) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
    dsimp [c₀]; rw [hpr, Real.log_inv]; exact neg_lt_zero.mpr (Real.log_pos h1lt)
  have h_true := tendstoInDistribution_bge_log_obsPosterior_odds_S1_S3 (τ₁Sq := 1) (τ₂Sq := 1)
    one_pos one_pos (α₁ := 3) (α₂ := 3 - 1 / 2) (α₃ := 3 - 1 / 2) (α₄ := 3)
    (α₅ := 3 - 1 / 2) (α₆ := 3) (β := 1 / 2) (lam := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one_pos
  have h_true0 : TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        2 * Real.log (√(n : ℝ) * (obsPosterior prior12 prior3 x n .S1 /
            obsPosterior prior12 prior3 x n .S3)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 1 1) (chiSquaredMeasure 1) := by
    have hshift_true : Real.log (2 * Real.pi) + Real.log ((1 : ℝ) / 1) +
        2 * Real.log (bgePrior12 3 (3 - 1 / 2) (3 - 1 / 2) 3 (1 / 2) 1 .S1 (0, 1, 1) /
          bgePrior3 (3 - 1 / 2) 3 (1 / 2) (1, 1)) = 0 := hshift_zero
    simpa only [hshift_true, sub_zero] using h_true
  have h_shift := h_true0.continuous_comp (g := fun z : ℝ ↦ z + c₀) (by fun_prop)
  have hmeas_eq : (chiSquaredMeasure 1).map (fun z : ℝ ↦ z + c₀) = chiSquaredMeasure 1 := by
    have h := tendstoInDistribution_unique
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        2 * Real.log (√(n : ℝ) * (obsPosterior prior12 prior3 x n .S1 /
            obsPosterior prior12 prior3 x n .S3)) + c₀)
      h_shift h_lit
    simpa only [Function.comp_def, id_eq, Measure.map_id] using h
  have hid : Integrable (fun z : ℝ ↦ z) (chiSquaredMeasure 1) := by
    simpa only [Real.rpow_one] using
      (integrable_rpow_chiSquaredMeasure_iff (k := 1) one_pos 1).mpr (by norm_num)
  have h_int := congrArg (fun μ : Measure ℝ ↦ ∫ z, z ∂μ) hmeas_eq
  rw [integral_map (f := fun z : ℝ ↦ z) (by fun_prop) continuous_id.aestronglyMeasurable,
    integral_add hid (integrable_const c₀),
    integral_id_chiSquaredMeasure zero_le_one,
    integral_const, probReal_univ, one_smul] at h_int
  linarith

private lemma discrepancyObsSample_suff :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![0, 1]
    suffS1X x 2 = 1 ∧ suffS2X x 2 = 2 ∧ suffS12X x 2 = 1 := by
  simp only [suffS1X_def, suffS2X_def, suffS12X_def, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  norm_num

/-- **Formalization-note counterexample** for Appendix F (Eq. (58), `uai2026-template.tex:1095`):
for concrete sample `(n = 2, x = ![![1,1], ![0,1]], m = 1, y₁ = 0, y = 1)`, the exact difference
`mixLogLik .S3 (mixMLE3) - mixLogLik .S1 (mixMLE1)` strictly disagrees with the literal
Eq. (58) formula, which adds a spurious observational term
`+(n / 2) log (1 - (S_{12}^X)^2 / (S_1^X S_2^X)) = log(1/2) < 0`. -/
theorem mixLogLik_S3_sub_S1_at_MLE_ne_appendix_eq :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![0, 1]
    let y₁ : ℕ → ℝ := fun _ ↦ 0
    mixLogLik .S3 0 (mixMLE3 x 2 y₁ 1).1 (mixMLE3 x 2 y₁ 1).2 1 x 2 y₁ 1 -
      mixLogLik .S1 (mixMLE1 x 2 y₁ 1 1).1 (mixMLE1 x 2 y₁ 1 1).2.1
        (mixMLE1 x 2 y₁ 1 1).2.2 1 x 2 y₁ 1 ≠
      (((2 : ℕ) : ℝ) + 1) / 2 * Real.log (1 - (suffS12X x 2 + suffS12Y y₁ 1 1) ^ 2 /
          ((suffS1X x 2 + suffS1Y y₁ 1) * (suffS2X x 2 + suffS2Y 1 1))) +
        ((2 : ℕ) : ℝ) / 2 *
          Real.log (1 - (suffS12X x 2) ^ 2 / (suffS1X x 2 * suffS2X x 2)) := by
  intro x y₁ h_eq
  obtain ⟨hs1, hs2, hs12⟩ := discrepancyObsSample_suff
  have hdet : 0 < suffS1X x 2 * suffS2X x 2 - (suffS12X x 2) ^ 2 := by rw [hs1, hs2, hs12]; norm_num
  have h_exact := mixLogLik_S1_sub_S3_at_MLE (y₁ := y₁) (y := 1) (m := 1) (by decide) hdet
  have h_neg : mixLogLik .S3 0 (mixMLE3 x 2 y₁ 1).1 (mixMLE3 x 2 y₁ 1).2 1 x 2 y₁ 1 -
      mixLogLik .S1 (mixMLE1 x 2 y₁ 1 1).1 (mixMLE1 x 2 y₁ 1 1).2.1
        (mixMLE1 x 2 y₁ 1 1).2.2 1 x 2 y₁ 1 =
      (((2 : ℕ) : ℝ) + 1) / 2 * Real.log (1 - (suffS12X x 2 + suffS12Y y₁ 1 1) ^ 2 /
        ((suffS1X x 2 + suffS1Y y₁ 1) * (suffS2X x 2 + suffS2Y 1 1))) := by
    linarith [h_exact]
  rw [h_neg] at h_eq
  have h_extra : Real.log (1 - (suffS12X x 2) ^ 2 / (suffS1X x 2 * suffS2X x 2)) = 0 := by
    linarith
  have hval : (1 : ℝ) - (suffS12X x 2) ^ 2 / (suffS1X x 2 * suffS2X x 2) = 1 / 2 := by
    rw [hs1, hs2, hs12]; norm_num
  rw [hval] at h_extra
  exact (Real.log_neg (by norm_num) (by norm_num)).ne h_extra

/-- **Formalization-note counterexample** for Appendix F (Eq. (59), `uai2026-template.tex:1106`):
for concrete sample `(n = 2, x = ![![1,1], ![0,1]], m = 1, y₁ = 0, y = 1)`,
`2 * (mixLogLik .S3 (mixMLE3) - mixLogLik .S2 (mixMLE2)) = 2 * log(1/2) ≠ log(1/2)`, refuting
the printed right-hand side `(n / 2) log(1 - (S_{12}^X)^2 / (S_1^X S_2^X))`. -/
theorem two_mul_mixLogLik_S3_sub_S2_at_MLE_ne_appendix_eq :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![0, 1]
    let y₁ : ℕ → ℝ := fun _ ↦ 0
    2 * (mixLogLik .S3 0 (mixMLE3 x 2 y₁ 1).1 (mixMLE3 x 2 y₁ 1).2 1 x 2 y₁ 1 -
        mixLogLik .S2 (mixMLE2 x 2 y₁ 1).1 (mixMLE2 x 2 y₁ 1).2.1
          (mixMLE2 x 2 y₁ 1).2.2 1 x 2 y₁ 1) ≠
      ((2 : ℕ) : ℝ) / 2 *
        Real.log (1 - (suffS12X x 2) ^ 2 / (suffS1X x 2 * suffS2X x 2)) := by
  intro x y₁ h_eq
  obtain ⟨hs1, hs2, hs12⟩ := discrepancyObsSample_suff
  have hdet : 0 < suffS1X x 2 * suffS2X x 2 - (suffS12X x 2) ^ 2 := by rw [hs1, hs2, hs12]; norm_num
  have h_exact := mixLogLik_S2_sub_S3_at_MLE (y₁ := y₁) (y := 1) (m := 1) (by decide) hdet
  have h_two : 2 * (mixLogLik .S3 0 (mixMLE3 x 2 y₁ 1).1 (mixMLE3 x 2 y₁ 1).2 1 x 2 y₁ 1 -
        mixLogLik .S2 (mixMLE2 x 2 y₁ 1).1 (mixMLE2 x 2 y₁ 1).2.1
          (mixMLE2 x 2 y₁ 1).2.2 1 x 2 y₁ 1) =
      (2 : ℝ) * Real.log (1 - (suffS12X x 2) ^ 2 / (suffS1X x 2 * suffS2X x 2)) := by
    linarith [h_exact]
  rw [h_two] at h_eq
  have hval : (1 : ℝ) - (suffS12X x 2) ^ 2 / (suffS1X x 2 * suffS2X x 2) = 1 / 2 := by
    rw [hs1, hs2, hs12]; norm_num
  rw [hval] at h_eq
  have h_zero : Real.log (1 / 2 : ℝ) = 0 := by linarith
  exact (Real.log_neg (by norm_num) (by norm_num)).ne h_zero

/-- **Formalization-note counterexample** for Appendix F (`uai2026-template.tex:1111`): under
`mixProductLaw .S3 0 1 1 0` with `n_k = m_k = k + 1` (`η = 1 / 2`) and BGe priors
(`α_i = 2, β = 1, lam = 1`), `√(n_k + m_k) * log (f(D_mix | S^3) / f(D_mix | S^1))` is NOT
`O_p(1)` (since `log(f(D_mix | S^3) / f(D_mix | S^1)) ~ (1 / 2) log(n_k + m_k) → +∞` while
`√(n_k + m_k) → +∞`). -/
theorem not_boundedInProbability_sqrt_mul_log_mixMarginalLik_S3_div_S1 :
    let prior12 := bgePrior12 2 2 2 2 1 1
    let prior3 := bgePrior3 2 2 1
    ¬ BoundedInProbability
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        √(((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) *
          Real.log (mixMarginalLik prior12 prior3 ω.1 (k + 1) ω.2 0 (k + 1) .S3 /
            mixMarginalLik prior12 prior3 ω.1 (k + 1) ω.2 0 (k + 1) .S1))
      (mixProductLaw .S3 0 1 1 0) := by
  intro prior12 prior3 h_bad
  let P := mixProductLaw .S3 0 1 1 0
  let n : ℕ → ℕ := fun k ↦ k + 1
  have hη : Tendsto (fun k : ℕ ↦ ((n k : ℝ) / ((n k : ℝ) + n k))) atTop (𝓝 (1 / 2 : ℝ)) :=
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).congr fun k ↦ by
      dsimp only [n]
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hk]; ring
  have hB1 := boundedInProbability_sqrt_mul_mixMarginalLik_S1_div_S3 (τ₁Sq := 1) (τ₂Sq := 1)
    one_pos one_pos 0 (n := n) (m := n) (η := 1 / 2) (by norm_num) (by norm_num)
    (tendsto_add_atTop_nat 1) (tendsto_add_atTop_nat 1) hη prior12 prior3
    (contDiffOn_bgePrior12_S1 _ _ _ _ _ _) (contDiffOn_bgePrior3 _ _ _)
    (integrableOn_bgePrior12_S1 two_pos two_pos one_pos one_pos)
    (integrableOn_bgePrior3 two_pos two_pos one_pos)
    (fun _ hθ ↦ bgePrior3_pos two_pos two_pos one_pos hθ)
  rw [boundedInProbability_iff] at h_bad hB1
  obtain ⟨M₁, hM₁, hev₁⟩ := h_bad (1 / 4) (by norm_num)
  obtain ⟨M₂, hM₂, hev₂⟩ := hB1 (1 / 4) (by norm_num)
  have hsq : Tendsto (fun k : ℕ ↦ √(((n k : ℝ) + n k))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono
      (fun k ↦ le_add_of_nonneg_right (Nat.cast_nonneg (n k)))
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  obtain ⟨k, hk1, hk2, hN1, hN2⟩ :=
    (hev₁.and (hev₂.and ((hsq.eventually_gt_atTop M₁).and
      (hsq.eventually_gt_atTop (M₂ * Real.exp 1))))).exists
  have hsq_pos : 0 < √(((n k : ℝ) + n k)) :=
    Real.sqrt_pos.mpr (by positivity)
  let A : Set ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) :=
    {ω | 1 ≤ |Real.log (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S3 /
      mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S1)|}
  let B : Set ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) :=
    {ω | Real.exp (-1) ≤ |mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S1 /
      mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S3|}
  have hsubA : A ⊆ {ω | M₁ < |√(((n k : ℝ) + n k)) *
      Real.log (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S3 /
        mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S1)|} := fun ω hω ↦ by
    simp only [A, Set.mem_ofPred_eq] at hω ⊢
    rw [abs_mul, abs_of_pos hsq_pos]
    exact lt_of_lt_of_le hN1 (le_mul_of_one_le_right hsq_pos.le hω)
  have hsubB : B ⊆ {ω | M₂ < |√(((n k : ℝ) + n k)) *
      (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S1 /
        mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S3)|} := fun ω hω ↦ by
    simp only [B, Set.mem_ofPred_eq] at hω ⊢
    rw [abs_mul, abs_of_pos hsq_pos]
    have hmul : M₂ = (M₂ * Real.exp 1) * Real.exp (-1) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc M₂ = (M₂ * Real.exp 1) * Real.exp (-1) := hmul
      _ < √(((n k : ℝ) + n k)) * Real.exp (-1) := mul_lt_mul_of_pos_right hN2 (Real.exp_pos _)
      _ ≤ √(((n k : ℝ) + n k)) * |mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S1 /
          mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S3| :=
        mul_le_mul_of_nonneg_left hω hsq_pos.le
  have hcov : (Set.univ : Set ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ))) ⊆ A ∪ B :=
    fun ω _ ↦ by
      by_cases hω : ω ∈ A
      · exact Or.inl hω
      · refine Or.inr ?_
        simp only [A, B, Set.mem_ofPred_eq, not_le] at hω ⊢
        have hf1 : 0 < mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S1 := by
          rw [bge_mixMarginalLik_eq two_pos two_pos two_pos two_pos two_pos two_pos one_pos one_pos]
          exact bgeMixWeight_pos two_pos two_pos two_pos two_pos two_pos two_pos one_pos one_pos
            _ _ _ _ _ .S1
        have hf3 : 0 < mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S3 := by
          rw [bge_mixMarginalLik_eq two_pos two_pos two_pos two_pos two_pos two_pos one_pos one_pos]
          exact bgeMixWeight_pos two_pos two_pos two_pos two_pos two_pos two_pos one_pos one_pos
            _ _ _ _ _ .S3
        have hlt1 : Real.log (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S3 /
            mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S1) ≤ 1 :=
          (le_abs_self _).trans hω.le
        have hrat_eq : mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S1 /
            mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S3 =
            Real.exp (-Real.log (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S3 /
              mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 0 (n k) .S1)) := by
          rw [Real.exp_neg, Real.exp_log (div_pos hf3 hf1), inv_div]
        rw [abs_of_pos (div_pos hf1 hf3), hrat_eq]
        exact Real.exp_le_exp.mpr (neg_le_neg hlt1)
  have hle : P.real Set.univ ≤ P.real A + P.real B :=
    (measureReal_mono hcov).trans (measureReal_union_le A B)
  have hA : P.real A ≤ 1 / 4 := (measureReal_mono hsubA).trans hk1
  have hB : P.real B ≤ 1 / 4 := (measureReal_mono hsubB).trans hk2
  have huniv : P.real Set.univ = 1 := probReal_univ
  linarith

/-- **Formalization-note counterexample** for Theorem G.1 (`uai2026-template.tex:1124–1125`):
the literal statement prints `√η` (`η = 1/4`) in the denominator instead of `√lam` (`lam = 1`),
scaling the marginal likelihood by `2`. -/
theorem bge_obsMarginalLik_S1_ne_sqrt_eta_formula :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let eta : ℝ := 1 / 4
    obsMarginalLik (bgePrior12 1 1 1 1 1 1) (bgePrior3 1 1 1) x 1 .S1 ≠
      ((2 * (1 : ℝ)) ^ ((1 : ℝ) + 1) * Real.Gamma (1 + (1 : ℝ) / 2) *
          Real.Gamma (1 + (1 : ℝ) / 2)) /
        (√eta * Real.pi ^ (1 : ℕ) * Real.Gamma 1 * Real.Gamma 1) *
        ((suffS2Xlam x 1 1) ^ ((1 : ℝ) + ((1 : ℝ) - 1) / 2) /
          (suffS2Xbeta x 1 1) ^ ((1 : ℝ) + (1 : ℝ) / 2)) *
        (1 / (suffS1Xbeta x 1 1 * suffS2Xlam x 1 1 - (suffS12X x 1) ^ 2) ^
          ((1 : ℝ) + (1 : ℝ) / 2)) := by
  intro x eta h_eq
  have hpos : 0 < obsMarginalLik (bgePrior12 1 1 1 1 1 1) (bgePrior3 1 1 1) x 1 .S1 := by
    rw [bge_obsMarginalLik_eq one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos]
    exact bgeObsWeight_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos x 1 .S1
  have hexact := bge_obsMarginalLik_S1 1 1 1 1 one_pos one_pos one_pos one_pos x 1
  simp only [Nat.cast_one] at hexact
  have hsqrt : √eta = 1 / 2 := by
    dsimp [eta]; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_double :
      ((2 * (1 : ℝ)) ^ ((1 : ℝ) + 1) * Real.Gamma (1 + (1 : ℝ) / 2) *
          Real.Gamma (1 + (1 : ℝ) / 2)) /
        (√eta * Real.pi ^ (1 : ℕ) * Real.Gamma 1 * Real.Gamma 1) *
        ((suffS2Xlam x 1 1) ^ ((1 : ℝ) + ((1 : ℝ) - 1) / 2) /
          (suffS2Xbeta x 1 1) ^ ((1 : ℝ) + (1 : ℝ) / 2)) *
        (1 / (suffS1Xbeta x 1 1 * suffS2Xlam x 1 1 - (suffS12X x 1) ^ 2) ^
          ((1 : ℝ) + (1 : ℝ) / 2)) =
      2 * obsMarginalLik (bgePrior12 1 1 1 1 1 1) (bgePrior3 1 1 1) x 1 .S1 := by
    rw [hexact, hsqrt, Real.sqrt_one]; ring
  linarith

/-- **Formalization-note counterexample** for Theorem G.2 (`uai2026-template.tex:1167`): the
literal statement prints `√η` and `π^(n + (m + 1) / 2)` instead of `√lam` and `π^(n + m / 2)`
(`lam = 1`, `η = 1 / 4`, `n = 1`, `m = 1`). -/
theorem bge_mixMarginalLik_S1_ne_appendix_formula :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let y₁ : ℕ → ℝ := fun _ ↦ 0
    let eta : ℝ := 1 / 4
    mixMarginalLik (bgePrior12 1 1 1 1 1 1) (bgePrior3 1 1 1) x 1 y₁ 0 1 .S1 ≠
      ((2 * (1 : ℝ)) ^ ((1 : ℝ) + 1) * Real.Gamma (1 + (1 : ℝ) / 2) *
          Real.Gamma (1 + ((1 : ℝ) + 1) / 2)) /
        (√eta * Real.pi ^ ((1 : ℝ) + ((1 : ℝ) + 1) / 2) * Real.Gamma 1 * Real.Gamma 1) *
        ((suffS2Xlam x 1 1 + suffS2Y 0 1) ^ ((1 : ℝ) + ((1 : ℝ) + 1 - 1) / 2) /
          (suffS2Xbeta x 1 1) ^ ((1 : ℝ) + (1 : ℝ) / 2)) *
        (1 / ((suffS1Xbeta x 1 1 + suffS1Y y₁ 1) * (suffS2Xlam x 1 1 + suffS2Y 0 1) -
          (suffS12X x 1 + suffS12Y y₁ 0 1) ^ 2) ^ ((1 : ℝ) + ((1 : ℝ) + 1) / 2)) := by
  intro x y₁ eta h_eq
  have hpos : 0 <
      mixMarginalLik (bgePrior12 1 1 1 1 1 1) (bgePrior3 1 1 1) x 1 y₁ 0 1 .S1 := by
    rw [bge_mixMarginalLik_eq one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos]
    exact bgeMixWeight_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos
      x 1 y₁ 0 1 .S1
  have hexact := bge_mixMarginalLik_S1 1 1 1 1 one_pos one_pos one_pos one_pos x 1 y₁ 0 1
  simp only [Nat.cast_one] at hexact
  have hsqrt : √eta = 1 / 2 := by
    dsimp [eta]; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpi : Real.pi ^ ((1 : ℝ) + ((1 : ℝ) + 1) / 2) =
      √Real.pi * Real.pi ^ ((1 : ℝ) + (1 : ℝ) / 2) := by
    rw [show (1 : ℝ) + ((1 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + ((1 : ℝ) + 1 / 2) by norm_num,
      Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
  have hscale :
      ((2 * (1 : ℝ)) ^ ((1 : ℝ) + 1) * Real.Gamma (1 + (1 : ℝ) / 2) *
          Real.Gamma (1 + ((1 : ℝ) + 1) / 2)) /
        (√eta * Real.pi ^ ((1 : ℝ) + ((1 : ℝ) + 1) / 2) * Real.Gamma 1 * Real.Gamma 1) *
        ((suffS2Xlam x 1 1 + suffS2Y 0 1) ^ ((1 : ℝ) + ((1 : ℝ) + 1 - 1) / 2) /
          (suffS2Xbeta x 1 1) ^ ((1 : ℝ) + (1 : ℝ) / 2)) *
        (1 / ((suffS1Xbeta x 1 1 + suffS1Y y₁ 1) * (suffS2Xlam x 1 1 + suffS2Y 0 1) -
          (suffS12X x 1 + suffS12Y y₁ 0 1) ^ 2) ^ ((1 : ℝ) + ((1 : ℝ) + 1) / 2)) =
      (2 / √Real.pi) *
        mixMarginalLik (bgePrior12 1 1 1 1 1 1) (bgePrior3 1 1 1) x 1 y₁ 0 1 .S1 := by
    rw [hexact, hsqrt, Real.sqrt_one, hpi]
    have hsp : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]
  rw [hscale] at h_eq
  have hgt : 1 < 2 / √Real.pi := by
    rw [one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  nlinarith

/-- **Formalization-note counterexample** for Remark 7 (`uai2026-template.tex:375–382`, `2β = λ`
vs `2βλ = 1`): at `α = 1`, `β = 1`, `lam = 2` (so `2 * β = lam`), score equivalence
`obsPosterior ... .S1 = obsPosterior ... .S2` fails on the concrete `n = 1` sample
`x 0 = ![2, 0]`. -/
theorem bge_scoreEquiv_ne_two_beta_eq_lam :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
    let prior12 := bgePrior12 1 (1 - 1 / 2) (1 - 1 / 2) 1 1 2
    let prior3 := bgePrior3 (1 - 1 / 2) 1 1
    obsPosterior prior12 prior3 x 1 .S1 ≠ obsPosterior prior12 prior3 x 1 .S2 := by
  intro x prior12 prior3 h_eq
  have hm1 := bge_obsMarginalLik_S1 (α₁ := 1) (α₂ := 1 - 1 / 2) (β := 1) (lam := 2)
    (1 - 1 / 2) 1 (1 - 1 / 2) 1 one_pos (by norm_num) one_pos two_pos x 1
  have hm2 := bge_obsMarginalLik_S2 (α₃ := 1 - 1 / 2) (α₄ := 1) (β := 1) (lam := 2)
    1 (1 - 1 / 2) (1 - 1 / 2) 1 (by norm_num) one_pos one_pos two_pos x 1
  simp only [Nat.cast_one] at hm1 hm2
  have hs1x : suffS1X x 1 = 4 := by simp [x, suffS1X_def]; norm_num
  have hs2x : suffS2X x 1 = 0 := by simp [x, suffS2X_def]
  have hs12x : suffS12X x 1 = 0 := by simp [x, suffS12X_def]
  have hsuff : suffS1Xlam x 1 2 = 9 / 2 ∧ suffS2Xlam x 1 2 = 1 / 2 ∧
      suffS1Xbeta x 1 1 = 6 ∧ suffS2Xbeta x 1 1 = 2 := by
    simp [suffS1Xlam_def, suffS2Xlam_def, suffS1Xbeta_def, suffS2Xbeta_def, hs1x, hs2x]
    norm_num
  obtain ⟨h1l, h2l, h1b, h2b⟩ := hsuff
  have hden_pos : 0 < obsMarginalLik prior12 prior3 x 1 .S1 +
      obsMarginalLik prior12 prior3 x 1 .S2 + obsMarginalLik prior12 prior3 x 1 .S3 := by
    rw [bge_obsMarginalLik_eq one_pos (by norm_num) (by norm_num) one_pos (by norm_num) one_pos
        one_pos two_pos,
      bge_obsMarginalLik_eq one_pos (by norm_num) (by norm_num) one_pos (by norm_num) one_pos
        one_pos two_pos,
      bge_obsMarginalLik_eq one_pos (by norm_num) (by norm_num) one_pos (by norm_num) one_pos
        one_pos two_pos]
    have hp : ∀ S : CausalStructure,
        0 < bgeObsWeight 1 (1 - 1 / 2) (1 - 1 / 2) 1 (1 - 1 / 2) 1 1 2 x 1 S :=
      bgeObsWeight_pos one_pos (by norm_num) (by norm_num) one_pos (by norm_num) one_pos
        one_pos two_pos x 1
    exact add_pos (add_pos (hp .S1) (hp .S2)) (hp .S3)
  simp only [obsPosterior_def] at h_eq
  have hm_eq : obsMarginalLik prior12 prior3 x 1 .S1 =
      obsMarginalLik prior12 prior3 x 1 .S2 := by
    exact (div_left_inj₀ hden_pos.ne').mp h_eq
  dsimp only [prior12, prior3] at hm_eq
  rw [hm1, hm2, h1l, h2l, h1b, h2b, hs12x] at hm_eq
  have hC : 0 < ((2 * (1 : ℝ)) ^ ((1 : ℝ) + (1 - 1 / 2)) *
      Real.Gamma (1 - 1 / 2 + (1 : ℝ) / 2) * Real.Gamma (1 + (1 : ℝ) / 2)) /
      (√2 * Real.pi ^ (1 : ℕ) * Real.Gamma 1 * Real.Gamma (1 - 1 / 2)) := by
    have hg1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)
    have hg2 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 + (1 : ℝ) / 2)
    positivity
  have h_red : ((1 / 2 : ℝ) ^ ((1 : ℝ) + ((1 : ℝ) - 1) / 2) /
        (2 : ℝ) ^ (1 - 1 / 2 + (1 : ℝ) / 2)) *
      (1 / (6 * (1 / 2 : ℝ) - 0 ^ 2) ^ ((1 : ℝ) + (1 : ℝ) / 2)) =
      ((9 / 2 : ℝ) ^ ((1 : ℝ) + ((1 : ℝ) - 1) / 2) /
        (6 : ℝ) ^ (1 - 1 / 2 + (1 : ℝ) / 2)) *
      (1 / ((9 / 2 : ℝ) * 2 - 0 ^ 2) ^ ((1 : ℝ) + (1 : ℝ) / 2)) := by
    have hmul : ((2 * (1 : ℝ)) ^ ((1 - 1 / 2 : ℝ) + 1) *
        Real.Gamma (1 - 1 / 2 + (1 : ℝ) / 2) * Real.Gamma (1 + (1 : ℝ) / 2)) /
        (√2 * Real.pi ^ (1 : ℕ) * Real.Gamma (1 - 1 / 2) * Real.Gamma 1) =
        ((2 * (1 : ℝ)) ^ ((1 : ℝ) + (1 - 1 / 2)) *
        Real.Gamma (1 - 1 / 2 + (1 : ℝ) / 2) * Real.Gamma (1 + (1 : ℝ) / 2)) /
        (√2 * Real.pi ^ (1 : ℕ) * Real.Gamma 1 * Real.Gamma (1 - 1 / 2)) := by
      rw [add_comm (1 - 1 / 2 : ℝ) 1]; ring
    rw [hmul] at hm_eq
    have := mul_left_cancel₀ hC.ne' (by simpa only [mul_assoc] using hm_eq)
    exact this
  have h1s : (1 : ℝ) + ((1 : ℝ) - 1) / 2 = 1 := by norm_num
  have h2s : (1 : ℝ) - 1 / 2 + (1 : ℝ) / 2 = 1 := by norm_num
  have h3s : (1 : ℝ) + (1 : ℝ) / 2 = 3 / 2 := by norm_num
  rw [h1s, h2s, h3s, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one] at h_red
  have hlhs : ((1 / 2 : ℝ) / 2) * (1 / (6 * (1 / 2 : ℝ) - 0 ^ 2) ^ ((3 : ℝ) / 2)) =
      1 / (4 * (3 : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [show (6 : ℝ) * (1 / 2 : ℝ) - 0 ^ 2 = 3 by norm_num]; ring
  have hrhs : ((9 / 2 : ℝ) / 6) * (1 / ((9 / 2 : ℝ) * 2 - 0 ^ 2) ^ ((3 : ℝ) / 2)) =
      1 / 36 := by
    have h9 : (9 : ℝ) ^ ((3 : ℝ) / 2) = 27 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast 3 2,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [show (9 / 2 : ℝ) * 2 - 0 ^ 2 = 9 by norm_num, h9]; norm_num
  rw [hlhs, hrhs] at h_red
  have hlt : (3 : ℝ) ^ ((3 : ℝ) / 2) < 9 := by
    have hpow : ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 27 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) ((3 : ℝ) / 2)]
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, one_mul] at h_red
  linarith

/-- **Formalization-note counterexample** for Remark 7 Eq. (12) (`uai2026-template.tex:377`): even
when `2 * β * lam = 1` (`α = 1`, `β = 1 / 8`, `lam = 4`) and `x = 0`, `n = 1`, omitting the
`√lam` factor from the third component yields `1 / 5` instead of the exact posterior `1 / 3`. -/
theorem bge_obsPosterior_scoreEquiv_ne_missing_sqrt_lam :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let ν : ℝ := 2 * 1 + (1 : ℝ)
    let Δ := suffS1Xbeta x 1 (1 / 8) * suffS2Xbeta x 1 (1 / 8) - (suffS12X x 1) ^ 2
    let uLit : CausalStructure → ℝ := fun s ↦ match s with
      | .S1 => Δ ^ (-ν / 2)
      | .S2 => Δ ^ (-ν / 2)
      | .S3 => (suffS1Xbeta x 1 (1 / 8)) ^ ((1 - ν) / 2) * (suffS2Xbeta x 1 (1 / 8)) ^ (-ν / 2)
    obsPosterior (bgePrior12 1 (1 - 1 / 2) (1 - 1 / 2) 1 (1 / 8) 4)
        (bgePrior3 (1 - 1 / 2) 1 (1 / 8)) x 1 .S3 ≠
      uLit .S3 / (uLit .S1 + uLit .S2 + uLit .S3) := by
  intro x ν Δ uLit
  have hex := bge_obsPosterior_scoreEquiv (α := 1) (β := 1 / 8) (lam := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) x 1 .S3
  have hs1x : suffS1X x 1 = 0 := by simp [x, suffS1X_def]
  have hs2x : suffS2X x 1 = 0 := by simp [x, suffS2X_def]
  have hs12x : suffS12X x 1 = 0 := by simp [x, suffS12X_def]
  have hs1b : suffS1Xbeta x 1 (1 / 8) = 1 / 4 := by
    simp [suffS1Xbeta_def, hs1x]; norm_num
  have hs2b : suffS2Xbeta x 1 (1 / 8) = 1 / 4 := by
    simp [suffS2Xbeta_def, hs2x]; norm_num
  have hpow16 : (1 / 16 : ℝ) ^ (-(3 : ℝ) / 2) = 64 := by
    rw [show (1 / 16 : ℝ) = (4 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← Real.rpow_intCast 4 (-2), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow4 : (1 / 4 : ℝ) ^ (-(3 : ℝ) / 2) = 8 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← Real.rpow_intCast 2 (-2), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow4m1 : (1 / 4 : ℝ) ^ ((1 - (3 : ℝ)) / 2) = 4 := by
    rw [show (1 - (3 : ℝ)) / 2 = (-1 : ℤ) by norm_num, Real.rpow_intCast]
    norm_num
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only [ν, Δ, uLit] at hex ⊢
  rw [Nat.cast_one] at hex
  rw [hs1b, hs2b, hs12x] at hex ⊢
  rw [show (2 * (1 : ℝ) + 1) = 3 by norm_num,
    show (1 / 4 : ℝ) * (1 / 4) - 0 ^ 2 = 1 / 16 by norm_num] at hex ⊢
  rw [hex, hpow16, hpow4, hpow4m1, hsqrt4]
  norm_num

end Papers.arxiv_2603_26460

end
