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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2603_26460.BGePosteriors
public import Papers.arxiv_2603_26460.ChiSquaredAsymptotics
public import Papers.arxiv_2603_26460.LaplaceRegularity
public import Papers.arxiv_2603_26460.MarginalAsymptotics
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Observational Independence Concentration and Log-Odds Asymptotics (`arXiv:2603.26460`)

Lean 4 formalization (under standard Lean axioms, without `sorry`) of marginal-likelihood and
posterior measurability, the observational $O_p(n^{-1/2})$ posterior concentration theorem under the
independence model `S3` (Theorem 3.2), and the exact $\chi_1^2$ distributional asymptotics
of the shifted log-posterior odds (Remark 4) for `arXiv:2603.26460`.

## Main declarations

- **Measurability of marginal likelihoods and posteriors**:
  `measurable_obsMarginalLik_S1`, `measurable_obsMarginalLik_S2`,
  `measurable_obsMarginalLik_S3`, `measurable_obsPosterior`,
  `measurable_mixMarginalLik_S1`, `measurable_mixMarginalLik_S2`,
  `measurable_mixMarginalLik_S3`, `measurable_mixPosterior`.
- **Observational $O_p(n^{-1/2})$ concentration (Theorem 3.2)**:
  `boundedInProbability_sqrt_mul_obsMarginalLik_S1_div_S3`,
  `boundedInProbability_sqrt_mul_obsMarginalLik_S2_div_S3`,
  `boundedInProbability_sqrt_mul_one_sub_obsPosterior_S3`,
  `tendstoInDistribution_sqrt_mul_one_sub_obsPosterior_S3`.
- **Log-posterior odds $\chi_1^2$ limit (Remark 4)**:
  `tendstoInDistribution_log_obsPosterior_odds_S1_S3`,
  `tendstoInDistribution_log_obsPosterior_odds_S2_S3`.

## Source correspondence

Corresponds to `arXiv:2603.26460`:
- Section 3.2, Theorem 3.2 (`uai2026-template.tex:225–230`) and Appendix C
  (`uai2026-template.tex:797–855`):
  `boundedInProbability_sqrt_mul_obsMarginalLik_S1_div_S3`,
  `boundedInProbability_sqrt_mul_obsMarginalLik_S2_div_S3`,
  `boundedInProbability_sqrt_mul_one_sub_obsPosterior_S3`,
  `tendstoInDistribution_sqrt_mul_one_sub_obsPosterior_S3`.
- Section 3.2, Remark 4 (Eq. (4), `uai2026-template.tex:233–241`):
  `tendstoInDistribution_log_obsPosterior_odds_S1_S3`,
  `tendstoInDistribution_log_obsPosterior_odds_S2_S3`.

## Formalization Notes

- In Remark 4 (Eq. (4), `uai2026-template.tex:238`), the displayed statistic omits the factor of
  $2$ on the log-prior ratio, omits the determinant ratio $\log(\tau_1^{*2}/\tau_2^{*2})$ (or
  $\log(\tau_2^{*2}/\tau_1^{*2})$ for $S^2$), omits $\log(2\pi)$, and reverses the sign on the
  constant shift. The exact $\chi_1^2$ limit requires subtracting
  $\log(2\pi) + \log(\tau_1^{*2}/\tau_2^{*2}) + 2\log(\pi(\theta^*\mid S^1) /
  \pi(\theta^*\mid S^3))$ (and analogously for $S^2$).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2603_26460

/-! ### 1. Measurability of Marginal Likelihoods and Posteriors -/

private lemma measurable_obsDensity_pair (S : CausalStructure) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦
      obsDensity S (p.2 0) (p.2 1) (p.2 2) p.1) := by
  have hm : Measurable (fun q : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      obsDensity S q.1 q.2.1 q.2.2.1 q.2.2.2) := by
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
  exact hm.comp (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp measurable_snd).prodMk
    (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp measurable_snd).prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable.comp measurable_snd).prodMk
        measurable_fst)))

private lemma measurable_obsDensity_pair2 :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      obsDensity .S3 0 (p.2 0) (p.2 1) p.1) := by
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ (p.1, WithLp.toLp 2 ![0, p.2 0, p.2 1])
  have hf : Measurable f :=
    measurable_fst.prodMk ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp measurable_snd
        · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp measurable_snd))
  have hcomp := (measurable_obsDensity_pair .S3).comp hf
  convert hcomp using 1
  ext p; simp [f]

private lemma measurable_intervDensity_pair (S : CausalStructure) (y : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      intervDensity S (p.2 0) (p.2 1) y p.1) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      intervDensity S (p.2 0) (p.2 1) y p.1) = fun p ↦
        (√(2 * π * max (p.2 1) 0))⁻¹ *
          Real.exp (-(p.1 - (if S = .S1 then p.2 0 * y else 0)) ^ 2 /
            (2 * max (p.2 1) 0)) := by
    ext ⟨z, θ⟩
    cases S <;> simp [intervDensity_S1, intervDensity_S2, intervDensity_S3, gaussianPDFReal_def]
  rw [heq]
  have hp0 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp measurable_snd
  have hp1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp measurable_snd
  have hmu : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      if S = .S1 then p.2 0 * y else 0 := by
    split_ifs
    · exact hp0.mul_const y
    · exact measurable_const
  have hv : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ max (p.2 1) 0 :=
    hp1.max measurable_const
  exact ((Real.continuous_sqrt.measurable.comp (hv.const_mul (2 * π))).inv).mul
    (Real.measurable_exp.comp
      (((measurable_fst.sub hmu).pow_const 2).neg.div (hv.const_mul 2)))

private lemma measurable_intervDensity_pair2 (y : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      intervDensity .S3 0 (p.2 0) y p.1) := by
  let f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ (p.1, WithLp.toLp 2 ![0, p.2 0, p.2 1])
  have hf : Measurable f :=
    measurable_fst.prodMk ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp measurable_snd
        · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp measurable_snd))
  have hcomp := (measurable_intervDensity_pair .S3 y).comp hf
  convert hcomp using 1
  ext p; simp [f]

private lemma measurable_indicator_paramDomain3 {p : ℝ × ℝ × ℝ → ℝ}
    (hp : ContinuousOn p paramDomain3Prod) :
    Measurable (paramDomain3.indicator fun θ : EuclideanSpace ℝ (Fin 3) ↦ p (θ 0, θ 1, θ 2)) := by
  have hc : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ p (θ 0, θ 1, θ 2)) paramDomain3 := by
    refine hp.comp ?_ fun θ hθ ↦ ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)).continuousOn
    · rw [mem_paramDomain3Prod]; exact (mem_paramDomain3 θ).mp hθ
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [Set.indicator_preimage]
  by_cases h0 : (0 : ℝ) ∈ U
  · have hset : Set.ite paramDomain3 ((fun θ ↦ p (θ 0, θ 1, θ 2)) ⁻¹' U)
        ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) ⁻¹' U) =
        (paramDomain3 ∩ (fun θ ↦ p (θ 0, θ 1, θ 2)) ⁻¹' U) ∪ paramDomain3ᶜ := by
      ext θ; by_cases hθ : θ ∈ paramDomain3 <;> simp [Set.ite, hθ, h0]
    rw [hset]
    exact (hc.isOpen_inter_preimage isOpen_paramDomain3 hU).measurableSet.union
      measurableSet_paramDomain3.compl
  · have hset : Set.ite paramDomain3 ((fun θ ↦ p (θ 0, θ 1, θ 2)) ⁻¹' U)
        ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) ⁻¹' U) =
        paramDomain3 ∩ (fun θ ↦ p (θ 0, θ 1, θ 2)) ⁻¹' U := by
      ext θ; by_cases hθ : θ ∈ paramDomain3 <;> simp [Set.ite, hθ, h0]
    rw [hset]
    exact (hc.isOpen_inter_preimage isOpen_paramDomain3 hU).measurableSet

private lemma measurable_indicator_paramDomain2 {p : ℝ × ℝ → ℝ}
    (hp : ContinuousOn p paramDomain2Prod) :
    Measurable (paramDomain2.indicator fun θ : EuclideanSpace ℝ (Fin 2) ↦ p (θ 0, θ 1)) := by
  have hc : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ p (θ 0, θ 1)) paramDomain2 := by
    refine hp.comp ?_ fun θ hθ ↦ ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).continuousOn
    · rw [mem_paramDomain2Prod]; exact (mem_paramDomain2 θ).mp hθ
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [Set.indicator_preimage]
  by_cases h0 : (0 : ℝ) ∈ U
  · have hset : Set.ite paramDomain2 ((fun θ ↦ p (θ 0, θ 1)) ⁻¹' U)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) ⁻¹' U) =
        (paramDomain2 ∩ (fun θ ↦ p (θ 0, θ 1)) ⁻¹' U) ∪ paramDomain2ᶜ := by
      ext θ; by_cases hθ : θ ∈ paramDomain2 <;> simp [Set.ite, hθ, h0]
    rw [hset]
    exact (hc.isOpen_inter_preimage isOpen_paramDomain2 hU).measurableSet.union
      measurableSet_paramDomain2.compl
  · have hset : Set.ite paramDomain2 ((fun θ ↦ p (θ 0, θ 1)) ⁻¹' U)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) ⁻¹' U) =
        paramDomain2 ∩ (fun θ ↦ p (θ 0, θ 1)) ⁻¹' U := by
      ext θ; by_cases hθ : θ ∈ paramDomain2 <;> simp [Set.ite, hθ, h0]
    rw [hset]
    exact (hc.isOpen_inter_preimage isOpen_paramDomain2 hU).measurableSet

/-- Measurability of the observational marginal likelihood under `S1` for priors continuous on
`paramDomain3Prod`. -/
theorem measurable_obsMarginalLik_S1
    {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ} (prior3 : ℝ × ℝ → ℝ)
    (h_cont : ContinuousOn (prior12 .S1) paramDomain3Prod) (n : ℕ) :
    Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsMarginalLik prior12 prior3 x n .S1) := by
  let F : (ℕ → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦
    (∏ i ∈ Finset.range n, obsDensity .S1 (q.2 0) (q.2 1) (q.2 2) (q.1 i)) *
      paramDomain3.indicator (fun θ ↦ prior12 .S1 (θ 0, θ 1, θ 2)) q.2
  have hF : StronglyMeasurable F :=
    ((Finset.measurable_prod (Finset.range n) fun i _ ↦
      (measurable_obsDensity_pair .S1).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_indicator_paramDomain3 h_cont).comp measurable_snd)).stronglyMeasurable
  have heq : (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsMarginalLik prior12 prior3 x n .S1) =
      fun x ↦ ∫ θ : EuclideanSpace ℝ (Fin 3), F (x, θ) ∂volume := by
    ext x
    rw [obsMarginalLik_S1_def, ← integral_indicator measurableSet_paramDomain3]
    congr 1; ext θ
    by_cases hθ : θ ∈ paramDomain3 <;> simp [F, hθ]
  rw [heq]
  exact hF.integral_prod_right'.measurable

/-- Measurability of the observational marginal likelihood under `S2` for priors continuous on
`paramDomain3Prod`. -/
theorem measurable_obsMarginalLik_S2
    {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ} (prior3 : ℝ × ℝ → ℝ)
    (h_cont : ContinuousOn (prior12 .S2) paramDomain3Prod) (n : ℕ) :
    Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsMarginalLik prior12 prior3 x n .S2) := by
  let F : (ℕ → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦
    (∏ i ∈ Finset.range n, obsDensity .S2 (q.2 0) (q.2 1) (q.2 2) (q.1 i)) *
      paramDomain3.indicator (fun θ ↦ prior12 .S2 (θ 0, θ 1, θ 2)) q.2
  have hF : StronglyMeasurable F :=
    ((Finset.measurable_prod (Finset.range n) fun i _ ↦
      (measurable_obsDensity_pair .S2).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_indicator_paramDomain3 h_cont).comp measurable_snd)).stronglyMeasurable
  have heq : (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsMarginalLik prior12 prior3 x n .S2) =
      fun x ↦ ∫ θ : EuclideanSpace ℝ (Fin 3), F (x, θ) ∂volume := by
    ext x
    rw [obsMarginalLik_S2_def, ← integral_indicator measurableSet_paramDomain3]
    congr 1; ext θ
    by_cases hθ : θ ∈ paramDomain3 <;> simp [F, hθ]
  rw [heq]
  exact hF.integral_prod_right'.measurable

/-- Measurability of the observational marginal likelihood under `S3` for priors continuous on
`paramDomain2Prod`. -/
theorem measurable_obsMarginalLik_S3
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) {prior3 : ℝ × ℝ → ℝ}
    (h_cont : ContinuousOn prior3 paramDomain2Prod) (n : ℕ) :
    Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsMarginalLik prior12 prior3 x n .S3) := by
  let F : (ℕ → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    (∏ i ∈ Finset.range n, obsDensity .S3 0 (q.2 0) (q.2 1) (q.1 i)) *
      paramDomain2.indicator (fun θ ↦ prior3 (θ 0, θ 1)) q.2
  have hF : StronglyMeasurable F :=
    ((Finset.measurable_prod (Finset.range n) fun i _ ↦
      measurable_obsDensity_pair2.comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_indicator_paramDomain2 h_cont).comp measurable_snd)).stronglyMeasurable
  have heq : (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsMarginalLik prior12 prior3 x n .S3) =
      fun x ↦ ∫ θ : EuclideanSpace ℝ (Fin 2), F (x, θ) ∂volume := by
    ext x
    rw [obsMarginalLik_S3_def, ← integral_indicator measurableSet_paramDomain2]
    congr 1; ext θ
    by_cases hθ : θ ∈ paramDomain2 <;> simp [F, hθ]
  rw [heq]
  exact hF.integral_prod_right'.measurable

/-- Measurability of the observational model posterior for continuous priors on the parameter
domains. -/
theorem measurable_obsPosterior
    {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ} {prior3 : ℝ × ℝ → ℝ}
    (h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod)
    (h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod)
    (h_cont3 : ContinuousOn prior3 paramDomain2Prod) (n : ℕ) (S : CausalStructure) :
    Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsPosterior prior12 prior3 x n S) := by
  have hm1 := measurable_obsMarginalLik_S1 prior3 h_cont1 n
  have hm2 := measurable_obsMarginalLik_S2 prior3 h_cont2 n
  have hm3 := measurable_obsMarginalLik_S3 prior12 h_cont3 n
  have hS : Measurable fun x ↦ obsMarginalLik prior12 prior3 x n S := by
    cases S <;> assumption
  have heq : (fun x ↦ obsPosterior prior12 prior3 x n S) = fun x ↦
      obsMarginalLik prior12 prior3 x n S /
        (obsMarginalLik prior12 prior3 x n .S1 +
          obsMarginalLik prior12 prior3 x n .S2 +
          obsMarginalLik prior12 prior3 x n .S3) := by
    ext x; exact obsPosterior_def prior12 prior3 x n S
  rw [heq]
  exact hS.div ((hm1.add hm2).add hm3)

private lemma measurable_mixObsTerm (S : CausalStructure) (i : ℕ) :
    Measurable fun q : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 3) ↦
      obsDensity S (q.2 0) (q.2 1) (q.2 2) (q.1.1 i) :=
  (measurable_obsDensity_pair S).comp (show Measurable fun q :
      ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 3) ↦ (q.1.1 i, q.2) from
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)

private lemma measurable_mixObsTerm2 (i : ℕ) :
    Measurable fun q : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦
      obsDensity .S3 0 (q.2 0) (q.2 1) (q.1.1 i) :=
  measurable_obsDensity_pair2.comp (show Measurable fun q :
      ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦ (q.1.1 i, q.2) from
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)

private lemma measurable_mixIntTerm (S : CausalStructure) (y : ℝ) (j : ℕ) :
    Measurable fun q : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 3) ↦
      intervDensity S (q.2 0) (q.2 1) y (q.1.2 j) :=
  (measurable_intervDensity_pair S y).comp (show Measurable fun q :
      ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 3) ↦ (q.1.2 j, q.2) from
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

private lemma measurable_mixIntTerm2 (y : ℝ) (j : ℕ) :
    Measurable fun q : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦
      intervDensity .S3 0 (q.2 0) y (q.1.2 j) :=
  (measurable_intervDensity_pair2 y).comp (show Measurable fun q :
      ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦ (q.1.2 j, q.2) from
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

/-- Measurability of the mixed-data marginal likelihood under `S1` for priors continuous on
`paramDomain3Prod`. -/
theorem measurable_mixMarginalLik_S1
    {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ} (prior3 : ℝ × ℝ → ℝ)
    (h_cont : ContinuousOn (prior12 .S1) paramDomain3Prod) (n : ℕ) (y : ℝ) (m : ℕ) :
    Measurable (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixMarginalLik prior12 prior3 ω.1 n ω.2 y m .S1) := by
  let F : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun q ↦
      (∏ i ∈ Finset.range n, obsDensity .S1 (q.2 0) (q.2 1) (q.2 2) (q.1.1 i)) *
        (∏ j ∈ Finset.range m, intervDensity .S1 (q.2 0) (q.2 1) y (q.1.2 j)) *
        paramDomain3.indicator (fun θ ↦ prior12 .S1 (θ 0, θ 1, θ 2)) q.2
  have hobs : Measurable fun q :
      ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 3) ↦
      ∏ i ∈ Finset.range n, obsDensity .S1 (q.2 0) (q.2 1) (q.2 2) (q.1.1 i) :=
    Finset.measurable_prod (Finset.range n) fun i _ ↦ measurable_mixObsTerm .S1 i
  have hint : Measurable fun q :
      ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 3) ↦
      ∏ j ∈ Finset.range m, intervDensity .S1 (q.2 0) (q.2 1) y (q.1.2 j) :=
    Finset.measurable_prod (Finset.range m) fun j _ ↦ measurable_mixIntTerm .S1 y j
  have hF : StronglyMeasurable F :=
    ((hobs.mul hint).mul ((measurable_indicator_paramDomain3 h_cont).comp
      measurable_snd)).stronglyMeasurable
  have heq : (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixMarginalLik prior12 prior3 ω.1 n ω.2 y m .S1) =
      fun ω ↦ ∫ θ : EuclideanSpace ℝ (Fin 3), F (ω, θ) ∂volume := by
    ext ω
    rw [mixMarginalLik_S1_def, ← integral_indicator measurableSet_paramDomain3]
    congr 1; ext θ
    by_cases hθ : θ ∈ paramDomain3 <;> simp [F, hθ]
  rw [heq]
  exact hF.integral_prod_right'.measurable

/-- Measurability of the mixed-data marginal likelihood under `S2` for priors continuous on
`paramDomain3Prod`. -/
theorem measurable_mixMarginalLik_S2
    {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ} (prior3 : ℝ × ℝ → ℝ)
    (h_cont : ContinuousOn (prior12 .S2) paramDomain3Prod) (n : ℕ) (y : ℝ) (m : ℕ) :
    Measurable (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixMarginalLik prior12 prior3 ω.1 n ω.2 y m .S2) := by
  let F : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun q ↦
      (∏ i ∈ Finset.range n, obsDensity .S2 (q.2 0) (q.2 1) (q.2 2) (q.1.1 i)) *
        (∏ j ∈ Finset.range m, intervDensity .S2 (q.2 0) (q.2 1) y (q.1.2 j)) *
        paramDomain3.indicator (fun θ ↦ prior12 .S2 (θ 0, θ 1, θ 2)) q.2
  have hobs : Measurable fun q :
      ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 3) ↦
      ∏ i ∈ Finset.range n, obsDensity .S2 (q.2 0) (q.2 1) (q.2 2) (q.1.1 i) :=
    Finset.measurable_prod (Finset.range n) fun i _ ↦ measurable_mixObsTerm .S2 i
  have hint : Measurable fun q :
      ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 3) ↦
      ∏ j ∈ Finset.range m, intervDensity .S2 (q.2 0) (q.2 1) y (q.1.2 j) :=
    Finset.measurable_prod (Finset.range m) fun j _ ↦ measurable_mixIntTerm .S2 y j
  have hF : StronglyMeasurable F :=
    ((hobs.mul hint).mul ((measurable_indicator_paramDomain3 h_cont).comp
      measurable_snd)).stronglyMeasurable
  have heq : (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixMarginalLik prior12 prior3 ω.1 n ω.2 y m .S2) =
      fun ω ↦ ∫ θ : EuclideanSpace ℝ (Fin 3), F (ω, θ) ∂volume := by
    ext ω
    rw [mixMarginalLik_S2_def, ← integral_indicator measurableSet_paramDomain3]
    congr 1; ext θ
    by_cases hθ : θ ∈ paramDomain3 <;> simp [F, hθ]
  rw [heq]
  exact hF.integral_prod_right'.measurable

/-- Measurability of the mixed-data marginal likelihood under `S3` for priors continuous on
`paramDomain2Prod`. -/
theorem measurable_mixMarginalLik_S3
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) {prior3 : ℝ × ℝ → ℝ}
    (h_cont : ContinuousOn prior3 paramDomain2Prod) (n : ℕ) (y : ℝ) (m : ℕ) :
    Measurable (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixMarginalLik prior12 prior3 ω.1 n ω.2 y m .S3) := by
  let F : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦
      (∏ i ∈ Finset.range n, obsDensity .S3 0 (q.2 0) (q.2 1) (q.1.1 i)) *
        (∏ j ∈ Finset.range m, intervDensity .S3 0 (q.2 0) y (q.1.2 j)) *
        paramDomain2.indicator (fun θ ↦ prior3 (θ 0, θ 1)) q.2
  have hobs : Measurable fun q :
      ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦
      ∏ i ∈ Finset.range n, obsDensity .S3 0 (q.2 0) (q.2 1) (q.1.1 i) :=
    Finset.measurable_prod (Finset.range n) fun i _ ↦ measurable_mixObsTerm2 i
  have hint : Measurable fun q :
      ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦
      ∏ j ∈ Finset.range m, intervDensity .S3 0 (q.2 0) y (q.1.2 j) :=
    Finset.measurable_prod (Finset.range m) fun j _ ↦ measurable_mixIntTerm2 y j
  have hF : StronglyMeasurable F :=
    ((hobs.mul hint).mul ((measurable_indicator_paramDomain2 h_cont).comp
      measurable_snd)).stronglyMeasurable
  have heq : (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixMarginalLik prior12 prior3 ω.1 n ω.2 y m .S3) =
      fun ω ↦ ∫ θ : EuclideanSpace ℝ (Fin 2), F (ω, θ) ∂volume := by
    ext ω
    rw [mixMarginalLik_S3_def, ← integral_indicator measurableSet_paramDomain2]
    congr 1; ext θ
    by_cases hθ : θ ∈ paramDomain2 <;> simp [F, hθ]
  rw [heq]
  exact hF.integral_prod_right'.measurable

/-- Measurability of the mixed-data model posterior for continuous priors on the parameter
domains. -/
theorem measurable_mixPosterior
    {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ} {prior3 : ℝ × ℝ → ℝ}
    (h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod)
    (h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod)
    (h_cont3 : ContinuousOn prior3 paramDomain2Prod)
    (n : ℕ) (y : ℝ) (m : ℕ) (S : CausalStructure) :
    Measurable (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixPosterior prior12 prior3 ω.1 n ω.2 y m S) := by
  have hm1 := measurable_mixMarginalLik_S1 prior3 h_cont1 n y m
  have hm2 := measurable_mixMarginalLik_S2 prior3 h_cont2 n y m
  have hm3 := measurable_mixMarginalLik_S3 prior12 h_cont3 n y m
  have hS : Measurable fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixMarginalLik prior12 prior3 ω.1 n ω.2 y m S := by
    cases S <;> assumption
  have heq : (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
      mixPosterior prior12 prior3 ω.1 n ω.2 y m S) = fun ω ↦
      mixMarginalLik prior12 prior3 ω.1 n ω.2 y m S /
        (mixMarginalLik prior12 prior3 ω.1 n ω.2 y m .S1 +
          mixMarginalLik prior12 prior3 ω.1 n ω.2 y m .S2 +
          mixMarginalLik prior12 prior3 ω.1 n ω.2 y m .S3) := by
    ext ω; exact mixPosterior_def prior12 prior3 ω.1 n ω.2 y m S
  rw [heq]
  exact hS.div ((hm1.add hm2).add hm3)

/-! ### 2. Observational Independence Concentration (Theorem 3.2) & Remark 4 -/

private lemma measurable_suffS1X' (n : ℕ) :
    Measurable fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦ suffS1X x n := by
  simp only [suffS1X_def]
  exact Finset.measurable_sum _ fun j _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
      (measurable_pi_apply j)).pow_const 2

private lemma measurable_suffS2X' (n : ℕ) :
    Measurable fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦ suffS2X x n := by
  simp only [suffS2X_def]
  exact Finset.measurable_sum _ fun j _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp
      (measurable_pi_apply j)).pow_const 2

private lemma measurable_suffS12X' (n : ℕ) :
    Measurable fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦ suffS12X x n := by
  simp only [suffS12X_def]
  exact Finset.measurable_sum _ fun j _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp (measurable_pi_apply j)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp (measurable_pi_apply j))

private lemma measurable_obsLogLik_mle1 (n : ℕ) :
    Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n) := by
  have heq : (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n) =
      fun x ↦ ∑ i ∈ Finset.range n, Real.log
        (obsDensity .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 (x i)) := by
    ext x; exact obsLogLik_def _ _ _ _ _ _
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ Real.measurable_log.comp ?_
  have hm1 := measurable_suffS1X' n
  have hm2 := measurable_suffS2X' n
  have hm12 := measurable_suffS12X' n
  have hθ : Measurable fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      (x i, WithLp.toLp 2 ![(obsMLE1 x n).1, (obsMLE1 x n).2.1, (obsMLE1 x n).2.2]) := by
    refine (measurable_pi_apply i).prodMk
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ ?_))
    simp only [obsMLE1_def]
    fin_cases k
    · exact hm12.div hm2
    · exact ((hm1.mul hm2).sub (hm12.pow_const 2)).div (hm2.const_mul (n : ℝ))
    · exact hm2.div_const (n : ℝ)
  exact (measurable_obsDensity_pair .S1).comp hθ

private lemma measurable_obsLogLik_mle2 (n : ℕ) :
    Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n) := by
  have heq : (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n) =
      fun x ↦ ∑ i ∈ Finset.range n, Real.log
        (obsDensity .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 (x i)) := by
    ext x; exact obsLogLik_def _ _ _ _ _ _
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ Real.measurable_log.comp ?_
  have hm1 := measurable_suffS1X' n
  have hm2 := measurable_suffS2X' n
  have hm12 := measurable_suffS12X' n
  have hθ : Measurable fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      (x i, WithLp.toLp 2 ![(obsMLE2 x n).1, (obsMLE2 x n).2.1, (obsMLE2 x n).2.2]) := by
    refine (measurable_pi_apply i).prodMk
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ ?_))
    simp only [obsMLE2_def]
    fin_cases k
    · exact hm12.div hm1
    · exact hm1.div_const (n : ℝ)
    · exact ((hm1.mul hm2).sub (hm12.pow_const 2)).div (hm1.const_mul (n : ℝ))
  exact (measurable_obsDensity_pair .S2).comp hθ

private lemma measurable_obsLogLik_mle3 (n : ℕ) :
    Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) := by
  have heq : (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) =
      fun x ↦ ∑ i ∈ Finset.range n, Real.log
        (obsDensity .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 (x i)) := by
    ext x; exact obsLogLik_def _ _ _ _ _ _
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ Real.measurable_log.comp ?_
  have hm1 := measurable_suffS1X' n
  have hm2 := measurable_suffS2X' n
  have hθ : Measurable fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      (x i, WithLp.toLp 2 ![(obsMLE3 x n).1, (obsMLE3 x n).2]) := by
    refine (measurable_pi_apply i).prodMk
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ ?_))
    simp only [obsMLE3_def]
    fin_cases k
    · exact hm1.div_const (n : ℝ)
    · exact hm2.div_const (n : ℝ)
  exact measurable_obsDensity_pair2.comp hθ

private lemma laplace_ratio_eq {N : ℝ} (hN : 0 < N) (f1 f3 ℓ1 ℓ3 : ℝ) :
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

private lemma obsMLE3Lim_S3_eq (τ₁Sq τ₂Sq : ℝ) :
    obsMLE3Lim .S3 0 τ₁Sq τ₂Sq = (τ₁Sq, τ₂Sq) := by
  change (obsCov .S3 0 τ₁Sq τ₂Sq 0 0, obsCov .S3 0 τ₁Sq τ₂Sq 1 1) = (τ₁Sq, τ₂Sq)
  simp [obsCov_S3]

private lemma mem_paramDomain3Prod_of_vec {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ paramDomain3) : (θ 0, θ 1, θ 2) ∈ paramDomain3Prod :=
  (mem_paramDomain3Prod _).mpr ((mem_paramDomain3 θ).mp hθ)

private lemma mem_paramDomain2Prod_of_vec {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ paramDomain2) : (θ 0, θ 1) ∈ paramDomain2Prod :=
  (mem_paramDomain2Prod _).mpr ((mem_paramDomain2 θ).mp hθ)

private def obsLaplace1 (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (n : ℝ) ^ ((3 : ℝ) / 2) *
    Real.exp (-obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n) *
    obsMarginalLik prior12 prior3 x n .S1

private def obsLaplace2 (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (n : ℝ) ^ ((3 : ℝ) / 2) *
    Real.exp (-obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n) *
    obsMarginalLik prior12 prior3 x n .S2

private def obsLaplace3 (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (n : ℝ) * Real.exp (-obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) *
    obsMarginalLik prior12 prior3 x n .S3

private lemma measurable_obsLaplace1 {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ}
    (prior3 : ℝ × ℝ → ℝ) (h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod) (n : ℕ) :
    Measurable (obsLaplace1 prior12 prior3 n) :=
  ((measurable_const.mul (Real.measurable_exp.comp (measurable_obsLogLik_mle1 n).neg)).mul
    (measurable_obsMarginalLik_S1 prior3 h_cont1 n))

private lemma measurable_obsLaplace2 {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ}
    (prior3 : ℝ × ℝ → ℝ) (h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod) (n : ℕ) :
    Measurable (obsLaplace2 prior12 prior3 n) :=
  ((measurable_const.mul (Real.measurable_exp.comp (measurable_obsLogLik_mle2 n).neg)).mul
    (measurable_obsMarginalLik_S2 prior3 h_cont2 n))

private lemma measurable_obsLaplace3 (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    {prior3 : ℝ × ℝ → ℝ} (h_cont3 : ContinuousOn prior3 paramDomain2Prod) (n : ℕ) :
    Measurable (obsLaplace3 prior12 prior3 n) :=
  ((measurable_const.mul (Real.measurable_exp.comp (measurable_obsLogLik_mle3 n).neg)).mul
    (measurable_obsMarginalLik_S3 prior12 h_cont3 n))

private lemma ae_tendsto_obsLaplace1_div_obsLaplace3_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod)
    (h_cont3 : ContinuousOn prior3 paramDomain2Prod)
    (h_int1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S3 0 τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ obsLaplace1 prior12 prior3 n x / obsLaplace3 prior12 prior3 n x) atTop
        (𝓝 (((2 * Real.pi) ^ ((3 : ℝ) / 2) *
            (fisherObs1 (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
            prior12 .S1 (0, τ₁Sq, τ₂Sq)) /
          ((2 * Real.pi) * (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
            prior3 (τ₁Sq, τ₂Sq)))) := by
  have hmem3d : (0, τ₁Sq, τ₂Sq) ∈ paramDomain3Prod := (mem_paramDomain3Prod _).mpr ⟨hτ₁, hτ₂⟩
  have hmem2d : (τ₁Sq, τ₂Sq) ∈ paramDomain2Prod := (mem_paramDomain2Prod _).mpr ⟨hτ₁, hτ₂⟩
  have hcat1 : ContinuousAt (prior12 .S1) (obsMLE1Lim .S3 0 τ₁Sq τ₂Sq) :=
    h_cont1.continuousAt (isOpen_paramDomain3Prod.mem_nhds hmem3d)
  have hcat3 : ContinuousAt prior3 (obsMLE3Lim .S3 0 τ₁Sq τ₂Sq) := by
    rw [obsMLE3Lim_S3_eq]; exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds hmem2d)
  have hlap1 := ae_tendsto_obsMarginalLik_laplace_S1 .S3 0 hτ₁ hτ₂ prior12 prior3 h_int1 hcat1
  have hlap3 := ae_tendsto_obsMarginalLik_laplace_S3 .S3 0 hτ₁ hτ₂ prior12 prior3 h_int3 hcat3
  have hL3_pos : 0 < (2 * Real.pi) * (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
      prior3 (τ₁Sq, τ₂Sq) := by
    have hd3 := (fisherObs3_posDef (θ := (τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
    have hp3 := h_pos3 (τ₁Sq, τ₂Sq) hmem2d
    positivity
  filter_upwards [hlap1, hlap3] with x hx1 hx3
  rw [obsMLE3Lim_S3_eq] at hx3
  exact hx1.div hx3 hL3_pos.ne'

private lemma ae_tendsto_obsLaplace2_div_obsLaplace3_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod)
    (h_cont3 : ContinuousOn prior3 paramDomain2Prod)
    (h_int2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S3 0 τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ obsLaplace2 prior12 prior3 n x / obsLaplace3 prior12 prior3 n x) atTop
        (𝓝 (((2 * Real.pi) ^ ((3 : ℝ) / 2) *
            (fisherObs2 (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
            prior12 .S2 (0, τ₁Sq, τ₂Sq)) /
          ((2 * Real.pi) * (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
            prior3 (τ₁Sq, τ₂Sq)))) := by
  have hmem3d : (0, τ₁Sq, τ₂Sq) ∈ paramDomain3Prod := (mem_paramDomain3Prod _).mpr ⟨hτ₁, hτ₂⟩
  have hmem2d : (τ₁Sq, τ₂Sq) ∈ paramDomain2Prod := (mem_paramDomain2Prod _).mpr ⟨hτ₁, hτ₂⟩
  have hcat2 : ContinuousAt (prior12 .S2) (obsMLE2Lim .S3 0 τ₁Sq τ₂Sq) :=
    h_cont2.continuousAt (isOpen_paramDomain3Prod.mem_nhds hmem3d)
  have hcat3 : ContinuousAt prior3 (obsMLE3Lim .S3 0 τ₁Sq τ₂Sq) := by
    rw [obsMLE3Lim_S3_eq]; exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds hmem2d)
  have hlap2 := ae_tendsto_obsMarginalLik_laplace_S2 .S3 0 hτ₁ hτ₂ prior12 prior3 h_int2 hcat2
  have hlap3 := ae_tendsto_obsMarginalLik_laplace_S3 .S3 0 hτ₁ hτ₂ prior12 prior3 h_int3 hcat3
  have hL3_pos : 0 < (2 * Real.pi) * (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
      prior3 (τ₁Sq, τ₂Sq) := by
    have hd3 := (fisherObs3_posDef (θ := (τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
    have hp3 := h_pos3 (τ₁Sq, τ₂Sq) hmem2d
    positivity
  filter_upwards [hlap2, hlap3] with x hx2 hx3
  rw [obsMLE3Lim_S3_eq] at hx3
  exact hx2.div hx3 hL3_pos.ne'

/-- **Observational Bayes factor rate (`S1` vs `S3` under `S3`)**: under
`obsProductLaw .S3 0 τ₁Sq τ₂Sq`, `√n * (f(D_obs | S1) / f(D_obs | S3))` is `O_p(1)`. -/
theorem boundedInProbability_sqrt_mul_obsMarginalLik_S1_div_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_smooth1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (h_int1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_smooth3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    BoundedInProbability
      (fun n (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S1 /
          obsMarginalLik prior12 prior3 x n .S3))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := by
  have h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod := h_smooth1.continuousOn
  have h_cont3 : ContinuousOn prior3 paramDomain2Prod := h_smooth3.continuousOn
  have hmA1 := measurable_obsLaplace1 prior3 h_cont1
  have hmA3 := measurable_obsLaplace3 prior12 h_cont3
  have hRatio_meas (n : ℕ) : AEMeasurable
      (fun x ↦ obsLaplace1 prior12 prior3 n x / obsLaplace3 prior12 prior3 n x)
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := ((hmA1 n).div (hmA3 n)).aemeasurable
  have hRatio_ae := ae_tendsto_obsLaplace1_div_obsLaplace3_S3 hτ₁ hτ₂ prior12 prior3
    h_cont1 h_cont3 h_int1 h_int3 h_pos3
  have hRatio_op := boundedInProbability_of_ae_tendsto_const hRatio_meas hRatio_ae
  have hProd_op := (boundedInProbability_exp_obsLogLik_S1_sub_S3_S3 hτ₁ hτ₂).mul hRatio_op
  have hProd_meas (n : ℕ) : AEMeasurable (fun x ↦
      Real.exp (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) *
        (obsLaplace1 prior12 prior3 n x / obsLaplace3 prior12 prior3 n x))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) :=
    ((Real.measurable_exp.comp
      ((measurable_obsLogLik_mle1 n).sub (measurable_obsLogLik_mle3 n))).mul
      ((hmA1 n).div (hmA3 n))).aemeasurable
  have hTarget_meas (n : ℕ) : AEMeasurable (fun x ↦
      √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S1 /
        obsMarginalLik prior12 prior3 x n .S3))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) :=
    (((measurable_obsMarginalLik_S1 prior3 h_cont1 n).div
      (measurable_obsMarginalLik_S3 prior12 h_cont3 n)).const_mul _).aemeasurable
  refine (BoundedInProbability.congr_ae hTarget_meas hProd_meas ?_).mpr hProd_op
  filter_upwards with x
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact laplace_ratio_eq (Nat.cast_pos.mpr hn) _ _ _ _

/-- **Observational Bayes factor rate (`S2` vs `S3` under `S3`)**: under
`obsProductLaw .S3 0 τ₁Sq τ₂Sq`, `√n * (f(D_obs | S2) / f(D_obs | S3))` is `O_p(1)`. -/
theorem boundedInProbability_sqrt_mul_obsMarginalLik_S2_div_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_smooth2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (h_int2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (h_int3 : IntegrableOn prior3 paramDomain2Prod volume)
    (h_smooth3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    BoundedInProbability
      (fun n (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S2 /
          obsMarginalLik prior12 prior3 x n .S3))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := by
  have h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod := h_smooth2.continuousOn
  have h_cont3 : ContinuousOn prior3 paramDomain2Prod := h_smooth3.continuousOn
  have hmA2 := measurable_obsLaplace2 prior3 h_cont2
  have hmA3 := measurable_obsLaplace3 prior12 h_cont3
  have hRatio_meas (n : ℕ) : AEMeasurable
      (fun x ↦ obsLaplace2 prior12 prior3 n x / obsLaplace3 prior12 prior3 n x)
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := ((hmA2 n).div (hmA3 n)).aemeasurable
  have hRatio_ae := ae_tendsto_obsLaplace2_div_obsLaplace3_S3 hτ₁ hτ₂ prior12 prior3
    h_cont2 h_cont3 h_int2 h_int3 h_pos3
  have hRatio_op := boundedInProbability_of_ae_tendsto_const hRatio_meas hRatio_ae
  have hProd_op := (boundedInProbability_exp_obsLogLik_S2_sub_S3_S3 hτ₁ hτ₂).mul hRatio_op
  have hProd_meas (n : ℕ) : AEMeasurable (fun x ↦
      Real.exp (obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) *
        (obsLaplace2 prior12 prior3 n x / obsLaplace3 prior12 prior3 n x))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) :=
    ((Real.measurable_exp.comp
      ((measurable_obsLogLik_mle2 n).sub (measurable_obsLogLik_mle3 n))).mul
      ((hmA2 n).div (hmA3 n))).aemeasurable
  have hTarget_meas (n : ℕ) : AEMeasurable (fun x ↦
      √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S2 /
        obsMarginalLik prior12 prior3 x n .S3))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) :=
    (((measurable_obsMarginalLik_S2 prior3 h_cont2 n).div
      (measurable_obsMarginalLik_S3 prior12 h_cont3 n)).const_mul _).aemeasurable
  refine (BoundedInProbability.congr_ae hTarget_meas hProd_meas ?_).mpr hProd_op
  filter_upwards with x
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact laplace_ratio_eq (Nat.cast_pos.mpr hn) _ _ _ _

private lemma obsMarginalLik_nonneg_S1 {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ}
    (prior3 : ℝ × ℝ → ℝ) (h_pos1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    0 ≤ obsMarginalLik prior12 prior3 x n .S1 := by
  rw [obsMarginalLik_S1_def]
  exact setIntegral_nonneg measurableSet_paramDomain3 fun θ hθ ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ obsDensity_nonneg _ _ _ _ _)
      (h_pos1 _ (mem_paramDomain3Prod_of_vec hθ)).le

private lemma obsMarginalLik_nonneg_S2 {prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ}
    (prior3 : ℝ × ℝ → ℝ) (h_pos2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    0 ≤ obsMarginalLik prior12 prior3 x n .S2 := by
  rw [obsMarginalLik_S2_def]
  exact setIntegral_nonneg measurableSet_paramDomain3 fun θ hθ ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ obsDensity_nonneg _ _ _ _ _)
      (h_pos2 _ (mem_paramDomain3Prod_of_vec hθ)).le

private lemma obsMarginalLik_nonneg_S3 (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    {prior3 : ℝ × ℝ → ℝ} (h_pos3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    0 ≤ obsMarginalLik prior12 prior3 x n .S3 := by
  rw [obsMarginalLik_S3_def]
  exact setIntegral_nonneg measurableSet_paramDomain2 fun θ hθ ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ obsDensity_nonneg _ _ _ _ _)
      (h_pos3 _ (mem_paramDomain2Prod_of_vec hθ)).le

/-- **Observational independence posterior concentration (Theorem 3.2)**:
under `obsProductLaw .S3 0 τ₁Sq τ₂Sq` with `0 < τ₁Sq, 0 < τ₂Sq` and $C^4$, integrable, positive
priors, `√n * (1 - obsPosterior prior12 prior3 x n .S3)` is `O_p(1)`. -/
theorem boundedInProbability_sqrt_mul_one_sub_obsPosterior_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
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
      (fun n (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        √(n : ℝ) * (1 - obsPosterior prior12 prior3 x n .S3))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := by
  have h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod := h_smooth1.continuousOn
  have h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod := h_smooth2.continuousOn
  have h_cont3 : ContinuousOn prior3 paramDomain2Prod := h_smooth3.continuousOn
  have hmem2d : (τ₁Sq, τ₂Sq) ∈ paramDomain2Prod := (mem_paramDomain2Prod _).mpr ⟨hτ₁, hτ₂⟩
  have hcat3 : ContinuousAt prior3 (obsMLE3Lim .S3 0 τ₁Sq τ₂Sq) := by
    rw [obsMLE3Lim_S3_eq]
    exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds hmem2d)
  have hpos_f3 := ae_eventually_obsMarginalLik_S3_pos .S3 0 hτ₁ hτ₂ prior12 prior3 h_int3 hcat3
    (by rw [obsMLE3Lim_S3_eq]; exact h_pos3 _ hmem2d)
  let C : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun n x ↦
    obsMarginalLik prior12 prior3 x n .S1 / obsMarginalLik prior12 prior3 x n .S3 +
      obsMarginalLik prior12 prior3 x n .S2 / obsMarginalLik prior12 prior3 x n .S3
  have hB1 := boundedInProbability_sqrt_mul_obsMarginalLik_S1_div_S3 hτ₁ hτ₂ prior12 prior3
    h_smooth1 h_int1 h_int3 h_smooth3 h_pos3
  have hB2 := boundedInProbability_sqrt_mul_obsMarginalLik_S2_div_S3 hτ₁ hτ₂ prior12 prior3
    h_smooth2 h_int2 h_int3 h_smooth3 h_pos3
  have hC_op : BoundedInProbability (fun n x ↦ √(n : ℝ) * C n x)
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := by
    have heq : (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦ √(n : ℝ) * C n x) =
        fun (n : ℕ) x ↦
          √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S1 /
            obsMarginalLik prior12 prior3 x n .S3) +
          √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S2 /
            obsMarginalLik prior12 prior3 x n .S3) := by
      ext n x; dsimp [C]; ring
    rw [heq]; exact hB1.add hB2
  have hC_nn_ev : ∀ᶠ n in atTop, ∀ᵐ x ∂obsProductLaw .S3 0 τ₁Sq τ₂Sq, 0 ≤ C n x :=
    Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦
      add_nonneg
        (div_nonneg (obsMarginalLik_nonneg_S1 prior3 h_pos1 x n)
          (obsMarginalLik_nonneg_S3 prior12 h_pos3 x n))
        (div_nonneg (obsMarginalLik_nonneg_S2 prior3 h_pos2 x n)
          (obsMarginalLik_nonneg_S3 prior12 h_pos3 x n))
  have hDiv := BoundedInProbability.div_one_add_of_nonneg hC_nn_ev hC_op
  have hDiv_meas (n : ℕ) : AEMeasurable (fun x ↦ √(n : ℝ) * (1 - (1 + C n x)⁻¹))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := by
    have hmC : Measurable (C n) :=
      ((measurable_obsMarginalLik_S1 prior3 h_cont1 n).div
        (measurable_obsMarginalLik_S3 prior12 h_cont3 n)).add
        ((measurable_obsMarginalLik_S2 prior3 h_cont2 n).div
          (measurable_obsMarginalLik_S3 prior12 h_cont3 n))
    exact ((measurable_const.sub ((measurable_const.add hmC).inv)).const_mul _).aemeasurable
  have hPost_meas (n : ℕ) : AEMeasurable
      (fun x ↦ √(n : ℝ) * (1 - obsPosterior prior12 prior3 x n .S3))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) :=
    ((measurable_const.sub (measurable_obsPosterior h_cont1 h_cont2 h_cont3 n .S3)).const_mul
      _).aemeasurable
  refine (BoundedInProbability.congr_ae hPost_meas hDiv_meas ?_).mpr hDiv
  filter_upwards [hpos_f3] with x hx3
  filter_upwards [hx3] with n h3
  congr 1
  rw [obsPosterior_def]
  dsimp [C]
  field_simp [h3.ne']
  ring

private lemma ratio_det_fisherObs_1_3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    (fisherObs3 (τ₁Sq, τ₂Sq)).det / (fisherObs1 (0, τ₁Sq, τ₂Sq)).det = τ₁Sq / τ₂Sq := by
  rw [det_fisherObs3, det_fisherObs1 hτ₁ hτ₂]
  field_simp [hτ₁.ne', hτ₂.ne']

private lemma ratio_det_fisherObs_2_3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    (fisherObs3 (τ₁Sq, τ₂Sq)).det / (fisherObs2 (0, τ₁Sq, τ₂Sq)).det = τ₂Sq / τ₁Sq := by
  rw [det_fisherObs3, det_fisherObs2 hτ₁ hτ₂]
  field_simp [hτ₁.ne', hτ₂.ne']

private lemma two_pi_rpow_three_halves_div :
    (2 * Real.pi) ^ ((3 : ℝ) / 2) / (2 * Real.pi) = √(2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.sqrt_eq_rpow, div_eq_iff h2pi.ne']
  calc
    (2 * Real.pi) ^ ((3 : ℝ) / 2) = (2 * Real.pi) ^ ((1 : ℝ) / 2 + 1) := by norm_num
    _ = (2 * Real.pi) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (1 : ℝ) := Real.rpow_add h2pi _ _
    _ = (2 * Real.pi) ^ ((1 : ℝ) / 2) * (2 * Real.pi) := by rw [Real.rpow_one]

private lemma laplace_const_ratio_S1 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {p1 p3 : ℝ} :
    ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (fisherObs1 (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p1) /
        ((2 * Real.pi) * (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p3) =
      √(2 * Real.pi) * √(τ₁Sq / τ₂Sq) * (p1 / p3) := by
  have hd1 := (fisherObs1_posDef (θ := (0, τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
  have hd3 := (fisherObs3_posDef (θ := (τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
  have hdet : (fisherObs1 (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) /
      (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) = √(τ₁Sq / τ₂Sq) := by
    rw [← ratio_det_fisherObs_1_3 hτ₁ hτ₂, Real.sqrt_eq_rpow,
      Real.div_rpow hd3.le hd1.le, neg_div, one_div,
      Real.rpow_neg hd1.le, Real.rpow_neg hd3.le, inv_div_inv]
  calc
    ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (fisherObs1 (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p1) /
        ((2 * Real.pi) * (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p3)
        = ((2 * Real.pi) ^ ((3 : ℝ) / 2) / (2 * Real.pi)) *
            ((fisherObs1 (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) /
              (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2)) * (p1 / p3) := by ring
    _ = √(2 * Real.pi) * √(τ₁Sq / τ₂Sq) * (p1 / p3) := by rw [two_pi_rpow_three_halves_div, hdet]

private lemma laplace_const_ratio_S2 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {p2 p3 : ℝ} :
    ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (fisherObs2 (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p2) /
        ((2 * Real.pi) * (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p3) =
      √(2 * Real.pi) * √(τ₂Sq / τ₁Sq) * (p2 / p3) := by
  have hd2 := (fisherObs2_posDef (θ := (0, τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
  have hd3 := (fisherObs3_posDef (θ := (τ₁Sq, τ₂Sq)) hτ₁ hτ₂).det_pos
  have hdet : (fisherObs2 (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) /
      (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) = √(τ₂Sq / τ₁Sq) := by
    rw [← ratio_det_fisherObs_2_3 hτ₁ hτ₂, Real.sqrt_eq_rpow,
      Real.div_rpow hd3.le hd2.le, neg_div, one_div,
      Real.rpow_neg hd2.le, Real.rpow_neg hd3.le, inv_div_inv]
  calc
    ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (fisherObs2 (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p2) /
        ((2 * Real.pi) * (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) * p3)
        = ((2 * Real.pi) ^ ((3 : ℝ) / 2) / (2 * Real.pi)) *
            ((fisherObs2 (0, τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2) /
              (fisherObs3 (τ₁Sq, τ₂Sq)).det ^ (-(1 : ℝ) / 2)) * (p2 / p3) := by ring
    _ = √(2 * Real.pi) * √(τ₂Sq / τ₁Sq) * (p2 / p3) := by rw [two_pi_rpow_three_halves_div, hdet]

/-- **Exact limiting distribution of `√n * (1 - obsPosterior ... .S3)` (Appendix C, line 853)**:
under `obsProductLaw .S3 0 τ₁Sq τ₂Sq`, `√n * (1 - obsPosterior prior12 prior3 x n .S3)` converges
in distribution to `(√(2π) * (√(τ₁²/τ₂²) * π(θ*|S1)/π(θ*|S3) + √(τ₂²/τ₁²) *
π(θ*|S2)/π(θ*|S3))) * exp(Z / 2)` where `Z ~ χ₁²`. -/
theorem tendstoInDistribution_sqrt_mul_one_sub_obsPosterior_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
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
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        √(n : ℝ) * (1 - obsPosterior prior12 prior3 x n .S3))
      atTop
      (fun z : ℝ ↦
        (√(2 * Real.pi) *
          (√(τ₁Sq / τ₂Sq) * (prior12 .S1 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq)) +
            √(τ₂Sq / τ₁Sq) * (prior12 .S2 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq)))) *
          Real.exp (z / 2))
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (chiSquaredMeasure 1) := by
  have h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod := h_smooth1.continuousOn
  have h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod := h_smooth2.continuousOn
  have h_cont3 : ContinuousOn prior3 paramDomain2Prod := h_smooth3.continuousOn
  have hmem2d : (τ₁Sq, τ₂Sq) ∈ paramDomain2Prod := (mem_paramDomain2Prod _).mpr ⟨hτ₁, hτ₂⟩
  have hcat3 : ContinuousAt prior3 (obsMLE3Lim .S3 0 τ₁Sq τ₂Sq) := by
    rw [obsMLE3Lim_S3_eq]; exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds hmem2d)
  have hpos_f3 := ae_eventually_obsMarginalLik_S3_pos .S3 0 hτ₁ hτ₂ prior12 prior3 h_int3 hcat3
    (by rw [obsMLE3Lim_S3_eq]; exact h_pos3 _ hmem2d)
  let P := obsProductLaw .S3 0 τ₁Sq τ₂Sq
  let A1 := obsLaplace1 prior12 prior3
  let A2 := obsLaplace2 prior12 prior3
  let A3 := obsLaplace3 prior12 prior3
  let c : ℝ := √(2 * Real.pi) *
    (√(τ₁Sq / τ₂Sq) * (prior12 .S1 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq)) +
      √(τ₂Sq / τ₁Sq) * (prior12 .S2 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq)))
  let D : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun n x ↦
    obsMarginalLik prior12 prior3 x n .S1 / obsMarginalLik prior12 prior3 x n .S3 +
      obsMarginalLik prior12 prior3 x n .S2 / obsMarginalLik prior12 prior3 x n .S3
  let S : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun n x ↦
    (A1 n x / A3 n x + A2 n x / A3 n x) * (1 + D n x)⁻¹
  have hm1 := measurable_obsMarginalLik_S1 prior3 h_cont1
  have hm2 := measurable_obsMarginalLik_S2 prior3 h_cont2
  have hm3 := measurable_obsMarginalLik_S3 prior12 h_cont3
  have hmA1 := measurable_obsLaplace1 prior3 h_cont1
  have hmA2 := measurable_obsLaplace2 prior3 h_cont2
  have hmA3 := measurable_obsLaplace3 prior12 h_cont3
  have hmD (n : ℕ) : Measurable (D n) := ((hm1 n).div (hm3 n)).add ((hm2 n).div (hm3 n))
  have hmS (n : ℕ) : Measurable (S n) :=
    (((hmA1 n).div (hmA3 n)).add ((hmA2 n).div (hmA3 n))).mul (measurable_const.add (hmD n)).inv
  have hD_prob : TendstoInMeasure P D atTop (fun _ ↦ (0 : ℝ)) := by
    have hB1 := boundedInProbability_sqrt_mul_obsMarginalLik_S1_div_S3 hτ₁ hτ₂ prior12 prior3
      h_smooth1 h_int1 h_int3 h_smooth3 h_pos3
    have hB2 := boundedInProbability_sqrt_mul_obsMarginalLik_S2_div_S3 hτ₁ hτ₂ prior12 prior3
      h_smooth2 h_int2 h_int3 h_smooth3 h_pos3
    have hB : BoundedInProbability (fun (n : ℕ) x ↦ √(n : ℝ) * D n x) P := by
      have heq : (fun (n : ℕ) x ↦ √(n : ℝ) * D n x) = fun (n : ℕ) x ↦
          √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S1 /
            obsMarginalLik prior12 prior3 x n .S3) +
          √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S2 /
            obsMarginalLik prior12 prior3 x n .S3) := by
        ext n x; dsimp [D]; ring
      rw [heq]; exact hB1.add hB2
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    rw [Metric.tendsto_nhds]; intro δ hδ
    rw [boundedInProbability_iff] at hB
    obtain ⟨M, hM, hevM⟩ := hB (δ / 2) (half_pos hδ)
    have hN : ∀ᶠ n : ℕ in atTop, M / ε < √(n : ℝ) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (M / ε)
    filter_upwards [hevM, hN, eventually_gt_atTop 0] with n hnM hnN hn0
    have hsub : {x | ε ≤ dist (D n x) 0} ⊆ {x | M < |√(n : ℝ) * D n x|} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hx ⊢
      have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
      rw [abs_mul, abs_of_pos hsn]
      calc M = (M / ε) * ε := by field_simp [hε.ne']
        _ < √(n : ℝ) * ε := mul_lt_mul_of_pos_right hnN hε
        _ ≤ √(n : ℝ) * |D n x| := mul_le_mul_of_nonneg_left hx hsn.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact lt_of_le_of_lt ((measureReal_mono hsub).trans hnM) (half_lt_self hδ)
  have hA12_ae : ∀ᵐ x ∂P, Tendsto (fun n ↦ A1 n x / A3 n x + A2 n x / A3 n x) atTop (𝓝 c) := by
    have hdiv1_ae := ae_tendsto_obsLaplace1_div_obsLaplace3_S3 hτ₁ hτ₂ prior12 prior3
      h_cont1 h_cont3 h_int1 h_int3 h_pos3
    have hdiv2_ae := ae_tendsto_obsLaplace2_div_obsLaplace3_S3 hτ₁ hτ₂ prior12 prior3
      h_cont2 h_cont3 h_int2 h_int3 h_pos3
    rw [laplace_const_ratio_S1 hτ₁ hτ₂] at hdiv1_ae
    rw [laplace_const_ratio_S2 hτ₁ hτ₂] at hdiv2_ae
    filter_upwards [hdiv1_ae, hdiv2_ae] with x hx1 hx2
    have hsum := hx1.add hx2
    have hlim_eq : √(2 * Real.pi) * √(τ₁Sq / τ₂Sq) * (prior12 .S1 (0, τ₁Sq, τ₂Sq) /
          prior3 (τ₁Sq, τ₂Sq)) +
        √(2 * Real.pi) * √(τ₂Sq / τ₁Sq) * (prior12 .S2 (0, τ₁Sq, τ₂Sq) /
          prior3 (τ₁Sq, τ₂Sq)) = c := by
      dsimp only [c]; ring
    rwa [hlim_eq] at hsum
  have hA12_prob : TendstoInMeasure P (fun n x ↦ A1 n x / A3 n x + A2 n x / A3 n x)
      atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (((hmA1 n).div (hmA3 n)).add ((hmA2 n).div (hmA3 n))).aestronglyMeasurable)
      hA12_ae
  have hS_prob : TendstoInMeasure P S atTop (fun _ ↦ c) := by
    have hpair : TendstoInMeasure P
        (fun n x ↦ (A1 n x / A3 n x + A2 n x / A3 n x, D n x)) atTop (fun _ ↦ (c, (0 : ℝ))) := by
      rw [tendstoInMeasure_iff_dist] at hA12_prob hD_prob ⊢
      intro ε hε
      have h1 := hA12_prob ε hε
      have h2 := hD_prob ε hε
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
        (fun _ ↦ bot_le) fun n ↦ ?_
      have hsub : {x | ε ≤ dist (A1 n x / A3 n x + A2 n x / A3 n x, D n x) (c, 0)} ⊆
          {x | ε ≤ dist (A1 n x / A3 n x + A2 n x / A3 n x) c} ∪ {x | ε ≤ dist (D n x) 0} :=
        fun x hx ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_union, Prod.dist_eq, le_max_iff] at hx ⊢
          exact hx
      exact (measure_mono hsub).trans (measure_union_le _ _)
    let φ : ℝ × ℝ → ℝ := fun q ↦ q.1 * (max (1 + q.2) (1 / 2 : ℝ))⁻¹
    have hφ_cont : Continuous φ :=
      continuous_fst.mul (((continuous_const.add continuous_snd).max continuous_const).inv₀
        fun _ ↦ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne')
    have hφ_pt : φ (c, 0) = c := by simp [φ]; norm_num
    have hφ_prob : TendstoInMeasure P
        (fun n x ↦ φ (A1 n x / A3 n x + A2 n x / A3 n x, D n x)) atTop (fun _ ↦ c) := by
      rw [tendstoInMeasure_iff_dist] at hpair ⊢
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := (c, 0))) ε hε
      rw [hφ_pt] at hδ
      have htail := hpair δ hδ_pos
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
        (fun _ ↦ bot_le) fun n ↦ measure_mono fun x hx ↦ ?_
      simp only [Set.mem_ofPred_eq] at hx ⊢
      by_contra! hlt
      exact not_lt_of_ge hx (hδ hlt)
    refine hφ_prob.congr_left fun n ↦ Eventually.of_forall fun x ↦ ?_
    have hD_nn : 0 ≤ D n x :=
      add_nonneg
        (div_nonneg (obsMarginalLik_nonneg_S1 prior3 h_pos1 x n)
          (obsMarginalLik_nonneg_S3 prior12 h_pos3 x n))
        (div_nonneg (obsMarginalLik_nonneg_S2 prior3 h_pos2 x n)
          (obsMarginalLik_nonneg_S3 prior12 h_pos3 x n))
    dsimp [S, φ]; rw [max_eq_left (by linarith)]
  have hchi := tendstoInDistribution_two_mul_obsLogLik_S1_sub_S3_S3 hτ₁ hτ₂
  have hexp : TendstoInDistribution
      (fun n x ↦ Real.exp (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))
      atTop (fun z : ℝ ↦ Real.exp (z / 2)) (fun _ ↦ P) (chiSquaredMeasure 1) := by
    have hc := hchi.continuous_comp (g := fun z : ℝ ↦ Real.exp (z / 2)) (by fun_prop)
    have heq : (fun n x ↦ (fun z : ℝ ↦ Real.exp (z / 2))
        (2 * (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
          obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))) =
        fun n x ↦ Real.exp (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
          obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) := by
      ext n x; dsimp only; congr 1; ring
    change TendstoInDistribution (fun n x ↦ Real.exp (obsLogLik .S1 (obsMLE1 x n).1
        (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))
      atTop (fun z : ℝ ↦ Real.exp (z / 2)) (fun _ ↦ P) (chiSquaredMeasure 1)
    rw [← heq]; exact hc
  have hslut := hexp.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop) hS_prob (fun n ↦ (hmS n).aemeasurable)
  have heq_lim : (fun z : ℝ ↦ Real.exp (z / 2) * c) =
      fun z : ℝ ↦ c * Real.exp (z / 2) := by ext z; ring
  have hmeas_target (n : ℕ) : AEMeasurable
      (fun x ↦ √(n : ℝ) * (1 - obsPosterior prior12 prior3 x n .S3)) P :=
    ((measurable_const.sub (measurable_obsPosterior h_cont1 h_cont2 h_cont3 n .S3)).const_mul
      _).aemeasurable
  rw [← heq_lim]
  refine TendstoInDistribution.of_eventually_eq_ae hslut hmeas_target ?_
  filter_upwards [ae_det_pos_obsSuffStats .S3 0 hτ₁ hτ₂, hpos_f3] with x hdet hf3
  filter_upwards [hdet, hf3, eventually_gt_atTop 0] with n hdn h3 hn0
  have hlog_eq := obsLogLik_S1_eq_S2_at_MLE hn0 hdn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hpost : 1 - obsPosterior prior12 prior3 x n .S3 = D n x * (1 + D n x)⁻¹ := by
    have h1 := obsMarginalLik_nonneg_S1 prior3 h_pos1 x n
    have h2 := obsMarginalLik_nonneg_S2 prior3 h_pos2 x n
    have hden : obsMarginalLik prior12 prior3 x n .S1 +
        obsMarginalLik prior12 prior3 x n .S2 +
        obsMarginalLik prior12 prior3 x n .S3 ≠ 0 := by linarith
    have h1D : 1 + (obsMarginalLik prior12 prior3 x n .S1 /
        obsMarginalLik prior12 prior3 x n .S3 +
        obsMarginalLik prior12 prior3 x n .S2 /
        obsMarginalLik prior12 prior3 x n .S3) ≠ 0 := by
      linarith [add_nonneg (div_nonneg h1 h3.le) (div_nonneg h2 h3.le)]
    rw [obsPosterior_def]; dsimp [D]; field_simp [h3.ne', hden, h1D]; ring
  have hratio1 := laplace_ratio_eq hn' (obsMarginalLik prior12 prior3 x n .S1)
    (obsMarginalLik prior12 prior3 x n .S3)
    (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n)
    (obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n)
  have hratio2 :
      √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S2 / obsMarginalLik prior12 prior3 x n .S3) =
        Real.exp (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
          obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) *
          (A2 n x / A3 n x) := by
    rw [laplace_ratio_eq hn' (obsMarginalLik prior12 prior3 x n .S2)
      (obsMarginalLik prior12 prior3 x n .S3)
      (obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n)
      (obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n)]
    exact congrArg₂ (· * ·) (congrArg Real.exp (by rw [hlog_eq])) rfl
  rw [hpost, ← mul_assoc, show √(n : ℝ) * D n x =
      √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S1 / obsMarginalLik prior12 prior3 x n .S3) +
      √(n : ℝ) * (obsMarginalLik prior12 prior3 x n .S2 / obsMarginalLik prior12 prior3 x n .S3)
      by dsimp [D]; ring,
    hratio1, hratio2, ← mul_add]
  dsimp [S, A1, A2, A3, obsLaplace1, obsLaplace2, obsLaplace3]; ring

private lemma two_mul_log_laplace_ratio {n : ℕ} (hn : 0 < n) {f1 f3 ℓ1 ℓ3 : ℝ}
    (hf1 : 0 < f1) (hf3 : 0 < f3) :
    2 * Real.log (√(n : ℝ) * (f1 / f3)) =
      2 * (ℓ1 - ℓ3) +
        2 * Real.log (((n : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-ℓ1) * f1) /
          ((n : ℝ) * Real.exp (-ℓ3) * f3)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA1 : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-ℓ1) * f1 :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hn' _) (Real.exp_pos _)) hf1
  have hA3 : 0 < (n : ℝ) * Real.exp (-ℓ3) * f3 :=
    mul_pos (mul_pos hn' (Real.exp_pos _)) hf3
  rw [laplace_ratio_eq hn' f1 f3 ℓ1 ℓ3,
    Real.log_mul (Real.exp_pos _).ne' (div_pos hA1 hA3).ne',
    Real.log_exp]
  ring

private lemma two_mul_log_const_ratio {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 * Real.log (√a * √b * c) = Real.log a + Real.log b + 2 * Real.log c := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  rw [Real.log_mul (mul_pos hsa hsb).ne' hc.ne', Real.log_mul hsa.ne' hsb.ne',
    Real.log_sqrt ha.le, Real.log_sqrt hb.le]
  ring

private lemma tendstoInMeasure_two_mul_log_div_sub_zero
    {P : Measure (ℕ → EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure P]
    {A B : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ} {L : ℝ} (hL : 0 < L)
    (hmA : ∀ n, Measurable (A n)) (hmB : ∀ n, Measurable (B n))
    (hdiv : ∀ᵐ x ∂P, Tendsto (fun n ↦ A n x / B n x) atTop (𝓝 L)) :
    TendstoInMeasure P (fun n x ↦ 2 * Real.log (A n x / B n x) - 2 * Real.log L)
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hmY (n : ℕ) : Measurable (fun x ↦ 2 * Real.log (A n x / B n x) - 2 * Real.log L) :=
    ((Real.measurable_log.comp ((hmA n).div (hmB n))).const_mul 2).sub measurable_const
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmY n).aestronglyMeasurable) ?_
  filter_upwards [hdiv] with x hx
  have hlog := ((Real.continuousAt_log hL.ne').tendsto.comp hx).const_mul 2
  simpa [sub_self] using hlog.sub (tendsto_const_nhds (x := 2 * Real.log L))

/-- **Shifted log-posterior odds $\chi_1^2$ limit (`S1` vs `S3`, repaired Remark 4, Eq. (4))**:
under `obsProductLaw .S3 0 τ₁Sq τ₂Sq`,
`2 * log (√n * (obsPosterior ... .S1 / obsPosterior ... .S3)) - (log (2π) + log (τ₁² / τ₂²) +
2 * log (π(θ* | S1) / π(θ* | S3)))` converges in distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_log_obsPosterior_odds_S1_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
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
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        2 * Real.log (√(n : ℝ) * (obsPosterior prior12 prior3 x n .S1 /
            obsPosterior prior12 prior3 x n .S3)) -
          (Real.log (2 * Real.pi) + Real.log (τ₁Sq / τ₂Sq) +
            2 * Real.log (prior12 .S1 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (chiSquaredMeasure 1) := by
  have h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod := h_smooth1.continuousOn
  have h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod := h_smooth2.continuousOn
  have h_cont3 : ContinuousOn prior3 paramDomain2Prod := h_smooth3.continuousOn
  have hmem3d : (0, τ₁Sq, τ₂Sq) ∈ paramDomain3Prod := (mem_paramDomain3Prod _).mpr ⟨hτ₁, hτ₂⟩
  have hmem2d : (τ₁Sq, τ₂Sq) ∈ paramDomain2Prod := (mem_paramDomain2Prod _).mpr ⟨hτ₁, hτ₂⟩
  have hcat1 := h_cont1.continuousAt (isOpen_paramDomain3Prod.mem_nhds hmem3d)
  have hcat3 : ContinuousAt prior3 (obsMLE3Lim .S3 0 τ₁Sq τ₂Sq) := by
    rw [obsMLE3Lim_S3_eq]; exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds hmem2d)
  have hpos_f1 := ae_eventually_obsMarginalLik_S1_pos .S3 0 hτ₁ hτ₂ prior12 prior3 h_int1 hcat1
    (h_pos1 _ hmem3d)
  have hpos_f3 := ae_eventually_obsMarginalLik_S3_pos .S3 0 hτ₁ hτ₂ prior12 prior3 h_int3 hcat3
    (by rw [obsMLE3Lim_S3_eq]; exact h_pos3 _ hmem2d)
  let P := obsProductLaw .S3 0 τ₁Sq τ₂Sq
  let A1 := obsLaplace1 prior12 prior3
  let A3 := obsLaplace3 prior12 prior3
  let L : ℝ := √(2 * Real.pi) * √(τ₁Sq / τ₂Sq) *
    (prior12 .S1 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))
  let c : ℝ := Real.log (2 * Real.pi) + Real.log (τ₁Sq / τ₂Sq) +
    2 * Real.log (prior12 .S1 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))
  have hL_pos : 0 < L := by
    have hp1 := h_pos1 _ hmem3d
    have hp3 := h_pos3 _ hmem2d
    dsimp [L]; positivity
  have hc_eq : 2 * Real.log L = c :=
    two_mul_log_const_ratio (by positivity) (div_pos hτ₁ hτ₂)
      (div_pos (h_pos1 _ hmem3d) (h_pos3 _ hmem2d))
  have hmA1 := measurable_obsLaplace1 prior3 h_cont1
  have hmA3 := measurable_obsLaplace3 prior12 h_cont3
  have hdiv_ae := ae_tendsto_obsLaplace1_div_obsLaplace3_S3 hτ₁ hτ₂ prior12 prior3
    h_cont1 h_cont3 h_int1 h_int3 h_pos3
  rw [laplace_const_ratio_S1 hτ₁ hτ₂] at hdiv_ae
  have hY_prob := tendstoInMeasure_two_mul_log_div_sub_zero hL_pos hmA1 hmA3 hdiv_ae
  rw [hc_eq] at hY_prob
  have hmY (n : ℕ) : AEMeasurable (fun x ↦ 2 * Real.log (A1 n x / A3 n x) - c) P :=
    (((Real.measurable_log.comp ((hmA1 n).div (hmA3 n))).const_mul 2).sub
      measurable_const).aemeasurable
  have hadd :=
    (tendstoInDistribution_two_mul_obsLogLik_S1_sub_S3_S3 hτ₁ hτ₂).add_of_tendstoInMeasure_const
      hY_prob hmY
  have hadd_id : (fun ω : ℝ ↦ id ω + (0 : ℝ)) = id := by ext ω; simp
  rw [hadd_id] at hadd
  have hmTarget (n : ℕ) : AEMeasurable (fun x ↦
      2 * Real.log (√(n : ℝ) * (obsPosterior prior12 prior3 x n .S1 /
        obsPosterior prior12 prior3 x n .S3)) - c) P := by
    have hp1 := measurable_obsPosterior h_cont1 h_cont2 h_cont3 n .S1
    have hp3 := measurable_obsPosterior h_cont1 h_cont2 h_cont3 n .S3
    exact (((Real.measurable_log.comp ((hp1.div hp3).const_mul _)).const_mul 2).sub
      measurable_const).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae hadd hmTarget ?_
  filter_upwards [hpos_f1, hpos_f3] with x hx1 hx3
  filter_upwards [hx1, hx3, eventually_gt_atTop 0] with n h1 h3 hn0
  have hpost_div : obsPosterior prior12 prior3 x n .S1 / obsPosterior prior12 prior3 x n .S3 =
      obsMarginalLik prior12 prior3 x n .S1 / obsMarginalLik prior12 prior3 x n .S3 := by
    have hden_pos : 0 < obsMarginalLik prior12 prior3 x n .S1 +
        obsMarginalLik prior12 prior3 x n .S2 + obsMarginalLik prior12 prior3 x n .S3 := by
      have h2 := obsMarginalLik_nonneg_S2 prior3 h_pos2 x n
      linarith
    simp only [obsPosterior_def]
    exact div_div_div_cancel_right₀ hden_pos.ne' _ _
  rw [hpost_div, two_mul_log_laplace_ratio hn0
    (ℓ1 := obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n)
    (ℓ3 := obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) h1 h3]
  dsimp [A1, A3, obsLaplace1, obsLaplace3]; ring

/-- **Shifted log-posterior odds $\chi_1^2$ limit (`S2` vs `S3`, repaired Remark 4, Eq. (4))**:
under `obsProductLaw .S3 0 τ₁Sq τ₂Sq`,
`2 * log (√n * (obsPosterior ... .S2 / obsPosterior ... .S3)) - (log (2π) + log (τ₂² / τ₁²) +
2 * log (π(θ* | S2) / π(θ* | S3)))` converges in distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_log_obsPosterior_odds_S2_S3
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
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
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        2 * Real.log (√(n : ℝ) * (obsPosterior prior12 prior3 x n .S2 /
            obsPosterior prior12 prior3 x n .S3)) -
          (Real.log (2 * Real.pi) + Real.log (τ₂Sq / τ₁Sq) +
            2 * Real.log (prior12 .S2 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (chiSquaredMeasure 1) := by
  have h_cont1 : ContinuousOn (prior12 .S1) paramDomain3Prod := h_smooth1.continuousOn
  have h_cont2 : ContinuousOn (prior12 .S2) paramDomain3Prod := h_smooth2.continuousOn
  have h_cont3 : ContinuousOn prior3 paramDomain2Prod := h_smooth3.continuousOn
  have hmem3d : (0, τ₁Sq, τ₂Sq) ∈ paramDomain3Prod := (mem_paramDomain3Prod _).mpr ⟨hτ₁, hτ₂⟩
  have hmem2d : (τ₁Sq, τ₂Sq) ∈ paramDomain2Prod := (mem_paramDomain2Prod _).mpr ⟨hτ₁, hτ₂⟩
  have hcat2 := h_cont2.continuousAt (isOpen_paramDomain3Prod.mem_nhds hmem3d)
  have hcat3 : ContinuousAt prior3 (obsMLE3Lim .S3 0 τ₁Sq τ₂Sq) := by
    rw [obsMLE3Lim_S3_eq]; exact h_cont3.continuousAt (isOpen_paramDomain2Prod.mem_nhds hmem2d)
  have hpos_f2 := ae_eventually_obsMarginalLik_S2_pos .S3 0 hτ₁ hτ₂ prior12 prior3 h_int2 hcat2
    (h_pos2 _ hmem3d)
  have hpos_f3 := ae_eventually_obsMarginalLik_S3_pos .S3 0 hτ₁ hτ₂ prior12 prior3 h_int3 hcat3
    (by rw [obsMLE3Lim_S3_eq]; exact h_pos3 _ hmem2d)
  let P := obsProductLaw .S3 0 τ₁Sq τ₂Sq
  let A2 := obsLaplace2 prior12 prior3
  let A3 := obsLaplace3 prior12 prior3
  let L : ℝ := √(2 * Real.pi) * √(τ₂Sq / τ₁Sq) *
    (prior12 .S2 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))
  let c : ℝ := Real.log (2 * Real.pi) + Real.log (τ₂Sq / τ₁Sq) +
    2 * Real.log (prior12 .S2 (0, τ₁Sq, τ₂Sq) / prior3 (τ₁Sq, τ₂Sq))
  have hL_pos : 0 < L := by
    have hp2 := h_pos2 _ hmem3d
    have hp3 := h_pos3 _ hmem2d
    dsimp [L]; positivity
  have hc_eq : 2 * Real.log L = c :=
    two_mul_log_const_ratio (by positivity) (div_pos hτ₂ hτ₁)
      (div_pos (h_pos2 _ hmem3d) (h_pos3 _ hmem2d))
  have hmA2 := measurable_obsLaplace2 prior3 h_cont2
  have hmA3 := measurable_obsLaplace3 prior12 h_cont3
  have hdiv_ae := ae_tendsto_obsLaplace2_div_obsLaplace3_S3 hτ₁ hτ₂ prior12 prior3
    h_cont2 h_cont3 h_int2 h_int3 h_pos3
  rw [laplace_const_ratio_S2 hτ₁ hτ₂] at hdiv_ae
  have hY_prob := tendstoInMeasure_two_mul_log_div_sub_zero hL_pos hmA2 hmA3 hdiv_ae
  rw [hc_eq] at hY_prob
  have hmY (n : ℕ) : AEMeasurable (fun x ↦ 2 * Real.log (A2 n x / A3 n x) - c) P :=
    (((Real.measurable_log.comp ((hmA2 n).div (hmA3 n))).const_mul 2).sub
      measurable_const).aemeasurable
  have hadd :=
    (tendstoInDistribution_two_mul_obsLogLik_S2_sub_S3_S3 hτ₁ hτ₂).add_of_tendstoInMeasure_const
      hY_prob hmY
  have hadd_id : (fun ω : ℝ ↦ id ω + (0 : ℝ)) = id := by ext ω; simp
  rw [hadd_id] at hadd
  have hmTarget (n : ℕ) : AEMeasurable (fun x ↦
      2 * Real.log (√(n : ℝ) * (obsPosterior prior12 prior3 x n .S2 /
        obsPosterior prior12 prior3 x n .S3)) - c) P := by
    have hp2 := measurable_obsPosterior h_cont1 h_cont2 h_cont3 n .S2
    have hp3 := measurable_obsPosterior h_cont1 h_cont2 h_cont3 n .S3
    exact (((Real.measurable_log.comp ((hp2.div hp3).const_mul _)).const_mul 2).sub
      measurable_const).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae hadd hmTarget ?_
  filter_upwards [hpos_f2, hpos_f3] with x hx2 hx3
  filter_upwards [hx2, hx3, eventually_gt_atTop 0] with n h2 h3 hn0
  have hpost_div : obsPosterior prior12 prior3 x n .S2 / obsPosterior prior12 prior3 x n .S3 =
      obsMarginalLik prior12 prior3 x n .S2 / obsMarginalLik prior12 prior3 x n .S3 := by
    have hden_pos : 0 < obsMarginalLik prior12 prior3 x n .S1 +
        obsMarginalLik prior12 prior3 x n .S2 + obsMarginalLik prior12 prior3 x n .S3 := by
      have h1 := obsMarginalLik_nonneg_S1 prior3 h_pos1 x n
      linarith
    simp only [obsPosterior_def]
    exact div_div_div_cancel_right₀ hden_pos.ne' _ _
  rw [hpost_div, two_mul_log_laplace_ratio hn0
    (ℓ1 := obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n)
    (ℓ3 := obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) h2 h3]
  dsimp [A2, A3, obsLaplace2, obsLaplace3]; ring

end Papers.arxiv_2603_26460

end
