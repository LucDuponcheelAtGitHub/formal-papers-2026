module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "A New Look at the Classical
   Estimation Problem", arXiv:2607.24890v1, https://arxiv.org/abs/2607.24890. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24890.ExponentialFamily
public import Papers.arxiv_2607_24890.LambdaOptimality

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Moments.Covariance
import TauCeti.Probability.Moments.Variance

/-!
# Sufficiency via Fisher Information and Efron's Statistical Curvature

This module formalizes in Lean with standard axioms Section 5.3 of
Paul W. Vos, *A New Look at the Classical Estimation Problem* (`arXiv:2607.24890v2`):

- **Sufficiency vs. marginal Fisher information**: $I_T(\theta) = I_P(\theta)$ for every
  $\theta \in \Theta$ if and only if $T$ is a sufficient statistic, and equivalently if and only
  if the marginal score generalized estimator equals the full-data score $P_\theta$-almost
  everywhere at every $\theta \in \Theta$.
- **Exponential-family attainment**: the score formula
  $\gamma^{(1)} = A'(\theta) + B'(\theta)T = B'(\theta)(T - \mathbb{E}_\theta[T])$
  (`\eqref{eq:expfam-score}`), Fisher information $I(\theta) = B'(\theta)^2 \mathrm{Var}(T)$, and
  uniform Cramér–Rao / $\Lambda$-optimality attainment $\Lambda(T) = I(\theta)$.
- **Efron's statistical curvature**: the second-order orthogonal component $\kappa_\theta$, exact
  $n$-fold i.i.d. scaling $\kappa_n(\theta) = \kappa_1(\theta) / \sqrt{n}$, and the finite-sample
  efficiency deficit identity
  $1 - \mathrm{Eff}(\tau_T) = (n I_1(\theta) - I_T(\theta)) / (n I_1(\theta))$
  (Efron's asymptotic MLE limit $1 - \mathrm{Eff}(\tau_{\hat{\theta}_n}) \to \kappa_1^2 / n$ cited
  in the source prose is contextual background rather than a numbered theorem of this paper).

## Main declarations

- `Papers.arxiv_2607_24890.IsSufficientStatistic`,
  `Papers.arxiv_2607_24890.IsOneParamExpFamily.isSufficientStatistic`,
  `Papers.arxiv_2607_24890.IsSufficientStatistic.score_ae_eq`,
  `Papers.arxiv_2607_24890.IsSufficientStatistic.fisherInfo_map_eq`,
  `Papers.arxiv_2607_24890.fisherInfo_map_eq_implies_isSufficientStatistic`,
  `Papers.arxiv_2607_24890.fisherInfo_map_eq_iff_isSufficientStatistic`,
  `Papers.arxiv_2607_24890.toReal_fisherInfo_map_eq_iff_isSufficientStatistic`,
  `Papers.arxiv_2607_24890.fisherInfo_map_eq_iff_isSufficientStatistic_and_score`.
- `Papers.arxiv_2607_24890.fisherInfo_map_eq_iff_score_eq`,
  `Papers.arxiv_2607_24890.fisherInfo_map_div_eq_sq_corr`.
- `Papers.arxiv_2607_24890.expFamilyScoreLp`,
  `Papers.arxiv_2607_24890.IsOneParamExpFamily.hasScoreAt`,
  `Papers.arxiv_2607_24890.IsOneParamExpFamily.integral_eq_neg_deriv_div`,
  `Papers.arxiv_2607_24890.IsOneParamExpFamily.fisherInfo_and_attainment`.
- `Papers.arxiv_2607_24890.scoreFirstSpan`,
  `Papers.arxiv_2607_24890.statisticalCurvature`,
  `Papers.arxiv_2607_24890.statisticalCurvature_eq_zero_of_mem_scoreFirstSpan`,
  `Papers.arxiv_2607_24890.statisticalCurvature_eq_sqrt_div`,
  `Papers.arxiv_2607_24890.statisticalCurvature_pi_eq_div_sqrt`,
  `Papers.arxiv_2607_24890.efficiency_deficit_pi_eq`.

## Source correspondence

- `NewLookAtClassicalEstimation.tex`:
  - Section 5.3 (`\label{subsec:L17gen}`, lines 1219–1328): `\eqref{eq:expfam-score}`,
    sufficiency via marginal Fisher information, uniform exponential-family attainment, and
    Efron's statistical curvature.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2607_24890

/-! ### Sufficiency via marginal score, uniform attainment, and Efron's curvature -/

section SufficiencyAndCurvature

/-- Marginal Fisher information equals full Fisher information at $\theta$ if and only if the
marginal score generalized estimator $v \circ T$ equals the full-data score $u$ $P_\theta$-almost
everywhere. -/
theorem fisherInfo_map_eq_iff_score_eq {S 𝒴 : Type*} [MeasurableSpace S] [MeasurableSpace 𝒴]
    {P : ℝ → Measure S} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u)
    {T : S → 𝒴} (hT : Measurable T) {v : Lp ℝ 2 ((P θ).map T)}
    (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v) :
    fisherInfo (fun t ↦ (P t).map T) θ = fisherInfo P θ ↔
      (u : S → ℝ) =ᵐ[P θ] fun s ↦ v (T s) :=
  hP.fisherInfo_map_eq_iff hT hQ

/-- Real-valued Fisher information equality characterization of $u = v \circ T$ $P_\theta$-a.e. -/
theorem toReal_fisherInfo_map_eq_iff_score_eq {S 𝒴 : Type*} [MeasurableSpace S]
    [MeasurableSpace 𝒴] {P : ℝ → Measure S} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u)
    {T : S → 𝒴} (hT : Measurable T) {v : Lp ℝ 2 ((P θ).map T)}
    (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v) :
    (fisherInfo (fun t ↦ (P t).map T) θ).toReal = (fisherInfo P θ).toReal ↔
      (u : S → ℝ) =ᵐ[P θ] fun s ↦ v (T s) := by
  rw [ENNReal.toReal_eq_toReal_iff' hQ.fisherInfo_ne_top hP.fisherInfo_ne_top]
  exact hP.fisherInfo_map_eq_iff hT hQ

/-- A measurable statistic $T : S \to \mathcal{Y}$ is sufficient for the family
$\{P_\theta : \theta \in \Theta\}$ if every measurable event $E \subseteq S$ admits a
parameter-free $\sigma(T)$-measurable conditional probability matching
$\mathbb{E}_{P_\theta}[\mathbf{1}_E \mid \sigma(T)]$ $P_\theta$-almost everywhere across
$\Theta$. -/
@[expose] def IsSufficientStatistic {S 𝒴 : Type*} [mS : MeasurableSpace S]
    [m𝒴 : MeasurableSpace 𝒴] (P : ℝ → Measure S) (Θ_sub : Set ℝ) (T : S → 𝒴) : Prop :=
  Measurable T ∧
    ∀ ⦃E : Set S⦄, MeasurableSet E →
      ∃ q : S → ℝ, StronglyMeasurable[MeasurableSpace.comap T m𝒴] q ∧
        ∀ θ ∈ Θ_sub, (P θ)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T m𝒴] =ᵐ[P θ] q

/-- Definitional unfolding of `IsSufficientStatistic`. -/
lemma isSufficientStatistic_def {S 𝒴 : Type*} [mS : MeasurableSpace S]
    [m𝒴 : MeasurableSpace 𝒴] (P : ℝ → Measure S) (Θ_sub : Set ℝ) (T : S → 𝒴) :
    IsSufficientStatistic P Θ_sub T = (Measurable T ∧
      ∀ ⦃E : Set S⦄, MeasurableSet E →
        ∃ q : S → ℝ, StronglyMeasurable[MeasurableSpace.comap T m𝒴] q ∧
          ∀ θ ∈ Θ_sub,
            (P θ)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T m𝒴] =ᵐ[P θ] q) := rfl

/-- Characterization of `IsSufficientStatistic`. -/
@[simp, grind =] theorem isSufficientStatistic_iff {S 𝒴 : Type*} [mS : MeasurableSpace S]
    [m𝒴 : MeasurableSpace 𝒴] {P : ℝ → Measure S} {Θ_sub : Set ℝ} {T : S → 𝒴} :
    IsSufficientStatistic P Θ_sub T ↔ Measurable T ∧
      ∀ ⦃E : Set S⦄, MeasurableSet E →
        ∃ q : S → ℝ, StronglyMeasurable[MeasurableSpace.comap T m𝒴] q ∧
          ∀ θ ∈ Θ_sub,
            (P θ)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T m𝒴] =ᵐ[P θ] q := Iff.rfl

/-- Sufficiency of the canonical statistic $T$ in any one-parameter exponential family. -/
theorem IsOneParamExpFamily.isSufficientStatistic {S : Type*} [MeasurableSpace S]
    {Θ : Set ℝ} {P : ℝ → Measure S} {μ : Measure S} {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ}
    (hF : IsOneParamExpFamily Θ P μ C A B T) : IsSufficientStatistic P Θ T := by
  refine ⟨(isOneParamExpFamily_iff.mp hF).2.2.1, fun E hE ↦ ?_⟩
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · exact ⟨0, stronglyMeasurable_zero, fun _ h ↦ False.elim h⟩
  · obtain ⟨hq_sm, hq_ae⟩ := expFamily_sufficient_condProb hF hθ₀ hE
    exact ⟨_, hq_sm, hq_ae⟩

/-- Forward implication of score sufficiency: if $T$ is sufficient on an open parameter set
$\Theta$, then at every $\theta \in \Theta$ admitting full and marginal scores $u$ and $v$,
the full-data score equals $v \circ T$ $P_\theta$-almost everywhere. -/
theorem IsSufficientStatistic.score_ae_eq {S 𝒴 : Type*} [mS : MeasurableSpace S]
    [m𝒴 : MeasurableSpace 𝒴] {P : ℝ → Measure S} {Θ : Set ℝ} (hopen : IsOpen Θ)
    {T : S → 𝒴} (hsuff : IsSufficientStatistic P Θ T) {θ : ℝ} (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {v : Lp ℝ 2 ((P θ).map T)}
    (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v) :
    (u : S → ℝ) =ᵐ[P θ] fun s ↦ v (T s) := by
  have hPθ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hT : Measurable T := hsuff.1
  have hm : MeasurableSpace.comap T m𝒴 ≤ mS := hT.comap_le
  have hclamp_cont : Continuous fun x : ℝ ↦ max (0 : ℝ) (min 1 x) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hu_int : Integrable (u : S → ℝ) (P θ) := (Lp.memLp u).integrable one_le_two
  have hvT_lp : MemLp (fun s ↦ v (T s)) 2 (P θ) := (Lp.memLp v).comp_measurePreserving ⟨hT, rfl⟩
  have hvT_int : Integrable (fun s ↦ v (T s)) (P θ) := hvT_lp.integrable one_le_two
  have hvT_sm : StronglyMeasurable[MeasurableSpace.comap T m𝒴] (fun s ↦ v (T s)) :=
    (Lp.stronglyMeasurable v).comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  refine Integrable.ae_eq_of_forall_setIntegral_eq (u : S → ℝ) (fun s ↦ v (T s)) hu_int hvT_int
    fun E hE _ ↦ ?_
  obtain ⟨q, hq_sm, hq_ae⟩ := hsuff.2 hE
  let q' : S → ℝ := fun s ↦ max 0 (min 1 (q s))
  have hq'_sm : StronglyMeasurable[MeasurableSpace.comap T m𝒴] q' :=
    hclamp_cont.comp_stronglyMeasurable hq_sm
  obtain ⟨g₀, hg₀_sm, hq'_eq⟩ := StronglyMeasurable.exists_eq_measurable_comp (Z := ℝ) hq'_sm
  let g : 𝒴 → ℝ := fun y ↦ max 0 (min 1 (g₀ y))
  have hg_meas : Measurable g := hclamp_cont.measurable.comp hg₀_sm.measurable
  have hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M := ⟨1, fun y ↦ by
    dsimp only [g]
    rw [abs_le]
    constructor
    · exact le_trans (by norm_num) (le_max_left 0 _)
    · exact max_le (by norm_num) (min_le_left 1 _)⟩
  have hgT_eq : ∀ s, g (T s) = q' s := fun s ↦ by
    have hq'_nonneg : 0 ≤ q' s := le_max_left 0 _
    have hq'_le1 : q' s ≤ 1 := max_le (by norm_num) (min_le_left 1 _)
    have hcomp : g₀ (T s) = q' s := congrFun hq'_eq.symm s
    dsimp only [g]
    rw [hcomp, min_eq_right hq'_le1, max_eq_right hq'_nonneg]
  have hq'_ae : ∀ δ ∈ Θ, ∀ [IsProbabilityMeasure (P δ)],
      (P δ)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T m𝒴] =ᵐ[P δ] q' := by
    intro δ hδ _
    have h1 : Integrable (E.indicator (1 : S → ℝ)) (P δ) := (integrable_const (1 : ℝ)).indicator hE
    have hnonneg : (0 : S → ℝ) ≤ᵐ[P δ]
        (P δ)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T m𝒴] :=
      condExp_nonneg (ae_of_all _ fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)
    have hle1 : (P δ)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T m𝒴] ≤ᵐ[P δ]
        (P δ)[fun _ : S ↦ (1 : ℝ) | MeasurableSpace.comap T m𝒴] :=
      condExp_mono h1 (integrable_const (1 : ℝ))
        (ae_of_all _ fun s ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) s)
    filter_upwards [hq_ae δ hδ, hnonneg, hle1] with s hs_eq hs0 hs1
    rw [condExp_const hm (1 : ℝ)] at hs1
    rw [hs_eq]
    have hs0' : 0 ≤ q s := hs_eq ▸ hs0
    have hs1' : q s ≤ 1 := hs_eq ▸ hs1
    dsimp only [q']
    rw [min_eq_right hs1', max_eq_right hs0']
  have hprob_nhds : ∀ᶠ δ in 𝓝 θ, IsProbabilityMeasure (P δ) := by
    have htend : Tendsto (fun δ : ℝ ↦ δ - θ) (𝓝 θ) (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using ((continuous_sub_right θ).continuousAt (x := θ)).tendsto
    simpa only [add_sub_cancel] using htend.eventually hP.eventually_isProbabilityMeasure
  have hev_eq : (fun δ ↦ ∫ s, E.indicator (1 : S → ℝ) s ∂(P δ)) =ᶠ[𝓝 θ]
      fun δ ↦ ∫ y, g y ∂((P δ).map T) := by
    filter_upwards [hopen.mem_nhds hθ, hprob_nhds] with δ hδ hδ_prob
    have : IsProbabilityMeasure (P δ) := hδ_prob
    calc ∫ s, E.indicator (1 : S → ℝ) s ∂(P δ)
        = ∫ s, (P δ)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T m𝒴] s ∂(P δ) :=
          (integral_condExp hm).symm
      _ = ∫ s, q' s ∂(P δ) := integral_congr_ae (hq'_ae δ hδ)
      _ = ∫ s, g (T s) ∂(P δ) := integral_congr_ae (ae_of_all _ fun s ↦ (hgT_eq s).symm)
      _ = ∫ y, g y ∂((P δ).map T) :=
          (integral_map hT.aemeasurable hg_meas.aestronglyMeasurable).symm
  have hd_left : HasDerivAt (fun δ ↦ ∫ s, E.indicator (1 : S → ℝ) s ∂(P δ))
      (∫ s, E.indicator (1 : S → ℝ) s * u s ∂(P θ)) θ :=
    hP.hasDerivAt_integral_of_bdd ((measurable_const).indicator hE) ⟨1, fun s ↦ by
      by_cases hs : s ∈ E <;> simp [hs]⟩
  have hd_right : HasDerivAt (fun δ ↦ ∫ y, g y ∂((P δ).map T))
      (∫ y, g y * v y ∂((P θ).map T)) θ :=
    hQ.hasDerivAt_integral_of_bdd hg_meas hg_bdd
  have hderiv_eq : ∫ s, E.indicator (1 : S → ℝ) s * u s ∂(P θ) =
      ∫ y, g y * v y ∂((P θ).map T) :=
    (hd_left.congr_of_eventuallyEq hev_eq.symm).unique hd_right
  have hE_int : Integrable (E.indicator (1 : S → ℝ)) (P θ) :=
    (integrable_const (1 : ℝ)).indicator hE
  have hEvT_int : Integrable (E.indicator (1 : S → ℝ) * fun s ↦ v (T s)) (P θ) :=
    hvT_int.norm.mono' (((measurable_const.indicator hE).mul (hvT_sm.mono hm).measurable
      ).aestronglyMeasurable) (ae_of_all _ fun s ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        by_cases hs : s ∈ E <;> simp [hs])
  have hpull := condExp_mul_of_stronglyMeasurable_right hvT_sm hEvT_int hE_int
  have hleft_set : ∫ s in E, (u : S → ℝ) s ∂(P θ) =
      ∫ s, E.indicator (1 : S → ℝ) s * u s ∂(P θ) := by
    rw [← integral_indicator hE]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ E <;> simp [hs]
  have hright_set : ∫ s in E, v (T s) ∂(P θ) =
      ∫ y, g y * v y ∂((P θ).map T) := by
    calc ∫ s in E, v (T s) ∂(P θ)
        = ∫ s, (E.indicator (1 : S → ℝ) * fun s ↦ v (T s)) s ∂(P θ) := by
          rw [← integral_indicator hE]
          refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
          by_cases hs : s ∈ E <;> simp [Pi.mul_apply, hs]
      _ = ∫ s, (P θ)[E.indicator (1 : S → ℝ) * fun s ↦ v (T s) |
            MeasurableSpace.comap T m𝒴] s ∂(P θ) := (integral_condExp hm).symm
      _ = ∫ s, ((P θ)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T m𝒴] *
            fun s ↦ v (T s)) s ∂(P θ) := integral_congr_ae hpull
      _ = ∫ s, q' s * v (T s) ∂(P θ) := integral_congr_ae ((hq'_ae θ hθ).mono fun s hs ↦ by
          dsimp only [Pi.mul_apply]; rw [hs])
      _ = ∫ s, g (T s) * v (T s) ∂(P θ) := integral_congr_ae (ae_of_all _ fun s ↦ by
          dsimp only; rw [hgT_eq s])
      _ = ∫ y, g y * v y ∂((P θ).map T) :=
          (integral_map hT.aemeasurable
            (hg_meas.mul (Lp.stronglyMeasurable v).measurable).aestronglyMeasurable).symm
  rw [hleft_set, hright_set, hderiv_eq]

/-- Forward implication for Fisher information: sufficiency of $T$ implies
$I_T(\theta) = I_P(\theta)$. -/
theorem IsSufficientStatistic.fisherInfo_map_eq {S 𝒴 : Type*} [mS : MeasurableSpace S]
    [m𝒴 : MeasurableSpace 𝒴] {P : ℝ → Measure S} {Θ : Set ℝ} (hopen : IsOpen Θ)
    {T : S → 𝒴} (hsuff : IsSufficientStatistic P Θ T) {θ : ℝ} (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {v : Lp ℝ 2 ((P θ).map T)}
    (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v) :
    fisherInfo (fun t ↦ (P t).map T) θ = fisherInfo P θ :=
  (hP.fisherInfo_map_eq_iff hsuff.1 hQ).mpr (hsuff.score_ae_eq hopen hθ hP hQ)

private lemma riemannSum_tendsto_intervalIntegral {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) :
    Tendsto (fun N : ℕ ↦ ((b - a) / ((N : ℝ) + 1)) *
      ∑ k ∈ Finset.range (N + 1), f (a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1))))
      atTop (𝓝 (∫ u in a..b, f u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := ε / (|b - a| + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_uIcc.uniformContinuousOn_of_continuous hf) ε' hε'
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hδ (by positivity : 0 < |b - a| + 1))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let step : ℝ := (b - a) / ((N : ℝ) + 1)
  let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) * step
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt (N + 1) = b := by
    dsimp only [pt, step]
    push_cast
    field_simp [hN1_pos.ne']
    ring
  have hpt_mem : ∀ k ≤ N + 1, pt k ∈ Set.uIcc a b := fun k hk ↦ by
    have ht0 : (0 : ℝ) ≤ (k : ℝ) / ((N : ℝ) + 1) := by positivity
    have ht1 : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hN1_pos]; exact_mod_cast hk
    have hseg : pt k ∈ segment ℝ a b := by
      refine ⟨1 - (k : ℝ) / ((N : ℝ) + 1), (k : ℝ) / ((N : ℝ) + 1), by linarith, ht0,
        by ring, ?_⟩
      dsimp only [pt, step, smul_eq_mul]
      ring
    rwa [segment_eq_uIcc] at hseg
  have hint_sub : ∀ k ∈ Finset.range (N + 1),
      IntervalIntegrable f volume (pt k) (pt (k + 1)) := fun k hk ↦ by
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (hf.mono (Set.uIcc_subset_uIcc (hpt_mem k (by omega))
      (hpt_mem (k + 1) (by omega)))).intervalIntegrable
  have hsum_int : ∫ u in a..b, f u =
      ∑ k ∈ Finset.range (N + 1), ∫ u in pt k..pt (k + 1), f u := by
    rw [← hpt0, ← hptN]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      hint_sub k (Finset.mem_range.mpr hk)).symm
  have hstep_dist : |step| < δ := by
    have h1 : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN 1)
    dsimp only [step]
    rw [abs_div, abs_of_pos hN1_pos, div_eq_mul_one_div]
    calc |b - a| * (1 / ((N : ℝ) + 1))
        ≤ (|b - a| + 1) * (1 / ((N₀ : ℝ) + 1)) := by
          exact mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ < (|b - a| + 1) * (δ / (|b - a| + 1)) :=
          mul_lt_mul_of_pos_left hN₀ (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hterm_const : ∀ k : ℕ,
      step * f (pt k) = ∫ _ in pt k..pt (k + 1), f (pt k) := fun k ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : pt (k + 1) - pt k = step := by
      dsimp only [pt]; push_cast; ring
    rw [hdiff]
  have hsum_eq : step * ∑ k ∈ Finset.range (N + 1), f (pt k) - ∫ u in a..b, f u =
      ∑ k ∈ Finset.range (N + 1), ∫ u in pt k..pt (k + 1), (f (pt k) - f u) := by
    rw [Finset.mul_sum, hsum_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hterm_const k, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k hk)]
  rw [Real.dist_eq, hsum_eq]
  have hnorm_sum : ‖∑ k ∈ Finset.range (N + 1),
      ∫ u in pt k..pt (k + 1), (f (pt k) - f u)‖ ≤
      ∑ k ∈ Finset.range (N + 1), ε' * |step| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbd : ∀ u ∈ Set.uIoc (pt k) (pt (k + 1)), ‖f (pt k) - f u‖ ≤ ε' := fun u hu ↦ by
      have hu_ucc : u ∈ Set.uIcc (pt k) (pt (k + 1)) := Set.uIoc_subset_uIcc hu
      have hu_K : u ∈ Set.uIcc a b :=
        Set.uIcc_subset_uIcc (hpt_mem k (by omega)) (hpt_mem (k + 1) (by omega)) hu_ucc
      have hdist_u : dist (pt k) u < δ := by
        rw [dist_comm]
        have hd_le : dist u (pt k) ≤ dist (pt (k + 1)) (pt k) := by
          rcases Set.mem_uIcc.mp hu_ucc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1),
              abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
            linarith
          · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h2),
              abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
            linarith
        have hstep_eq : dist (pt (k + 1)) (pt k) = |step| := by
          rw [Real.dist_eq]; dsimp only [pt]; push_cast; congr 1; ring
        exact (hd_le.trans_eq hstep_eq).trans_lt hstep_dist
      exact (huc (pt k) (hpt_mem k (by omega)) u hu_K hdist_u).le
    have hdiff : |pt (k + 1) - pt k| = |step| := by
      dsimp only [pt]; push_cast; congr 1; ring
    simpa only [hdiff] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc |∑ k ∈ Finset.range (N + 1), ∫ u in pt k..pt (k + 1), (f (pt k) - f u)|
      = ‖∑ k ∈ Finset.range (N + 1), ∫ u in pt k..pt (k + 1), (f (pt k) - f u)‖ := rfl
    _ ≤ ∑ _ ∈ Finset.range (N + 1), ε' * |step| := hnorm_sum
    _ = ((N : ℝ) + 1) * (ε' * (|b - a| / ((N : ℝ) + 1))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        dsimp only [step]; rw [abs_div, abs_of_pos hN1_pos]
    _ = ε * (|b - a| / (|b - a| + 1)) := by
        dsimp only [ε']; field_simp [hN1_pos.ne']
    _ < ε := by
        have hfrac : |b - a| / (|b - a| + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        exact mul_lt_of_lt_one_right hε hfrac

/-- Converse implication of score sufficiency on convex open dominated regular families: if
$I_T(\theta) = I_P(\theta)$ for every $\theta \in \Theta$, then $T$ is a sufficient statistic
for $\{P_\theta : \theta \in \Theta\}$. -/
theorem fisherInfo_map_eq_implies_isSufficientStatistic {S 𝒴 : Type*} [mS : MeasurableSpace S]
    [m𝒴 : MeasurableSpace 𝒴] {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hdom : IsScoreDomFamily P μ Θ ℓ) (hconv : Convex ℝ Θ)
    {T : S → 𝒴} (hT : Measurable T)
    (hQ : ∀ θ ∈ Θ, ∃ v : Lp ℝ 2 ((P θ).map T), HasScoreAt (fun t ↦ (P t).map T) θ v)
    (hI : ∀ θ ∈ Θ, fisherInfo (fun t ↦ (P t).map T) θ = fisherInfo P θ) :
    IsSufficientStatistic P Θ T := by
  classical
  refine ⟨hT, fun E hE ↦ ?_⟩
  rcases Θ.eq_empty_or_nonempty with h_empty | ⟨θ₀, hθ₀⟩
  · refine ⟨0, stronglyMeasurable_zero, fun θ hθ ↦ ?_⟩
    rw [h_empty] at hθ; exact False.elim hθ
  have hsm := hdom.1
  have hopen := hsm.1
  have hP_eq := hsm.2.2.1
  have hprob := hsm.2.2.2.1
  have hpos := hsm.2.2.2.2.2.1
  have hcd := hsm.2.2.2.2.2.2
  let v : ℝ → 𝒴 → ℝ := fun q y ↦
    if hq : q ∈ Θ then
      ((Classical.choose (hQ q hq) : Lp ℝ 2 ((P q).map T)) : 𝒴 → ℝ) y
    else 0
  have hv_meas : ∀ q : ℝ, Measurable (v q) := fun q ↦ by
    dsimp only [v]
    split_ifs with hq
    · exact (Lp.stronglyMeasurable (Classical.choose (hQ q hq) : Lp ℝ 2 ((P q).map T))).measurable
    · exact measurable_zero
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset Θ
  have hae_D : ∀ q ∈ D, ∀ᵐ s ∂μ, higherScore ℓ 1 q s = v q (T s) := fun q hqD ↦ by
    have hq : q ∈ Θ := hD_sub hqD
    have : IsProbabilityMeasure (P q) := hprob q hq
    have hP_q := hasScoreAt_of_scoreDomAt hsm hq (hdom.2 q hq)
    have hQ_q := Classical.choose_spec (hQ q hq)
    have hsc_ae := (hP_q.fisherInfo_map_eq_iff hT hQ_q).mp (hI q hq)
    have hd_ae : (densityScoreLp hsm hq (hdom.2 q hq) : S → ℝ) =ᵐ[P q] higherScore ℓ 1 q := by
      rw [densityScoreLp_def]; exact (memLp_higherScore_one hsm hq (hdom.2 q hq)).coeFn_toLp
    have hv_eq : ∀ y, v q y =
        ((Classical.choose (hQ q hq) : Lp ℝ 2 ((P q).map T)) : 𝒴 → ℝ) y := fun y ↦ by
      dsimp only [v]; rw [dite_eq_left hq]
    have hPq_ae : ∀ᵐ s ∂(P q), higherScore ℓ 1 q s = v q (T s) := by
      filter_upwards [hsc_ae, hd_ae] with s hs1 hs2
      rw [← hs2, hs1, hv_eq]
    exact (ae_iff_of_smoothDensity hsm hq).mp hPq_ae
  have hae_all : ∀ᵐ s ∂μ, ∀ q ∈ D, higherScore ℓ 1 q s = v q (T s) :=
    (ae_ball_iff hD_cnt).mpr hae_D
  let q_approx : ℝ → ℕ → ℝ := fun u n ↦
    if hu : u ∈ Θ then
      Classical.choose (Metric.mem_closure_iff.mp (hD_dense hu) ((n : ℝ) + 1)⁻¹ (by positivity))
    else u
  have hq_mem : ∀ u (hu : u ∈ Θ) n, q_approx u n ∈ D := fun u hu n ↦ by
    dsimp only [q_approx]; rw [dite_eq_left hu]
    exact (Classical.choose_spec
      (Metric.mem_closure_iff.mp (hD_dense hu) ((n : ℝ) + 1)⁻¹ (by positivity))).1
  have hq_tendsto : ∀ u (hu : u ∈ Θ), Tendsto (q_approx u) atTop (𝓝 u) := fun u hu ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := (Classical.choose_spec
      (Metric.mem_closure_iff.mp (hD_dense hu) ((n : ℝ) + 1)⁻¹ (by positivity))).2
    dsimp only [q_approx]; rw [dite_eq_left hu, dist_comm]
    refine hdist.trans_le ?_
    have hle : ((1 : ℝ) / ((n : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    rw [one_div] at hle; exact hle.trans hN.le
  let w : ℝ → 𝒴 → ℝ := fun u y ↦
    (liminf (fun n ↦ (v (q_approx u n) y : EReal)) atTop).toReal
  have hw_meas : ∀ u : ℝ, Measurable (w u) := fun u ↦
    Measurable.ereal_toReal <| Measurable.liminf fun n ↦
      continuous_coe_real_ereal.measurable.comp (hv_meas (q_approx u n))
  have hhs_cont : ∀ s, ContinuousOn (fun u ↦ higherScore ℓ 1 u s) Θ := fun s ↦ by
    have hderiv_cont : ContinuousOn (fun u ↦ deriv (fun δ ↦ ℓ δ s) u) Θ := by
      simpa only [iteratedDeriv_one] using
        ((hcd s).continuousOn_deriv_of_isOpen hopen le_rfl).congr fun u hu ↦ rfl
    refine (hderiv_cont.div ((hcd s).continuousOn) fun u hu ↦ (hpos u hu s).ne').congr
      fun u _ ↦ ?_
    exact higherScore_one ℓ u s
  have hw_eq : ∀ s, (∀ q ∈ D, higherScore ℓ 1 q s = v q (T s)) →
      ∀ u ∈ Θ, w u (T s) = higherScore ℓ 1 u s := fun s hs u hu ↦ by
    have hlim_hs : Tendsto (fun n ↦ higherScore ℓ 1 (q_approx u n) s) atTop
        (𝓝 (higherScore ℓ 1 u s)) :=
      ((hhs_cont s).continuousAt (hopen.mem_nhds hu)).tendsto.comp (hq_tendsto u hu)
    have hlim_v : Tendsto (fun n ↦ (v (q_approx u n) (T s) : EReal)) atTop
        (𝓝 (higherScore ℓ 1 u s : EReal)) := by
      have hfun : (fun n ↦ (v (q_approx u n) (T s) : EReal)) =
          fun n ↦ (higherScore ℓ 1 (q_approx u n) s : EReal) := by
        ext n; rw [hs _ (hq_mem u hu n)]
      rw [hfun]
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp hlim_hs
    dsimp only [w]
    rw [hlim_v.liminf_eq, EReal.toReal_coe]
  let g_fam : ℝ → 𝒴 → ℝ := fun θ y ↦
    Real.exp ((liminf (fun N : ℕ ↦ ((((θ - θ₀) / ((N : ℝ) + 1)) *
      ∑ k ∈ Finset.range (N + 1),
        w (θ₀ + (k : ℝ) * ((θ - θ₀) / ((N : ℝ) + 1))) y : ℝ) : EReal)) atTop).toReal)
  have hg_meas : ∀ θ : ℝ, Measurable (g_fam θ) := fun θ ↦ by
    refine Real.continuous_exp.measurable.comp (Measurable.ereal_toReal <| Measurable.liminf fun N ↦
      continuous_coe_real_ereal.measurable.comp ?_)
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hw_meas _)
  have hg_ae_ratio : ∀ θ ∈ Θ, ∀ᵐ s ∂μ, g_fam θ (T s) = ℓ θ s / ℓ θ₀ s := fun θ hθ ↦ by
    refine hae_all.mono fun s hs ↦ ?_
    have hK_sub : Set.uIcc θ₀ θ ⊆ Θ := hconv.ordConnected.uIcc_subset hθ₀ hθ
    have hS_lim : Tendsto (fun N : ℕ ↦ ((θ - θ₀) / ((N : ℝ) + 1)) *
        ∑ k ∈ Finset.range (N + 1),
          w (θ₀ + (k : ℝ) * ((θ - θ₀) / ((N : ℝ) + 1))) (T s))
        atTop (𝓝 (∫ u in θ₀..θ, higherScore ℓ 1 u s)) := by
      have hfn : (fun N : ℕ ↦ ((θ - θ₀) / ((N : ℝ) + 1)) *
          ∑ k ∈ Finset.range (N + 1),
            w (θ₀ + (k : ℝ) * ((θ - θ₀) / ((N : ℝ) + 1))) (T s)) =
          fun N : ℕ ↦ ((θ - θ₀) / ((N : ℝ) + 1)) *
            ∑ k ∈ Finset.range (N + 1),
              higherScore ℓ 1 (θ₀ + (k : ℝ) * ((θ - θ₀) / ((N : ℝ) + 1))) s := by
        ext N
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ N + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans
          (Nat.le_succ N)
        have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have ht0 : (0 : ℝ) ≤ (k : ℝ) / ((N : ℝ) + 1) := by positivity
        have ht1 : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hN1_pos]; exact_mod_cast hk_le
        have hpt_uIcc : θ₀ + (k : ℝ) * ((θ - θ₀) / ((N : ℝ) + 1)) ∈ Set.uIcc θ₀ θ := by
          rw [← segment_eq_uIcc]
          exact ⟨1 - (k : ℝ) / ((N : ℝ) + 1), (k : ℝ) / ((N : ℝ) + 1), by linarith, ht0,
            by ring, by dsimp [smul_eq_mul]; ring⟩
        exact hw_eq s hs _ (hK_sub hpt_uIcc)
      rw [hfn]
      exact riemannSum_tendsto_intervalIntegral ((hhs_cont s).mono hK_sub)
    have hftc : ∫ u in θ₀..θ, higherScore ℓ 1 u s = Real.log (ℓ θ s / ℓ θ₀ s) := by
      have hderiv : ∀ u ∈ Set.uIcc θ₀ θ,
          HasDerivAt (fun t ↦ Real.log (ℓ t s)) (higherScore ℓ 1 u s) u := fun u hu ↦ by
        have huΘ := hK_sub hu
        have hdℓ : HasDerivAt (fun t ↦ ℓ t s) (deriv (fun t ↦ ℓ t s) u) u :=
          ((hcd s).contDiffAt (hopen.mem_nhds huΘ)).differentiableAt one_ne_zero |>.hasDerivAt
        rw [higherScore_one]
        exact hdℓ.log (hpos u huΘ s).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hhs_cont s).mono hK_sub).intervalIntegrable,
        Real.log_div (hpos θ hθ s).ne' (hpos θ₀ hθ₀ s).ne']
    have hlim_E : Tendsto (fun N : ℕ ↦ ((((θ - θ₀) / ((N : ℝ) + 1)) *
        ∑ k ∈ Finset.range (N + 1),
          w (θ₀ + (k : ℝ) * ((θ - θ₀) / ((N : ℝ) + 1))) (T s) : ℝ) : EReal))
        atTop (𝓝 (Real.log (ℓ θ s / ℓ θ₀ s) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp (hftc ▸ hS_lim)
    dsimp only [g_fam]
    rw [hlim_E.liminf_eq, EReal.toReal_coe, Real.exp_log (div_pos (hpos θ hθ s) (hpos θ₀ hθ₀ s))]
  have hP_fact : ∀ θ ∈ Θ,
      P θ = (P θ₀).withDensity (fun s ↦ ENNReal.ofReal (g_fam θ (T s))) := fun θ hθ ↦ by
    have hm1 : Measurable fun s ↦ ENNReal.ofReal (ℓ θ₀ s) :=
      ENNReal.measurable_ofReal.comp (hsm.2.2.2.2.1 θ₀ hθ₀)
    have hm2 : Measurable fun s ↦ ENNReal.ofReal (g_fam θ (T s)) :=
      ENNReal.measurable_ofReal.comp ((hg_meas θ).comp hT)
    rw [hP_eq θ hθ, hP_eq θ₀ hθ₀, ← withDensity_mul μ hm1 hm2]
    refine withDensity_congr_ae ((hg_ae_ratio θ hθ).mono fun s hs ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hpos θ₀ hθ₀ s).le, hs,
      mul_div_cancel₀ _ (hpos θ₀ hθ₀ s).ne']
  have : IsProbabilityMeasure (P θ₀) := hprob θ₀ hθ₀
  have hm : MeasurableSpace.comap T m𝒴 ≤ mS := hT.comap_le
  let q : S → ℝ := (P θ₀)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T m𝒴]
  have hq_sm : StronglyMeasurable[MeasurableSpace.comap T m𝒴] q := stronglyMeasurable_condExp
  refine ⟨q, hq_sm, fun θ hθ ↦ ?_⟩
  have hPθ : IsProbabilityMeasure (P θ) := hprob θ hθ
  have hE_int₀ : Integrable (E.indicator (1 : S → ℝ)) (P θ₀) :=
    (integrable_const (1 : ℝ)).indicator hE
  have hE_intθ : Integrable (E.indicator (1 : S → ℝ)) (P θ) :=
    (integrable_const (1 : ℝ)).indicator hE
  have hq_le1_0 : ∀ᵐ s ∂(P θ₀), ‖q s‖ ≤ 1 := by
    have hnonneg : (0 : S → ℝ) ≤ᵐ[P θ₀] q := condExp_nonneg
      (ae_of_all _ fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)
    have hle1 : q ≤ᵐ[P θ₀] (P θ₀)[fun _ : S ↦ (1 : ℝ) | MeasurableSpace.comap T m𝒴] :=
      condExp_mono hE_int₀ (integrable_const (1 : ℝ))
        (ae_of_all _ fun s ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) s)
    filter_upwards [hnonneg, hle1] with s hs0 hs1
    rw [condExp_const hm (1 : ℝ)] at hs1
    rw [Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1
  have hq_intθ : Integrable q (P θ) := (integrable_const (1 : ℝ)).mono'
    (hq_sm.mono hm).aestronglyMeasurable
    ((mutuallyAC_of_smoothDensity hsm hθ hθ₀).ae_le hq_le1_0)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hE_intθ (fun _ _ _ ↦ hq_intθ.integrableOn)
    (fun G hG _ ↦ ?_) hq_sm.aestronglyMeasurable
  have hg_int₀ : Integrable (fun s ↦ g_fam θ (T s)) (P θ₀) := by
    have hlt : ∫⁻ s, ENNReal.ofReal (g_fam θ (T s)) ∂(P θ₀) = 1 := by
      have hu : (P θ) Set.univ = 1 := measure_univ
      rwa [hP_fact θ hθ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    refine ⟨((hg_meas θ).comp hT).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦ (Real.exp_pos _).le), hlt]
    exact ENNReal.one_lt_top
  let w_ind : S → ℝ := G.indicator (fun s ↦ g_fam θ (T s))
  have hw_ind_sm : StronglyMeasurable[MeasurableSpace.comap T m𝒴] w_ind :=
    ((hg_meas θ).comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable.indicator hG
  have hw_ind_int₀ : Integrable w_ind (P θ₀) := hg_int₀.indicator (hm G hG)
  have hw_ind_nn : ∀ s, 0 ≤ w_ind s := fun s ↦
    Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) s
  have hwE_int₀ : Integrable (w_ind * E.indicator (1 : S → ℝ)) (P θ₀) :=
    hw_ind_int₀.mono' ((hw_ind_sm.mono hm).aestronglyMeasurable.mul hE_int₀.aestronglyMeasurable)
      (ae_of_all _ fun s ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_ind_nn s)]
        exact mul_le_of_le_one_right (hw_ind_nn s) (by by_cases hs : s ∈ E <;> simp [hs]))
  have hpull := condExp_mul_of_stronglyMeasurable_left hw_ind_sm hwE_int₀ hE_int₀
  have hto_θ : ∀ f : S → ℝ, ∫ s in G, f s ∂(P θ) = ∫ s, (w_ind * f) s ∂(P θ₀) := fun f ↦ by
    have hm_ofR : Measurable fun s ↦ ENNReal.ofReal (g_fam θ (T s)) :=
      ENNReal.measurable_ofReal.comp ((hg_meas θ).comp hT)
    rw [hP_fact θ hθ, ← integral_indicator (hm G hG),
      integral_withDensity_eq_integral_toReal_smul hm_ofR
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [w_ind, Pi.mul_apply]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    by_cases hs : s ∈ G
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero, zero_mul]
  rw [hto_θ q, hto_θ (E.indicator (1 : S → ℝ)), ← integral_congr_ae hpull, integral_condExp hm]

/-- On any convex open dominated regular family whose marginal laws of $T$ admit parametric scores,
$I_T(\theta) = I_P(\theta)$ for all $\theta \in \Theta$ if and only if $T$ is sufficient. -/
theorem fisherInfo_map_eq_iff_isSufficientStatistic {S 𝒴 : Type*} [MeasurableSpace S]
    [MeasurableSpace 𝒴] {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hdom : IsScoreDomFamily P μ Θ ℓ) (hconv : Convex ℝ Θ)
    {T : S → 𝒴} (hT : Measurable T)
    (hQ : ∀ θ ∈ Θ, ∃ v : Lp ℝ 2 ((P θ).map T), HasScoreAt (fun t ↦ (P t).map T) θ v) :
    (∀ θ ∈ Θ, fisherInfo (fun t ↦ (P t).map T) θ = fisherInfo P θ) ↔
      IsSufficientStatistic P Θ T := by
  refine ⟨fun hI ↦ fisherInfo_map_eq_implies_isSufficientStatistic hdom hconv hT hQ hI,
    fun hsuff θ hθ ↦ ?_⟩
  have hP := hasScoreAt_of_scoreDomAt hdom.1 hθ (hdom.2 θ hθ)
  obtain ⟨v, hQv⟩ := hQ θ hθ
  exact hsuff.fisherInfo_map_eq hdom.1.1 hθ hP hQv

/-- Real-valued Fisher information characterization of sufficiency on convex open dominated regular
families. -/
theorem toReal_fisherInfo_map_eq_iff_isSufficientStatistic {S 𝒴 : Type*} [MeasurableSpace S]
    [MeasurableSpace 𝒴] {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hdom : IsScoreDomFamily P μ Θ ℓ) (hconv : Convex ℝ Θ)
    {T : S → 𝒴} (hT : Measurable T)
    (hQ : ∀ θ ∈ Θ, ∃ v : Lp ℝ 2 ((P θ).map T), HasScoreAt (fun t ↦ (P t).map T) θ v) :
    (∀ θ ∈ Θ, (fisherInfo (fun t ↦ (P t).map T) θ).toReal = (fisherInfo P θ).toReal) ↔
      IsSufficientStatistic P Θ T := by
  rw [← fisherInfo_map_eq_iff_isSufficientStatistic hdom hconv hT hQ]
  refine forall₂_congr fun θ hθ ↦ ?_
  obtain ⟨v, hQv⟩ := hQ θ hθ
  have hP := hasScoreAt_of_scoreDomAt hdom.1 hθ (hdom.2 θ hθ)
  exact ENNReal.toReal_eq_toReal_iff' hQv.fisherInfo_ne_top hP.fisherInfo_ne_top

/-- Characterization of sufficiency via equality of the marginal score generalized estimator with
the full-data score: on a convex open dominated regular family, $I_T(\theta) = I_P(\theta)$ for
all $\theta \in \Theta$ if and only if $T$ is sufficient, and equivalently if and only if
$\tau_T(\cdot, \theta) = \gamma_\theta^{(1)}$ $P_\theta$-almost everywhere at every
$\theta \in \Theta$. -/
theorem fisherInfo_map_eq_iff_isSufficientStatistic_and_score {S 𝒴 : Type*} [MeasurableSpace S]
    [MeasurableSpace 𝒴] {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hdom : IsScoreDomFamily P μ Θ ℓ) (hconv : Convex ℝ Θ)
    {T : S → 𝒴} (hT : Measurable T) {u_T : ℝ → 𝒴 → ℝ}
    (hQ : ∀ θ ∈ Θ, ∃ v : Lp ℝ 2 ((P θ).map T),
      HasScoreAt (fun t ↦ (P t).map T) θ v ∧ (u_T θ : 𝒴 → ℝ) =ᵐ[(P θ).map T] v) :
    ((∀ θ ∈ Θ, fisherInfo (fun t ↦ (P t).map T) θ = fisherInfo P θ) ↔
        IsSufficientStatistic P Θ T) ∧
      (IsSufficientStatistic P Θ T ↔
        ∀ θ ∈ Θ, (fun s ↦ marginalScoreGenEstimator T u_T s θ) =ᵐ[P θ] higherScore ℓ 1 θ) ∧
      ((∀ θ ∈ Θ, fisherInfo (fun t ↦ (P t).map T) θ = fisherInfo P θ) ↔
        ∀ θ ∈ Θ, (fun s ↦ marginalScoreGenEstimator T u_T s θ) =ᵐ[P θ] higherScore ℓ 1 θ) := by
  have hQ_ex : ∀ θ ∈ Θ, ∃ v : Lp ℝ 2 ((P θ).map T), HasScoreAt (fun t ↦ (P t).map T) θ v :=
    fun θ hθ ↦ let ⟨v, hv, _⟩ := hQ θ hθ; ⟨v, hv⟩
  have h12 := fisherInfo_map_eq_iff_isSufficientStatistic hdom hconv hT hQ_ex
  have h13 : (∀ θ ∈ Θ, fisherInfo (fun t ↦ (P t).map T) θ = fisherInfo P θ) ↔
      ∀ θ ∈ Θ, (fun s ↦ marginalScoreGenEstimator T u_T s θ) =ᵐ[P θ] higherScore ℓ 1 θ := by
    refine forall₂_congr fun θ hθ ↦ ?_
    obtain ⟨v, hQv, huv⟩ := hQ θ hθ
    have : IsProbabilityMeasure (P θ) := hdom.1.2.2.2.1 θ hθ
    have hP := hasScoreAt_of_scoreDomAt hdom.1 hθ (hdom.2 θ hθ)
    have hd_ae : (densityScoreLp hdom.1 hθ (hdom.2 θ hθ) : S → ℝ) =ᵐ[P θ] higherScore ℓ 1 θ := by
      rw [densityScoreLp_def]; exact (memLp_higherScore_one hdom.1 hθ (hdom.2 θ hθ)).coeFn_toLp
    have huv_s : (fun s ↦ marginalScoreGenEstimator T u_T s θ) =ᵐ[P θ] fun s ↦ v (T s) := by
      simp only [marginalScoreGenEstimator_apply]
      exact ae_of_ae_map hT.aemeasurable huv
    rw [hP.fisherInfo_map_eq_iff hT hQv]
    exact ⟨fun heq ↦ huv_s.trans (heq.symm.trans hd_ae),
      fun heq ↦ hd_ae.trans (heq.symm.trans huv_s)⟩
  exact ⟨h12, h12.symm.trans h13, h13⟩

/-- Efficiency of the marginal score generalized estimator $v \circ T$: the retained Fisher
information fraction $I_T(\theta) / I(\theta)$ equals $\mathrm{Corr}_{P_\theta}^2(v \circ T, u)$. -/
theorem fisherInfo_map_div_eq_sq_corr {S 𝒴 : Type*} [MeasurableSpace S] [MeasurableSpace 𝒴]
    {P : ℝ → Measure S} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u)
    {T : S → 𝒴} (hT : Measurable T) {v : Lp ℝ 2 ((P θ).map T)}
    (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v)
    (hv_pos : 0 < (fisherInfo (fun t ↦ (P t).map T) θ).toReal)
    (hu_pos : 0 < (fisherInfo P θ).toReal) :
    (fisherInfo (fun t ↦ (P t).map T) θ).toReal / (fisherInfo P θ).toReal =
      (cov[fun s ↦ v (T s), u; P θ] /
        (√(variance (fun s ↦ v (T s)) (P θ)) * √(variance u (P θ)))) ^ 2 := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have : IsProbabilityMeasure ((P θ).map T) := hQ.isProbabilityMeasure
  have hvT_lp : MemLp (fun s ↦ v (T s)) 2 (P θ) := (Lp.memLp v).comp_measurePreserving ⟨hT, rfl⟩
  have hvT_mean : ∫ s, v (T s) ∂(P θ) = 0 := by
    rw [← integral_map hT.aemeasurable ((Lp.memLp v).integrable one_le_two).aestronglyMeasurable]
    exact hQ.integral_eq_zero
  have hvar_vT : variance (fun s ↦ v (T s)) (P θ) =
      (fisherInfo (fun t ↦ (P t).map T) θ).toReal := by
    rw [variance_eq_sub hvT_lp, hvT_mean, zero_pow two_ne_zero, sub_zero,
      hQ.toReal_fisherInfo_eq_integral_sq]
    exact (integral_map hT.aemeasurable (Lp.memLp v).integrable_sq.aestronglyMeasurable).symm
  have hcov : cov[fun s ↦ v (T s), u; P θ] = (fisherInfo (fun t ↦ (P t).map T) θ).toReal := by
    rw [covariance_eq_sub hvT_lp (Lp.memLp u), hP.integral_eq_zero, mul_zero, sub_zero]
    change ∫ s, v (T s) * u s ∂(P θ) = (fisherInfo (fun t ↦ (P t).map T) θ).toReal
    rw [← hP.integral_mul_score_map hT hQ v, hQ.toReal_fisherInfo_eq_integral_sq]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (sq (v y)).symm)
  rw [hcov, hvar_vT, ← hP.toReal_fisherInfo_eq_variance, div_pow, mul_pow,
    Real.sq_sqrt hv_pos.le, Real.sq_sqrt hu_pos.le]
  field_simp [hv_pos.ne', hu_pos.ne']

/-- Parametric $L^2(P_\theta)$ score $s \mapsto B'(\theta)(T(s) - \mathbb{E}_{P_\theta}[T])$ of a
one-parameter exponential family at $\theta \in \Theta$. -/
noncomputable def expFamilyScoreLp {S : Type*} [MeasurableSpace S]
    {Θ : Set ℝ} {P : ℝ → Measure S} {μ : Measure S} {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ}
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ) : Lp ℝ 2 (P θ) :=
  have : IsProbabilityMeasure (P θ) := (isOneParamExpFamily_iff.mp hF).2.2.2.2.2.2.1 θ hθ
  have hT2 : MemLp T 2 (P θ) := (hF.memLp_two_pow hθ 1).ae_eq (ae_of_all _ fun s ↦ pow_one (T s))
  ((hT2.sub (memLp_const (∫ x, T x ∂(P θ)))).const_mul (deriv B θ)).toLp
    (fun s ↦ deriv B θ * (T s - ∫ x, T x ∂(P θ)))

/-- Almost-everywhere evaluation of `expFamilyScoreLp`. -/
theorem expFamilyScoreLp_ae_eq {S : Type*} [MeasurableSpace S]
    {Θ : Set ℝ} {P : ℝ → Measure S} {μ : Measure S} {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ}
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ) :
    (expFamilyScoreLp hF hθ : S → ℝ) =ᵐ[P θ] fun s ↦ deriv B θ * (T s - ∫ x, T x ∂(P θ)) :=
  have : IsProbabilityMeasure (P θ) := (isOneParamExpFamily_iff.mp hF).2.2.2.2.2.2.1 θ hθ
  MemLp.coeFn_toLp ((((hF.memLp_two_pow hθ 1).ae_eq (ae_of_all _ fun s ↦ pow_one (T s))).sub
    (memLp_const (∫ x, T x ∂(P θ)))).const_mul (deriv B θ))

section ExpFamilyScore
variable {S : Type*} [MeasurableSpace S] {Θ : Set ℝ} {P : ℝ → Measure S} {μ : Measure S}
  {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ}

/-- In a one-parameter exponential family on a neighborhood of $\theta \in \Theta$ where $B$ is
differentiable at $\theta$, $A$ has derivative $-B'(\theta)\,\mathbb{E}_{P_\theta}[T]$ at $\theta$
and $P$ admits parametric score `expFamilyScoreLp hF hθ` ($= A'(\theta) + B'(\theta) T$ a.e.). -/
theorem IsOneParamExpFamily.hasScoreAt
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ)
    (hΘ_nhds : Θ ∈ 𝓝 θ) (hB : DifferentiableAt ℝ B θ) :
    HasScoreAt P θ (expFamilyScoreLp hF hθ) ∧
      HasDerivAt A (-deriv B θ * ∫ x, T x ∂(P θ)) θ ∧
      ((expFamilyScoreLp hF hθ : S → ℝ) =ᵐ[P θ] fun s ↦ deriv A θ + deriv B θ * T s) := by
  have hPθ : IsProbabilityMeasure (P θ) := (isOneParamExpFamily_iff.mp hF).2.2.2.2.2.2.1 θ hθ
  have h0 := hF.zero_mem_interior_integrableExpSet hθ
  let φ : ℝ → ℝ := fun u ↦ B u - B θ
  have hφ_deriv : HasDerivAt φ (deriv B θ) θ := hB.hasDerivAt.sub_const (B θ)
  have hφ0 : φ θ = 0 := sub_self (B θ)
  have hφ_int : φ θ ∈ interior (integrableExpSet T (P θ)) := hφ0.symm ▸ h0
  let Q : ℝ → Measure S := fun ξ ↦ (P θ).tilted (ξ * T ·)
  have hQ_score : HasScoreAt (fun u ↦ Q (φ u)) θ (deriv B θ • tiltedScore T (P θ) hφ_int) :=
    (hasScoreAt_tilted_mul hφ_int).comp_hasDerivAt hφ_deriv
  have hQP_ev : (fun u ↦ Q (φ u)) =ᶠ[𝓝 θ] P := by
    filter_upwards [hΘ_nhds] with u hu; exact (hF.eq_tilted_mul hθ hu).symm
  have hQθ : Q (φ θ) = P θ := hQP_ev.self_of_nhds
  have hcgf_deriv : HasDerivAt (cgf T (P θ)) (∫ x, T x ∂(P θ)) 0 := by
    have hd := (analyticAt_cgf h0).differentiableAt.hasDerivAt
    have hi := ProbabilityTheory.integral_tilted_mul_self h0
    have htz : ((P θ).tilted fun x ↦ (0 : ℝ) * T x) = P θ := by
      rw [show (fun x : S ↦ (0 : ℝ) * T x) = 0 by ext; simp, tilted_zero]
    rw [htz] at hi; rwa [hi.symm] at hd
  have hA_ev : (fun u ↦ A θ - cgf T (P θ) (φ u)) =ᶠ[𝓝 θ] A := by
    filter_upwards [hΘ_nhds] with u hu
    have hcgf_u : cgf T (P θ) (φ u) = A θ - A u := by
      rw [cgf, mgf, (hF.integrable_and_integral_exp_sub hθ hu).2, Real.log_exp]
    linarith
  have hA_deriv : HasDerivAt A (-deriv B θ * ∫ x, T x ∂(P θ)) θ :=
    (((hasDerivAt_const θ (A θ)).sub ((hφ0.symm ▸ hcgf_deriv).comp θ hφ_deriv)
      ).congr_of_eventuallyEq hA_ev.symm).congr_deriv (by ring)
  have hscore_ae : ((deriv B θ • tiltedScore T (P θ) hφ_int : Lp ℝ 2 (Q (φ θ))) : S → ℝ)
      =ᵐ[Q (φ θ)] expFamilyScoreLp hF hθ := by
    have hd0 : deriv (cgf T (P θ)) (φ θ) = ∫ x, T x ∂(P θ) := hφ0 ▸ hcgf_deriv.deriv
    have haeP : (expFamilyScoreLp hF hθ : S → ℝ) =ᵐ[Q (φ θ)]
        fun s ↦ deriv B θ * (T s - ∫ x, T x ∂(P θ)) := by
      rw [hQθ]; exact expFamilyScoreLp_ae_eq hF hθ
    filter_upwards [Lp.coeFn_smul (deriv B θ) (tiltedScore T (P θ) hφ_int),
      tiltedScore_ae_eq hφ_int, haeP] with s hsm ht hs
    rw [hsm, Pi.smul_apply, ht, hd0, hs, smul_eq_mul]
  refine ⟨hQ_score.congr_nhds hQP_ev hscore_ae, hA_deriv, ?_⟩
  filter_upwards [expFamilyScoreLp_ae_eq hF hθ] with s hs; rw [hs, hA_deriv.deriv]; ring

/-- Mean formula $\mathbb{E}_{P_\theta}[T] = -A'(\theta) / B'(\theta)$ when $B'(\theta) \neq 0$. -/
theorem IsOneParamExpFamily.integral_eq_neg_deriv_div
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ)
    (hΘ_nhds : Θ ∈ 𝓝 θ) (hB : DifferentiableAt ℝ B θ) (hB' : deriv B θ ≠ 0) :
    ∫ x, T x ∂(P θ) = -deriv A θ / deriv B θ := by
  have hd := (hF.hasScoreAt hθ hΘ_nhds hB).2.1.deriv
  field_simp [hB']; linarith

/-- Fisher information formula $I(\theta) = B'(\theta)^2\,\mathrm{Var}_{P_\theta}(T)$ and uniform
$\Lambda$-optimality / Cramér–Rao attainment of $T$ in a one-parameter exponential family. -/
theorem IsOneParamExpFamily.fisherInfo_and_attainment
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ)
    (hΘ_nhds : Θ ∈ 𝓝 θ) (hB : DifferentiableAt ℝ B θ) (hB' : deriv B θ ≠ 0)
    (hvar : 0 < variance T (P θ)) :
    (fisherInfo P θ).toReal = (deriv B θ) ^ 2 * variance T (P θ) ∧
      pointEstimatorLambda P T θ = (fisherInfo P θ).toReal ∧
      pointEstimatorLambdaEff P T θ = 1 ∧
      variance T (P θ) =
        (deriv (fun u ↦ ∫ s, T s ∂(P u)) θ) ^ 2 / (fisherInfo P θ).toReal := by
  obtain ⟨-, -, hT_meas, -, -, -, hprob_F, -⟩ := isOneParamExpFamily_iff.mp hF
  have hPθ : IsProbabilityMeasure (P θ) := hprob_F θ hθ
  obtain ⟨hP_score, -, -⟩ := hF.hasScoreAt hθ hΘ_nhds hB
  have hI_eq : (fisherInfo P θ).toReal = (deriv B θ) ^ 2 * variance T (P θ) := by
    rw [hP_score.toReal_fisherInfo_eq_variance, variance_congr (expFamilyScoreLp_ae_eq hF hθ),
      variance_const_mul, variance_sub_const hT_meas.aestronglyMeasurable]
  have hI_pos : 0 < (fisherInfo P θ).toReal :=
    hI_eq ▸ mul_pos (sq_pos_of_ne_zero hB') hvar
  let φ : ℝ → ℝ := fun u ↦ B u - B θ
  have hφ0 : φ θ = 0 := sub_self (B θ)
  have h0 := hF.zero_mem_interior_integrableExpSet hθ
  have hmean_ev : (fun u ↦ ∫ s, T s ∂(P u)) =ᶠ[𝓝 θ] fun u ↦ deriv (cgf T (P θ)) (φ u) := by
    filter_upwards [hΘ_nhds, ((hB.hasDerivAt.sub_const (B θ)).continuousAt).eventually
      (hφ0.symm ▸ isOpen_interior.mem_nhds h0)] with u hu hφu
    rw [hF.eq_tilted_mul hθ hu, ProbabilityTheory.integral_tilted_mul_self hφu]
  have hd_cgf2 : HasDerivAt (deriv (cgf T (P θ))) (variance T (P θ)) 0 := by
    have hi := ProbabilityTheory.iteratedDeriv_two_cgf_eq_integral h0
    have hm := ProbabilityTheory.integral_tilted_mul_self h0
    have htz : ((P θ).tilted fun x ↦ (0 : ℝ) * T x) = P θ := by
      rw [show (fun x : S ↦ (0 : ℝ) * T x) = 0 by ext; simp, tilted_zero]
    rw [htz] at hm
    simp only [zero_mul, Real.exp_zero, mul_one, mgf_zero, div_one] at hi
    rw [← hm, ← variance_eq_integral hT_meas.aemeasurable, iteratedDeriv_succ,
      iteratedDeriv_one] at hi
    exact hi ▸ (analyticAt_cgf h0).deriv.differentiableAt.hasDerivAt
  have hd_mean : deriv (fun u ↦ ∫ s, T s ∂(P u)) θ = deriv B θ * variance T (P θ) := by
    rw [hmean_ev.deriv_eq]
    have hcomp := (hφ0.symm ▸ hd_cgf2).comp θ (hB.hasDerivAt.sub_const (B θ))
    change deriv ((deriv (cgf T (P θ))) ∘ φ) θ = deriv B θ * variance T (P θ)
    rw [hcomp.deriv, mul_comm]
  have hlam : pointEstimatorLambda P T θ = (fisherInfo P θ).toReal := by
    rw [pointEstimatorLambda_def, hd_mean, hI_eq, mul_pow]; field_simp [hvar.ne']
  exact ⟨hI_eq, hlam, by rw [pointEstimatorLambdaEff_def, hlam, div_self hI_pos.ne'],
    by rw [hd_mean, hI_eq, mul_pow]; field_simp [hB']⟩

end ExpFamilyScore

/-- First-order score subspace $\mathrm{Span}\{1, u\} \subseteq L^2(\mu)$. -/
noncomputable def scoreFirstSpan {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ {Lp.const 2 μ (1 : ℝ), u}

/-- Definitional unfolding of `scoreFirstSpan`. -/
lemma scoreFirstSpan_def {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) :
    scoreFirstSpan μ u = Submodule.span ℝ {Lp.const 2 μ (1 : ℝ), u} := by rfl

/-- Orthogonal projection instance on `scoreFirstSpan`. -/
instance hasOrthogonalProjection_scoreFirstSpan {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) : (scoreFirstSpan μ u).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (scoreFirstSpan μ u) := by
    rw [scoreFirstSpan_def]; exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  infer_instance

/-- Efron's statistical curvature $\kappa_\theta$: the $L^2(P_\theta)$-norm of the component of
$L_\theta'' + I(\theta)$ orthogonal to $\mathrm{Span}\{1, u\}$, normalized by $I(\theta)$. -/
noncomputable def statisticalCurvature {S : Type*} [MeasurableSpace S]
    (P : ℝ → Measure S) (θ : ℝ) [IsFiniteMeasure (P θ)] (u L2deriv : Lp ℝ 2 (P θ)) : ℝ :=
  ‖(L2deriv + (fisherInfo P θ).toReal • Lp.const 2 (P θ) (1 : ℝ)) -
    (scoreFirstSpan (P θ) u).starProjection
      (L2deriv + (fisherInfo P θ).toReal • Lp.const 2 (P θ) (1 : ℝ))‖ /
    (fisherInfo P θ).toReal

/-- Definitional unfolding of `statisticalCurvature`. -/
lemma statisticalCurvature_def {S : Type*} [MeasurableSpace S]
    (P : ℝ → Measure S) (θ : ℝ) [IsFiniteMeasure (P θ)] (u L2deriv : Lp ℝ 2 (P θ)) :
    statisticalCurvature P θ u L2deriv =
      ‖(L2deriv + (fisherInfo P θ).toReal • Lp.const 2 (P θ) (1 : ℝ)) -
        (scoreFirstSpan (P θ) u).starProjection
          (L2deriv + (fisherInfo P θ).toReal • Lp.const 2 (P θ) (1 : ℝ))‖ /
        (fisherInfo P θ).toReal := by rfl

/-- Efron's statistical curvature vanishes whenever $L_\theta'' \in \mathrm{Span}\{1, u\}$. -/
theorem statisticalCurvature_eq_zero_of_mem_scoreFirstSpan {S : Type*} [MeasurableSpace S]
    (P : ℝ → Measure S) (θ : ℝ) [IsFiniteMeasure (P θ)]
    {u L2deriv : Lp ℝ 2 (P θ)} (hmem : L2deriv ∈ scoreFirstSpan (P θ) u) :
    statisticalCurvature P θ u L2deriv = 0 := by
  have hsum : L2deriv + (fisherInfo P θ).toReal • Lp.const 2 (P θ) (1 : ℝ) ∈
      scoreFirstSpan (P θ) u :=
    Submodule.add_mem _ hmem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  rw [statisticalCurvature_def, Submodule.starProjection_eq_self_iff.mpr hsum, sub_self,
    norm_zero, zero_div]

/-- Variance-covariance formula for Efron's statistical curvature:
$\kappa_\theta = \sqrt{\mathrm{Var}_{P_\theta}(L_\theta'') -
\mathrm{Cov}_{P_\theta}(L_\theta'', u)^2 / I(\theta)} / I(\theta)$. -/
theorem statisticalCurvature_eq_sqrt_div {S : Type*} [MeasurableSpace S]
    {P : ℝ → Measure S} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u)
    (L2deriv : Lp ℝ 2 (P θ)) [IsFiniteMeasure (P θ)] (hI : 0 < (fisherInfo P θ).toReal) :
    statisticalCurvature P θ u L2deriv =
      √(variance L2deriv (P θ) - cov[L2deriv, u; P θ] ^ 2 / (fisherInfo P θ).toReal) /
        (fisherInfo P θ).toReal := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hu_ne : ‖u‖ ≠ 0 := fun h0 ↦ by
    rw [hP.toReal_fisherInfo, h0, sq, mul_zero] at hI; exact lt_irrefl 0 hI
  let oneLp : Lp ℝ 2 (P θ) := Lp.const 2 (P θ) (1 : ℝ)
  let m : ℝ := ∫ s, L2deriv s ∂(P θ)
  let c : ℝ := ∫ s, (L2deriv s - m) * u s ∂(P θ)
  let a : ℝ := c / ‖u‖ ^ 2
  let v : Lp ℝ 2 (P θ) := (m + (fisherInfo P θ).toReal) • oneLp + a • u
  have hv_mem : v ∈ scoreFirstSpan (P θ) u := Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  let w : Lp ℝ 2 (P θ) := L2deriv + (fisherInfo P θ).toReal • oneLp
  have hw_sub_ae : ((w - v : Lp ℝ 2 (P θ)) : S → ℝ) =ᵐ[P θ] fun s ↦ L2deriv s - m - a * u s := by
    filter_upwards [Lp.coeFn_sub w v, Lp.coeFn_add L2deriv ((fisherInfo P θ).toReal • oneLp),
      Lp.coeFn_smul (fisherInfo P θ).toReal oneLp,
      Lp.coeFn_add ((m + (fisherInfo P θ).toReal) • oneLp) (a • u),
      Lp.coeFn_smul (m + (fisherInfo P θ).toReal) oneLp,
      Lp.coeFn_smul a u, Lp.coeFn_const 2 (P θ) (1 : ℝ)] with s h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Pi.add_apply, h5,
      Pi.smul_apply, h6, Pi.smul_apply, h7]
    simp only [Function.const_apply, smul_eq_mul, mul_one]; ring
  have hproj_eq : (scoreFirstSpan (P θ) u).starProjection w = v := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv_mem fun z hz ↦ ?_
    refine Submodule.span_induction (p := fun z _ ↦ ⟪w - v, z⟫_ℝ = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hz
    intro z hzm
    rcases Set.mem_insert_iff.mp hzm with h1 | h2
    · rw [h1, L2.inner_def]
      have hint_eq : ∫ s, ⟪(w - v) s, oneLp s⟫_ℝ ∂(P θ) =
          ∫ s, (L2deriv s - m - a * u s) ∂(P θ) := by
        refine integral_congr_ae ?_
        filter_upwards [hw_sub_ae, Lp.coeFn_const 2 (P θ) (1 : ℝ)] with s hs hc1
        rw [RCLike.inner_apply, conj_trivial, hs, hc1, Function.const_apply, one_mul]
      have hL1 : Integrable (L2deriv : S → ℝ) (P θ) := (Lp.memLp L2deriv).integrable one_le_two
      have hu1 : Integrable (u : S → ℝ) (P θ) := (Lp.memLp u).integrable one_le_two
      rw [hint_eq, integral_sub (f := fun s ↦ L2deriv s - m) (g := fun s ↦ a * u s)
          (hL1.sub (integrable_const m)) (hu1.const_mul a),
        integral_sub (f := fun s ↦ L2deriv s) (g := fun _ ↦ m) hL1 (integrable_const m),
        integral_const, probReal_univ, one_smul, sub_self, zero_sub, integral_const_mul,
        hP.integral_eq_zero, mul_zero, neg_zero]
    · rw [Set.mem_singleton_iff.mp h2, L2.inner_def]
      have hint_eq : ∫ s, ⟪(w - v) s, u s⟫_ℝ ∂(P θ) =
          ∫ s, ((L2deriv s - m) * u s - a * u s ^ 2) ∂(P θ) := by
        refine integral_congr_ae (hw_sub_ae.mono fun s hs ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, hs]; ring
      rw [hint_eq, integral_sub (f := fun s ↦ (L2deriv s - m) * u s) (g := fun s ↦ a * u s ^ 2)
        (((Lp.memLp L2deriv).sub (memLp_const m)).integrable_mul (Lp.memLp u))
        ((Lp.memLp u).integrable_sq.const_mul a), integral_const_mul,
        show ∫ s, u s ^ 2 ∂(P θ) = ‖u‖ ^ 2 by
          simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq u]
      dsimp only [a, c]; rw [div_mul_cancel₀ _ (sq_pos_of_ne_zero hu_ne).ne', sub_self]
  have hc_cov : c = cov[L2deriv, u; P θ] := by
    rw [covariance_eq_sub (Lp.memLp L2deriv) (Lp.memLp u), hP.integral_eq_zero, mul_zero, sub_zero]
    dsimp only [c, m]
    change ∫ s, (L2deriv s - ∫ y, L2deriv y ∂(P θ)) * u s ∂(P θ) = ∫ s, L2deriv s * u s ∂(P θ)
    rw [show (fun s ↦ (L2deriv s - ∫ y, L2deriv y ∂(P θ)) * u s) =
        fun s ↦ L2deriv s * u s - (∫ y, L2deriv y ∂(P θ)) * u s by ext s; ring,
      integral_sub (f := fun s ↦ L2deriv s * u s) (g := fun s ↦ (∫ y, L2deriv y ∂(P θ)) * u s)
        ((Lp.memLp L2deriv).integrable_mul (Lp.memLp u))
        (((Lp.memLp u).integrable one_le_two).const_mul _),
      integral_const_mul, hP.integral_eq_zero, mul_zero, sub_zero]
  have hnorm_sq : ‖w - v‖ ^ 2 =
      variance L2deriv (P θ) - cov[L2deriv, u; P θ] ^ 2 / (fisherInfo P θ).toReal := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (w - v), show ∫ s, ‖(w - v) s‖ ^ 2 ∂(P θ) =
        ∫ s, (L2deriv s - m - a * u s) ^ 2 ∂(P θ) from integral_congr_ae
        (hw_sub_ae.mono fun s hs ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs, hs]),
      ← hP.variance_sub_div_norm_sq_eq_integral_sq (Lp.memLp L2deriv) hu_ne, ← hc_cov,
      hP.toReal_fisherInfo]
  rw [statisticalCurvature_def, hproj_eq, ← Real.sqrt_sq (norm_nonneg (w - v)), hnorm_sq]

/-- Coordinate sum $\omega \mapsto \sum_{i : \mathrm{Fin}\,n} f(\omega_i)$ in
$L^2(P^{\otimes n})$. -/
noncomputable def piCoordSumLp {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] (n : ℕ) (f : Lp ℝ 2 P) :
    Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ P) :=
  ((memLp_finsetSum' Finset.univ fun i _ ↦ (Lp.memLp f).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n ↦ P) i)).ae_eq
    (ae_of_all _ fun ω ↦ by simp only [Finset.sum_apply, Function.comp_apply])).toLp
    (fun ω ↦ ∑ i : Fin n, f (ω i))

/-- Almost-everywhere evaluation of `piCoordSumLp`. -/
theorem piCoordSumLp_ae_eq {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] (n : ℕ) (f : Lp ℝ 2 P) :
    (piCoordSumLp P n f : (Fin n → S) → ℝ) =ᵐ[Measure.pi fun _ : Fin n ↦ P]
      fun ω ↦ ∑ i : Fin n, f (ω i) :=
  MemLp.coeFn_toLp (((memLp_finsetSum' Finset.univ fun i _ ↦ (Lp.memLp f).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n ↦ P) i)).ae_eq
    (ae_of_all _ fun ω ↦ by simp only [Finset.sum_apply, Function.comp_apply])))

/-- Sample-size scaling of Efron's statistical curvature on $n$-fold i.i.d. product models
($n \ge 1$): $\kappa_n(\theta) = \kappa_1(\theta) / \sqrt{n}$. -/
theorem statisticalCurvature_pi_eq_div_sqrt {S : Type*} [MeasurableSpace S]
    {P : ℝ → Measure S} {θ : ℝ} [IsProbabilityMeasure (P θ)] {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (L2deriv : Lp ℝ 2 (P θ))
    (hI : 0 < (fisherInfo P θ).toReal) {n : ℕ} (hn : 1 ≤ n) :
    statisticalCurvature (fun t ↦ Measure.pi fun _ : Fin n ↦ P t) θ
      ((hP.memLp_pi_sum (Fin n)).toLp (fun ω ↦ ∑ i : Fin n, u (ω i)))
      (piCoordSumLp (P θ) n L2deriv) =
      statisticalCurvature P θ u L2deriv / √(n : ℝ) := by
  let Pn : ℝ → Measure (Fin n → S) := fun t ↦ Measure.pi fun _ : Fin n ↦ P t
  let un : Lp ℝ 2 (Pn θ) := (hP.memLp_pi_sum (Fin n)).toLp (fun ω ↦ ∑ i : Fin n, u (ω i))
  have hPn : HasScoreAt Pn θ un := hP.pi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hIn_eq : (fisherInfo Pn θ).toReal = (n : ℝ) * (fisherInfo P θ).toReal := by
    rw [hP.fisherInfo_pi, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hIn_pos : 0 < (fisherInfo Pn θ).toReal := by rw [hIn_eq]; positivity
  have hvar_sum : ∀ f : S → ℝ, MemLp f 2 (P θ) →
      variance (fun ω : Fin n → S ↦ ∑ i : Fin n, f (ω i)) (Pn θ) =
        (n : ℝ) * variance f (P θ) := fun f hf ↦ by
    let X : Fin n → (Fin n → S) → ℝ := fun i ω ↦ f (ω i)
    have hindep : iIndepFun X (Measure.pi fun _ : Fin n ↦ P θ) :=
      iIndepFun_pi fun _ ↦ hf.aemeasurable
    have hsum_fn : (fun ω : Fin n → S ↦ ∑ i : Fin n, f (ω i)) = ∑ i ∈ Finset.univ, X i := by
      ext ω; simp only [Finset.sum_apply, X]
    dsimp only [Pn]
    rw [hsum_fn, IndepFun.variance_sum (s := Finset.univ) (X := X)
      (fun i _ ↦ hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P θ) i))
      (fun i _ j _ hij ↦ hindep.indepFun hij)]
    have hterm : ∀ i : Fin n,
        variance (X i) (Measure.pi fun _ : Fin n ↦ P θ) = variance f (P θ) := fun i ↦ by
      have hmp_i := measurePreserving_eval (fun _ : Fin n ↦ P θ) i
      have hf_map : AEMeasurable f ((Measure.pi fun _ : Fin n ↦ P θ).map (Function.eval i)) :=
        hmp_i.map_eq.symm ▸ hf.aemeasurable
      have hmap_eval : (Measure.pi fun _ : Fin n ↦ P θ).map (X i) =
          ((Measure.pi fun _ : Fin n ↦ P θ).map (Function.eval i)).map f :=
        (hf_map.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable).symm
      have hlaw_f : HasLaw (X i) ((P θ).map f) (Measure.pi fun _ : Fin n ↦ P θ) :=
        ⟨hf.aemeasurable.comp_quasiMeasurePreserving hmp_i.quasiMeasurePreserving, by
          rw [hmap_eval, hmp_i.map_eq]⟩
      rw [hlaw_f.variance_eq, (⟨hf.aemeasurable, rfl⟩ : HasLaw f ((P θ).map f) (P θ)).variance_eq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let L2n := piCoordSumLp (P θ) n L2deriv
  have hL2n_mem : MemLp (fun ω : Fin n → S ↦ ∑ i : Fin n, L2deriv (ω i)) 2 (Pn θ) :=
    (Lp.memLp L2n).ae_eq (piCoordSumLp_ae_eq (P θ) n L2deriv)
  have hvar_L2n : variance L2n (Pn θ) = (n : ℝ) * variance L2deriv (P θ) := by
    rw [variance_congr (piCoordSumLp_ae_eq (P θ) n L2deriv), hvar_sum L2deriv (Lp.memLp L2deriv)]
  have hcov_L2n : cov[L2n, un; Pn θ] = (n : ℝ) * cov[L2deriv, u; P θ] := by
    have hpol1 := variance_add (Lp.memLp L2deriv) (Lp.memLp u)
    have hpoln := variance_add hL2n_mem (hP.memLp_pi_sum (Fin n))
    have hsum_add : (fun ω : Fin n → S ↦ ∑ i : Fin n, L2deriv (ω i)) +
        (fun ω : Fin n → S ↦ ∑ i : Fin n, u (ω i)) =
        fun ω ↦ ∑ i : Fin n, (L2deriv (ω i) + u (ω i)) := by ext ω; simp [Finset.sum_add_distrib]
    rw [hsum_add, hvar_sum (fun s ↦ L2deriv s + u s) ((Lp.memLp L2deriv).add (Lp.memLp u)),
      show (fun s ↦ L2deriv s + u s) = (L2deriv : S → ℝ) + (u : S → ℝ) from rfl, hpol1,
      hvar_sum L2deriv (Lp.memLp L2deriv), hvar_sum u (Lp.memLp u)] at hpoln
    rw [TauCeti.covariance_congr_ae (piCoordSumLp_ae_eq (P θ) n L2deriv)
      (MemLp.coeFn_toLp (hP.memLp_pi_sum (Fin n)))]; linarith
  change statisticalCurvature Pn θ un L2n = statisticalCurvature P θ u L2deriv / √(n : ℝ)
  rw [statisticalCurvature_eq_sqrt_div hPn L2n hIn_pos,
    statisticalCurvature_eq_sqrt_div hP L2deriv hI, hvar_L2n, hcov_L2n, hIn_eq]
  set R := variance L2deriv (P θ) - cov[L2deriv, u; P θ] ^ 2 / (fisherInfo P θ).toReal
  have hrad : (n : ℝ) * variance L2deriv (P θ) -
      ((n : ℝ) * cov[L2deriv, u; P θ]) ^ 2 / ((n : ℝ) * (fisherInfo P θ).toReal) = (n : ℝ) * R := by
    dsimp [R]; field_simp [hn_pos.ne', hI.ne']
  have hsqn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hnsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
  rw [hrad, Real.sqrt_mul hn_pos.le]
  nth_rw 2 [hnsq]
  field_simp [hsqn, hI.ne']

/-- Finite-sample $n$-fold i.i.d. efficiency deficit identity for any measurable statistic
$T : (\mathrm{Fin}\,n \to S) \to \mathcal{Y}$:
$1 - \mathrm{Eff}(\tau_T) = 1 - \mathrm{Corr}^2(\tau_T, \gamma^{(1)}) =
(n I_1(\theta) - I_T(\theta)) / (n I_1(\theta))$. -/
theorem efficiency_deficit_pi_eq {S 𝒴 : Type*} [MeasurableSpace S] [MeasurableSpace 𝒴]
    {P : ℝ → Measure S} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u)
    {n : ℕ} (hn : 1 ≤ n) {T : (Fin n → S) → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 ((Measure.pi fun _ : Fin n ↦ P θ).map T)}
    (hQ : HasScoreAt (fun t ↦ (Measure.pi fun _ : Fin n ↦ P t).map T) θ v)
    (hv_pos : 0 < (fisherInfo (fun t ↦ (Measure.pi fun _ : Fin n ↦ P t).map T) θ).toReal)
    (hI : 0 < (fisherInfo P θ).toReal) :
    let Pn : ℝ → Measure (Fin n → S) := fun t ↦ Measure.pi fun _ : Fin n ↦ P t
    let un : Lp ℝ 2 (Pn θ) := (hP.memLp_pi_sum (Fin n)).toLp (fun ω ↦ ∑ i : Fin n, u (ω i))
    1 - (fisherInfo (fun t ↦ (Pn t).map T) θ).toReal / (fisherInfo Pn θ).toReal =
      1 - (cov[fun ω ↦ v (T ω), un; Pn θ] /
        (√(variance (fun ω ↦ v (T ω)) (Pn θ)) * √(variance un (Pn θ)))) ^ 2 ∧
    1 - (fisherInfo (fun t ↦ (Pn t).map T) θ).toReal / (fisherInfo Pn θ).toReal =
      ((n : ℝ) * (fisherInfo P θ).toReal -
        (fisherInfo (fun t ↦ (Pn t).map T) θ).toReal) / ((n : ℝ) * (fisherInfo P θ).toReal) := by
  let Pn : ℝ → Measure (Fin n → S) := fun t ↦ Measure.pi fun _ : Fin n ↦ P t
  let un : Lp ℝ 2 (Pn θ) := (hP.memLp_pi_sum (Fin n)).toLp (fun ω ↦ ∑ i : Fin n, u (ω i))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hIn_eq : (fisherInfo Pn θ).toReal = (n : ℝ) * (fisherInfo P θ).toReal := by
    rw [hP.fisherInfo_pi, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  refine ⟨?_, ?_⟩
  · rw [fisherInfo_map_div_eq_sq_corr hP.pi hT hQ hv_pos (by rw [hIn_eq]; positivity)]
  · rw [hIn_eq]; field_simp [hn_pos.ne', hI.ne']

end SufficiencyAndCurvature

end Papers.arxiv_2607_24890
