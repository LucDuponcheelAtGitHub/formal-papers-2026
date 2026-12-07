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

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2607_24890.PointwiseRisk
public import Papers.arxiv_2607_24890.ScoreBounds
public import Papers.arxiv_2607_24890.UnbiasedHilbert

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Cramér–Rao Attainment, Chapman–Robbins, ML Heuristics, and Common Hilbert Spaces

Formalization in Lean with standard axioms of Sections 4.4, 6, and 7 of Paul W. Vos,
*A New Look at the Classical Estimation Problem* (`arXiv:2607.24890v2`).

## Main declarations

- Uniform Cramér–Rao attainment and Chapman–Robbins bound:
  `exp_family_of_uniform_cramer_rao`, `chapman_robbins_quotient_le`,
  `chapman_robbins_limsup_bound`, `chapman_robbins_recovers_cramer_rao`.
- Maximum likelihood heuristics made exact:
  `score_mem_closedLikelihoodRatioSpan`, `newtonStep`, `fisherScoringStep`,
  `fisherScoringStep_sub_eq_score_dir`, `newtonStep_exact_on_quadratic_logLik`.
- The two Hilbert spaces $H = \bigcap_\theta V_\theta$ and $H_\theta^\perp$:
  `commonL2Submodule`, `zeroMeanCommonL2`, `ae_eq_iff_of_mutuallyAC`,
  `mem_zeroMeanCommonL2_iff_inner_const_eq_zero`, `scoreSpan_one_orthogonal_split`.

## Source correspondence

Corresponds to `NewLookAtClassicalEstimation.tex`:
- Section 4.4: Item 13(a) and Item 14 (Chapman–Robbins).
- Section 6: `\label{subsec:L14}`, and
  `\label{subsec:M6}`.
- Section 7: $H = \bigcap_\theta V_\theta$ and $H_\theta^\perp$.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2607_24890

/-! ### Section 4.4: Uniform Cramér–Rao attainment and Chapman–Robbins inequality -/

section UniformAttainmentAndChapmanRobbins

variable {S : Type*} [MeasurableSpace S]

private lemma ae_eq_score_mul_of_cramer_rao_eq {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hreg : HasScoreRegularity P μ Θ ℓ) {g : ℝ → ℝ} {t : S → ℝ}
    (ht : IsUnbiasedEstimator P Θ g t) {θ : ℝ} (hθ : θ ∈ Θ)
    (hattain : variance t (P θ) = (deriv g θ) ^ 2 / (fisherInfo P θ).toReal) :
    ∀ᵐ s ∂μ, t s - g θ = (deriv g θ / (fisherInfo P θ).toReal) * higherScore ℓ 1 θ s := by
  have hsm := hreg.1.1
  have hdom := hreg.1.2 θ hθ
  have hI : 0 < (fisherInfo P θ).toReal := hreg.2 θ hθ
  have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  obtain ⟨_, hg'_eq, _⟩ := item12E_differentiable_and_cramer_rao hreg ht
  obtain ⟨hγ0, hγ2, _⟩ := fisherInfo_eq_second_moment_and_variance hsm hθ hdom
  set c : S → ℝ := fun s ↦ t s - g θ
  set γ : S → ℝ := higherScore ℓ 1 θ
  set a : ℝ := deriv g θ / (fisherInfo P θ).toReal
  have hcLp : MemLp c 2 (P θ) := (ht.2.1 θ hθ).sub (memLp_const (g θ))
  have hγLp : MemLp γ 2 (P θ) := memLp_higherScore_one hsm hθ hdom
  set cLp := hcLp.toLp c
  set γLp := hγLp.toLp γ
  have hc_norm : ‖cLp‖ ^ 2 = variance t (P θ) := by
    rw [← real_inner_self_eq_norm_sq cLp, L2.inner_def,
      variance_eq_integral ht.1.aemeasurable, ht.2.2 θ hθ]
    refine integral_congr_ae ((MemLp.coeFn_toLp hcLp).mono fun _ hs ↦ ?_)
    dsimp only [cLp, c, RCLike.inner_apply] at hs ⊢
    rw [hs, conj_trivial, sq]
  have hγ_norm : ‖γLp‖ ^ 2 = (fisherInfo P θ).toReal := by
    rw [← real_inner_self_eq_norm_sq γLp, L2.inner_def, hγ2]
    refine integral_congr_ae ((MemLp.coeFn_toLp hγLp).mono fun _ hs ↦ ?_)
    dsimp only [γLp, γ, RCLike.inner_apply] at hs ⊢
    rw [hs, conj_trivial, sq]
  have hcγ_inner : ⟪cLp, γLp⟫_ℝ = deriv g θ := by
    rw [L2.inner_def, hg'_eq θ hθ]
    have hcongr : (fun s ↦ inner ℝ (cLp s) (γLp s)) =ᵐ[P θ] fun s ↦ γ s * t s - g θ * γ s := by
      filter_upwards [MemLp.coeFn_toLp hcLp, MemLp.coeFn_toLp hγLp] with s hcs hγs
      dsimp only [cLp, γLp, c, RCLike.inner_apply] at hcs hγs ⊢
      rw [hcs, hγs, conj_trivial]; ring
    rw [integral_congr_ae hcongr,
      integral_sub (f := fun s ↦ γ s * t s) (g := fun s ↦ g θ * γ s)
        (hγLp.integrable_mul (ht.2.1 θ hθ))
        ((hγLp.integrable one_le_two).const_mul (g θ)),
      integral_const_mul, hγ0, mul_zero, sub_zero]
  have hdiff_norm : ‖cLp - a • γLp‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      hc_norm, hattain, hcγ_inner, hγ_norm]
    dsimp only [a]
    field_simp [hI.ne']; ring
  have hLp_eq : cLp = a • γLp := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_norm))
  have hae_P : ∀ᵐ s ∂(P θ), t s - g θ = a * γ s := by
    have hcoe := Lp.ext_iff.mp hLp_eq
    filter_upwards [hcoe, MemLp.coeFn_toLp hcLp, Lp.coeFn_smul a γLp,
      MemLp.coeFn_toLp hγLp] with s hs hcs hsmul hγs
    dsimp only [cLp, γLp, c] at hs hcs hsmul hγs
    rw [hcs] at hs
    rw [hs, hsmul, Pi.smul_apply, hγs, smul_eq_mul]
  exact (ae_iff_of_smoothDensity hsm hθ).mp hae_P

private lemma continuousOn_deriv_of_contDiffOn_one {Θ : Set ℝ} {f : ℝ → ℝ}
    (hopen : IsOpen Θ) (hf : ContDiffOn ℝ 1 f Θ) : ContinuousOn (deriv f) Θ := by
  have hfd : ContinuousOn (fderivWithin ℝ f Θ) Θ :=
    hf.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl
  exact (hfd.clm_apply continuousOn_const).congr fun θ hθ ↦ by
    rw [← derivWithin_of_isOpen hopen hθ, derivWithin]

omit [MeasurableSpace S] in
private lemma continuousOn_higherScore_one {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} (hopen : IsOpen Θ)
    (hpos : ∀ δ ∈ Θ, ∀ s, 0 < ℓ δ s) (hc2 : ∀ s, ContDiffOn ℝ 2 (fun δ ↦ ℓ δ s) Θ) (s : S) :
    ContinuousOn (fun δ ↦ higherScore ℓ 1 δ s) Θ := by
  have hd_cont : ContinuousOn (deriv (fun δ ↦ ℓ δ s)) Θ :=
    continuousOn_deriv_of_contDiffOn_one hopen ((hc2 s).of_le one_le_two)
  have hℓ_cont : ContinuousOn (fun δ ↦ ℓ δ s) Θ := (hc2 s).continuousOn
  have hdiv : ContinuousOn (fun δ ↦ deriv (fun u ↦ ℓ u s) δ / ℓ δ s) Θ :=
    hd_cont.div hℓ_cont fun δ hδ ↦ (hpos δ hδ s).ne'
  simpa only [higherScore_one] using hdiv

private lemma ae_forall_score_eq_of_uniform_cramer_rao {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} (hreg : HasScoreRegularity P μ Θ ℓ)
    (hc2 : ∀ s, ContDiffOn ℝ 2 (fun δ ↦ ℓ δ s) Θ) {g : ℝ → ℝ} {t : S → ℝ}
    (ht : IsUnbiasedEstimator P Θ g t) (hg_c1 : ContDiffOn ℝ 1 g Θ)
    (hI_cont : ContinuousOn (fun θ ↦ (fisherInfo P θ).toReal) Θ)
    (hattain : ∀ θ ∈ Θ, variance t (P θ) = (deriv g θ) ^ 2 / (fisherInfo P θ).toReal) :
    ∀ᵐ s ∂μ, ∀ θ ∈ Θ, t s - g θ = (deriv g θ / (fisherInfo P θ).toReal) * higherScore ℓ 1 θ s := by
  have hsm := hreg.1.1
  let a : ℝ → ℝ := fun θ ↦ deriv g θ / (fisherInfo P θ).toReal
  have ha_cont : ContinuousOn a Θ :=
    (continuousOn_deriv_of_contDiffOn_one hsm.1 hg_c1).div hI_cont
      fun θ hθ ↦ (hreg.2 θ hθ).ne'
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense Θ
  let Θ₀ : Set ℝ := Subtype.val '' D
  have hΘ₀_count : Θ₀.Countable := hD_count.image _
  have hΘ₀_sub : Θ₀ ⊆ Θ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hae_dense : ∀ᵐ s ∂μ, ∀ θ ∈ Θ₀, t s - g θ = a θ * higherScore ℓ 1 θ s :=
    (ae_ball_iff hΘ₀_count).mpr fun θ hθ ↦
      ae_eq_score_mul_of_cramer_rao_eq hreg ht (hΘ₀_sub hθ) (hattain θ (hΘ₀_sub hθ))
  refine hae_dense.mono fun s hs θ hθ ↦ ?_
  have hcl : (⟨θ, hθ⟩ : Θ) ∈ closure D := hD_dense ⟨θ, hθ⟩
  rw [mem_closure_iff_seq_limit] at hcl
  obtain ⟨u, huD, hu_lim⟩ := hcl
  have hu_val : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 θ) :=
    (continuous_subtype_val.tendsto ⟨θ, hθ⟩).comp hu_lim
  have hleft : Tendsto (fun n ↦ t s - g (u n)) atTop (𝓝 (t s - g θ)) :=
    tendsto_const_nhds.sub ((hg_c1.continuousOn.continuousAt (hsm.1.mem_nhds hθ)).tendsto.comp
      hu_val)
  have hright_fn : ContinuousOn (fun δ ↦ a δ * higherScore ℓ 1 δ s) Θ :=
    ha_cont.mul (continuousOn_higherScore_one hsm.1 hsm.2.2.2.2.2.1 hc2 s)
  have hright : Tendsto (fun n ↦ a (u n) * higherScore ℓ 1 (u n) s) atTop
      (𝓝 (a θ * higherScore ℓ 1 θ s)) :=
    (hright_fn.continuousAt (hsm.1.mem_nhds hθ)).tendsto.comp hu_val
  have heq_seq : (fun n ↦ t s - g (u n)) = fun n ↦ a (u n) * higherScore ℓ 1 (u n) s :=
    funext fun n ↦ hs (u n) ⟨u n, huD n, rfl⟩
  rw [heq_seq] at hleft
  exact tendsto_nhds_unique hleft hright

private lemma hasDerivAt_exp_family_AB {Θ : Set ℝ} (hopen : IsOpen Θ) (hconv : Convex ℝ Θ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Θ) {a g : ℝ → ℝ} (ha_cont : ContinuousOn a Θ)
    (ha_ne : ∀ θ ∈ Θ, a θ ≠ 0) (hg_cont : ContinuousOn g Θ) :
    let B : ℝ → ℝ := fun θ ↦ ∫ u in θ₀..θ, (a u)⁻¹
    let A : ℝ → ℝ := fun θ ↦ -∫ u in θ₀..θ, g u / a u
    ∀ θ ∈ Θ, HasDerivAt A (-g θ / a θ) θ ∧ HasDerivAt B (a θ)⁻¹ θ := by
  intro B A θ hθ
  have huIcc : Set.uIcc θ₀ θ ⊆ Θ := by
    rcases le_total θ₀ θ with hle | hge
    · rw [Set.uIcc_of_le hle, ← segment_eq_Icc hle]; exact hconv.segment_subset hθ₀ hθ
    · rw [Set.uIcc_of_ge hge, ← segment_eq_Icc hge]; exact hconv.segment_subset hθ hθ₀
  have hinv_cont : ContinuousOn (fun u ↦ (a u)⁻¹) Θ := ha_cont.inv₀ ha_ne
  have hB : HasDerivAt B (a θ)⁻¹ θ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hinv_cont.mono huIcc).intervalIntegrable)
      (hinv_cont.stronglyMeasurableAtFilter hopen θ hθ)
      (hinv_cont.continuousAt (hopen.mem_nhds hθ))
  have hga_cont : ContinuousOn (fun u ↦ g u / a u) Θ := hg_cont.div ha_cont ha_ne
  have hA_raw : HasDerivAt (fun x ↦ ∫ u in θ₀..x, g u / a u) (g θ / a θ) θ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hga_cont.mono huIcc).intervalIntegrable)
      (hga_cont.stronglyMeasurableAtFilter hopen θ hθ)
      (hga_cont.continuousAt (hopen.mem_nhds hθ))
  have hA : HasDerivAt A (-g θ / a θ) θ := by
    have hA_eq : A = -fun x ↦ ∫ u in θ₀..x, g u / a u := rfl
    rw [hA_eq]
    simpa only [neg_div] using hA_raw.neg
  exact ⟨hA, hB⟩

omit [MeasurableSpace S] in
private lemma exp_form_of_score_ode {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} (hopen : IsOpen Θ)
    (hconv : Convex ℝ Θ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Θ) (hpos : ∀ θ ∈ Θ, ∀ s, 0 < ℓ θ s)
    (hc1 : ∀ s, ContDiffOn ℝ 1 (fun δ ↦ ℓ δ s) Θ) {a g : ℝ → ℝ}
    (ha_cont : ContinuousOn a Θ) (ha_ne : ∀ θ ∈ Θ, a θ ≠ 0) (hg_cont : ContinuousOn g Θ)
    {t : S → ℝ} {s : S} (hode : ∀ θ ∈ Θ, t s - g θ = a θ * higherScore ℓ 1 θ s) :
    let B : ℝ → ℝ := fun θ ↦ ∫ u in θ₀..θ, (a u)⁻¹
    let A : ℝ → ℝ := fun θ ↦ -∫ u in θ₀..θ, g u / a u
    ∀ θ ∈ Θ, ℓ θ s = (ℓ θ₀ s * Real.exp (-A θ₀ - B θ₀ * t s)) * Real.exp (A θ + B θ * t s) := by
  intro B A θ hθ
  have hAB := hasDerivAt_exp_family_AB hopen hconv hθ₀ ha_cont ha_ne hg_cont
  let F : ℝ → ℝ := fun δ ↦ Real.log (ℓ δ s) - (A δ + B δ * t s)
  have hF_hd : ∀ δ ∈ Θ, HasDerivAt F 0 δ := fun δ hδ ↦ by
    have hℓ_hd : HasDerivAt (fun u ↦ ℓ u s) (deriv (fun u ↦ ℓ u s) δ) δ :=
      (((hc1 s).contDiffAt (hopen.mem_nhds hδ)).differentiableAt one_ne_zero).hasDerivAt
    have hlog_hd : HasDerivAt (fun u ↦ Real.log (ℓ u s)) (higherScore ℓ 1 δ s) δ := by
      rw [higherScore_one]; exact hℓ_hd.log (hpos δ hδ s).ne'
    have hlin_hd : HasDerivAt (fun u ↦ A u + B u * t s) (-g δ / a δ + (a δ)⁻¹ * t s) δ :=
      (hAB δ hδ).1.add ((hAB δ hδ).2.mul_const (t s))
    have hzero : higherScore ℓ 1 δ s - (-g δ / a δ + (a δ)⁻¹ * t s) = 0 := by
      have h1 := hode δ hδ
      have haδ := ha_ne δ hδ
      field_simp [haδ] at h1 ⊢
      linarith
    exact hzero ▸ hlog_hd.sub hlin_hd
  have hF_const : F θ = F θ₀ :=
    hconv.is_const_of_fderivWithin_eq_zero
      (fun δ hδ ↦ (hF_hd δ hδ).differentiableAt.differentiableWithinAt)
      (fun δ hδ ↦ by
        rw [(hF_hd δ hδ).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hopen.uniqueDiffOn δ hδ)]
        simp)
      hθ hθ₀
  have hlog_eq : Real.log (ℓ θ s) =
      (Real.log (ℓ θ₀ s) + (-A θ₀ - B θ₀ * t s)) + (A θ + B θ * t s) := by
    dsimp only [F] at hF_const; linarith
  have hexp := congrArg Real.exp hlog_eq
  rw [Real.exp_log (hpos θ hθ s), Real.exp_add, Real.exp_add, Real.exp_log (hpos θ₀ hθ₀ s)] at hexp
  exact hexp

/-- Uniform Cramér–Rao attainment characterization: if an unbiased estimator $t \in U_g$ of a $C^1$
estimand $g$ with $g'(\theta) \neq 0$ attains the Cramér–Rao lower bound uniformly on a nonempty
open interval $\Theta \subseteq \mathbb{R}$, then the density family has one-parameter exponential
form $\ell_\theta(s) = \varphi(s)\exp(A(\theta) + B(\theta)t(s))$ with $g = -A'/B'$. -/
theorem exp_family_of_uniform_cramer_rao {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} {g : ℝ → ℝ} {t : S → ℝ}
    (hopen : IsOpen Θ) (hconv : Convex ℝ Θ) (hne : Θ.Nonempty)
    (hreg : HasScoreRegularity P μ Θ ℓ)
    (hc2 : ∀ s, ContDiffOn ℝ 2 (fun δ ↦ ℓ δ s) Θ)
    (ht : IsUnbiasedEstimator P Θ g t)
    (hg_c1 : ContDiffOn ℝ 1 g Θ)
    (hI_cont : ContinuousOn (fun θ ↦ (fisherInfo P θ).toReal) Θ)
    (hg'_ne : ∀ θ ∈ Θ, deriv g θ ≠ 0)
    (hattain : ∀ θ ∈ Θ, variance t (P θ) = (deriv g θ) ^ 2 / (fisherInfo P θ).toReal) :
    ∃ (φ : S → ℝ) (A B : ℝ → ℝ),
      (∀ s, 0 < φ s) ∧
      (∀ θ ∈ Θ, DifferentiableAt ℝ A θ ∧ DifferentiableAt ℝ B θ ∧ deriv B θ ≠ 0 ∧
        g θ = -deriv A θ / deriv B θ) ∧
      (∀ᵐ s ∂μ, ∀ θ ∈ Θ, ℓ θ s = φ s * Real.exp (A θ + B θ * t s)) := by
  obtain ⟨θ₀, hθ₀⟩ := hne
  have hsm := hreg.1.1
  let a : ℝ → ℝ := fun θ ↦ deriv g θ / (fisherInfo P θ).toReal
  have ha_cont : ContinuousOn a Θ :=
    (continuousOn_deriv_of_contDiffOn_one hopen hg_c1).div hI_cont
      fun θ hθ ↦ (hreg.2 θ hθ).ne'
  have ha_ne : ∀ θ ∈ Θ, a θ ≠ 0 := fun θ hθ ↦ div_ne_zero (hg'_ne θ hθ) (hreg.2 θ hθ).ne'
  let B : ℝ → ℝ := fun θ ↦ ∫ u in θ₀..θ, (a u)⁻¹
  let A : ℝ → ℝ := fun θ ↦ -∫ u in θ₀..θ, g u / a u
  let φ : S → ℝ := fun s ↦ ℓ θ₀ s * Real.exp (-A θ₀ - B θ₀ * t s)
  have hae_ode := ae_forall_score_eq_of_uniform_cramer_rao hreg hc2 ht hg_c1 hI_cont hattain
  have hAB := hasDerivAt_exp_family_AB hopen hconv hθ₀ ha_cont ha_ne hg_c1.continuousOn
  refine ⟨φ, A, B, fun s ↦ mul_pos (hsm.2.2.2.2.2.1 θ₀ hθ₀ s) (Real.exp_pos _), ?_, ?_⟩
  · intro θ hθ
    obtain ⟨hA_hd, hB_hd⟩ := hAB θ hθ
    refine ⟨hA_hd.differentiableAt, hB_hd.differentiableAt, ?_, ?_⟩
    · rw [hB_hd.deriv]; exact inv_ne_zero (ha_ne θ hθ)
    · rw [hA_hd.deriv, hB_hd.deriv]
      have haθ := ha_ne θ hθ
      field_simp [haθ]
  · refine hae_ode.mono fun s hs ↦ ?_
    exact exp_form_of_score_ode hopen hconv hθ₀ hsm.2.2.2.2.2.1 hsm.2.2.2.2.2.2
      ha_cont ha_ne hg_c1.continuousOn hs

/-- Finite-step Chapman–Robbins inequality: for any $t \in L^2(P_\theta)$ with
$\mathbb{E}_\theta[t] = g(\theta)$ and $\mathbb{E}_\delta[t] = g(\delta)$ under
$P_\delta \ll P_\theta$,
$((g(\delta) - g(\theta))/d)^2 / \mathbb{E}_\theta[((\Omega_{\delta,\theta} - 1)/d)^2] \le
\mathrm{Var}_\theta(t)$. -/
theorem chapman_robbins_quotient_le {Θ : Type*} {P : Θ → Measure S} {δ θ : Θ}
    [IsProbabilityMeasure (P δ)] [IsProbabilityMeasure (P θ)] (hac : P δ ≪ P θ)
    (hΩ : MemLp (likelihoodRatio P δ θ) 2 (P θ)) {t : S → ℝ} (ht : MemLp t 2 (P θ))
    {g : Θ → ℝ} (hgθ : ∫ s, t s ∂(P θ) = g θ) (hgδ : ∫ s, t s ∂(P δ) = g δ) (d : ℝ) :
    ((g δ - g θ) / d) ^ 2 /
      (∫ s, ((likelihoodRatio P δ θ s - 1) / d) ^ 2 ∂(P θ)) ≤ variance t (P θ) := by
  set D := ∫ s, ((likelihoodRatio P δ θ s - 1) / d) ^ 2 ∂(P θ)
  have hD_nn : 0 ≤ D := integral_nonneg fun s ↦ sq_nonneg _
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · rw [← hD0, div_zero]; exact variance_nonneg t (P θ)
  · rw [div_le_iff₀ hD_pos]
    set f₁ : S → ℝ := fun s ↦ t s - g θ
    set f₂ : S → ℝ := fun s ↦ (likelihoodRatio P δ θ s - 1) / d
    have hf₁ : MemLp f₁ 2 (P θ) := ht.sub (memLp_const (g θ))
    have hf₂ : MemLp f₂ 2 (P θ) :=
      ((hΩ.sub (memLp_const 1)).const_mul d⁻¹).ae_eq (ae_of_all _ fun s ↦ by
        dsimp only [Pi.mul_apply, Pi.sub_apply, f₂]; ring)
    set x₁ := hf₁.toLp f₁
    set x₂ := hf₂.toLp f₂
    have hx₁_norm : ‖x₁‖ ^ 2 = variance t (P θ) := by
      rw [← real_inner_self_eq_norm_sq x₁, L2.inner_def,
        variance_eq_integral ht.aemeasurable, hgθ]
      refine integral_congr_ae ((MemLp.coeFn_toLp hf₁).mono fun _ hs ↦ ?_)
      dsimp only [x₁, f₁, RCLike.inner_apply] at hs ⊢
      rw [hs, conj_trivial, sq]
    have hx₂_norm : ‖x₂‖ ^ 2 = D := by
      rw [← real_inner_self_eq_norm_sq x₂, L2.inner_def]
      refine integral_congr_ae ((MemLp.coeFn_toLp hf₂).mono fun _ hs ↦ ?_)
      dsimp only [x₂, f₂, D, RCLike.inner_apply] at hs ⊢
      rw [hs, conj_trivial, sq]
    have hΩ_int : Integrable (likelihoodRatio P δ θ) (P θ) := hΩ.integrable one_le_two
    have hΩ_mean : ∫ s, likelihoodRatio P δ θ s ∂(P θ) = 1 := by
      have h1 := integral_mul_likelihoodRatio_eq hac (fun _ : S ↦ (1 : ℝ))
      simp only [one_mul, integral_const, probReal_univ, one_smul] at h1
      exact h1
    have hinner : ⟪x₁, x₂⟫_ℝ = (g δ - g θ) / d := by
      rw [L2.inner_def]
      have hcongr : (fun s ↦ inner ℝ (x₁ s) (x₂ s)) =ᵐ[P θ]
          fun s ↦ ((t s * likelihoodRatio P δ θ s - t s) -
            (g θ * likelihoodRatio P δ θ s - g θ)) / d := by
        filter_upwards [MemLp.coeFn_toLp hf₁, MemLp.coeFn_toLp hf₂] with s hs₁ hs₂
        dsimp only [x₁, x₂, f₁, f₂, RCLike.inner_apply] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂, conj_trivial]; ring
      rw [integral_congr_ae hcongr, integral_div,
        integral_sub (f := fun s ↦ t s * likelihoodRatio P δ θ s - t s)
          (g := fun s ↦ g θ * likelihoodRatio P δ θ s - g θ)
          ((ht.integrable_mul hΩ).sub (ht.integrable one_le_two))
          ((hΩ_int.const_mul (g θ)).sub (integrable_const (g θ))),
        integral_sub (f := fun s ↦ t s * likelihoodRatio P δ θ s) (g := t)
          (ht.integrable_mul hΩ) (ht.integrable one_le_two),
        integral_sub (f := fun s ↦ g θ * likelihoodRatio P δ θ s) (g := fun _ ↦ g θ)
          (hΩ_int.const_mul (g θ)) (integrable_const (g θ)),
        integral_mul_likelihoodRatio_eq hac t, hgδ, hgθ, integral_const_mul, hΩ_mean,
        integral_const, probReal_univ, one_smul]
      ring
    have hcs : ⟪x₁, x₂⟫_ℝ ^ 2 ≤ ‖x₁‖ ^ 2 * ‖x₂‖ ^ 2 := by
      have habs := abs_real_inner_le_norm x₁ x₂
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow] at hsq
      exact hsq
    rw [hinner, hx₁_norm, hx₂_norm] at hcs
    exact hcs

/-- Chapman–Robbins lower bound: for any $t \in U_g$ and any accumulation point $\theta$ of
$\Theta \setminus \{\theta\}$,
$\limsup_{\delta \to \theta} ((g(\delta) - g(\theta))/(\delta - \theta))^2 /
\mathbb{E}_\theta[((\Omega_{\delta,\theta} - 1)/(\delta - \theta))^2] \le
\mathrm{Var}_\theta(t)$. -/
theorem chapman_robbins_limsup_bound {P : ℝ → Measure S} {Θ : Set ℝ} {θ : ℝ}
    (hacc : (𝓝[Θ \ {θ}] θ).NeBot)
    (hprob : ∀ δ ∈ Θ, IsProbabilityMeasure (P δ))
    (hac : ∀ δ ∈ Θ, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {g : ℝ → ℝ} {t : S → ℝ} (ht : t ∈ unbiasedEstimates P Θ g) (hθ : θ ∈ Θ) :
    Filter.limsup
      (fun δ ↦ ((g δ - g θ) / (δ - θ)) ^ 2 /
        ∫ s, ((likelihoodRatio P δ θ s - 1) / (δ - θ)) ^ 2 ∂(P θ))
      (𝓝[Θ \ {θ}] θ) ≤ variance t (P θ) := by
  have := hprob θ hθ
  have := hacc
  have hle : ∀ᶠ δ in 𝓝[Θ \ {θ}] θ,
      ((g δ - g θ) / (δ - θ)) ^ 2 /
        ∫ s, ((likelihoodRatio P δ θ s - 1) / (δ - θ)) ^ 2 ∂(P θ) ≤ variance t (P θ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδΘ : δ ∈ Θ := hδ.1
    have := hprob δ hδΘ
    exact chapman_robbins_quotient_le (hac δ hδΘ) (hLR δ hδΘ) (ht.1.2 θ hθ) (ht.2 θ hθ)
      (ht.2 δ hδΘ) (δ - θ)
  have hbd : IsBoundedUnder (· ≥ ·) (𝓝[Θ \ {θ}] θ)
      (fun δ ↦ ((g δ - g θ) / (δ - θ)) ^ 2 /
        ∫ s, ((likelihoodRatio P δ θ s - 1) / (δ - θ)) ^ 2 ∂(P θ)) :=
    Filter.isBoundedUnder_of ⟨(0 : ℝ), fun _ ↦
      div_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)⟩
  exact Filter.limsup_le_of_le hbd.isCoboundedUnder_le hle

/-- Under dominated smooth-density score regularity, the Chapman–Robbins difference-quotient
lower bound converges as $\delta \to \theta$ ($\delta \neq \theta$) to the Cramér–Rao bound
$(g'(\theta))^2 / I_P(\theta)$. -/
theorem chapman_robbins_recovers_cramer_rao {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hreg : HasScoreRegularity P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ)
    {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g θ) :
    Tendsto
      (fun δ ↦ ((g δ - g θ) / (δ - θ)) ^ 2 /
        ∫ s, ((densityRatio ℓ δ θ s - 1) / (δ - θ)) ^ 2 ∂(P θ))
      (𝓝[≠] θ) (𝓝 ((deriv g θ) ^ 2 / (fisherInfo P θ).toReal)) := by
  have hsm := hreg.1.1
  have hdom := hreg.1.2 θ hθ
  have hI : 0 < (fisherInfo P θ).toReal := hreg.2 θ hθ
  have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  have hnum : Tendsto (fun δ ↦ ((g δ - g θ) / (δ - θ)) ^ 2) (𝓝[≠] θ) (𝓝 ((deriv g θ) ^ 2)) := by
    have hsl : Tendsto (fun δ ↦ (g δ - g θ) / (δ - θ)) (𝓝[≠] θ) (𝓝 (deriv g θ)) :=
      (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).congr fun δ ↦ slope_def_field g θ δ
    exact hsl.pow 2
  have hl2 := tendsto_L2_densityRatio_diffQuot hsm hθ hdom
  have hγ_lp : MemLp (higherScore ℓ 1 θ) 2 (P θ) := memLp_higherScore_one hsm hθ hdom
  have ⟨ε, hε, hball, M, _, hM_lp, hM_bd⟩ := hdom
  let γLp := hγ_lp.toLp (higherScore ℓ 1 θ)
  have hγ_norm : ‖γLp‖ = √((fisherInfo P θ).toReal) := by
    rw [← Real.sqrt_sq (norm_nonneg γLp), ← real_inner_self_eq_norm_sq γLp, L2.inner_def,
      (fisherInfo_eq_second_moment_and_variance hsm hθ hdom).2.1]
    congr 1
    refine integral_congr_ae ((MemLp.coeFn_toLp hγ_lp).mono fun _ hs ↦ ?_)
    dsimp only [γLp, RCLike.inner_apply] at hs ⊢
    rw [hs, conj_trivial, sq]
  have hden_norm : Tendsto (fun δ ↦ √(∫ s, ((densityRatio ℓ δ θ s - 1) / (δ - θ)) ^ 2 ∂(P θ)))
      (𝓝[≠] θ) (𝓝 ‖γLp‖) := by
    have hdiff_norm : Tendsto
        (fun δ ↦ √(∫ s, ((densityRatio ℓ δ θ s - 1) / (δ - θ) - higherScore ℓ 1 θ s) ^ 2 ∂(P θ)))
        (𝓝[≠] θ) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hl2
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds θ hε), self_mem_nhdsWithin,
      hdiff_norm.eventually (gt_mem_nhds hη)] with δ hδ hne hlt
    have huIcc : Set.uIcc θ δ ⊆ Metric.closedBall θ ε := fun u hu ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hδ ⊢
      rcases le_total θ δ with hle | hge
      · rw [Set.uIcc_of_le hle] at hu; exact ⟨by linarith [hu.1, hδ.1], by linarith [hu.2, hδ.2]⟩
      · rw [Set.uIcc_of_ge hge] at hu; exact ⟨by linarith [hu.1, hδ.1], by linarith [hu.2, hδ.2]⟩
    have hmvt : ∀ s, |(densityRatio ℓ δ θ s - 1) / (δ - θ)| ≤ M s := fun s ↦ by
      have hm := (convex_uIcc θ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ (((hsm.2.2.2.2.2.2 s).contDiffAt
          (hsm.1.mem_nhds (hball (huIcc hu)))).differentiableAt one_ne_zero).hasDerivAt
            |>.hasDerivWithinAt)
        (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hM_bd u (huIcc hu) s)
        Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
      have hpos_ℓ : 0 < ℓ θ s := hsm.2.2.2.2.2.1 θ hθ s
      have hpos_d : 0 < |δ - θ| := abs_pos.mpr (sub_ne_zero.mpr hne)
      rw [densityRatio_apply, show (ℓ δ s / ℓ θ s - 1) / (δ - θ) =
        (ℓ δ s - ℓ θ s) / (ℓ θ s * (δ - θ)) by field_simp [hpos_ℓ.ne', sub_ne_zero.mpr hne],
        abs_div, abs_mul, abs_of_pos hpos_ℓ, div_le_iff₀ (mul_pos hpos_ℓ hpos_d)]
      linarith
    let q : S → ℝ := fun s ↦ (densityRatio ℓ δ θ s - 1) / (δ - θ)
    have hq_meas : Measurable q := by
      dsimp only [q]; simp only [densityRatio_apply]
      exact (((hsm.2.2.2.2.1 δ (hball hδ)).div (hsm.2.2.2.2.1 θ hθ)).sub_const 1).div_const
        (δ - θ)
    have hq_lp : MemLp q 2 (P θ) :=
      hM_lp.norm.mono' hq_meas.aestronglyMeasurable (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hmvt s).trans (le_abs_self (M s)))
    let qLp := hq_lp.toLp q
    have hq_norm : ‖qLp‖ = √(∫ s, q s ^ 2 ∂(P θ)) := by
      rw [← Real.sqrt_sq (norm_nonneg qLp), ← real_inner_self_eq_norm_sq qLp, L2.inner_def]
      congr 1
      refine integral_congr_ae ((MemLp.coeFn_toLp hq_lp).mono fun _ hs ↦ ?_)
      dsimp only [qLp, RCLike.inner_apply] at hs ⊢
      rw [hs, conj_trivial, sq]
    have hdiff_eq : ‖qLp - γLp‖ = √(∫ s, (q s - higherScore ℓ 1 θ s) ^ 2 ∂(P θ)) := by
      rw [← Real.sqrt_sq (norm_nonneg (qLp - γLp)), ← real_inner_self_eq_norm_sq (qLp - γLp),
        L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub qLp γLp, MemLp.coeFn_toLp hq_lp,
        MemLp.coeFn_toLp hγ_lp] with s hsub hqs hγs
      dsimp only [qLp, γLp, RCLike.inner_apply, Pi.sub_apply] at hsub hqs hγs ⊢
      rw [hsub, hqs, hγs, conj_trivial, sq]
    rw [Real.dist_eq, ← hq_norm]
    exact (abs_norm_sub_norm_le qLp γLp).trans_lt (hdiff_eq ▸ hlt)
  have hden : Tendsto (fun δ ↦ ∫ s, ((densityRatio ℓ δ θ s - 1) / (δ - θ)) ^ 2 ∂(P θ))
      (𝓝[≠] θ) (𝓝 (fisherInfo P θ).toReal) := by
    have hsq := hden_norm.pow 2
    rw [hγ_norm, Real.sq_sqrt hI.le] at hsq
    refine hsq.congr fun δ ↦ ?_
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  exact hnum.div hden hI.ne'

end UniformAttainmentAndChapmanRobbins

/-! ### Section 6: Maximum likelihood heuristics made exact -/

section MaximumLikelihoodHeuristics

variable {S : Type*}

/-- Under `IsScoreDomAt`, the $L^2(P_\theta)$ score `densityScoreLp` belongs
to the closed likelihood-ratio span $W_\theta = \mathrm{likelihoodRatioSpan}\ P\ \Theta\ \theta$. -/
theorem score_mem_closedLikelihoodRatioSpan [MeasurableSpace S] {P : ℝ → Measure S}
    {μ : Measure S} {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ)
    {θ : ℝ} (hθ : θ ∈ Θ) (hdom : IsScoreDomAt P Θ ℓ θ) :
    densityScoreLp hsm hθ hdom ∈ likelihoodRatioSpan P Θ θ := by
  have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  have ⟨ε, hε, hball, M, _, hM_lp, hM_bd⟩ := hdom
  let step : ℕ → ℝ := fun n ↦ ε * ((n : ℝ) + 2)⁻¹
  let δ : ℕ → ℝ := fun n ↦ θ + step n
  have hstep_pos : ∀ n, 0 < step n := fun n ↦ by dsimp only [step]; positivity
  have hδ_ne : ∀ n, δ n ≠ θ := fun n ↦ by dsimp only [δ]; linarith [hstep_pos n]
  have hδ_ball : ∀ n, δ n ∈ Metric.closedBall θ ε := fun n ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, show δ n - θ = step n by dsimp only [δ]; ring,
      abs_of_pos (hstep_pos n)]
    dsimp only [step]
    simpa only [div_eq_mul_inv] using (div_lt_self hε (by linarith)).le
  have hδ_mem : ∀ n, δ n ∈ Θ := fun n ↦ hball (hδ_ball n)
  have hmvt : ∀ n s, |(densityRatio ℓ (δ n) θ s - 1) / (δ n - θ)| ≤ M s := fun n s ↦ by
    have huIcc : Set.uIcc θ (δ n) ⊆ Metric.closedBall θ ε := fun u hu ↦ by
      rw [Set.uIcc_of_le (by dsimp only [δ]; linarith [hstep_pos n])] at hu
      have hb := hδ_ball n
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hb ⊢
      exact ⟨by linarith [hu.1, hb.1], by linarith [hu.2, hb.2]⟩
    have hm := (convex_uIcc θ (δ n)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (((hsm.2.2.2.2.2.2 s).contDiffAt
        (hsm.1.mem_nhds (hball (huIcc hu)))).differentiableAt one_ne_zero).hasDerivAt
          |>.hasDerivWithinAt)
      (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hM_bd u (huIcc hu) s)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    have hpos_ℓ : 0 < ℓ θ s := hsm.2.2.2.2.2.1 θ hθ s
    have hpos_d : 0 < |δ n - θ| := abs_pos.mpr (sub_ne_zero.mpr (hδ_ne n))
    rw [densityRatio_apply, show (ℓ (δ n) s / ℓ θ s - 1) / (δ n - θ) =
      (ℓ (δ n) s - ℓ θ s) / (ℓ θ s * (δ n - θ)) by
        field_simp [hpos_ℓ.ne', sub_ne_zero.mpr (hδ_ne n)],
      abs_div, abs_mul, abs_of_pos hpos_ℓ, div_le_iff₀ (mul_pos hpos_ℓ hpos_d)]
    linarith
  have hDR_lp : ∀ n, MemLp (densityRatio ℓ (δ n) θ) 2 (P θ) := fun n ↦ by
    have hsub_meas : Measurable (fun s ↦ densityRatio ℓ (δ n) θ s - 1) := by
      simp only [densityRatio_apply]
      exact ((hsm.2.2.2.2.1 (δ n) (hδ_mem n)).div (hsm.2.2.2.2.1 θ hθ)).sub_const 1
    have hsub_lp : MemLp (fun s ↦ densityRatio ℓ (δ n) θ s - 1) 2 (P θ) :=
      (hM_lp.norm.const_mul |δ n - θ|).mono' hsub_meas.aestronglyMeasurable
        (ae_of_all _ fun s ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 := hmvt n s
          rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (hδ_ne n)))] at h1
          rw [mul_comm]
          exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self (M s)) (abs_nonneg _)))
    exact (hsub_lp.add (memLp_const 1)).ae_eq (ae_of_all _ fun s ↦ sub_add_cancel _ _)
  have hLR_lp : ∀ n, MemLp (likelihoodRatio P (δ n) θ) 2 (P θ) := fun n ↦
    (hDR_lp n).ae_eq (likelihoodRatio_ae_eq_densityRatio hsm (hδ_mem n) hθ).symm
  let c1 : Lp ℝ 2 (P θ) := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let x : ℕ → Lp ℝ 2 (P θ) := fun n ↦
    (δ n - θ)⁻¹ • ((hLR_lp n).toLp (likelihoodRatio P (δ n) θ) - c1)
  have hx_mem : ∀ n, x n ∈ likelihoodRatioSpan P Θ θ := fun n ↦
    (likelihoodRatioSpan P Θ θ).smul_mem _
      ((likelihoodRatioSpan P Θ θ).sub_mem
        (toLp_likelihoodRatio_mem_likelihoodRatioSpan (hδ_mem n) (hLR_lp n))
        (one_mem_likelihoodRatioSpan hθ))
  have hδ_tendsto : Tendsto δ atTop (𝓝[≠] θ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hδ_ne⟩
    have h0 : Tendsto step atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa only [step, mul_zero] using hinv.const_mul ε
    simpa only [δ, add_zero] using tendsto_const_nhds.add h0
  have hl2_seq : Tendsto
      (fun n ↦ ∫ s, ((densityRatio ℓ (δ n) θ s - 1) / (δ n - θ) - higherScore ℓ 1 θ s) ^ 2 ∂(P θ))
      atTop (𝓝 0) :=
    (tendsto_L2_densityRatio_diffQuot hsm hθ hdom).comp hδ_tendsto
  set u := densityScoreLp hsm hθ hdom
  have hx_tendsto : Tendsto x atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : (fun n ↦ ‖x n - u‖) = fun n ↦
        √(∫ s, ((densityRatio ℓ (δ n) θ s - 1) / (δ n - θ) - higherScore ℓ 1 θ s) ^ 2 ∂(P θ)) := by
      ext n
      rw [← Real.sqrt_sq (norm_nonneg (x n - u)), ← real_inner_self_eq_norm_sq (x n - u),
        L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      have hu_ae : (u : S → ℝ) =ᵐ[P θ] higherScore ℓ 1 θ := by
        dsimp only [u]; rw [densityScoreLp_def]; exact MemLp.coeFn_toLp _
      filter_upwards [Lp.coeFn_sub (x n) u,
        Lp.coeFn_smul (δ n - θ)⁻¹ ((hLR_lp n).toLp (likelihoodRatio P (δ n) θ) - c1),
        Lp.coeFn_sub ((hLR_lp n).toLp (likelihoodRatio P (δ n) θ)) c1,
        MemLp.coeFn_toLp (hLR_lp n), MemLp.coeFn_toLp (memLp_const (1 : ℝ)),
        likelihoodRatio_ae_eq_densityRatio hsm (hδ_mem n) hθ, hu_ae]
        with s hsub hsmul hsub2 hlr hc1 hae_dr hus
      dsimp only [x, c1, RCLike.inner_apply, Pi.smul_apply, Pi.sub_apply]
        at hsub hsmul hsub2 hlr hc1 ⊢
      rw [hsub, hsmul, hsub2, hlr, hc1, hae_dr, hus, smul_eq_mul, inv_mul_eq_div, conj_trivial,
        sq]
    have hnorm_pt : ∀ n, ‖x n - u‖ =
        √(∫ s, ((densityRatio ℓ (δ n) θ s - 1) / (δ n - θ) - higherScore ℓ 1 θ s) ^ 2 ∂(P θ)) :=
      congrFun hnorm_eq
    simp_rw [hnorm_pt]
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hl2_seq
  exact (isClosed_likelihoodRatioSpan P Θ θ).mem_of_tendsto hx_tendsto (Eventually.of_forall hx_mem)

/-- One Newton–Raphson step $u^*(s) = u(s) - L'(u(s) \mid s) / L''(u(s) \mid s)$ for solving the
score equation $L'(\theta \mid s) = 0$. -/
@[expose] noncomputable def newtonStep (ℓ : ℝ → S → ℝ) (u : S → ℝ) (s : S) : ℝ :=
  u s - deriv (fun θ ↦ Real.log (ℓ θ s)) (u s) /
    iteratedDeriv 2 (fun θ ↦ Real.log (ℓ θ s)) (u s)

/-- Definitional unfolding of `newtonStep`. -/
lemma newtonStep_def (ℓ : ℝ → S → ℝ) (u : S → ℝ) :
    newtonStep ℓ u = fun s ↦ u s - deriv (fun θ ↦ Real.log (ℓ θ s)) (u s) /
      iteratedDeriv 2 (fun θ ↦ Real.log (ℓ θ s)) (u s) := rfl

/-- Pointwise evaluation of `newtonStep`. -/
@[simp, grind =] lemma newtonStep_apply (ℓ : ℝ → S → ℝ) (u : S → ℝ) (s : S) :
    newtonStep ℓ u s = u s - deriv (fun θ ↦ Real.log (ℓ θ s)) (u s) /
      iteratedDeriv 2 (fun θ ↦ Real.log (ℓ θ s)) (u s) := rfl

/-- One Fisher scoring step $u^{**}(s) = u(s) + L'(u(s) \mid s) / I(u(s))$. -/
@[expose] noncomputable def fisherScoringStep [MeasurableSpace S] (P : ℝ → Measure S)
    (ℓ : ℝ → S → ℝ) (u : S → ℝ) (s : S) : ℝ :=
  u s + deriv (fun θ ↦ Real.log (ℓ θ s)) (u s) / (fisherInfo P (u s)).toReal

/-- Definitional unfolding of `fisherScoringStep`. -/
lemma fisherScoringStep_def [MeasurableSpace S] (P : ℝ → Measure S) (ℓ : ℝ → S → ℝ) (u : S → ℝ) :
    fisherScoringStep P ℓ u = fun s ↦
      u s + deriv (fun θ ↦ Real.log (ℓ θ s)) (u s) / (fisherInfo P (u s)).toReal := rfl

/-- Pointwise evaluation of `fisherScoringStep`. -/
@[simp, grind =] lemma fisherScoringStep_apply [MeasurableSpace S] (P : ℝ → Measure S)
    (ℓ : ℝ → S → ℝ) (u : S → ℝ) (s : S) :
    fisherScoringStep P ℓ u s =
      u s + deriv (fun θ ↦ Real.log (ℓ θ s)) (u s) / (fisherInfo P (u s)).toReal := rfl

/-- The Fisher scoring update step moves in the score direction,
$u^{**}(s) - u(s) = \gamma_{u(s)}^{(1)}(s) / I(u(s))$. -/
theorem fisherScoringStep_sub_eq_score_dir [MeasurableSpace S] {P : ℝ → Measure S}
    {ℓ : ℝ → S → ℝ} {u : S → ℝ} {s : S} (hpos : 0 < ℓ (u s) s)
    (hd : DifferentiableAt ℝ (fun θ ↦ ℓ θ s) (u s)) :
    fisherScoringStep P ℓ u s - u s = higherScore ℓ 1 (u s) s / (fisherInfo P (u s)).toReal := by
  rw [fisherScoringStep_apply, deriv_log_eq_higherScore_one hpos hd]
  ring

/-- Exactness of one Newton–Raphson step on quadratic log-likelihoods (such as Gaussian location
families): from any initial estimate $u(s)$, $u^*(s) = -b/(2a)$ and $L'(u^*(s) \mid s) = 0$. -/
theorem newtonStep_exact_on_quadratic_logLik {ℓ : ℝ → S → ℝ} {u : S → ℝ} {s : S}
    {a b c : ℝ} (ha : a ≠ 0)
    (hquad : ∀ θ : ℝ, Real.log (ℓ θ s) = a * θ ^ 2 + b * θ + c) :
    newtonStep ℓ u s = -b / (2 * a) ∧
      deriv (fun θ ↦ Real.log (ℓ θ s)) (newtonStep ℓ u s) = 0 := by
  have hderiv : ∀ θ : ℝ, deriv (fun v ↦ Real.log (ℓ v s)) θ = 2 * a * θ + b := fun θ ↦ by
    have hfn : (fun v ↦ Real.log (ℓ v s)) = fun v ↦ a * v ^ 2 + b * v + c := funext hquad
    rw [hfn]
    have htot :=
      (((hasDerivAt_pow 2 θ).const_mul a).add ((hasDerivAt_id θ).const_mul b)).add_const c
    have hd : HasDerivAt (fun v : ℝ ↦ a * v ^ 2 + b * v + c) (2 * a * θ + b) θ := by
      convert htot using 1
      · rfl
      · norm_num; ring
    exact hd.deriv
  have hderiv2 : iteratedDeriv 2 (fun v ↦ Real.log (ℓ v s)) (u s) = 2 * a := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfn : deriv (fun v ↦ Real.log (ℓ v s)) = fun θ ↦ 2 * a * θ + b := funext hderiv
    rw [hfn]
    have htot : HasDerivAt (fun θ : ℝ ↦ 2 * a * θ + b) (2 * a * 1) (u s) :=
      ((hasDerivAt_id (u s)).const_mul (2 * a)).add_const b
    simpa only [mul_one] using htot.deriv
  have hstep : newtonStep ℓ u s = -b / (2 * a) := by
    rw [newtonStep_apply, hderiv (u s), hderiv2]
    field_simp [ha]
    ring
  refine ⟨hstep, ?_⟩
  rw [hderiv, hstep]
  field_simp [ha]
  ring

end MaximumLikelihoodHeuristics

/-! ### Section 7: The two Hilbert spaces $H = \bigcap_\theta V_\theta$ and $H_\theta^\perp$ -/

section CommonHilbertSpaces

variable {Θ S : Type*} [MeasurableSpace S]

/-- Bahadur's common space $H = \bigcap_{\theta \in \Theta_{\mathrm{sub}}} V_\theta$ of measurable
statistics square-integrable under every $P_\theta$ ($\theta \in \Theta_{\mathrm{sub}}$), endowed
with its $\mathbb{R}$-submodule structure inside `S → ℝ`. -/
@[expose] def commonL2Submodule (P : Θ → Measure S) (Θ_sub : Set Θ) : Submodule ℝ (S → ℝ) where
  carrier := bahadurSpace P Θ_sub
  zero_mem' := isBahadurEstimate_iff_mem_bahadurSpace.mp ⟨measurable_zero, fun _ _ ↦ MemLp.zero⟩
  add_mem' {f g} hf hg := by
    have hf' := isBahadurEstimate_iff_mem_bahadurSpace.mpr hf
    have hg' := isBahadurEstimate_iff_mem_bahadurSpace.mpr hg
    exact isBahadurEstimate_iff_mem_bahadurSpace.mp
      ⟨hf'.1.add hg'.1, fun θ hθ ↦ (hf'.2 θ hθ).add (hg'.2 θ hθ)⟩
  smul_mem' c {f} hf := by
    have hf' := isBahadurEstimate_iff_mem_bahadurSpace.mpr hf
    exact isBahadurEstimate_iff_mem_bahadurSpace.mp
      ⟨hf'.1.const_mul c, fun θ hθ ↦ (hf'.2 θ hθ).const_mul c⟩

/-- Definitional unfolding of `commonL2Submodule`. -/
lemma commonL2Submodule_def (P : Θ → Measure S) (Θ_sub : Set Θ) :
    (commonL2Submodule P Θ_sub : Set (S → ℝ)) = bahadurSpace P Θ_sub := rfl

/-- Membership characterization for `commonL2Submodule`. -/
@[simp, grind =] lemma mem_commonL2Submodule_iff {P : Θ → Measure S} {Θ_sub : Set Θ}
    {h : S → ℝ} : h ∈ commonL2Submodule P Θ_sub ↔ IsBahadurEstimate P Θ_sub h := by
  change h ∈ bahadurSpace P Θ_sub ↔ _
  exact isBahadurEstimate_iff_mem_bahadurSpace.symm

/-- The zero-mean subspace $H_\theta^\perp = \{h \in H : \mathbb{E}_\theta[h] = 0\}$ at
$\theta \in \Theta_{\mathrm{sub}}$. -/
@[expose] def zeroMeanCommonL2 (P : Θ → Measure S) (Θ_sub : Set Θ) {θ : Θ} (hθ : θ ∈ Θ_sub)
    [IsFiniteMeasure (P θ)] : Submodule ℝ (S → ℝ) where
  carrier := {h | h ∈ commonL2Submodule P Θ_sub ∧ ∫ s, h s ∂(P θ) = 0}
  zero_mem' := ⟨zero_mem _, integral_zero S ℝ⟩
  add_mem' {f g} hf hg := ⟨add_mem hf.1 hg.1, by
    have hf' := mem_commonL2Submodule_iff.mp hf.1
    have hg' := mem_commonL2Submodule_iff.mp hg.1
    change ∫ s, (f s + g s) ∂(P θ) = 0
    rw [integral_add ((hf'.2 θ hθ).integrable one_le_two) ((hg'.2 θ hθ).integrable one_le_two),
      hf.2, hg.2, add_zero]⟩
  smul_mem' c {f} hf := ⟨Submodule.smul_mem _ c hf.1, by
    change ∫ s, (c * f s) ∂(P θ) = 0
    rw [integral_const_mul, hf.2, mul_zero]⟩

/-- Definitional unfolding of `zeroMeanCommonL2`. -/
lemma zeroMeanCommonL2_def (P : Θ → Measure S) (Θ_sub : Set Θ) {θ : Θ} (hθ : θ ∈ Θ_sub)
    [IsFiniteMeasure (P θ)] :
    (zeroMeanCommonL2 P Θ_sub hθ : Set (S → ℝ)) =
      {h | h ∈ commonL2Submodule P Θ_sub ∧ ∫ s, h s ∂(P θ) = 0} := rfl

/-- Membership characterization for `zeroMeanCommonL2`. -/
@[simp, grind =] lemma mem_zeroMeanCommonL2_iff {P : Θ → Measure S} {Θ_sub : Set Θ} {θ : Θ}
    (hθ : θ ∈ Θ_sub) [IsFiniteMeasure (P θ)] {h : S → ℝ} :
    h ∈ zeroMeanCommonL2 P Θ_sub hθ ↔
      h ∈ commonL2Submodule P Θ_sub ∧ ∫ s, h s ∂(P θ) = 0 := Iff.rfl

/-- `zeroMeanCommonL2` is a submodule of `commonL2Submodule`. -/
theorem zeroMeanCommonL2_le_commonL2Submodule (P : Θ → Measure S) (Θ_sub : Set Θ) {θ : Θ}
    (hθ : θ ∈ Θ_sub) [IsFiniteMeasure (P θ)] :
    zeroMeanCommonL2 P Θ_sub hθ ≤ commonL2Submodule P Θ_sub := fun _ hh ↦ hh.1

/-- Under mutual absolute continuity on $\Theta_{\mathrm{sub}}$, almost-everywhere equality $f = h$
is invariant across all $P_\theta$ ($\theta \in \Theta_{\mathrm{sub}}$), making the canonical
identification of equivalence classes across $V_\theta = L^2(P_\theta)$ independent of $\theta$. -/
theorem ae_eq_iff_of_mutuallyAC {P : Θ → Measure S} {Θ_sub : Set Θ}
    (hac : ∀ θ₁ ∈ Θ_sub, ∀ θ₂ ∈ Θ_sub, P θ₁ ≪ P θ₂)
    {θ₁ θ₂ : Θ} (hθ₁ : θ₁ ∈ Θ_sub) (hθ₂ : θ₂ ∈ Θ_sub) (f h : S → ℝ) :
    f =ᵐ[P θ₁] h ↔ f =ᵐ[P θ₂] h :=
  ⟨fun h1 ↦ (hac θ₂ hθ₂ θ₁ hθ₁).ae_le h1, fun h2 ↦ (hac θ₁ hθ₁ θ₂ hθ₂).ae_le h2⟩

/-- For $h \in H$, membership in $H_\theta^\perp$ is equivalent to
$L^2(P_\theta)$-orthogonality to all constants, $\langle h, c \rangle_{L^2(P_\theta)} = 0$. -/
theorem mem_zeroMeanCommonL2_iff_inner_const_eq_zero {P : Θ → Measure S} {Θ_sub : Set Θ}
    {θ : Θ} (hθ : θ ∈ Θ_sub) [IsFiniteMeasure (P θ)]
    {h : S → ℝ} (hh : h ∈ commonL2Submodule P Θ_sub) :
    h ∈ zeroMeanCommonL2 P Θ_sub hθ ↔
      ∀ c : ℝ,
        inner ℝ (((mem_commonL2Submodule_iff.mp hh).2 θ hθ).toLp h)
          ((memLp_const c).toLp (fun _ ↦ c)) = 0 := by
  have hh' := mem_commonL2Submodule_iff.mp hh
  have hinner_eq : ∀ c : ℝ,
      inner ℝ ((hh'.2 θ hθ).toLp h) ((memLp_const c).toLp (fun _ ↦ c)) =
        c * ∫ s, h s ∂(P θ) := by
    intro c
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(hh'.2 θ hθ).coeFn_toLp, (memLp_const c).coeFn_toLp] with s hs₁ hs₂
    dsimp only [RCLike.inner_apply]
    rw [hs₁, hs₂, conj_trivial, mul_comm]
  rw [mem_zeroMeanCommonL2_iff]
  refine ⟨fun ⟨_, hint⟩ c ↦ by rw [hinner_eq c, hint, mul_zero], fun hall ↦ ⟨hh, ?_⟩⟩
  have h1 := hall 1
  rw [hinner_eq 1, one_mul] at h1
  exact h1

/-- In $L^2(P_\theta)$, the first-order score span $W_\theta^{(1)}$ splits
orthogonally into $\mathrm{Span}\{1\} \sqcup \mathrm{Span}\{\gamma_\theta^{(1)}\}$ with
$\langle 1, \gamma_\theta^{(1)} \rangle_{L^2(P_\theta)} = 0$, and the orthogonal projection of any
$v \in W_\theta^{(1)}$ onto $(\mathrm{Span}\{1\})^\perp$ is
$(\langle v, \gamma_\theta^{(1)} \rangle / \|\gamma_\theta^{(1)}\|^2) \gamma_\theta^{(1)}$. -/
theorem scoreSpan_one_orthogonal_split {P : ℝ → Measure S} {θ : ℝ} [IsProbabilityMeasure (P θ)]
    {scores : ℕ → Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ (scores 1)) :
    let c1 : Lp ℝ 2 (P θ) :=
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (P θ) Set.univ) (1 : ℝ)
    scoreSpan P θ scores 1 = Submodule.span ℝ {c1} ⊔ Submodule.span ℝ {scores 1} ∧
      ⟪c1, scores 1⟫_ℝ = 0 ∧
      ∀ v ∈ scoreSpan P θ scores 1,
        (Submodule.span ℝ {c1})ᗮ.starProjection v =
          (⟪v, scores 1⟫_ℝ / ‖scores 1‖ ^ 2) • scores 1 := by
  intro c1
  have hsplit : scoreSpan P θ scores 1 = Submodule.span ℝ {c1} ⊔ Submodule.span ℝ {scores 1} := by
    rw [scoreSpan_def, Set.Icc_self, Set.image_singleton, ← Set.singleton_union,
      Submodule.span_union]
  have horth_c1 : ⟪c1, scores 1⟫_ℝ = 0 := by
    rw [L2.inner_indicatorConstLp_one, setIntegral_univ, hP.integral_eq_zero]
  have hproj : ∀ v ∈ scoreSpan P θ scores 1,
      (Submodule.span ℝ {c1})ᗮ.starProjection v =
        (⟪v, scores 1⟫_ℝ / ‖scores 1‖ ^ 2) • scores 1 := by
    intro v hv
    rw [hsplit, Submodule.mem_sup] at hv
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hv
    rw [Submodule.mem_span_singleton] at hw₁ hw₂
    obtain ⟨a, rfl⟩ := hw₁
    obtain ⟨b, rfl⟩ := hw₂
    have hvec :
        (⟪a • c1 + b • scores 1, scores 1⟫_ℝ / ‖scores 1‖ ^ 2) • scores 1 = b • scores 1 := by
      by_cases hsn : ‖scores 1‖ ^ 2 = 0
      · have hs0 : scores 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsn)
        simp [hs0]
      · rw [inner_add_left, inner_smul_left, inner_smul_left, horth_c1,
          real_inner_self_eq_norm_sq]
        simp only [conj_trivial, mul_zero, zero_add]
        rw [mul_div_cancel_right₀ b hsn]
    rw [hvec]
    refine Submodule.eq_starProjection_of_mem_orthogonal' (K := (Submodule.span ℝ {c1})ᗮ)
      ?_ ?_ (add_comm (a • c1) (b • scores 1))
    · rw [Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨r, rfl⟩ := hz
      rw [inner_smul_left, inner_smul_right, horth_c1, mul_zero, mul_zero]
    · rw [Submodule.orthogonal_orthogonal_eq_closure]
      have hfd : FiniteDimensional ℝ (Submodule.span ℝ {c1}) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_singleton c1)
      have hcl : IsClosed (Submodule.span ℝ {c1} : Set (Lp ℝ 2 (P θ))) :=
        Submodule.isClosed_of_finiteDimensional _
      rw [hcl.submodule_topologicalClosure_eq]
      exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton c1))
  exact ⟨hsplit, horth_c1, hproj⟩

end CommonHilbertSpaces

end Papers.arxiv_2607_24890
