module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li,
   Yunxiao Chen, Chengchun Shi, "Learning Perturbations to Extrapolate Your LLM",
   arXiv:2605.13284 (v1), https://arxiv.org/abs/2605.13284. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13284.Model
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fisher Consistency of the Perturbed Score Estimating Equation

This module formalizes Propositions `prop: fisher_consistency` (Appendix B.3, lines 1376–1378;
proof in Appendix C, lines 1473–1501) and `prop: fisher_consistency_2` (Appendix B.2,
lines 1277–1281; proof in Appendix C, lines 1465–1468) of Cen et al. (`arXiv:2605.13284v1`):

* `HasPerturbedDGP`: the two-stage conditional data-generating law under `γ₀ = (θ₀, β₀)` in
  Section 2 (`sec:method`) and Appendix C (`prop: fisher_consistency`), formalized via:
  1. `IsProbabilityMeasure P` and observation measurability,
  2. Measurability of the score, perturbation, and synthetic-generator maps at `γ₀`,
  3. Product factorization of `(X_{<t}, w_t^{(k)}, w̃_t^{(k)})` with latent marginal
     `M.latentMeasure` and independence of the synthetic base noise `ε̃_t^{(k)} ~ M.noiseMeasure`,
  4. Unobserved latent family `w*` matching `(X_{<t}, w_t^{(k)}, w̃_t^{(k)})` in law and
     disintegrating `X_t` against `M.baseCondDensity (M.paramTheta γ₀)` wrt `M.tokenRefMeasure`,
  5. Bochner integrability of observed and candidate-`γ₀` synthetic score terms.
  Because `X̃_t^{(k)}(γ)` depends on the evaluation parameter `γ` via `M.synthToken`,
  `HasPerturbedDGP` implies `𝔼[ψ(γ₀; obs)] = 0` without collapsing `popGrad M μ γ` away from `γ₀`.
* `integral_sampleScoreDiff_eq_zero`, `fisher_consistency`, and `popGrad_eq_zero_of_dgp`:
  unbiasedness of `ψ(γ₀; obs)`, `Ψ_n(γ₀)`, and `∇J(γ₀) = 0` under `HasPerturbedDGP`.
* `fisher_consistency_set` and `fisher_consistency_set_of_dgp`: unbiasedness `∇J(γ*) = 0` and
  `𝔼[Ψ_n(γ*)] = 0` for every `γ* ∈ Γ*`.
* `exists_fisher_consistency_witness`: active non-vacuity instantiation on a normalized 1D
  Gaussian-location model (`d = 1`, `L = 1`, `K = 1`, `r = 1`, `E = EuclideanSpace ℝ (Fin 2)`)
  at `γ₀ = (1, 0)` where `HasPerturbedDGP` holds, `scoreFn` and `sampleScoreDiff` vary non-trivially
  with `γ`, `popGrad μ γ₀ = 0`, yet `popGrad μ 0 ≠ 0`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped InnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2605_13284

/-! ### 1. Two-Stage Conditional Data-Generating Process -/

section PerturbedDGP

variable {E Θ B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {d L K r : ℕ}

private lemma integrable_finset_sum' {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Measurability of `z ↦ z.seq` on `PerturbTrainingObs d L K r`. -/
private lemma measurable_obs_seq :
    Measurable (fun z : PerturbTrainingObs d L K r ↦ z.seq) := by
  have hm_prod : Measurable (@PerturbTrainingObs.toProd d L K r) := comap_measurable _
  have hseq_eq :
      (fun z : PerturbTrainingObs d L K r ↦ z.seq) = Prod.fst ∘ PerturbTrainingObs.toProd := by
    ext z t i
    rw [Function.comp_apply, PerturbTrainingObs.toProd_def]
  rw [hseq_eq]
  exact measurable_fst.comp hm_prod

/-- Measurability of `z ↦ prefixEmb z.seq t` on `PerturbTrainingObs d L K r`. -/
private lemma measurable_obs_prefixEmb {t : Fin L} :
    Measurable (fun z : PerturbTrainingObs d L K r ↦ prefixEmb z.seq t) := by
  refine measurable_pi_iff.mpr fun s ↦ ?_
  have hs : Measurable (fun seq : SeqEmb d L ↦ seq (⟨s.1, Nat.lt_trans s.2 t.2⟩ : Fin L)) :=
    measurable_pi_apply (⟨s.1, Nat.lt_trans s.2 t.2⟩ : Fin L)
  have hpf : (fun z : PerturbTrainingObs d L K r ↦ prefixEmb z.seq t s) =
      (fun seq : SeqEmb d L ↦ seq (⟨s.1, Nat.lt_trans s.2 t.2⟩ : Fin L)) ∘
        (fun z : PerturbTrainingObs d L K r ↦ z.seq) := by
    ext z i
    simp [Function.comp_apply, prefixEmb_apply]
  rw [hpf]
  exact hs.comp measurable_obs_seq

/-- Measurability of `z ↦ z.latent k t` on `PerturbTrainingObs d L K r`. -/
private lemma measurable_obs_latent_step {k : Fin K} {t : Fin L} :
    Measurable (fun z : PerturbTrainingObs d L K r ↦ z.latent k t) := by
  have hm_prod : Measurable (@PerturbTrainingObs.toProd d L K r) := comap_measurable _
  have hlat_eq : (fun z : PerturbTrainingObs d L K r ↦ z.latent) =
      Prod.fst ∘ Prod.snd ∘ PerturbTrainingObs.toProd := by
    ext z k' t' i
    rw [Function.comp_apply, Function.comp_apply, PerturbTrainingObs.toProd_def]
  exact (measurable_pi_apply t).comp ((measurable_pi_apply k).comp (by
    change Measurable (fun z : PerturbTrainingObs d L K r ↦ z.latent)
    rw [hlat_eq]
    exact measurable_fst.comp (measurable_snd.comp hm_prod)))

/-- Measurability of `z ↦ z.tildeLatent k t` on `PerturbTrainingObs d L K r`. -/
private lemma measurable_obs_tildeLatent_step {k : Fin K} {t : Fin L} :
    Measurable (fun z : PerturbTrainingObs d L K r ↦ z.tildeLatent k t) := by
  have hm_prod : Measurable (@PerturbTrainingObs.toProd d L K r) := comap_measurable _
  have htlat_eq : (fun z : PerturbTrainingObs d L K r ↦ z.tildeLatent) =
      Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ PerturbTrainingObs.toProd := by
    ext z k' t' i
    simp only [Function.comp_apply]
    rw [PerturbTrainingObs.toProd_def]
  exact (measurable_pi_apply t).comp ((measurable_pi_apply k).comp (by
    change Measurable (fun z : PerturbTrainingObs d L K r ↦ z.tildeLatent)
    rw [htlat_eq]
    exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hm_prod))))

/-- Measurability of `z ↦ z.tildeNoise k t` on `PerturbTrainingObs d L K r`. -/
private lemma measurable_obs_tildeNoise_step {k : Fin K} {t : Fin L} :
    Measurable (fun z : PerturbTrainingObs d L K r ↦ z.tildeNoise k t) := by
  have hm_prod : Measurable (@PerturbTrainingObs.toProd d L K r) := comap_measurable _
  have htnoise_eq : (fun z : PerturbTrainingObs d L K r ↦ z.tildeNoise) =
      Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ PerturbTrainingObs.toProd := by
    ext z k' t' i
    simp only [Function.comp_apply]
    rw [PerturbTrainingObs.toProd_def]
  exact (measurable_pi_apply t).comp ((measurable_pi_apply k).comp (by
    change Measurable (fun z : PerturbTrainingObs d L K r ↦ z.tildeNoise)
    rw [htnoise_eq]
    exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hm_prod))))

/-- Two-stage conditional data-generating law at parameter `γ₀ = (θ₀, β₀)` (Section 2,
`sec:method`, and Appendix C, `prop: fisher_consistency`, lines 1473–1501):
* `P` is a probability measure and each observation `Z i` is `AEMeasurable` under `P`;
* At `γ₀`, `scoreFn M γ₀ t` is `StronglyMeasurable` and `M.perturbMap (M.paramBeta γ₀) t` and
  `M.synthToken (M.paramTheta γ₀) t` are jointly measurable;
* `(X_{i,<t}, w_{i,t}^{(k)}, w̃_{i,t}^{(k)})` factors as `(law of X_{i,<t}) × p × p` and is
  independent of `ε̃_{i,t}^{(k)} ~ M.noiseMeasure`;
* There exists an unobserved latent family `w*_{i,k,t}` matching `(X_{i,<t}, w_{i,t}^{(k)},
  w̃_{i,t}^{(k)})` in joint law under `P` and disintegrating `X_{i,t}` against
  `M.baseCondDensity (M.paramTheta γ₀)` wrt `M.tokenRefMeasure`;
* Both observed and candidate-`γ₀` synthetic score terms are Bochner-integrable under `P`. -/
def HasPerturbedDGP (M : ContinuousPerturbModel E Θ B d L K r) (γ₀ : E)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (Z : Fin n → Ω → PerturbTrainingObs d L K r) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ i : Fin n, AEMeasurable (Z i) P) ∧
  (∀ t : Fin L, StronglyMeasurable
    (fun q : TokenEmb d × PrefixEmb d t.1 × LatentVec r ↦ scoreFn M γ₀ t q.1 q.2.1 q.2.2)) ∧
  (∀ t : Fin L, Measurable
    (fun q : PrefixEmb d t.1 × LatentVec r ↦ M.perturbMap (M.paramBeta γ₀) t q.2 q.1)) ∧
  (∀ t : Fin L, Measurable
    (fun q : PrefixEmb d t.1 × TokenEmb d ↦ M.synthToken (M.paramTheta γ₀) t q.1 q.2)) ∧
  (∀ (i : Fin n) (k : Fin K) (t : Fin L),
    Measure.map (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, (Z i ω).tildeLatent k t))
      P = (Measure.map (fun ω ↦ prefixEmb (Z i ω).seq t) P).prod
        (M.latentMeasure.prod M.latentMeasure)) ∧
  (∀ (i : Fin n) (k : Fin K) (t : Fin L),
    Measure.map (fun ω ↦ ((prefixEmb (Z i ω).seq t, (Z i ω).latent k t, (Z i ω).tildeLatent k t),
        (Z i ω).tildeNoise k t)) P =
      (Measure.map (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t,
        (Z i ω).tildeLatent k t)) P).prod M.noiseMeasure) ∧
  (∃ wStar : Fin n → Fin K → Fin L → Ω → LatentVec r,
    (∀ (i : Fin n) (k : Fin K) (t : Fin L),
      Measure.map (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, wStar i k t ω)) P =
        Measure.map
          (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, (Z i ω).tildeLatent k t))
          P) ∧
    (∀ (i : Fin n) (k : Fin K) (t : Fin L)
      (φ : TokenEmb d → PrefixEmb d t.1 → LatentVec r → LatentVec r → E),
      Integrable
        (fun ω ↦ φ ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t)
          (wStar i k t ω)) P →
      ∫ ω, φ ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t) (wStar i k t ω)
        ∂P =
        ∫ u, (∫ x,
          M.baseCondDensity (M.paramTheta γ₀) t x
            (u.1 + M.perturbMap (M.paramBeta γ₀) t u.2.2 u.1) •
          φ x u.1 u.2.1 u.2.2 ∂M.tokenRefMeasure)
          ∂(Measure.map
            (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, wStar i k t ω)) P))) ∧
  (∀ (i : Fin n) (k : Fin K) (t : Fin L),
    Integrable
      (fun ω ↦ scoreFn M γ₀ t ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t))
      P) ∧
  (∀ (i : Fin n) (k : Fin K) (t : Fin L),
    Integrable
      (fun ω ↦ scoreFn M γ₀ t (synthObsToken M γ₀ (Z i ω) k t) (prefixEmb (Z i ω).seq t)
        ((Z i ω).latent k t)) P)

/-- Definitional unfolding of `HasPerturbedDGP`. -/
theorem hasPerturbedDGP_def (M : ContinuousPerturbModel E Θ B d L K r) (γ₀ : E)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (Z : Fin n → Ω → PerturbTrainingObs d L K r) :
    HasPerturbedDGP M γ₀ P Z =
      (IsProbabilityMeasure P ∧
      (∀ i : Fin n, AEMeasurable (Z i) P) ∧
      (∀ t : Fin L, StronglyMeasurable
        (fun q : TokenEmb d × PrefixEmb d t.1 × LatentVec r ↦ scoreFn M γ₀ t q.1 q.2.1 q.2.2)) ∧
      (∀ t : Fin L, Measurable
        (fun q : PrefixEmb d t.1 × LatentVec r ↦ M.perturbMap (M.paramBeta γ₀) t q.2 q.1)) ∧
      (∀ t : Fin L, Measurable
        (fun q : PrefixEmb d t.1 × TokenEmb d ↦ M.synthToken (M.paramTheta γ₀) t q.1 q.2)) ∧
      (∀ (i : Fin n) (k : Fin K) (t : Fin L),
        Measure.map (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t,
          (Z i ω).tildeLatent k t)) P =
          (Measure.map (fun ω ↦ prefixEmb (Z i ω).seq t) P).prod
            (M.latentMeasure.prod M.latentMeasure)) ∧
      (∀ (i : Fin n) (k : Fin K) (t : Fin L),
        Measure.map (fun ω ↦ ((prefixEmb (Z i ω).seq t, (Z i ω).latent k t,
          (Z i ω).tildeLatent k t), (Z i ω).tildeNoise k t)) P =
          (Measure.map (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t,
            (Z i ω).tildeLatent k t)) P).prod M.noiseMeasure) ∧
      (∃ wStar : Fin n → Fin K → Fin L → Ω → LatentVec r,
        (∀ (i : Fin n) (k : Fin K) (t : Fin L),
          Measure.map (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, wStar i k t ω)) P =
            Measure.map
              (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, (Z i ω).tildeLatent k t))
              P) ∧
        (∀ (i : Fin n) (k : Fin K) (t : Fin L)
          (φ : TokenEmb d → PrefixEmb d t.1 → LatentVec r → LatentVec r → E),
          Integrable
            (fun ω ↦ φ ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t)
              (wStar i k t ω)) P →
          ∫ ω, φ ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t) (wStar i k t ω)
            ∂P =
            ∫ u, (∫ x,
              M.baseCondDensity (M.paramTheta γ₀) t x
                (u.1 + M.perturbMap (M.paramBeta γ₀) t u.2.2 u.1) •
              φ x u.1 u.2.1 u.2.2 ∂M.tokenRefMeasure)
              ∂(Measure.map
                (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, wStar i k t ω)) P))) ∧
      (∀ (i : Fin n) (k : Fin K) (t : Fin L),
        Integrable
          (fun ω ↦ scoreFn M γ₀ t ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t))
          P) ∧
      (∀ (i : Fin n) (k : Fin K) (t : Fin L),
        Integrable
          (fun ω ↦ scoreFn M γ₀ t (synthObsToken M γ₀ (Z i ω) k t) (prefixEmb (Z i ω).seq t)
            ((Z i ω).latent k t)) P)) := by rfl

/-- Characterization of `HasPerturbedDGP`. -/
@[simp]
theorem hasPerturbedDGP_iff (M : ContinuousPerturbModel E Θ B d L K r) (γ₀ : E)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (Z : Fin n → Ω → PerturbTrainingObs d L K r) :
    HasPerturbedDGP M γ₀ P Z ↔
      IsProbabilityMeasure P ∧
      (∀ i : Fin n, AEMeasurable (Z i) P) ∧
      (∀ t : Fin L, StronglyMeasurable
        (fun q : TokenEmb d × PrefixEmb d t.1 × LatentVec r ↦ scoreFn M γ₀ t q.1 q.2.1 q.2.2)) ∧
      (∀ t : Fin L, Measurable
        (fun q : PrefixEmb d t.1 × LatentVec r ↦ M.perturbMap (M.paramBeta γ₀) t q.2 q.1)) ∧
      (∀ t : Fin L, Measurable
        (fun q : PrefixEmb d t.1 × TokenEmb d ↦ M.synthToken (M.paramTheta γ₀) t q.1 q.2)) ∧
      (∀ (i : Fin n) (k : Fin K) (t : Fin L),
        Measure.map (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t,
          (Z i ω).tildeLatent k t)) P =
          (Measure.map (fun ω ↦ prefixEmb (Z i ω).seq t) P).prod
            (M.latentMeasure.prod M.latentMeasure)) ∧
      (∀ (i : Fin n) (k : Fin K) (t : Fin L),
        Measure.map (fun ω ↦ ((prefixEmb (Z i ω).seq t, (Z i ω).latent k t,
          (Z i ω).tildeLatent k t), (Z i ω).tildeNoise k t)) P =
          (Measure.map (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t,
            (Z i ω).tildeLatent k t)) P).prod M.noiseMeasure) ∧
      (∃ wStar : Fin n → Fin K → Fin L → Ω → LatentVec r,
        (∀ (i : Fin n) (k : Fin K) (t : Fin L),
          Measure.map (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, wStar i k t ω)) P =
            Measure.map
              (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, (Z i ω).tildeLatent k t))
              P) ∧
        (∀ (i : Fin n) (k : Fin K) (t : Fin L)
          (φ : TokenEmb d → PrefixEmb d t.1 → LatentVec r → LatentVec r → E),
          Integrable
            (fun ω ↦ φ ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t)
              (wStar i k t ω)) P →
          ∫ ω, φ ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t) (wStar i k t ω)
            ∂P =
            ∫ u, (∫ x,
              M.baseCondDensity (M.paramTheta γ₀) t x
                (u.1 + M.perturbMap (M.paramBeta γ₀) t u.2.2 u.1) •
              φ x u.1 u.2.1 u.2.2 ∂M.tokenRefMeasure)
              ∂(Measure.map
                (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, wStar i k t ω)) P))) ∧
      (∀ (i : Fin n) (k : Fin K) (t : Fin L),
        Integrable
          (fun ω ↦ scoreFn M γ₀ t ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t))
          P) ∧
      (∀ (i : Fin n) (k : Fin K) (t : Fin L),
        Integrable
          (fun ω ↦ scoreFn M γ₀ t (synthObsToken M γ₀ (Z i ω) k t) (prefixEmb (Z i ω).seq t)
            ((Z i ω).latent k t)) P) := by rfl

/-- Synthetic token expectation disintegration derived from `M.synthToken_map` and independence of
`tildeNoise` under `HasPerturbedDGP`. -/
private lemma integral_synth_scoreFn_eq
    {M : ContinuousPerturbModel E Θ B d L K r} {γ₀ : E}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Z : Fin n → Ω → PerturbTrainingObs d L K r} (hDGP : HasPerturbedDGP M γ₀ P Z)
    (i : Fin n) (k : Fin K) (t : Fin L) :
    ∫ ω, scoreFn M γ₀ t (synthObsToken M γ₀ (Z i ω) k t) (prefixEmb (Z i ω).seq t)
        ((Z i ω).latent k t) ∂P =
      ∫ u, (∫ x,
        M.baseCondDensity (M.paramTheta γ₀) t x
          (u.1 + M.perturbMap (M.paramBeta γ₀) t u.2.2 u.1) •
          scoreFn M γ₀ t x u.1 u.2.1 ∂M.tokenRefMeasure)
        ∂(Measure.map
          (fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, (Z i ω).tildeLatent k t))
          P) := by
  obtain ⟨hP_prob, hZ_aem, hsc_sm, hpm_meas, hst_meas, _, hnoise_law, _, _, hint_syn⟩ := hDGP
  have _ : IsProbabilityMeasure M.noiseMeasure := M.noiseMeasure_isProb
  let π₃ : Ω → PrefixEmb d t.1 × LatentVec r × LatentVec r :=
    fun ω ↦ (prefixEmb (Z i ω).seq t, (Z i ω).latent k t, (Z i ω).tildeLatent k t)
  let π₄ : Ω → (PrefixEmb d t.1 × LatentVec r × LatentVec r) × TokenEmb d :=
    fun ω ↦ (π₃ ω, (Z i ω).tildeNoise k t)
  have hπ₃_aem : AEMeasurable π₃ P :=
    (measurable_obs_prefixEmb.prodMk (measurable_obs_latent_step.prodMk
      measurable_obs_tildeLatent_step)).comp_aemeasurable (hZ_aem i)
  have hπ₄_aem : AEMeasurable π₄ P :=
    hπ₃_aem.prodMk (measurable_obs_tildeNoise_step.comp_aemeasurable (hZ_aem i))
  have _ : IsProbabilityMeasure (Measure.map π₃ P) :=
    (Measure.isProbabilityMeasure_map_iff hπ₃_aem).mpr hP_prob
  let ctxOf : PrefixEmb d t.1 × LatentVec r × LatentVec r → PrefixEmb d t.1 :=
    fun u ↦ u.1 + M.perturbMap (M.paramBeta γ₀) t u.2.2 u.1
  have hctxOf_meas : Measurable ctxOf :=
    measurable_fst.add
      ((hpm_meas t).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  let G : (PrefixEmb d t.1 × LatentVec r × LatentVec r) × TokenEmb d → E := fun q ↦
    scoreFn M γ₀ t (M.synthToken (M.paramTheta γ₀) t (ctxOf q.1) q.2) q.1.1 q.1.2.1
  have hG_sm : StronglyMeasurable G :=
    (hsc_sm t).comp_measurable (((hst_meas t).comp ((hctxOf_meas.comp measurable_fst).prodMk
      measurable_snd)).prodMk ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  have hG_comp :
      (fun ω ↦ scoreFn M γ₀ t (synthObsToken M γ₀ (Z i ω) k t) (prefixEmb (Z i ω).seq t)
        ((Z i ω).latent k t)) = G ∘ π₄ := by
    ext ω; simp [G, π₄, π₃, ctxOf, synthObsToken_def, perturbedPrefix_def]
  have hG_int_map : Integrable G (Measure.map π₄ P) := by
    refine (integrable_map_measure hG_sm.aestronglyMeasurable hπ₄_aem).mpr ?_
    rw [← hG_comp]
    exact hint_syn i k t
  have hG_int_prod : Integrable G ((Measure.map π₃ P).prod M.noiseMeasure) := by
    rwa [← hnoise_law i k t]
  have hstep1 :
      ∫ ω, scoreFn M γ₀ t (synthObsToken M γ₀ (Z i ω) k t) (prefixEmb (Z i ω).seq t)
          ((Z i ω).latent k t) ∂P =
        ∫ u, (∫ ε, G (u, ε) ∂M.noiseMeasure) ∂(Measure.map π₃ P) := by
    rw [hG_comp]
    change ∫ ω, G (π₄ ω) ∂P = _
    rw [← integral_map hπ₄_aem hG_sm.aestronglyMeasurable, hnoise_law i k t,
      integral_prod G hG_int_prod]
  rw [hstep1]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have hsc_u : StronglyMeasurable (fun x : TokenEmb d ↦ scoreFn M γ₀ t x u.1 u.2.1) :=
    (hsc_sm t).comp_measurable (measurable_id.prodMk (measurable_const (a := (u.1, u.2.1))))
  have hs_map := M.synthToken_map (M.paramTheta γ₀) t (ctxOf u)
  let dens : TokenEmb d → ℝ≥0 := fun x ↦
    ⟨M.baseCondDensity (M.paramTheta γ₀) t x (ctxOf u), M.baseCondDensity_nonneg _ _ _ _⟩
  have hdens_meas : Measurable dens := (M.baseCondDensity_measurable _ _ _).subtype_mk
  have hdens_coe :
      (fun x ↦ ENNReal.ofReal (M.baseCondDensity (M.paramTheta γ₀) t x (ctxOf u))) =
        fun x ↦ (dens x : ℝ≥0∞) := by
    ext x
    exact ENNReal.ofReal_eq_coe_nnreal (M.baseCondDensity_nonneg _ _ _ _)
  dsimp only [G]
  rw [← integral_map (M.synthToken_measurable _ _ _).aemeasurable hsc_u.aestronglyMeasurable,
    hs_map, hdens_coe, integral_withDensity_eq_integral_smul hdens_meas]
  rfl

/-- Per-sample score difference unbiasedness under `HasPerturbedDGP` (Appendix C, proof of
`prop: fisher_consistency`, lines 1475–1500): for each sample `i : Fin n`,
`𝔼_{γ₀}[ψ(γ₀; obs_i)] = 0`. -/
theorem integral_sampleScoreDiff_eq_zero
    (M : ContinuousPerturbModel E Θ B d L K r) (γ₀ : E) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (Z : Fin n → Ω → PerturbTrainingObs d L K r)
    (hDGP : HasPerturbedDGP M γ₀ P Z) (i : Fin n) :
    ∫ ω, sampleScoreDiff M γ₀ (Z i ω) ∂P = 0 := by
  have ⟨_, _, _, _, _, _, _, ⟨wStar, hlaw, hobs⟩, hint_obs, hint_syn⟩ := hDGP
  have hterm : ∀ (k : Fin K) (t : Fin L),
      ∫ ω, (scoreFn M γ₀ t ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t) -
        scoreFn M γ₀ t (synthObsToken M γ₀ (Z i ω) k t) (prefixEmb (Z i ω).seq t)
          ((Z i ω).latent k t)) ∂P = 0 := by
    intro k t
    let φ : TokenEmb d → PrefixEmb d t.1 → LatentVec r → LatentVec r → E :=
      fun x ctx w _ ↦ scoreFn M γ₀ t x ctx w
    have heq_obs := hobs i k t φ (hint_obs i k t)
    have heq_syn := integral_synth_scoreFn_eq hDGP i k t
    have heq_int :
        ∫ ω, scoreFn M γ₀ t ((Z i ω).seq t) (prefixEmb (Z i ω).seq t) ((Z i ω).latent k t) ∂P =
          ∫ ω, scoreFn M γ₀ t (synthObsToken M γ₀ (Z i ω) k t) (prefixEmb (Z i ω).seq t)
            ((Z i ω).latent k t) ∂P := by
      rw [heq_obs, heq_syn, hlaw i k t]
    rw [integral_sub (hint_obs i k t) (hint_syn i k t), heq_int, sub_self]
  simp only [sampleScoreDiff_def]
  rw [integral_finset_sum' Finset.univ]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_finset_sum' Finset.univ]
    · exact Finset.sum_eq_zero fun t _ ↦ hterm k t
    · exact fun t _ ↦ (hint_obs i k t).sub (hint_syn i k t)
  · exact fun k _ ↦ integrable_finset_sum' Finset.univ fun t _ ↦
      (hint_obs i k t).sub (hint_syn i k t)

/-- **Proposition `prop: fisher_consistency` (Fisher consistency under identifiability)**:
Under the two-stage conditional data-generating law `HasPerturbedDGP M γ₀ P Z` at parameter
`γ₀ = (θ₀, β₀)`, the empirical estimating function `Ψ_n(γ₀)` has expectation zero:
`𝔼_{γ₀}[Ψ_n(γ₀)] = 0` (Appendix B.3, lines 1376–1378; proof in Appendix C, lines 1473–1501). -/
theorem fisher_consistency (M : ContinuousPerturbModel E Θ B d L K r)
    (γ₀ : E) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (Z : Fin n → Ω → PerturbTrainingObs d L K r)
    (hDGP : HasPerturbedDGP M γ₀ P Z) :
    ∫ ω, empiricalEstimatingEq M γ₀ (fun i ↦ Z i ω) ∂P = 0 := by
  have hint_sample : ∀ i : Fin n, Integrable (fun ω ↦ sampleScoreDiff M γ₀ (Z i ω)) P := by
    obtain ⟨_, _, _, _, _, _, _, _, hint_obs, hint_syn⟩ := hDGP
    intro i
    simp only [sampleScoreDiff_def]
    exact integrable_finset_sum' Finset.univ fun k _ ↦
      integrable_finset_sum' Finset.univ fun t _ ↦
        (hint_obs i k t).sub (hint_syn i k t)
  simp only [empiricalEstimatingEq_def]
  rw [integral_smul, integral_finset_sum' Finset.univ (fun i _ ↦ hint_sample i)]
  have hsum : ∑ i : Fin n, ∫ ω, sampleScoreDiff M γ₀ (Z i ω) ∂P = 0 :=
    Finset.sum_eq_zero fun i _ ↦ integral_sampleScoreDiff_eq_zero M γ₀ P Z hDGP i
  rw [hsum, smul_zero]

/-- Population-level Fisher consistency: if the observation distribution `μ` satisfies
`HasPerturbedDGP` at `γ₀`, then `∇J(γ₀) = 𝔼_μ[ψ(γ₀; obs)] = 0`. -/
theorem popGrad_eq_zero_of_dgp (M : ContinuousPerturbModel E Θ B d L K r)
    (γ₀ : E) (μ : Measure (PerturbTrainingObs d L K r))
    (hDGP : HasPerturbedDGP M γ₀ μ (fun (_ : Fin 1) obs ↦ obs)) :
    popGrad M μ γ₀ = 0 := by
  simpa [popGrad_def] using integral_sampleScoreDiff_eq_zero M γ₀ μ _ hDGP 0

/-- **Proposition `prop: fisher_consistency_2` (Fisher consistency on the stationary set `Γ*`)**:
For every `γ* ∈ Γ* = {γ ∈ Γ : ∇J(γ) = 0}`, the population gradient vanishes (`∇J(γ*) = 0`), and
for any sample `Z` of size `n` whose observations are identically distributed according to `μ`,
the empirical estimating equation is unbiased: `𝔼[Ψ_n(γ*)] = 0` (Appendix B.2, lines 1277–1281;
proof in Appendix C, lines 1465–1468). -/
theorem fisher_consistency_set (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set E) {γStar : E}
    (hmem : γStar ∈ stationarySet M μ Γ)
    (hint : Integrable (sampleScoreDiff M γStar) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (Z : Fin n → Ω → PerturbTrainingObs d L K r)
    (hmeas : ∀ i : Fin n, Measurable (Z i))
    (hident : ∀ i : Fin n, Measure.map (Z i) P = μ) :
    popGrad M μ γStar = 0 ∧ ∫ ω, empiricalEstimatingEq M γStar (fun i ↦ Z i ω) ∂P = 0 := by
  have hpop : popGrad M μ γStar = 0 := (mem_stationarySet_iff.mp hmem).2
  refine ⟨hpop, ?_⟩
  have hint_i : ∀ i : Fin n, Integrable (fun ω ↦ sampleScoreDiff M γStar (Z i ω)) P := by
    intro i
    have hint_map : Integrable (sampleScoreDiff M γStar) (Measure.map (Z i) P) := by
      rwa [hident i]
    exact hint_map.comp_measurable (hmeas i)
  simp only [empiricalEstimatingEq_def]
  rw [integral_smul, integral_finset_sum' Finset.univ (fun i _ ↦ hint_i i)]
  have hsum : ∑ i : Fin n, ∫ ω, sampleScoreDiff M γStar (Z i ω) ∂P = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have haes : AEStronglyMeasurable (sampleScoreDiff M γStar) (Measure.map (Z i) P) := by
      rw [hident i]
      exact hint.aestronglyMeasurable
    rw [← integral_map (hmeas i).aemeasurable haes, hident i]
    rw [popGrad_def] at hpop
    exact hpop
  rw [hsum, smul_zero]

/-- Conditional-DGP counterpart of Proposition `prop: fisher_consistency_2` (Appendix C,
line 1467): for any `γ* ∈ Γ*` at which `Z` follows the two-stage conditional data-generating
law `HasPerturbedDGP M γ* P Z`, both `∇J(γ*) = 0` and `𝔼[Ψ_n(γ*)] = 0`. -/
theorem fisher_consistency_set_of_dgp
    (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r))
    (Γ : Set E) {γStar : E} (hmem : γStar ∈ stationarySet M μ Γ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (Z : Fin n → Ω → PerturbTrainingObs d L K r)
    (hDGP : HasPerturbedDGP M γStar P Z) :
    popGrad M μ γStar = 0 ∧ ∫ ω, empiricalEstimatingEq M γStar (fun i ↦ Z i ω) ∂P = 0 :=
  ⟨(mem_stationarySet_iff.mp hmem).2, fisher_consistency M γStar P Z hDGP⟩

end PerturbedDGP

/-! ### 2. Concrete 1D Gaussian-Location Non-Vacuity Witness -/

section GaussianWitness

private lemma integral_volume_tokenEmb_eq_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : TokenEmb 1 → F) :
    ∫ x : TokenEmb 1, g x ∂volume = ∫ y : ℝ, g (fun _ ↦ y) ∂volume := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have h1 := hmp.integral_comp' (fun y : ℝ ↦ g (fun _ ↦ y))
  have heq : (fun x : TokenEmb 1 ↦ g (fun _ ↦ MeasurableEquiv.funUnique (Fin 1) ℝ x)) = g := by
    ext x; congr 1; ext i; fin_cases i; rfl
  rwa [heq] at h1

private lemma map_pi_gaussianReal_eq_withDensity (m : ℝ) :
    (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (fun ε (_ : Fin 1) ↦ m + ε 0) =
      (volume : Measure (Fin 1 → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianPDFReal m 1 (x 0))) := by
  have hmap : (fun ε : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ m + ε 0) =
      fun ε i ↦ m + ε i := by
    ext ε i; fin_cases i; rfl
  rw [hmap, Measure.pi_map_pi (μ := fun _ : Fin 1 ↦ gaussianReal 0 1)
    (fun _ ↦ (measurable_const_add m).aemeasurable)]
  have hcoord : (fun _ : Fin 1 ↦ (gaussianReal 0 1).map (fun y ↦ m + y)) =
      fun _ ↦ gaussianReal m 1 := by
    ext1 i
    rw [gaussianReal_map_const_add, zero_add]
  rw [hcoord]
  refine Measure.pi_eq (μ := fun _ : Fin 1 ↦ gaussianReal m 1) fun s hs ↦ ?_
  have hpre : (Set.univ.pi s : Set (Fin 1 → ℝ)) =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (s 0) := by
    ext x; simp [Fin.forall_fin_one]
  have hvol := volume_preserving_funUnique (Fin 1) ℝ
  have hlin :
      ∫⁻ a in (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (s 0),
          ENNReal.ofReal (gaussianPDFReal m 1 (a 0)) ∂volume =
        ∫⁻ y in s 0, ENNReal.ofReal (gaussianPDFReal m 1 y) ∂volume :=
    hvol.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun y ↦ ENNReal.ofReal (gaussianPDFReal m 1 y)) (s 0)
  rw [withDensity_apply _ (.univ_pi hs), hpre, hlin, ← withDensity_apply _ (hs 0),
    show (fun y ↦ ENNReal.ofReal (gaussianPDFReal m 1 y)) = gaussianPDF m 1 from rfl,
    ← gaussianReal_of_var_ne_zero m one_ne_zero,
    Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]

/-- Concrete normalized 1D Gaussian-location model (`d = 1`, `L = 1`, `K = 1`, `r = 1`,
`E = EuclideanSpace ℝ (Fin 2)`): `X_0 | θ ~ 𝒩(θ, 1)` with `θ = γ 0`, `β = γ 1`, latent
density `p(w) = 𝒩(0, 1)`, and conditional sampler `synthToken θ _ _ ε = θ + ε`. -/
private noncomputable def gaussianLocationModel :
    ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 1 1 1 1 where
  paramTheta γ := γ 0
  paramBeta γ := γ 1
  tokenRefMeasure := volume
  latentRefMeasure := volume
  noiseMeasure := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
  noiseMeasure_isProb := inferInstance
  baseCondDensity θ _ x _ := gaussianPDFReal θ 1 (x 0)
  baseCondDensity_nonneg θ _ x _ := gaussianPDFReal_nonneg θ 1 (x 0)
  baseCondDensity_measurable θ _ _ :=
    (stronglyMeasurable_gaussianPDFReal θ 1).measurable.comp (measurable_pi_apply 0)
  integral_baseCondDensity θ _ _ := by
    rw [integral_volume_tokenEmb_eq_vec]
    exact integral_gaussianPDFReal_eq_one θ one_ne_zero
  perturbMap _ _ _ ctx := ctx
  latentDensity w := gaussianPDFReal 0 1 (w 0)
  latentDensity_nonneg w := gaussianPDFReal_nonneg 0 1 (w 0)
  latentDensity_measurable :=
    (stronglyMeasurable_gaussianPDFReal 0 1).measurable.comp (measurable_pi_apply 0)
  integral_latentDensity := by
    rw [integral_volume_tokenEmb_eq_vec]
    exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  synthToken θ _ _ ε := fun _ ↦ θ + ε 0
  synthToken_measurable θ _ _ :=
    Measurable.of_eval fun _ ↦ measurable_const.add (measurable_pi_apply 0)
  synthToken_map θ _ _ := map_pi_gaussianReal_eq_withDensity θ

private lemma gaussianLocation_perturbedLogLik (γ : EuclideanSpace ℝ (Fin 2))
    (x : TokenEmb 1) (ctx : PrefixEmb 1 0) (w : LatentVec 1) :
    perturbedLogLik gaussianLocationModel γ 0 x ctx w =
      Real.log ((√(2 * Real.pi))⁻¹) - (x 0 - γ 0) ^ 2 / 2 := by
  simp only [perturbedLogLik_def, gaussianLocationModel, gaussianPDFReal_def, NNReal.coe_one,
    mul_one]
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.log_mul (inv_ne_zero hpi.ne') (Real.exp_ne_zero _), Real.log_exp]
  ring

private lemma gaussianLocation_scoreFn (γ : EuclideanSpace ℝ (Fin 2))
    (x : TokenEmb 1) (ctx : PrefixEmb 1 0) (w : LatentVec 1) :
    scoreFn gaussianLocationModel γ 0 x ctx w = EuclideanSpace.single 0 (x 0 - γ 0) := by
  have heq : (fun γ' ↦ perturbedLogLik gaussianLocationModel γ' 0 x ctx w) =
      fun γ' ↦ Real.log ((√(2 * Real.pi))⁻¹) - (x 0 - γ' 0) ^ 2 * 2⁻¹ := by
    ext γ'
    rw [gaussianLocation_perturbedLogLik, div_eq_mul_inv]
  have hp0 : HasFDerivAt (fun γ' : EuclideanSpace ℝ (Fin 2) ↦ γ' 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) γ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hsub : HasFDerivAt (fun γ' : EuclideanSpace ℝ (Fin 2) ↦ x 0 - γ' 0)
      (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) γ :=
    hp0.const_sub (x 0)
  have hsq := hsub.pow 2
  have hdiv := (hsq.mul_const (2 : ℝ)⁻¹).const_sub (Real.log ((√(2 * Real.pi))⁻¹))
  have hfd : fderiv ℝ (fun γ' ↦ perturbedLogLik gaussianLocationModel γ' 0 x ctx w) γ =
      (x 0 - γ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
    rw [heq, hdiv.fderiv]
    ext v
    simp only [neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  simp only [scoreFn_def, gradVec_def, hfd]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v
  simp [EuclideanSpace.inner_single_left]

private lemma gaussianLocation_sampleScoreDiff (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 1 1 1 1) :
    sampleScoreDiff gaussianLocationModel γ obs =
      EuclideanSpace.single 0 (obs.seq 0 0 - γ 0 - obs.tildeNoise 0 0 0) := by
  rw [sampleScoreDiff_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Finset.sum_singleton, synthObsToken_def, gaussianLocation_scoreFn, gaussianLocation_scoreFn]
  dsimp only [gaussianLocationModel]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  ext v
  simp [EuclideanSpace.inner_single_left]
  ring

/-- Sample space `ℝ × ℝ × ℝ × ℝ × ℝ` carrying `(w, w*, w̃, ε, ε̃)` for the 1D witness. -/
private abbrev GaussianWitnessSpace : Type := ℝ × ℝ × ℝ × ℝ × ℝ

/-- Product standard normal probability measure on `GaussianWitnessSpace`. -/
private noncomputable def gaussianWitnessMeasure : Measure GaussianWitnessSpace :=
  (gaussianReal 0 1).prod
    ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))))

private instance instIsProbabilityMeasureGaussianWitness :
    IsProbabilityMeasure gaussianWitnessMeasure := by
  unfold gaussianWitnessMeasure; infer_instance

private abbrev witnessGamma0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private def gaussianWitnessObs (_ : Fin 1) (ω : GaussianWitnessSpace) :
    PerturbTrainingObs 1 1 1 1 where
  seq _ _ := 1 + ω.2.2.2.1
  latent _ _ _ := ω.1
  tildeLatent _ _ _ := ω.2.2.1
  tildeNoise _ _ _ := ω.2.2.2.2

private def gaussianWitnessWStar (_ : Fin 1) (_ : Fin 1) (_ : Fin 1)
    (ω : GaussianWitnessSpace) : LatentVec 1 :=
  fun _ ↦ ω.2.1

private lemma integrable_gaussianReal_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

private lemma pi_gaussianReal_eq_map :
    (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
      (gaussianReal 0 1).map (fun (y : ℝ) (_ : Fin 1) ↦ y) := by
  refine Measure.pi_eq (μ := fun _ : Fin 1 ↦ gaussianReal 0 1) fun s hs ↦ ?_
  have hm : Measurable (fun (y : ℝ) (_ : Fin 1) ↦ y) := Measurable.of_eval fun _ ↦ measurable_id
  rw [Measure.map_apply hm (.univ_pi hs)]
  have hpre : (fun (y : ℝ) (_ : Fin 1) ↦ y) ⁻¹' (Set.univ.pi s) = s 0 := by
    ext y; simp [Fin.forall_fin_one]
  rw [hpre, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]

private lemma gaussianLocation_latentMeasure_eq :
    gaussianLocationModel.latentMeasure = (gaussianReal 0 1).map (fun y (_ : Fin 1) ↦ y) := by
  have h0 := (map_pi_gaussianReal_eq_withDensity 0).symm
  have hfun : (fun ε : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ (0 : ℝ) + ε 0) = id := by
    ext ε i; fin_cases i; simp
  rw [hfun, Measure.map_id, pi_gaussianReal_eq_map] at h0
  rw [ContinuousPerturbModel.latentMeasure_def]
  exact h0

private lemma gaussianLocation_noiseMeasure_eq :
    gaussianLocationModel.noiseMeasure = (gaussianReal 0 1).map (fun y (_ : Fin 1) ↦ y) :=
  pi_gaussianReal_eq_map

private lemma integral_gaussianReal_shift1_eq_tokenEmb {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ψ : TokenEmb 1 → F) :
    ∫ e : ℝ, ψ (fun _ ↦ 1 + e) ∂(gaussianReal 0 1) =
      ∫ x : TokenEmb 1, gaussianPDFReal 1 1 (x 0) • ψ x ∂volume := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpdf (e : ℝ) : gaussianPDFReal 0 1 e = gaussianPDFReal 1 1 (1 + e) := by
    rw [add_comm 1 e, gaussianPDFReal_add]; simp
  simp_rw [hpdf]
  rw [integral_add_left_eq_self (fun y : ℝ ↦ gaussianPDFReal 1 1 y • ψ (fun _ ↦ y)) 1,
    integral_volume_tokenEmb_eq_vec]

private noncomputable def witnessZeroPrefix : PrefixEmb 1 (0 : Fin 1).1 :=
  prefixEmb (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) 0

private lemma gaussianWitness_law₁ :
    Measure.map (fun ω : GaussianWitnessSpace ↦ (ω.1, ω.2.1)) gaussianWitnessMeasure =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hcomp : (fun ω : GaussianWitnessSpace ↦ (ω.1, ω.2.1)) = Prod.map id Prod.fst := rfl
  rw [gaussianWitnessMeasure, hcomp, ← Measure.map_prod_map _ _ measurable_id measurable_fst,
    Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]

private lemma gaussianWitness_law₂ :
    Measure.map (fun ω : GaussianWitnessSpace ↦ (ω.1, ω.2.2.1)) gaussianWitnessMeasure =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hcomp : (fun ω : GaussianWitnessSpace ↦ (ω.1, ω.2.2.1)) =
      Prod.map id (Prod.fst ∘ Prod.snd) := rfl
  rw [gaussianWitnessMeasure, hcomp,
    ← Measure.map_prod_map _ _ measurable_id (measurable_fst.comp measurable_snd),
    Measure.map_id, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private lemma gaussianWitness_law₃ :
    Measure.map (fun ω : GaussianWitnessSpace ↦ ((ω.1, ω.2.2.1), ω.2.2.2.2))
        gaussianWitnessMeasure =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussianReal 0 1) := by
  let g25 : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.2.1, q.2.2.2)
  have hg25 : g25 = Prod.map id Prod.snd ∘ Prod.snd := by ext q <;> rfl
  have hmg25 : Measurable g25 := by
    rw [hg25]
    exact (measurable_id.prodMap measurable_snd).comp measurable_snd
  have hcomp :
      (fun ω : GaussianWitnessSpace ↦ ((ω.1, ω.2.2.1), ω.2.2.2.2)) =
        MeasurableEquiv.prodAssoc.symm ∘ Prod.map id g25 := by
    ext ω <;> rfl
  have hmap25 : Measure.map g25
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod
        (gaussianReal 0 1)))) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [hg25, ← Measure.map_map (measurable_id.prodMap measurable_snd) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      Measure.map_snd_prod, measure_univ, one_smul]
  rw [gaussianWitnessMeasure, hcomp,
    ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hmg25),
    ← Measure.map_prod_map _ _ measurable_id hmg25, Measure.map_id, hmap25]
  exact (measurePreserving_prodAssoc
    (gaussianReal 0 1) (gaussianReal 0 1) (gaussianReal 0 1)).symm.map_eq

private noncomputable def witnessULift (p : ℝ × ℝ) :
    PrefixEmb 1 (0 : Fin 1).1 × LatentVec 1 × LatentVec 1 :=
  (witnessZeroPrefix, fun _ ↦ p.1, fun _ ↦ p.2)

private lemma witnessULift_measurable : Measurable witnessULift :=
  measurable_const.prodMk ((Measurable.of_eval fun _ ↦ measurable_fst).prodMk
    (Measurable.of_eval fun _ ↦ measurable_snd))

private lemma gaussianWitness_uLiftLaw :
    Measure.map
        (fun ω : GaussianWitnessSpace ↦
          (prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
            (gaussianWitnessObs 0 ω).tildeLatent 0 0))
        gaussianWitnessMeasure =
      Measure.map witnessULift ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hm₂ : Measurable (fun ω : GaussianWitnessSpace ↦ (ω.1, ω.2.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have heq₂ :
      (fun ω : GaussianWitnessSpace ↦
        (prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
          (gaussianWitnessObs 0 ω).tildeLatent 0 0)) =
      witnessULift ∘ (fun ω : GaussianWitnessSpace ↦ (ω.1, ω.2.2.1)) := by
    ext ω : 1
    refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
  rw [heq₂, ← Measure.map_map witnessULift_measurable hm₂, gaussianWitness_law₂]

private lemma gaussianWitness_jointLaw_eq :
    Measure.map
        (fun ω : GaussianWitnessSpace ↦
          (prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
            gaussianWitnessWStar 0 0 0 ω))
        gaussianWitnessMeasure =
      Measure.map
        (fun ω : GaussianWitnessSpace ↦
          (prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
            (gaussianWitnessObs 0 ω).tildeLatent 0 0))
        gaussianWitnessMeasure := by
  have hm₁ : Measurable (fun ω : GaussianWitnessSpace ↦ (ω.1, ω.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have heq₁ :
      (fun ω : GaussianWitnessSpace ↦
        (prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
          gaussianWitnessWStar 0 0 0 ω)) =
      witnessULift ∘ (fun ω : GaussianWitnessSpace ↦ (ω.1, ω.2.1)) := by
    ext ω : 1
    refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
  rw [heq₁, ← Measure.map_map witnessULift_measurable hm₁, gaussianWitness_law₁,
    gaussianWitness_uLiftLaw]

private lemma gaussianWitness_latentProdLaw :
    Measure.map
        (fun ω : GaussianWitnessSpace ↦
          (prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
            (gaussianWitnessObs 0 ω).tildeLatent 0 0))
        gaussianWitnessMeasure =
      (Measure.map (fun ω : GaussianWitnessSpace ↦ prefixEmb (gaussianWitnessObs 0 ω).seq 0)
        gaussianWitnessMeasure).prod
        (gaussianLocationModel.latentMeasure.prod gaussianLocationModel.latentMeasure) := by
  have hpref :
      Measure.map (fun ω : GaussianWitnessSpace ↦ prefixEmb (gaussianWitnessObs 0 ω).seq 0)
        gaussianWitnessMeasure = Measure.dirac witnessZeroPrefix := by
    have hconst :
        (fun ω : GaussianWitnessSpace ↦ prefixEmb (gaussianWitnessObs 0 ω).seq 0) =
          fun _ ↦ witnessZeroPrefix := by
      ext ω s; exact Fin.elim0 s
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  let lMap : ℝ → LatentVec 1 := fun y _ ↦ y
  have hlMap : Measurable lMap := Measurable.of_eval fun _ ↦ measurable_id
  have hcomp : witnessULift = (fun q : PrefixEmb 1 (0 : Fin 1).1 × (ℝ × ℝ) ↦
      (q.1, (lMap q.2.1, lMap q.2.2))) ∘ (fun p : ℝ × ℝ ↦ (witnessZeroPrefix, p)) := rfl
  have hlhs :
      Measure.map witnessULift ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        (Measure.dirac witnessZeroPrefix).prod
          (((gaussianReal 0 1).map lMap).prod ((gaussianReal 0 1).map lMap)) := by
    have hp1 : Measurable (fun p : ℝ × ℝ ↦ (witnessZeroPrefix, p)) :=
      measurable_const.prodMk measurable_id
    have hp2 : Measurable (fun q : PrefixEmb 1 (0 : Fin 1).1 × (ℝ × ℝ) ↦
        (q.1, (lMap q.2.1, lMap q.2.2))) :=
      measurable_fst.prodMk
        (((hlMap.comp measurable_fst).comp measurable_snd).prodMk
          ((hlMap.comp measurable_snd).comp measurable_snd))
    have hdir : Measure.map (fun p : ℝ × ℝ ↦ (witnessZeroPrefix, p))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        (Measure.dirac witnessZeroPrefix).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply hp1 (hs.prod ht)]
      by_cases hw : witnessZeroPrefix ∈ s
      · have hpre : (fun p : ℝ × ℝ ↦ (witnessZeroPrefix, p)) ⁻¹' (s ×ˢ t) = t := by
          ext p; simp [hw]
        rw [hpre, Measure.dirac_apply' _ hs, Set.indicator_of_mem hw, Pi.one_apply, one_mul]
      · have hpre : (fun p : ℝ × ℝ ↦ (witnessZeroPrefix, p)) ⁻¹' (s ×ˢ t) = ∅ := by
          ext p; simp [hw]
        rw [hpre, measure_empty, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hw, zero_mul]
    rw [hcomp, ← Measure.map_map hp2 hp1, hdir]
    change Measure.map (Prod.map id (Prod.map lMap lMap))
        ((Measure.dirac witnessZeroPrefix).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) = _
    rw [← Measure.map_prod_map _ _ measurable_id (hlMap.prodMap hlMap), Measure.map_id,
      ← Measure.map_prod_map _ _ hlMap hlMap]
  rw [gaussianWitness_uLiftLaw, hlhs, hpref, gaussianLocation_latentMeasure_eq]

private lemma gaussianWitness_noiseProdLaw :
    Measure.map
        (fun ω : GaussianWitnessSpace ↦
          ((prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
            (gaussianWitnessObs 0 ω).tildeLatent 0 0),
          (gaussianWitnessObs 0 ω).tildeNoise 0 0))
        gaussianWitnessMeasure =
      (Measure.map
          (fun ω : GaussianWitnessSpace ↦
            (prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
              (gaussianWitnessObs 0 ω).tildeLatent 0 0))
          gaussianWitnessMeasure).prod
        gaussianLocationModel.noiseMeasure := by
  let nMap : ℝ → TokenEmb 1 := fun y _ ↦ y
  have hnMap : Measurable nMap := Measurable.of_eval fun _ ↦ measurable_id
  have hm₃ : Measurable (fun ω : GaussianWitnessSpace ↦ ((ω.1, ω.2.2.1), ω.2.2.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have heq₃ :
      (fun ω : GaussianWitnessSpace ↦
        ((prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
          (gaussianWitnessObs 0 ω).tildeLatent 0 0),
          (gaussianWitnessObs 0 ω).tildeNoise 0 0)) =
      Prod.map witnessULift nMap ∘
        (fun ω : GaussianWitnessSpace ↦ ((ω.1, ω.2.2.1), ω.2.2.2.2)) := by
    ext ω : 1
    refine Prod.ext (Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)) rfl
  rw [heq₃, ← Measure.map_map (witnessULift_measurable.prodMap hnMap) hm₃, gaussianWitness_law₃,
    ← Measure.map_prod_map _ _ witnessULift_measurable hnMap, gaussianWitness_uLiftLaw,
    gaussianLocation_noiseMeasure_eq]

private lemma integral_five_gaussians_coord4 {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (H : ℝ × ℝ → ℝ → F)
    (hint : Integrable (fun ω : GaussianWitnessSpace ↦ H (ω.1, ω.2.1) ω.2.2.2.1)
      gaussianWitnessMeasure) :
    ∫ ω : GaussianWitnessSpace, H (ω.1, ω.2.1) ω.2.2.2.1 ∂gaussianWitnessMeasure =
      ∫ p : ℝ × ℝ, (∫ e : ℝ, H p e ∂(gaussianReal 0 1))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let P₃₄₅ : Measure (ℝ × ℝ × ℝ) :=
    (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))
  have hP_eq : gaussianWitnessMeasure =
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod P₃₄₅) := rfl
  have hmp_assoc : MeasurePreserving MeasurableEquiv.prodAssoc
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod P₃₄₅)
      gaussianWitnessMeasure := by
    rw [hP_eq]
    exact ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  let G : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → F := fun q ↦ H q.1 q.2.2.1
  have hint_assoc : Integrable G (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod P₃₄₅) :=
    (hmp_assoc.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hint
  rw [← hmp_assoc.integral_comp' (fun ω ↦ H (ω.1, ω.2.1) ω.2.2.2.1)]
  change ∫ q, G q ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).prod P₃₄₅) =
    ∫ p, (∫ e, H p e ∂(gaussianReal 0 1)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
  rw [integral_prod G hint_assoc]
  refine integral_congr_ae (Filter.Eventually.mono hint_assoc.prod_right_ae fun p hp ↦ ?_)
  dsimp [G, P₃₄₅] at hp ⊢
  rw [integral_prod _ hp]
  obtain ⟨x₃₀, hx₃₀⟩ := hp.prod_right_ae.exists
  have hq₄ : ∫ q₄ : ℝ × ℝ, H p q₄.1 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ e : ℝ, H p e ∂(gaussianReal 0 1) := by
    rw [integral_prod _ hx₃₀]
    simp only [integral_const, probReal_univ, one_smul]
  change ∫ (_ : ℝ), (∫ q₄ : ℝ × ℝ, H p q₄.1 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
    ∂(gaussianReal 0 1) = ∫ e : ℝ, H p e ∂(gaussianReal 0 1)
  rw [hq₄, integral_const, probReal_univ, one_smul]

private lemma integrable_inner_gaussian_of_coord4
    (H : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (hint : Integrable (fun ω : GaussianWitnessSpace ↦ H (ω.1, ω.2.1) ω.2.2.2.1)
      gaussianWitnessMeasure) :
    Integrable (fun p : ℝ × ℝ ↦ ∫ e : ℝ, H p e ∂(gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let P₃₄₅ : Measure (ℝ × ℝ × ℝ) :=
    (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))
  have hP_eq : gaussianWitnessMeasure =
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod P₃₄₅) := rfl
  have hmp_assoc : MeasurePreserving MeasurableEquiv.prodAssoc
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod P₃₄₅)
      gaussianWitnessMeasure := by
    rw [hP_eq]
    exact ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  let G : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun q ↦ H q.1 q.2.2.1
  have hint_assoc : Integrable G (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod P₃₄₅) :=
    (hmp_assoc.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hint
  refine hint_assoc.integral_prod_left.congr ?_
  refine Filter.Eventually.mono hint_assoc.prod_right_ae fun p hp ↦ ?_
  dsimp [G, P₃₄₅] at hp ⊢
  rw [integral_prod _ hp]
  obtain ⟨x₃₀, hx₃₀⟩ := hp.prod_right_ae.exists
  have hq₄ : ∫ q₄ : ℝ × ℝ, H p q₄.1 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ e : ℝ, H p e ∂(gaussianReal 0 1) := by
    rw [integral_prod _ hx₃₀]
    simp only [integral_const, probReal_univ, one_smul]
  change ∫ (_ : ℝ), (∫ q₄ : ℝ × ℝ, H p q₄.1 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
    ∂(gaussianReal 0 1) = ∫ e : ℝ, H p e ∂(gaussianReal 0 1)
  rw [hq₄, integral_const, probReal_univ, one_smul]

private lemma integral_pushforward_uLift
    (φ : TokenEmb 1 → PrefixEmb 1 (0 : Fin 1).1 → LatentVec 1 → LatentVec 1 →
      EuclideanSpace ℝ (Fin 2))
    (hint : Integrable
      (fun p : ℝ × ℝ ↦ ∫ e : ℝ,
        φ (fun _ ↦ 1 + e) witnessZeroPrefix (fun _ ↦ p.1) (fun _ ↦ p.2) ∂(gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    ∫ p : ℝ × ℝ, (∫ e : ℝ,
        φ (fun _ ↦ 1 + e) witnessZeroPrefix (fun _ ↦ p.1) (fun _ ↦ p.2) ∂(gaussianReal 0 1))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ u : PrefixEmb 1 (0 : Fin 1).1 × LatentVec 1 × LatentVec 1,
        (∫ x : TokenEmb 1,
          gaussianLocationModel.baseCondDensity
            (gaussianLocationModel.paramTheta witnessGamma0) 0 x
            (u.1 + gaussianLocationModel.perturbMap
              (gaussianLocationModel.paramBeta witnessGamma0) 0 u.2.2 u.1) •
            φ x u.1 u.2.1 u.2.2 ∂volume)
        ∂(Measure.map
          (fun p : ℝ × ℝ ↦ (witnessZeroPrefix, (fun _ ↦ p.1 : LatentVec 1),
            (fun _ ↦ p.2 : LatentVec 1)))
          ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  let P₁₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let uLift : ℝ × ℝ → PrefixEmb 1 (0 : Fin 1).1 × LatentVec 1 × LatentVec 1 :=
    fun p ↦ (witnessZeroPrefix, fun _ ↦ p.1, fun _ ↦ p.2)
  let uInv : PrefixEmb 1 (0 : Fin 1).1 × LatentVec 1 × LatentVec 1 → ℝ × ℝ :=
    fun u ↦ (u.2.1 0, u.2.2 0)
  have huLift : Measurable uLift :=
    measurable_const.prodMk ((Measurable.of_eval fun _ ↦ measurable_fst).prodMk
      (Measurable.of_eval fun _ ↦ measurable_snd))
  have huInv : Measurable uInv :=
    ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))
  let K : PrefixEmb 1 (0 : Fin 1).1 × LatentVec 1 × LatentVec 1 → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ ∫ x : TokenEmb 1,
      gaussianLocationModel.baseCondDensity (gaussianLocationModel.paramTheta witnessGamma0) 0 x
        (u.1 + gaussianLocationModel.perturbMap
          (gaussianLocationModel.paramBeta witnessGamma0) 0 u.2.2 u.1) •
        φ x u.1 u.2.1 u.2.2 ∂volume
  have hK_comp : K ∘ uLift =
      fun p : ℝ × ℝ ↦ ∫ e : ℝ,
        φ (fun _ ↦ 1 + e) witnessZeroPrefix (fun _ ↦ p.1) (fun _ ↦ p.2) ∂(gaussianReal 0 1) := by
    ext p : 1
    simp only [Function.comp_apply, K, uLift, gaussianLocationModel, witnessGamma0]
    exact (integral_gaussianReal_shift1_eq_tokenEmb
      (fun x ↦ φ x witnessZeroPrefix (fun _ ↦ p.1) (fun _ ↦ p.2))).symm
  have hK_fact : K = (K ∘ uLift) ∘ uInv := by
    ext u : 1
    simp only [Function.comp_apply, uInv, uLift]
    have h1 : witnessZeroPrefix = u.1 := by ext s; exact Fin.elim0 s
    have h2 : (fun _ : Fin 1 ↦ u.2.1 0) = u.2.1 := by ext i; fin_cases i; rfl
    have h3 : (fun _ : Fin 1 ↦ u.2.2 0) = u.2.2 := by ext i; fin_cases i; rfl
    rw [h1, h2, h3]
  have hmap_inv : Measure.map uInv (Measure.map uLift P₁₂) = P₁₂ := by
    have hinv_id : uInv ∘ uLift = id := by ext p <;> rfl
    rw [Measure.map_map huInv huLift, hinv_id, Measure.map_id]
  have haes : AEStronglyMeasurable K (Measure.map uLift P₁₂) := by
    rw [hK_fact, hK_comp]
    have haes_inv : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ ∫ e : ℝ,
          φ (fun _ ↦ 1 + e) witnessZeroPrefix (fun _ ↦ p.1) (fun _ ↦ p.2) ∂(gaussianReal 0 1))
        (Measure.map uInv (Measure.map uLift P₁₂)) := by
      rw [hmap_inv]
      exact hint.aestronglyMeasurable
    exact haes_inv.comp_measurable huInv
  rw [integral_map huLift.aemeasurable haes]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  exact (congr_fun hK_comp p).symm

private lemma gaussianWitnessObs0_measurable : Measurable (gaussianWitnessObs 0) := by
  have hcomp : PerturbTrainingObs.toProd ∘ gaussianWitnessObs 0 = fun ω : GaussianWitnessSpace ↦
      ((fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ) + ω.2.2.2.1),
       (fun (_ _ _ : Fin 1) ↦ ω.1),
       (fun (_ _ _ : Fin 1) ↦ ω.2.2.1),
       (fun (_ _ _ : Fin 1) ↦ ω.2.2.2.2)) :=
    funext fun ω ↦ PerturbTrainingObs.toProd_def _
  have hprod : Measurable (PerturbTrainingObs.toProd ∘ gaussianWitnessObs 0) := by
    rw [hcomp]
    exact (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_const.add
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_pi_iff.mpr fun _ ↦ measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_pi_iff.mpr fun _ ↦
          measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_pi_iff.mpr fun _ ↦
          measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (gaussianWitnessObs 0)
    (MeasurableSpace.comap (@PerturbTrainingObs.toProd 1 1 1 1) inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact hprod

private lemma gaussianWitness_hasPerturbedDGP :
    HasPerturbedDGP gaussianLocationModel witnessGamma0
      gaussianWitnessMeasure gaussianWitnessObs := by
  let uLift : ℝ × ℝ → PrefixEmb 1 (0 : Fin 1).1 × LatentVec 1 × LatentVec 1 :=
    fun p ↦ (witnessZeroPrefix, fun _ ↦ p.1, fun _ ↦ p.2)
  have huLift : Measurable uLift :=
    measurable_const.prodMk ((Measurable.of_eval fun _ ↦ measurable_fst).prodMk
      (Measurable.of_eval fun _ ↦ measurable_snd))
  have hm₁ : Measurable (fun ω : GaussianWitnessSpace ↦ (ω.1, ω.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hZ_meas : Measurable (gaussianWitnessObs 0) := gaussianWitnessObs0_measurable
  refine ⟨instIsProbabilityMeasureGaussianWitness, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.forall_fin_one.mpr hZ_meas.aemeasurable
  · refine Fin.forall_fin_one.mpr ?_
    have hsc :
        (fun q : TokenEmb 1 × PrefixEmb 1 (0 : Fin 1).1 × LatentVec 1 ↦
          scoreFn gaussianLocationModel witnessGamma0 0 q.1 q.2.1 q.2.2) =
        fun q ↦ ((q.1 0 - 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      ext q v; simp [gaussianLocation_scoreFn, witnessGamma0]
    rw [hsc]
    exact ((((measurable_pi_apply 0).comp measurable_fst).sub_const 1).smul_const
      _).stronglyMeasurable
  · refine Fin.forall_fin_one.mpr ?_
    change Measurable (fun q : PrefixEmb 1 (0 : Fin 1).1 × LatentVec 1 ↦ q.1)
    exact measurable_fst
  · refine Fin.forall_fin_one.mpr ?_
    have hst :
        (fun q : PrefixEmb 1 (0 : Fin 1).1 × TokenEmb 1 ↦
          gaussianLocationModel.synthToken (gaussianLocationModel.paramTheta witnessGamma0) 0
            q.1 q.2) =
        fun q _ ↦ (1 : ℝ) + q.2 0 := by
      ext q i; rfl
    rw [hst]
    exact Measurable.of_eval fun _ ↦
      measurable_const.add ((measurable_pi_apply 0).comp measurable_snd)
  · exact Fin.forall_fin_one.mpr
      (Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr gaussianWitness_latentProdLaw))
  · exact Fin.forall_fin_one.mpr
      (Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr gaussianWitness_noiseProdLaw))
  · refine ⟨gaussianWitnessWStar, ?_, ?_⟩
    · exact Fin.forall_fin_one.mpr
        (Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr gaussianWitness_jointLaw_eq))
    · refine Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr
        fun φ hint ↦ ?_))
      let H : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun p e ↦ φ (fun _ ↦ 1 + e) witnessZeroPrefix (fun _ ↦ p.1) (fun _ ↦ p.2)
      have hmap_u :
          Measure.map
              (fun ω : GaussianWitnessSpace ↦
                (prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
                  gaussianWitnessWStar 0 0 0 ω))
              gaussianWitnessMeasure =
            Measure.map uLift ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        have heq :
            (fun ω : GaussianWitnessSpace ↦
              (prefixEmb (gaussianWitnessObs 0 ω).seq 0, (gaussianWitnessObs 0 ω).latent 0 0,
                gaussianWitnessWStar 0 0 0 ω)) =
            uLift ∘ (fun ω : GaussianWitnessSpace ↦ (ω.1, ω.2.1)) := by
          ext ω : 1
          refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
        rw [heq, ← Measure.map_map huLift hm₁, gaussianWitness_law₁]
      have hint_H : Integrable (fun ω : GaussianWitnessSpace ↦ H (ω.1, ω.2.1) ω.2.2.2.1)
          gaussianWitnessMeasure := by
        convert hint using 1
        ext ω : 1
        dsimp [H, gaussianWitnessObs, gaussianWitnessWStar, witnessZeroPrefix]
        congr 1
        ext s; exact Fin.elim0 s
      have hstep := integral_five_gaussians_coord4 H hint_H
      have hpush := integral_pushforward_uLift φ (integrable_inner_gaussian_of_coord4 H hint_H)
      have hlhs :
          (∫ ω : GaussianWitnessSpace,
            φ ((gaussianWitnessObs 0 ω).seq 0) (prefixEmb (gaussianWitnessObs 0 ω).seq 0)
              ((gaussianWitnessObs 0 ω).latent 0 0) (gaussianWitnessWStar 0 0 0 ω)
            ∂gaussianWitnessMeasure) =
          ∫ ω : GaussianWitnessSpace, H (ω.1, ω.2.1) ω.2.2.2.1 ∂gaussianWitnessMeasure := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp [H, gaussianWitnessObs, gaussianWitnessWStar, witnessZeroPrefix]
        congr 1
        ext s; exact Fin.elim0 s
      have href : gaussianLocationModel.tokenRefMeasure = volume := rfl
      rw [href, hlhs, hstep, hpush, hmap_u]
  · refine Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr ?_))
    have hscore :
        (fun ω : GaussianWitnessSpace ↦
          scoreFn gaussianLocationModel witnessGamma0 0 ((gaussianWitnessObs 0 ω).seq 0)
            (prefixEmb (gaussianWitnessObs 0 ω).seq 0) ((gaussianWitnessObs 0 ω).latent 0 0)) =
        fun ω : GaussianWitnessSpace ↦
          ω.2.2.2.1 • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      ext ω : 1
      rw [gaussianLocation_scoreFn]
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
      ext v
      simp [gaussianWitnessObs, EuclideanSpace.inner_single_left]
    rw [hscore]
    exact ((((integrable_gaussianReal_id.comp_fst _).comp_snd _).comp_snd _).comp_snd _).smul_const
      _
  · refine Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr ?_))
    have hscore :
        (fun ω : GaussianWitnessSpace ↦
          scoreFn gaussianLocationModel witnessGamma0 0
            (synthObsToken gaussianLocationModel witnessGamma0 (gaussianWitnessObs 0 ω) 0 0)
            (prefixEmb (gaussianWitnessObs 0 ω).seq 0) ((gaussianWitnessObs 0 ω).latent 0 0)) =
        fun ω : GaussianWitnessSpace ↦
          ω.2.2.2.2 • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      ext ω : 1
      rw [gaussianLocation_scoreFn]
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
      ext v
      simp [synthObsToken_def, gaussianLocationModel, gaussianWitnessObs,
        EuclideanSpace.inner_single_left]
    rw [hscore]
    exact ((((integrable_gaussianReal_id.comp_snd _).comp_snd _).comp_snd _).comp_snd _).smul_const
      _

/-- **Non-vacuity witness**: a concrete normalized 1D Gaussian-location model (`d = 1`, `L = 1`,
`K = 1`, `r = 1`, `E = EuclideanSpace ℝ (Fin 2)`) and probability space `(Ω, P)` such that:
1. `HasPerturbedDGP M γ₀ P Z` holds at `γ₀ = (1, 0) ≠ 0`;
2. `scoreFn M γ₀ 0` is non-zero pointwise whenever `x 0 ≠ γ₀ 0`;
3. `sampleScoreDiff M γ₀ (Z 0 ω)` is non-zero at a concrete outcome `ω : Ω`;
4. `∫ ω, sampleScoreDiff M γ₀ (Z 0 ω) ∂P = 0` and
   `∫ ω, empiricalEstimatingEq M γ₀ (fun i ↦ Z i ω) ∂P = 0`;
5. `∃ γ, popGrad M (P.map (Z 0)) γ ≠ 0` (confirming `popGrad` varies non-trivially with `γ`). -/
theorem exists_fisher_consistency_witness :
    ∃ (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 1 1 1 1)
      (γ₀ : EuclideanSpace ℝ (Fin 2))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Fin 1 → Ω → PerturbTrainingObs 1 1 1 1),
      IsProbabilityMeasure P ∧
      HasPerturbedDGP M γ₀ P Z ∧
      (∀ (x : TokenEmb 1) (ctx : PrefixEmb 1 0) (w : LatentVec 1),
        x 0 ≠ γ₀ 0 → scoreFn M γ₀ 0 x ctx w ≠ 0) ∧
      (∃ ω : Ω, sampleScoreDiff M γ₀ (Z 0 ω) ≠ 0) ∧
      (∫ ω, sampleScoreDiff M γ₀ (Z 0 ω) ∂P = 0) ∧
      (∫ ω, empiricalEstimatingEq M γ₀ (fun i ↦ Z i ω) ∂P = 0) ∧
      (∃ γ : EuclideanSpace ℝ (Fin 2), popGrad M (P.map (Z 0)) γ ≠ 0) := by
  refine ⟨gaussianLocationModel, witnessGamma0, GaussianWitnessSpace, inferInstance,
    gaussianWitnessMeasure, gaussianWitnessObs, instIsProbabilityMeasureGaussianWitness,
    gaussianWitness_hasPerturbedDGP, ?_, ?_, ?_, ?_, ?_⟩
  · intro x ctx w hx hzero
    rw [gaussianLocation_scoreFn] at hzero
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪EuclideanSpace.single 0 1, v⟫_ℝ) hzero
    exact hx (sub_eq_zero.mp (by simpa [EuclideanSpace.inner_single_left, witnessGamma0] using h0))
  · refine ⟨(0, 0, 0, 1, 0), fun hzero ↦ ?_⟩
    rw [gaussianLocation_sampleScoreDiff] at hzero
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪EuclideanSpace.single 0 1, v⟫_ℝ) hzero
    simp [gaussianWitnessObs] at h0
  · exact integral_sampleScoreDiff_eq_zero gaussianLocationModel witnessGamma0
      gaussianWitnessMeasure gaussianWitnessObs gaussianWitness_hasPerturbedDGP 0
  · exact fisher_consistency gaussianLocationModel witnessGamma0
      gaussianWitnessMeasure gaussianWitnessObs gaussianWitness_hasPerturbedDGP
  · refine ⟨0, fun hzero ↦ ?_⟩
    have hscore : sampleScoreDiff gaussianLocationModel 0 =
        fun obs ↦ (obs.seq 0 0 - obs.tildeNoise 0 0 0) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext obs v
      rw [gaussianLocation_sampleScoreDiff]
      fin_cases v <;> simp [EuclideanSpace.single, sub_zero]
    have hmeas_obs : Measurable (sampleScoreDiff gaussianLocationModel 0) := by
      rw [hscore]
      have hseq : Measurable (fun obs : PerturbTrainingObs 1 1 1 1 ↦ obs.seq 0 0) :=
        (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp measurable_obs_seq)
      exact (hseq.sub ((measurable_pi_apply 0).comp measurable_obs_tildeNoise_step)).smul_const _
    have hm4 : Measurable (fun ω : GaussianWitnessSpace ↦ ω.2.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hm5 : Measurable (fun ω : GaussianWitnessSpace ↦ ω.2.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hint4 : Integrable (fun ω : GaussianWitnessSpace ↦ ω.2.2.2.1) gaussianWitnessMeasure :=
      (((integrable_gaussianReal_id.comp_fst _).comp_snd _).comp_snd _).comp_snd _
    have hint5 : Integrable (fun ω : GaussianWitnessSpace ↦ ω.2.2.2.2) gaussianWitnessMeasure :=
      (((integrable_gaussianReal_id.comp_snd _).comp_snd _).comp_snd _).comp_snd _
    have hm3_law :
        Measure.map (Prod.snd : GaussianWitnessSpace → ℝ × ℝ × ℝ × ℝ) gaussianWitnessMeasure =
          (gaussianReal 0 1).prod ((gaussianReal 0 1).prod
            ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
      rw [gaussianWitnessMeasure, Measure.map_snd_prod, measure_univ, one_smul]
    have hm4_law :
        Measure.map (Prod.snd ∘ Prod.snd : GaussianWitnessSpace → ℝ × ℝ × ℝ)
            gaussianWitnessMeasure =
          (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [← Measure.map_map measurable_snd measurable_snd, hm3_law,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hm5_law :
        Measure.map (Prod.snd ∘ Prod.snd ∘ Prod.snd : GaussianWitnessSpace → ℝ × ℝ)
            gaussianWitnessMeasure =
          (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [← Measure.map_map measurable_snd (measurable_snd.comp measurable_snd), hm4_law,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hmap4 : gaussianWitnessMeasure.map (fun ω : GaussianWitnessSpace ↦ ω.2.2.2.1) =
        gaussianReal 0 1 := by
      change Measure.map (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) gaussianWitnessMeasure = _
      rw [← Measure.map_map measurable_fst
          (measurable_snd.comp (measurable_snd.comp measurable_snd)),
        hm5_law, Measure.map_fst_prod, measure_univ, one_smul]
    have hmap5 : gaussianWitnessMeasure.map (fun ω : GaussianWitnessSpace ↦ ω.2.2.2.2) =
        gaussianReal 0 1 := by
      change Measure.map (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) gaussianWitnessMeasure = _
      rw [← Measure.map_map measurable_snd
          (measurable_snd.comp (measurable_snd.comp measurable_snd)),
        hm5_law, Measure.map_snd_prod, measure_univ, one_smul]
    have he4 : ∫ ω : GaussianWitnessSpace, ω.2.2.2.1 ∂gaussianWitnessMeasure = 0 := by
      change ∫ ω : GaussianWitnessSpace, id ω.2.2.2.1 ∂gaussianWitnessMeasure = 0
      rw [← integral_map hm4.aemeasurable measurable_id.aestronglyMeasurable, hmap4]
      exact integral_id_gaussianReal
    have he5 : ∫ ω : GaussianWitnessSpace, ω.2.2.2.2 ∂gaussianWitnessMeasure = 0 := by
      change ∫ ω : GaussianWitnessSpace, id ω.2.2.2.2 ∂gaussianWitnessMeasure = 0
      rw [← integral_map hm5.aemeasurable measurable_id.aestronglyMeasurable, hmap5]
      exact integral_id_gaussianReal
    have hadd : Integrable (fun ω : GaussianWitnessSpace ↦ (1 : ℝ) + ω.2.2.2.1)
        gaussianWitnessMeasure :=
      (integrable_const 1).add hint4
    have hval : popGrad gaussianLocationModel
        (gaussianWitnessMeasure.map (gaussianWitnessObs 0)) 0 =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      rw [popGrad_def, integral_map gaussianWitnessObs0_measurable.aemeasurable
        hmeas_obs.aestronglyMeasurable]
      simp_rw [hscore, gaussianWitnessObs]
      rw [integral_smul_const, integral_sub hadd hint5,
        integral_add (integrable_const 1) hint4, integral_const, probReal_univ,
        smul_eq_mul, mul_one, he4, he5, add_zero, sub_zero, one_smul]
    rw [hval] at hzero
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp [EuclideanSpace.single] at h0

end GaussianWitness

end Papers.arxiv_2605_13284
