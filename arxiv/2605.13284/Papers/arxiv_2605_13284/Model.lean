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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Continuous Perturbation Autoregressive Model and Estimating Equations

This module formalizes the core mathematical objects of Section 2 (`sec:method`), Section 3
(`sec:theory`), and Appendix B.1 (`subsec: additional_expla_method`) of Cen et al.
(`arXiv:2605.13284v1`):

* Token embeddings in `ℝ^d`, prefixes `X_{<t}`, full sequences `X_{≤L}`, latent perturbations
  `w ∈ ℝ^r`, base autoregressive conditional density `P_θ(x | X_{<t} + T_β(w | X_{<t}))`
  (nonnegative and normalized to integral `1` wrt `tokenRefMeasure`), contextual perturbation map
  `T_β(w | X_{<t})`, normalized latent density `p(w)` wrt `latentRefMeasure`, and conditional
  synthetic token generator `synthToken` realizing `P_θ(· | ctx)`.
* Candidate-parameter synthetic token `X̃_t^{(k)}(γ)` generated via `synthObsToken`, reflecting
  Algorithm 1 (`alg:enpretrain_pro`, line 375) and Appendix B.1 (line 1211).
* Score vector `s_t(γ; x, X_{<t}, w) = ∇_γ log P_θ(x | X_{<t} + T_β(w | X_{<t}))` via the Riesz
  gradient `gradVec` of the Fréchet derivative.
* Stop-gradient per-sample log-likelihood contrast `ℓ(γ; obs)` (`sampleLogLikDiffAt`,
  `sampleLogLikDiff`), per-sample estimating function `ψ(γ; obs)` (`sampleScoreDiff`), empirical
  training objective `ℒ_n(γ)` (`corpusObjectiveAt`, `corpusObjective`), and empirical estimating
  equation `Ψ_n(γ)` (`empiricalEstimatingEq`).
* Exact gradient identity `∇_γ ℒ_n(γ) = n • Ψ_n(γ)` linking Algorithm 1 (`alg:enpretrain_pro`)
  and Equation (2) (`eqn: def_estimate_eqn`).
* Population objective `J(γ)`, gradient `∇J(γ)`, Hessian `H(γ)`, stationary set `Γ*`, and
  set distance `d(γ, Γ*) = Metric.infDist γ Γ*`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2605_13284

/-! ### 1. Embeddings, Prefixes, and Normalized Model Specification -/

/-- A token embedding vector in ambient dimension `d`. -/
abbrev TokenEmb (d : ℕ) : Type := Fin d → ℝ

/-- A sequence of `L` token embeddings `X_{≤L} ∈ ℝ^{d × L}`. -/
abbrev SeqEmb (d L : ℕ) : Type := Fin L → TokenEmb d

/-- A prefix `X_{<t} ∈ ℝ^{d × t}` of length `t`. -/
abbrev PrefixEmb (d t : ℕ) : Type := Fin t → TokenEmb d

/-- A low-dimensional latent perturbation vector `w ∈ ℝ^r`. -/
abbrev LatentVec (r : ℕ) : Type := Fin r → ℝ

/-- Extract the length-`t` prefix `X_{<t}` from a sequence `X_{≤L}` at step `t : Fin L`. -/
def prefixEmb {d L : ℕ} (X : SeqEmb d L) (t : Fin L) : PrefixEmb d t.1 :=
  fun s ↦ X ⟨s.1, Nat.lt_trans s.2 t.2⟩

theorem prefixEmb_def {d L : ℕ} (X : SeqEmb d L) (t : Fin L) :
    prefixEmb X t = fun s ↦ X ⟨s.1, Nat.lt_trans s.2 t.2⟩ := by rfl

@[simp]
theorem prefixEmb_apply {d L : ℕ} (X : SeqEmb d L) (t : Fin L) (s : Fin t.1) :
    prefixEmb X t s = X ⟨s.1, Nat.lt_trans s.2 t.2⟩ := by rfl

/-- Specification of a normalized continuous-perturbation autoregressive language model with
parameter space `E` decomposed via projections `paramTheta : E → Θ` and `paramBeta : E → B`,
normalized conditional density `baseCondDensity θ t x ctx` wrt `tokenRefMeasure`, perturbation map
`perturbMap β t w ctx`, normalized latent density `latentDensity w` wrt `latentRefMeasure`, and
measurable conditional generator `synthToken θ t ctx` pushing `noiseMeasure` forward to
`P_θ(· | ctx)`. -/
structure ContinuousPerturbModel (E Θ B : Type*) (d L K r : ℕ) where
  /-- Extract the base language-model parameter `θ` from `γ = (θ, β)`. -/
  paramTheta : E → Θ
  /-- Extract the perturbation-network parameter `β` from `γ = (θ, β)`. -/
  paramBeta : E → B
  /-- Reference measure for token embeddings `x ∈ ℝ^d`. -/
  tokenRefMeasure : Measure (TokenEmb d)
  /-- Reference measure for latent perturbation vectors `w ∈ ℝ^r`. -/
  latentRefMeasure : Measure (LatentVec r)
  /-- Base probability measure for synthetic sampling noise `ε̃ ∈ ℝ^d`. -/
  noiseMeasure : Measure (TokenEmb d)
  /-- The synthetic noise measure is a probability measure. -/
  noiseMeasure_isProb : IsProbabilityMeasure noiseMeasure
  /-- Conditional density `P_θ(x | ctx)` of the next token embedding `x` given perturbed prefix. -/
  baseCondDensity : Θ → ∀ t : Fin L, TokenEmb d → PrefixEmb d t.1 → ℝ
  /-- Nonnegativity of `baseCondDensity`. -/
  baseCondDensity_nonneg : ∀ θ t x ctx, 0 ≤ baseCondDensity θ t x ctx
  /-- Measurability of `x ↦ baseCondDensity θ t x ctx`. -/
  baseCondDensity_measurable : ∀ θ t ctx, Measurable (fun x ↦ baseCondDensity θ t x ctx)
  /-- Unit-integral normalization `∫ x, P_θ(x | ctx) ∂tokenRefMeasure = 1`. -/
  integral_baseCondDensity : ∀ θ t ctx, ∫ x, baseCondDensity θ t x ctx ∂tokenRefMeasure = 1
  /-- Contextual perturbation map `T_β(w | ctx)` applied to prefix `ctx` and latent `w`. -/
  perturbMap : B → ∀ t : Fin L, LatentVec r → PrefixEmb d t.1 → PrefixEmb d t.1
  /-- Pre-specified density `p(w)` of the latent perturbation variable `w ∈ ℝ^r`. -/
  latentDensity : LatentVec r → ℝ
  /-- Nonnegativity of `latentDensity`. -/
  latentDensity_nonneg : ∀ w, 0 ≤ latentDensity w
  /-- Measurability of `latentDensity`. -/
  latentDensity_measurable : Measurable latentDensity
  /-- Unit-integral normalization `∫ w, p(w) ∂latentRefMeasure = 1`. -/
  integral_latentDensity : ∫ w, latentDensity w ∂latentRefMeasure = 1
  /-- Conditional generator mapping `(θ, t, ctx, ε̃)` to a draw from `P_θ(· | ctx)`. -/
  synthToken : Θ → ∀ t : Fin L, PrefixEmb d t.1 → TokenEmb d → TokenEmb d
  /-- Measurability of `ε̃ ↦ synthToken θ t ctx ε̃`. -/
  synthToken_measurable : ∀ θ t ctx, Measurable (synthToken θ t ctx)
  /-- The generator pushes `noiseMeasure` forward to `tokenRefMeasure.withDensity P_θ(· | ctx)`. -/
  synthToken_map : ∀ θ t ctx,
    noiseMeasure.map (synthToken θ t ctx) =
      tokenRefMeasure.withDensity (fun x ↦ ENNReal.ofReal (baseCondDensity θ t x ctx))

/-- Latent perturbation distribution `p(w) d(latentRefMeasure)` induced by `M`. -/
noncomputable def ContinuousPerturbModel.latentMeasure {E Θ B : Type*} {d L K r : ℕ}
    (M : ContinuousPerturbModel E Θ B d L K r) : Measure (LatentVec r) :=
  M.latentRefMeasure.withDensity (fun w ↦ ENNReal.ofReal (M.latentDensity w))

theorem ContinuousPerturbModel.latentMeasure_def {E Θ B : Type*} {d L K r : ℕ}
    (M : ContinuousPerturbModel E Θ B d L K r) :
    M.latentMeasure =
      M.latentRefMeasure.withDensity (fun w ↦ ENNReal.ofReal (M.latentDensity w)) := by rfl

/-- Conditional token probability distribution `P_θ(x | ctx) d(tokenRefMeasure)` induced by `M`. -/
noncomputable def ContinuousPerturbModel.tokenMeasure {E Θ B : Type*} {d L K r : ℕ}
    (M : ContinuousPerturbModel E Θ B d L K r) (θ : Θ) (t : Fin L) (ctx : PrefixEmb d t.1) :
    Measure (TokenEmb d) :=
  M.tokenRefMeasure.withDensity (fun x ↦ ENNReal.ofReal (M.baseCondDensity θ t x ctx))

theorem ContinuousPerturbModel.tokenMeasure_def {E Θ B : Type*} {d L K r : ℕ}
    (M : ContinuousPerturbModel E Θ B d L K r) (θ : Θ) (t : Fin L) (ctx : PrefixEmb d t.1) :
    M.tokenMeasure θ t ctx =
      M.tokenRefMeasure.withDensity (fun x ↦ ENNReal.ofReal (M.baseCondDensity θ t x ctx)) := by rfl

/-- A single training observation `(X_{≤L}, {w_t^{(k)}}, {w̃_t^{(k)}}, {ε̃_t^{(k)}})` in
Algorithm 1 (`alg:enpretrain_pro`) and Equation (1) (`eqn: def_psi`), carrying auxiliary
noise `ε̃_t^{(k)}` so the synthetic token `X̃_t^{(k)}(γ)` depends on candidate `γ = (θ, β)`. -/
structure PerturbTrainingObs (d L K r : ℕ) where
  /-- Observed token embedding sequence `X_{≤L}`. -/
  seq : SeqEmb d L
  /-- Primary latent perturbation draws `w_t^{(k)}`. -/
  latent : Fin K → Fin L → LatentVec r
  /-- Auxiliary latent perturbation draws `w̃_t^{(k)}` for synthetic generation. -/
  tildeLatent : Fin K → Fin L → LatentVec r
  /-- Auxiliary base noise draws `ε̃_t^{(k)}` realizing `X̃_t^{(k)}(γ)`. -/
  tildeNoise : Fin K → Fin L → TokenEmb d

/-- Canonical product measurable structure on `PerturbTrainingObs d L K r`. -/
def PerturbTrainingObs.toProd {d L K r : ℕ} (obs : PerturbTrainingObs d L K r) :
    SeqEmb d L × (Fin K → Fin L → LatentVec r) × (Fin K → Fin L → LatentVec r) ×
      (Fin K → Fin L → TokenEmb d) :=
  (obs.seq, obs.latent, obs.tildeLatent, obs.tildeNoise)

theorem PerturbTrainingObs.toProd_def {d L K r : ℕ} (obs : PerturbTrainingObs d L K r) :
    obs.toProd = (obs.seq, obs.latent, obs.tildeLatent, obs.tildeNoise) := by rfl

instance instMeasurableSpacePerturbTrainingObs (d L K r : ℕ) :
    MeasurableSpace (PerturbTrainingObs d L K r) :=
  MeasurableSpace.comap PerturbTrainingObs.toProd inferInstance

/-- Perturbed prefix embedding `X_{<t} + T_β(w | X_{<t})` appearing in Algorithm 1
(`alg:enpretrain_pro`, line 370) and Algorithm 2 (`alg:enpretrain_pro_inference`, line 404). -/
def perturbedPrefix {E Θ B : Type*} {d L K r : ℕ} (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (t : Fin L) (w : LatentVec r) (ctx : PrefixEmb d t.1) : PrefixEmb d t.1 :=
  ctx + M.perturbMap (M.paramBeta γ) t w ctx

theorem perturbedPrefix_def {E Θ B : Type*} {d L K r : ℕ}
    (M : ContinuousPerturbModel E Θ B d L K r) (γ : E) (t : Fin L) (w : LatentVec r)
    (ctx : PrefixEmb d t.1) :
    perturbedPrefix M γ t w ctx = ctx + M.perturbMap (M.paramBeta γ) t w ctx := by rfl

/-- Synthetic token embedding `X̃_t^{(k)}(γ) ~ P_θ(· | X_{<t} + T_β(w̃_t^{(k)} | X_{<t}))`
generated at candidate parameter `γ = (θ, β)` (Algorithm 1 line 375 and Appendix B.1 line 1211). -/
def synthObsToken {E Θ B : Type*} {d L K r : ℕ} (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (obs : PerturbTrainingObs d L K r) (k : Fin K) (t : Fin L) : TokenEmb d :=
  M.synthToken (M.paramTheta γ) t
    (perturbedPrefix M γ t (obs.tildeLatent k t) (prefixEmb obs.seq t)) (obs.tildeNoise k t)

theorem synthObsToken_def {E Θ B : Type*} {d L K r : ℕ}
    (M : ContinuousPerturbModel E Θ B d L K r) (γ : E) (obs : PerturbTrainingObs d L K r)
    (k : Fin K) (t : Fin L) :
    synthObsToken M γ obs k t =
      M.synthToken (M.paramTheta γ) t
        (perturbedPrefix M γ t (obs.tildeLatent k t) (prefixEmb obs.seq t))
        (obs.tildeNoise k t) := by rfl

/-! ### 2. Riesz Gradient, Score Function, and Estimating Equations -/

section RieszGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Riesz gradient vector `∇f(γ) ∈ E` of a scalar function `f : E → ℝ` on a real Hilbert space
`E`, defined via the Riesz representation of `fderiv ℝ f γ`. -/
noncomputable def gradVec (f : E → ℝ) (γ : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f γ)

theorem gradVec_def (f : E → ℝ) (γ : E) :
    gradVec f γ = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f γ) := by rfl

@[simp]
theorem inner_gradVec (f : E → ℝ) (γ v : E) :
    ⟪gradVec f γ, v⟫_ℝ = fderiv ℝ f γ v := by
  simp [gradVec_def]

theorem gradVec_add {f g : E → ℝ} {γ : E}
    (hf : DifferentiableAt ℝ f γ) (hg : DifferentiableAt ℝ g γ) :
    gradVec (fun x ↦ f x + g x) γ = gradVec f γ + gradVec g γ := by
  simp only [gradVec_def]
  have hfd : fderiv ℝ (fun x ↦ f x + g x) γ = fderiv ℝ f γ + fderiv ℝ g γ :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [hfd, map_add]

theorem gradVec_sub {f g : E → ℝ} {γ : E}
    (hf : DifferentiableAt ℝ f γ) (hg : DifferentiableAt ℝ g γ) :
    gradVec (fun x ↦ f x - g x) γ = gradVec f γ - gradVec g γ := by
  simp only [gradVec_def]
  have hfd : fderiv ℝ (fun x ↦ f x - g x) γ = fderiv ℝ f γ - fderiv ℝ g γ :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [hfd, map_sub]

theorem gradVec_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {γ : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) γ) :
    gradVec (fun x ↦ ∑ i ∈ s, f i x) γ = ∑ i ∈ s, gradVec (f i) γ := by
  simp only [gradVec_def]
  have hfd : fderiv ℝ (fun x ↦ ∑ i ∈ s, f i x) γ = ∑ i ∈ s, fderiv ℝ (f i) γ :=
    (HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt).fderiv
  rw [hfd, map_sum]

end RieszGradient

section ModelObjectives

variable {E Θ B : Type*} {d L K r : ℕ}

/-- Perturbed log-likelihood `log P_θ(x | ctx + T_β(w | ctx))` at parameter `γ`. -/
noncomputable def perturbedLogLik (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (t : Fin L) (x : TokenEmb d) (ctx : PrefixEmb d t.1) (w : LatentVec r) : ℝ :=
  Real.log (M.baseCondDensity (M.paramTheta γ) t x (perturbedPrefix M γ t w ctx))

theorem perturbedLogLik_def (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (t : Fin L) (x : TokenEmb d) (ctx : PrefixEmb d t.1) (w : LatentVec r) :
    perturbedLogLik M γ t x ctx w =
      Real.log (M.baseCondDensity (M.paramTheta γ) t x (perturbedPrefix M γ t w ctx)) := by rfl

/-- Stop-gradient per-sample log-likelihood contrast `ℓ(γ; obs)` with synthetic token
`X̃_t^{(k)}(γSg)` evaluated at `γSg`:
`∑_{k, t} { log P_θ(X_t | X_{<t} + T_β(w_t^{(k)} | X_{<t}))
  - log P_θ(X̃_t^{(k)}(γSg) | X_{<t} + T_β(w_t^{(k)} | X_{<t})) }`. -/
noncomputable def sampleLogLikDiffAt (M : ContinuousPerturbModel E Θ B d L K r)
    (γSg γ : E) (obs : PerturbTrainingObs d L K r) : ℝ :=
  ∑ k : Fin K, ∑ t : Fin L,
    (perturbedLogLik M γ t (obs.seq t) (prefixEmb obs.seq t) (obs.latent k t) -
      perturbedLogLik M γ t (synthObsToken M γSg obs k t) (prefixEmb obs.seq t) (obs.latent k t))

theorem sampleLogLikDiffAt_def (M : ContinuousPerturbModel E Θ B d L K r)
    (γSg γ : E) (obs : PerturbTrainingObs d L K r) :
    sampleLogLikDiffAt M γSg γ obs =
      ∑ k : Fin K, ∑ t : Fin L,
        (perturbedLogLik M γ t (obs.seq t) (prefixEmb obs.seq t) (obs.latent k t) -
          perturbedLogLik M γ t (synthObsToken M γSg obs k t)
            (prefixEmb obs.seq t) (obs.latent k t)) := by rfl

/-- Per-sample log-likelihood contrast `ℓ(γ; obs) := sampleLogLikDiffAt M γ γ obs`
(Section 3, `sec:theory`, lines 462–466). -/
noncomputable def sampleLogLikDiff (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (obs : PerturbTrainingObs d L K r) : ℝ :=
  sampleLogLikDiffAt M γ γ obs

theorem sampleLogLikDiff_def (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (obs : PerturbTrainingObs d L K r) :
    sampleLogLikDiff M γ obs = sampleLogLikDiffAt M γ γ obs := by rfl

/-- Stop-gradient empirical training objective `ℒ_n(γ)` evaluated with synthetic draws at `γSg`. -/
noncomputable def corpusObjectiveAt (M : ContinuousPerturbModel E Θ B d L K r)
    (γSg γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) : ℝ :=
  ∑ i : Fin n, sampleLogLikDiffAt M γSg γ (corpus i)

theorem corpusObjectiveAt_def (M : ContinuousPerturbModel E Θ B d L K r)
    (γSg γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) :
    corpusObjectiveAt M γSg γ corpus = ∑ i : Fin n, sampleLogLikDiffAt M γSg γ (corpus i) := by rfl

/-- Empirical training objective `ℒ_n(γ) = ∑_{i=1}^n ℓ(γ; obs_i)` from Algorithm 1
(`alg:enpretrain_pro`). -/
noncomputable def corpusObjective (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) : ℝ :=
  corpusObjectiveAt M γ γ corpus

theorem corpusObjective_def (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) :
    corpusObjective M γ corpus = corpusObjectiveAt M γ γ corpus := by rfl

/-- Population objective `J(γ) := 𝔼[ℓ(γ; obs)]` (Section 3, line 469). -/
noncomputable def popObjective (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ : E) : ℝ :=
  ∫ obs, sampleLogLikDiff M γ obs ∂μ

theorem popObjective_def (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ : E) :
    popObjective M μ γ = ∫ obs, sampleLogLikDiff M γ obs ∂μ := by rfl

end ModelObjectives

section ScoreAndEstimatingEq

variable {E Θ B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {d L K r : ℕ}

/-- Score vector `s_t(γ; x, X_{<t}, w) = ∇_γ log P_θ(x | X_{<t} + T_β(w | X_{<t}))`
(Appendix B.1, `subsec: additional_expla_method`). -/
noncomputable def scoreFn (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (t : Fin L) (x : TokenEmb d) (ctx : PrefixEmb d t.1) (w : LatentVec r) : E :=
  gradVec (fun γ' ↦ perturbedLogLik M γ' t x ctx w) γ

theorem scoreFn_def (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (t : Fin L) (x : TokenEmb d) (ctx : PrefixEmb d t.1) (w : LatentVec r) :
    scoreFn M γ t x ctx w = gradVec (fun γ' ↦ perturbedLogLik M γ' t x ctx w) γ := by rfl

/-- Per-sample estimating function `ψ(γ; obs)` (Equation (1), `eqn: def_psi`):
`∑_{k, t} { s_t(γ; X_t, X_{<t}, w_t^{(k)}) - s_t(γ; X̃_t^{(k)}(γ), X_{<t}, w_t^{(k)}) }`. -/
noncomputable def sampleScoreDiff (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (obs : PerturbTrainingObs d L K r) : E :=
  ∑ k : Fin K, ∑ t : Fin L,
    (scoreFn M γ t (obs.seq t) (prefixEmb obs.seq t) (obs.latent k t) -
      scoreFn M γ t (synthObsToken M γ obs k t) (prefixEmb obs.seq t) (obs.latent k t))

theorem sampleScoreDiff_def (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (obs : PerturbTrainingObs d L K r) :
    sampleScoreDiff M γ obs =
      ∑ k : Fin K, ∑ t : Fin L,
        (scoreFn M γ t (obs.seq t) (prefixEmb obs.seq t) (obs.latent k t) -
          scoreFn M γ t (synthObsToken M γ obs k t)
            (prefixEmb obs.seq t) (obs.latent k t)) := by rfl

/-- **Exact stop-gradient identity (per observation)**: differentiating `γ' ↦ ℓ(γSg = γ, γ'; obs)`
at `γ' = γ` recovers `ψ(γ; obs)` (Appendix B.1, line 1235). -/
theorem gradVec_sampleLogLikDiffAt_eq_sampleScoreDiff
    (M : ContinuousPerturbModel E Θ B d L K r) {γ : E} {obs : PerturbTrainingObs d L K r}
    (hdiff_obs : ∀ (k : Fin K) (t : Fin L),
      DifferentiableAt ℝ
        (fun γ' ↦ perturbedLogLik M γ' t (obs.seq t) (prefixEmb obs.seq t) (obs.latent k t)) γ)
    (hdiff_syn : ∀ (k : Fin K) (t : Fin L),
      DifferentiableAt ℝ
        (fun γ' ↦ perturbedLogLik M γ' t (synthObsToken M γ obs k t)
          (prefixEmb obs.seq t) (obs.latent k t)) γ) :
    gradVec (fun γ' ↦ sampleLogLikDiffAt M γ γ' obs) γ = sampleScoreDiff M γ obs := by
  simp only [sampleLogLikDiffAt_def, sampleScoreDiff_def, scoreFn_def]
  rw [gradVec_sum Finset.univ]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [gradVec_sum Finset.univ]
    · exact Finset.sum_congr rfl fun t _ ↦ gradVec_sub (hdiff_obs k t) (hdiff_syn k t)
    · exact fun t _ ↦ (hdiff_obs k t).sub (hdiff_syn k t)
  · exact fun k _ ↦ DifferentiableAt.fun_sum fun t _ ↦ (hdiff_obs k t).sub (hdiff_syn k t)

/-- Empirical estimating function `Ψ_n(γ) = n⁻¹ ∑_{i=1}^n ψ(γ; obs_i)` from Equation (2)
(`eqn: def_estimate_eqn`). -/
noncomputable def empiricalEstimatingEq (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, sampleScoreDiff M γ (corpus i)

theorem empiricalEstimatingEq_def (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) :
    empiricalEstimatingEq M γ corpus =
      (n : ℝ)⁻¹ • ∑ i : Fin n, sampleScoreDiff M γ (corpus i) := by rfl

/-- **Exact stop-gradient identity (corpus level)**: `∇_{γ'} ℒ_n(γSg = γ, γ')|_{γ'=γ} = n • Ψ_n(γ)`
for `n ≥ 1` (Appendix B.1, line 1238). -/
theorem gradVec_corpusObjectiveAt_eq_nsmul_empiricalEstimatingEq
    (M : ContinuousPerturbModel E Θ B d L K r) {γ : E} {n : ℕ} (hn : n ≠ 0)
    (corpus : Fin n → PerturbTrainingObs d L K r)
    (hdiff_obs : ∀ (i : Fin n) (k : Fin K) (t : Fin L),
      DifferentiableAt ℝ
        (fun γ' ↦
          perturbedLogLik M γ' t ((corpus i).seq t)
            (prefixEmb (corpus i).seq t) ((corpus i).latent k t)) γ)
    (hdiff_syn : ∀ (i : Fin n) (k : Fin K) (t : Fin L),
      DifferentiableAt ℝ
        (fun γ' ↦
          perturbedLogLik M γ' t (synthObsToken M γ (corpus i) k t)
            (prefixEmb (corpus i).seq t) ((corpus i).latent k t)) γ) :
    gradVec (fun γ' ↦ corpusObjectiveAt M γ γ' corpus) γ =
      (n : ℝ) • empiricalEstimatingEq M γ corpus := by
  have hdiff_i : ∀ i : Fin n,
      DifferentiableAt ℝ (fun γ' ↦ sampleLogLikDiffAt M γ γ' (corpus i)) γ :=
    fun i ↦ DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun t _ ↦
      (hdiff_obs i k t).sub (hdiff_syn i k t)
  simp only [corpusObjectiveAt_def, empiricalEstimatingEq_def]
  rw [gradVec_sum Finset.univ (fun i _ ↦ hdiff_i i)]
  have hsum : ∑ i : Fin n, gradVec (fun γ' ↦ sampleLogLikDiffAt M γ γ' (corpus i)) γ =
      ∑ i : Fin n, sampleScoreDiff M γ (corpus i) :=
    Finset.sum_congr rfl fun i _ ↦
      gradVec_sampleLogLikDiffAt_eq_sampleScoreDiff M (hdiff_obs i) (hdiff_syn i)
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [hsum, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Population gradient `∇J(γ) := 𝔼[ψ(γ; obs)]` (Section 3, line 470). -/
noncomputable def popGrad (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ : E) : E :=
  ∫ obs, sampleScoreDiff M γ obs ∂μ

theorem popGrad_def (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ : E) :
    popGrad M μ γ = ∫ obs, sampleScoreDiff M γ obs ∂μ := by rfl

/-- Population Hessian `H(γ) := 𝔼[∇_γ ψ(γ; obs)]` as a continuous linear operator `E →L[ℝ] E`
(Section 3, line 472). -/
noncomputable def popHessian (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ : E) : E →L[ℝ] E :=
  ∫ obs, fderiv ℝ (fun γ' ↦ sampleScoreDiff M γ' obs) γ ∂μ

theorem popHessian_def (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ : E) :
    popHessian M μ γ = ∫ obs, fderiv ℝ (fun γ' ↦ sampleScoreDiff M γ' obs) γ ∂μ := by rfl

/-- Stationary parameter set `Γ* := {γ ∈ Γ : ∇J(γ) = 0}` (Section 3, line 475). -/
def stationarySet (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set E) : Set E :=
  {γ ∈ Γ | popGrad M μ γ = 0}

theorem stationarySet_def (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set E) :
    stationarySet M μ Γ = {γ ∈ Γ | popGrad M μ γ = 0} := by rfl

@[simp]
theorem mem_stationarySet_iff {M : ContinuousPerturbModel E Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set E} {γ : E} :
    γ ∈ stationarySet M μ Γ ↔ γ ∈ Γ ∧ popGrad M μ γ = 0 := by rfl

/-- **Assumption `ass: compact` (Compactness, Section 3, lines 487–490)**:
the trainable parameter set `Γ` is compact, and the stationary set `Γ* = {γ ∈ Γ : ∇J(γ) = 0}`
is contained in `interior Γ`. -/
def AssCompact (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set E) : Prop :=
  IsCompact Γ ∧ stationarySet M μ Γ ⊆ interior Γ

theorem assCompact_def (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set E) :
    AssCompact M μ Γ = (IsCompact Γ ∧ stationarySet M μ Γ ⊆ interior Γ) := by rfl

@[simp]
theorem assCompact_iff {M : ContinuousPerturbModel E Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set E} :
    AssCompact M μ Γ ↔ IsCompact Γ ∧ stationarySet M μ Γ ⊆ interior Γ := by rfl

end ScoreAndEstimatingEq

/-! ### 3. Parameter-Set Distance -/

section SetDistance

variable {E : Type*} [PseudoMetricSpace E]

/-- Distance `d(γ, Γ*) := inf_{γ* ∈ Γ*} ‖γ - γ*‖` formalized via `Metric.infDist`
(Section 3, line 480). -/
noncomputable def paramSetDist (γ : E) (ΓStar : Set E) : ℝ :=
  Metric.infDist γ ΓStar

theorem paramSetDist_def (γ : E) (ΓStar : Set E) :
    paramSetDist γ ΓStar = Metric.infDist γ ΓStar := by rfl

@[simp]
theorem paramSetDist_nonneg (γ : E) (ΓStar : Set E) :
    0 ≤ paramSetDist γ ΓStar :=
  Metric.infDist_nonneg

theorem paramSetDist_eq_zero_of_mem {γ : E} {ΓStar : Set E} (h : γ ∈ ΓStar) :
    paramSetDist γ ΓStar = 0 :=
  Metric.infDist_zero_of_mem h

theorem paramSetDist_le_dist_of_mem {γ γStar : E} {ΓStar : Set E} (h : γStar ∈ ΓStar) :
    paramSetDist γ ΓStar ≤ dist γ γStar :=
  Metric.infDist_le_dist_of_mem h

end SetDistance

/-! ### 4. Training with Optional Debiasing (`alg:enpretrain_pro`) and Inference
    (`alg:enpretrain_pro_inference`) -/

section Algorithms

variable {E Θ B : Type*} {d L K r : ℕ}

/-- Stop-gradient per-sample log-likelihood term in Algorithm 1 (`alg:enpretrain_pro`,
lines 371–384) parameterized by `debias : Bool` and synthetic evaluation point `γSg`. -/
noncomputable def sampleLogLikWithDebiasAt (M : ContinuousPerturbModel E Θ B d L K r)
    (debias : Bool) (γSg γ : E) (obs : PerturbTrainingObs d L K r) : ℝ :=
  ∑ k : Fin K, ∑ t : Fin L,
    (perturbedLogLik M γ t (obs.seq t) (prefixEmb obs.seq t) (obs.latent k t) -
      if debias then
        perturbedLogLik M γ t (synthObsToken M γSg obs k t) (prefixEmb obs.seq t) (obs.latent k t)
      else 0)

theorem sampleLogLikWithDebiasAt_def (M : ContinuousPerturbModel E Θ B d L K r)
    (debias : Bool) (γSg γ : E) (obs : PerturbTrainingObs d L K r) :
    sampleLogLikWithDebiasAt M debias γSg γ obs =
      ∑ k : Fin K, ∑ t : Fin L,
        (perturbedLogLik M γ t (obs.seq t) (prefixEmb obs.seq t) (obs.latent k t) -
          if debias then
            perturbedLogLik M γ t (synthObsToken M γSg obs k t)
              (prefixEmb obs.seq t) (obs.latent k t)
          else 0) := by rfl

/-- Per-sample log-likelihood term in Algorithm 1 (`alg:enpretrain_pro`, lines 371–384)
parameterized by `debias : Bool`. -/
noncomputable def sampleLogLikWithDebias (M : ContinuousPerturbModel E Θ B d L K r)
    (debias : Bool) (γ : E) (obs : PerturbTrainingObs d L K r) : ℝ :=
  sampleLogLikWithDebiasAt M debias γ γ obs

theorem sampleLogLikWithDebias_def (M : ContinuousPerturbModel E Θ B d L K r)
    (debias : Bool) (γ : E) (obs : PerturbTrainingObs d L K r) :
    sampleLogLikWithDebias M debias γ obs = sampleLogLikWithDebiasAt M debias γ γ obs := by rfl

@[simp]
theorem sampleLogLikWithDebiasAt_true_eq (M : ContinuousPerturbModel E Θ B d L K r)
    (γSg γ : E) (obs : PerturbTrainingObs d L K r) :
    sampleLogLikWithDebiasAt M true γSg γ obs = sampleLogLikDiffAt M γSg γ obs := by rfl

@[simp]
theorem sampleLogLikWithDebias_true_eq (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (obs : PerturbTrainingObs d L K r) :
    sampleLogLikWithDebias M true γ obs = sampleLogLikDiff M γ obs := by rfl

/-- Stop-gradient corpus-level Algorithm 1 (`alg:enpretrain_pro`, line 384) objective `ℒ(γ)`. -/
noncomputable def corpusObjectiveWithDebiasAt (M : ContinuousPerturbModel E Θ B d L K r)
    (debias : Bool) (γSg γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) : ℝ :=
  ∑ i : Fin n, sampleLogLikWithDebiasAt M debias γSg γ (corpus i)

theorem corpusObjectiveWithDebiasAt_def (M : ContinuousPerturbModel E Θ B d L K r)
    (debias : Bool) (γSg γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) :
    corpusObjectiveWithDebiasAt M debias γSg γ corpus =
      ∑ i : Fin n, sampleLogLikWithDebiasAt M debias γSg γ (corpus i) := by rfl

/-- Corpus-level Algorithm 1 (`alg:enpretrain_pro`, line 384) training objective `ℒ(γ)`
parameterized by `debias : Bool`. -/
noncomputable def corpusObjectiveWithDebias (M : ContinuousPerturbModel E Θ B d L K r)
    (debias : Bool) (γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) : ℝ :=
  corpusObjectiveWithDebiasAt M debias γ γ corpus

theorem corpusObjectiveWithDebias_def (M : ContinuousPerturbModel E Θ B d L K r)
    (debias : Bool) (γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) :
    corpusObjectiveWithDebias M debias γ corpus =
      corpusObjectiveWithDebiasAt M debias γ γ corpus := by rfl

@[simp]
theorem corpusObjectiveWithDebiasAt_true_eq (M : ContinuousPerturbModel E Θ B d L K r)
    (γSg γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) :
    corpusObjectiveWithDebiasAt M true γSg γ corpus = corpusObjectiveAt M γSg γ corpus := by rfl

@[simp]
theorem corpusObjectiveWithDebias_true_eq (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) :
    corpusObjectiveWithDebias M true γ corpus = corpusObjective M γ corpus := by rfl

/-- When `debias = false`, `corpusObjectiveWithDebias` reduces to the un-debiased observed
log-likelihood sum `∑_{i,k,t} log P_θ(X_{i,t} | X_{i,<t} + T_β(w_{i,t}^{(k)} | X_{i,<t}))`. -/
theorem corpusObjectiveWithDebias_false_eq (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) {n : ℕ} (corpus : Fin n → PerturbTrainingObs d L K r) :
    corpusObjectiveWithDebias M false γ corpus =
      ∑ i : Fin n, ∑ k : Fin K, ∑ t : Fin L,
        perturbedLogLik M γ t ((corpus i).seq t)
          (prefixEmb (corpus i).seq t) ((corpus i).latent k t) := by
  simp [corpusObjectiveWithDebias_def, corpusObjectiveWithDebiasAt_def,
    sampleLogLikWithDebiasAt_def]

/-- Gradient identity for Algorithm 1 (`alg:enpretrain_pro`) with `debias = true`:
`∇_{γ'} ℒ(γSg = γ, γ')|_{γ'=γ} = n • Ψ_n(γ)`. -/
theorem gradVec_corpusObjectiveWithDebiasAt_true
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : ContinuousPerturbModel E Θ B d L K r) {γ : E} {n : ℕ} (hn : n ≠ 0)
    (corpus : Fin n → PerturbTrainingObs d L K r)
    (hdiff_obs : ∀ (i : Fin n) (k : Fin K) (t : Fin L),
      DifferentiableAt ℝ
        (fun γ' ↦
          perturbedLogLik M γ' t ((corpus i).seq t)
            (prefixEmb (corpus i).seq t) ((corpus i).latent k t)) γ)
    (hdiff_syn : ∀ (i : Fin n) (k : Fin K) (t : Fin L),
      DifferentiableAt ℝ
        (fun γ' ↦
          perturbedLogLik M γ' t (synthObsToken M γ (corpus i) k t)
            (prefixEmb (corpus i).seq t) ((corpus i).latent k t)) γ) :
    gradVec (fun γ' ↦ corpusObjectiveWithDebiasAt M true γ γ' corpus) γ =
      (n : ℝ) • empiricalEstimatingEq M γ corpus := by
  simpa [corpusObjectiveWithDebiasAt_true_eq] using
    gradVec_corpusObjectiveAt_eq_nsmul_empiricalEstimatingEq M hn corpus hdiff_obs hdiff_syn

/-- Single-step marginal predictive density at position `t` in Algorithm 2
(`alg:enpretrain_pro_inference`, lines 402–405):
`∫ w, p(w) * P_θ(x | X_{<t} + T_β(w | X_{<t})) d(latentRefMeasure)(w)`. -/
noncomputable def inferenceStepDensity (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (t : Fin L) (ctx : PrefixEmb d t.1) (x : TokenEmb d) : ℝ :=
  ∫ w, M.latentDensity w *
    M.baseCondDensity (M.paramTheta γ) t x (perturbedPrefix M γ t w ctx) ∂M.latentRefMeasure

theorem inferenceStepDensity_def (M : ContinuousPerturbModel E Θ B d L K r)
    (γ : E) (t : Fin L) (ctx : PrefixEmb d t.1) (x : TokenEmb d) :
    inferenceStepDensity M γ t ctx x =
      ∫ w, M.latentDensity w *
        M.baseCondDensity (M.paramTheta γ) t x (perturbedPrefix M γ t w ctx)
        ∂M.latentRefMeasure := by rfl

/-- Autoregressive step of Algorithm 2 (`alg:enpretrain_pro_inference`, lines 403–407): given a
prefix `ctx` of length `t.1`, latent draw `w`, and sampled next token embedding `x`, form the
extended prefix `ctx'` of length `t.1 + 1` by appending `x`. -/
def appendTokenEmb {d t : ℕ} (ctx : PrefixEmb d t) (x : TokenEmb d) : PrefixEmb d (t + 1) :=
  fun s ↦ if h : s.1 < t then ctx ⟨s.1, h⟩ else x

theorem appendTokenEmb_def {d t : ℕ} (ctx : PrefixEmb d t) (x : TokenEmb d) :
    appendTokenEmb ctx x = fun s ↦ if h : s.1 < t then ctx ⟨s.1, h⟩ else x := by rfl

@[simp]
theorem appendTokenEmb_castSucc {d t : ℕ} (ctx : PrefixEmb d t) (x : TokenEmb d)
    (s : Fin t) :
    appendTokenEmb ctx x s.castSucc = ctx s := by
  simp [appendTokenEmb_def, s.isLt]

@[simp]
theorem appendTokenEmb_last {d t : ℕ} (ctx : PrefixEmb d t) (x : TokenEmb d) :
    appendTokenEmb ctx x (Fin.last t) = x := by
  simp [appendTokenEmb_def]

end Algorithms

end Papers.arxiv_2605_13284
