module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38725.Defs

/-!
# Operational Joint and Separate Source–Channel Code Models and Nonasymptotic Bounds

Operational coding structures and non-asymptotic achievability/converse bound formulas for
`arXiv:2609.38725v2` under standard Lean axioms:

1. **Non-asymptotic achievability and converse kernels**: `achievabilityKernel`,
   `altAchievabilityKernel`, `nonasymptoticAchievabilityBound`, `conditionalConverseTerm`, and
   `nonasymptoticConverseBound`.
2. **Operational joint and separate source–channel codes**: deterministic and general randomized
   joint source–channel codes (`DeterministicJSCCCode`, `RandomizedJSCCCode`,
   `ExistsDeterministicJSCCCode`, `ExistsJSCCCode`), fixed-length source codes
   (`DeterministicSourceCode`), fixed-length channel codes (`DeterministicChannelCode`, an
   abbreviation for `InformationTheory.ChannelBlockCode`, with BLEC metrics
   `blecChannelSuccessProb`, `blecChannelErrorProb`, and `IsAdmissibleChannelCode`), and
   symmetrized separate source–channel codes (`symmetrizedSSCCCode`) concatenated through an
   independent uniform permutation.

## Main declarations

- `Papers.arxiv_2609_38725.achievabilityKernel`,
  `Papers.arxiv_2609_38725.nonasymptoticAchievabilityBound`,
  `Papers.arxiv_2609_38725.conditionalConverseTerm`,
  `Papers.arxiv_2609_38725.nonasymptoticConverseBound`
- `Papers.arxiv_2609_38725.DeterministicJSCCCode`,
  `Papers.arxiv_2609_38725.RandomizedJSCCCode`,
  `Papers.arxiv_2609_38725.DeterministicSourceCode`,
  `Papers.arxiv_2609_38725.DeterministicChannelCode` (reusing
  `InformationTheory.ChannelBlockCode`),
  `Papers.arxiv_2609_38725.blecChannelSuccessProb`,
  `Papers.arxiv_2609_38725.blecChannelErrorProb`,
  `Papers.arxiv_2609_38725.IsAdmissibleChannelCode`,
  `Papers.arxiv_2609_38725.symmetrizedSSCCCode`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section II-C, Problem Formulation (Table `\label{tab:parameters}`, $(d, \epsilon, n, k)$ codes),
- Section III–IV non-asymptotic bound expressions, and
- Section V separate coding architecture.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Non-asymptotic achievability and converse bound kernels -/

/-- Conditional excess-distortion integrand
$\Psi_j(\upsilon; d) = \frac{1 - \rho}{1 + (2^{m j} - 1) \rho}$ of the random GMS–BLEC coding
scheme when `j` blocks are unerased and the covering probability is `ρ`. -/
def achievabilityKernel (m j : ℕ) (ρ : ℝ) : ℝ :=
  (1 - ρ) / (1 + ((2 : ℝ) ^ (m * j) - 1) * ρ)

lemma achievabilityKernel_def (m j : ℕ) (ρ : ℝ) :
    achievabilityKernel m j ρ = (1 - ρ) / (1 + ((2 : ℝ) ^ (m * j) - 1) * ρ) :=
  rfl

/-- Looser one-shot specialization integrand $\overline{\Psi}_j(\upsilon; d) = \frac{1}{1 + 2^{mj}
\rho}$ used for comparison with general Poisson-matching bounds. -/
def altAchievabilityKernel (m j : ℕ) (ρ : ℝ) : ℝ :=
  1 / (1 + (2 : ℝ) ^ (m * j) * ρ)

lemma altAchievabilityKernel_def (m j : ℕ) (ρ : ℝ) :
    altAchievabilityKernel m j ρ = 1 / (1 + (2 : ℝ) ^ (m * j) * ρ) :=
  rfl

/-- Non-asymptotic JSCC achievability bound $A_n(k)$ summing over `0 ≤ j ≤ n` the product of
`erasureCountPMF p j` with the source-energy expectation of `achievabilityKernel`. -/
def nonasymptoticAchievabilityBound (m n k : ℕ) (p : Fin n → ℝ) (σ d : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    erasureCountPMF p j *
      ∫ υ in Ioi (0 : ℝ), sourceEnergyPDF k υ * achievabilityKernel m j (sphericalCapProb k σ d υ)

lemma nonasymptoticAchievabilityBound_def (m n k : ℕ) (p : Fin n → ℝ) (σ d : ℝ) :
    nonasymptoticAchievabilityBound m n k p σ d =
      ∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ∫ υ in Ioi (0 : ℝ),
            sourceEnergyPDF k υ * achievabilityKernel m j (sphericalCapProb k σ d υ) :=
  rfl

/-- Conditional converse lower bound $\Theta_j(k, d)$ given `j` unerased blocks, combining the
spherical-cap union bound and the Gaussian centered-ball volume bound. -/
def conditionalConverseTerm (m j k : ℕ) (σ d : ℝ) : ℝ :=
  let δ := d / σ ^ 2
  max
    (∫ υ in Ioi (0 : ℝ),
      sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ))
    (1 - cdf (TauCeti.Probability.chiSquaredMeasure k)
      ((k : ℝ) * δ * (2 : ℝ) ^ ((2 * (m * j) : ℝ) / (k : ℝ))))

lemma conditionalConverseTerm_def (m j k : ℕ) (σ d : ℝ) :
    conditionalConverseTerm m j k σ d =
      max
        (∫ υ in Ioi (0 : ℝ),
          sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ))
        (1 - cdf (TauCeti.Probability.chiSquaredMeasure k)
          ((k : ℝ) * (d / σ ^ 2) * (2 : ℝ) ^ ((2 * (m * j) : ℝ) / (k : ℝ)))) :=
  rfl

/-- Non-asymptotic JSCC converse lower bound $C_n(k) = \sum_{j=0}^n \pi_j \Theta_j(k, d)$. -/
def nonasymptoticConverseBound (m n k : ℕ) (p : Fin n → ℝ) (σ d : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), erasureCountPMF p j * conditionalConverseTerm m j k σ d

lemma nonasymptoticConverseBound_def (m n k : ℕ) (p : Fin n → ℝ) (σ d : ℝ) :
    nonasymptoticConverseBound m n k p σ d =
      ∑ j ∈ Finset.range (n + 1), erasureCountPMF p j * conditionalConverseTerm m j k σ d :=
  rfl

/-! ### 2. Operational joint and separate source–channel coding models -/

/-- A deterministic $(n, k)$ joint source–channel code consisting of a measurable encoder
`f : ℝ^k → X^n` and a decoder `g : Y^n → ℝ^k`. -/
structure DeterministicJSCCCode (m n k : ℕ) where
  /-- Measurable source–channel encoder mapping `EuclideanSpace ℝ (Fin k)` to `n` blocks. -/
  enc : EuclideanSpace ℝ (Fin k) → (Fin n → BlockSymbol m)
  /-- Measurability of the encoder mapping `enc`. -/
  measurable_enc : Measurable enc
  /-- Decoder mapping received block-erasure sequences to `EuclideanSpace ℝ (Fin k)`. -/
  dec : (Fin n → ErasureSymbol m) → EuclideanSpace ℝ (Fin k)

/-- Excess-distortion probability $\mathbb{P}[\|S^k - g(Y^n)\|^2 > k d]$ of a deterministic
$(n, k)$ joint source–channel code over $\mathrm{BLEC}(2^m, p_1, \dots, p_n)$ for source
$S^k \sim \mathcal{N}(0, \sigma^2 I_k)$. -/
def DeterministicJSCCCode.excessDistortionProb {m n k : ℕ} (C : DeterministicJSCCCode m n k)
    (p : Fin n → ℝ) (σ d : ℝ) : ℝ :=
  ((gaussianSourceMeasure k σ).compProd
      ((blecBlockKernel m n p).comap C.enc C.measurable_enc)).real
    {sy | (k : ℝ) * d < ‖sy.1 - C.dec sy.2‖ ^ 2}

/-- Predicate that a deterministic $(n, k)$ code is a $(d, \epsilon, n, k)$ source–channel code. -/
def DeterministicJSCCCode.IsAdmissible {m n k : ℕ} (C : DeterministicJSCCCode m n k)
    (p : Fin n → ℝ) (σ d ε : ℝ) : Prop :=
  C.excessDistortionProb p σ d ≤ ε

/-- A (possibly randomized) $(n, k)$ joint source–channel code allowing shared/private randomness
`(Seed, seedLaw)` independent of the source and channel erasures together with Markov-kernel
encoder and decoder mappings. -/
structure RandomizedJSCCCode.{u} (m n k : ℕ) where
  /-- Randomness space shared between (or factorized across) the encoder and decoder. -/
  Seed : Type u
  /-- Measurable space structure on `Seed`. -/
  [measurableSpaceSeed : MeasurableSpace Seed]
  /-- Probability law of the source- and channel-independent coding seed. -/
  seedLaw : Measure Seed
  /-- `seedLaw` is a probability measure. -/
  [isProbabilityMeasureSeedLaw : IsProbabilityMeasure seedLaw]
  /-- Markov-kernel encoder mapping `(ω, s^k)` to a distribution over `X^n`. -/
  encKernel : Kernel (Seed × EuclideanSpace ℝ (Fin k)) (Fin n → BlockSymbol m)
  /-- `encKernel` is a Markov kernel. -/
  [isMarkovKernelEnc : IsMarkovKernel encKernel]
  /-- Markov-kernel decoder mapping `(ω, y^n)` to a distribution over `ℝ^k`. -/
  decKernel : Kernel (Seed × (Fin n → ErasureSymbol m)) (EuclideanSpace ℝ (Fin k))
  /-- `decKernel` is a Markov kernel. -/
  [isMarkovKernelDec : IsMarkovKernel decKernel]

attribute [instance] RandomizedJSCCCode.measurableSpaceSeed
  RandomizedJSCCCode.isProbabilityMeasureSeedLaw
  RandomizedJSCCCode.isMarkovKernelEnc
  RandomizedJSCCCode.isMarkovKernelDec

/-- Joint probability measure over `(((Seed × ℝ^k) × X^n) × Y^n) × ℝ^k` induced by a randomized
$(n, k)$ source–channel code, Gaussian source `gaussianSourceMeasure k σ`, and `blecBlockKernel`. -/
def RandomizedJSCCCode.jointLaw.{u} {m n k : ℕ} (C : RandomizedJSCCCode.{u} m n k)
    (p : Fin n → ℝ) (σ : ℝ) :
    Measure
      ((((C.Seed × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m)) ×
          (Fin n → ErasureSymbol m)) ×
        EuclideanSpace ℝ (Fin k)) :=
  let μ0 := C.seedLaw.prod (gaussianSourceMeasure k σ)
  let μ1 := μ0.compProd C.encKernel
  let κY := (blecBlockKernel m n p).comap Prod.snd measurable_snd
  let μ2 := μ1.compProd κY
  let κZ := C.decKernel.comap (fun w ↦ (w.1.1.1, w.2)) (by fun_prop)
  μ2.compProd κZ

/-- `RandomizedJSCCCode.jointLaw` is a probability measure. -/
instance instIsProbabilityMeasureRandomizedJointLaw.{u} {m n k : ℕ}
    (C : RandomizedJSCCCode.{u} m n k) (p : Fin n → ℝ) (σ : ℝ) :
    IsProbabilityMeasure (C.jointLaw p σ) := by
  dsimp [RandomizedJSCCCode.jointLaw]
  infer_instance

/-- Excess-distortion probability $\mathbb{P}[\|S^k - Z^k\|^2 > k d]$ of a randomized $(n, k)$
source–channel code. -/
def RandomizedJSCCCode.excessDistortionProb.{u} {m n k : ℕ} (C : RandomizedJSCCCode.{u} m n k)
    (p : Fin n → ℝ) (σ d : ℝ) : ℝ :=
  (C.jointLaw p σ).real {w | (k : ℝ) * d < ‖w.1.1.1.2 - w.2‖ ^ 2}

/-- Predicate that a randomized $(n, k)$ code is a $(d, \epsilon, n, k)$ source–channel code. -/
def RandomizedJSCCCode.IsAdmissible.{u} {m n k : ℕ} (C : RandomizedJSCCCode.{u} m n k)
    (p : Fin n → ℝ) (σ d ε : ℝ) : Prop :=
  C.excessDistortionProb p σ d ≤ ε

/-- Canonical embedding of a deterministic $(n, k)$ source–channel code as a randomized code with
trivial `PUnit` seed space and deterministic kernels. -/
def DeterministicJSCCCode.toRandomized.{u} {m n k : ℕ} (C : DeterministicJSCCCode m n k) :
    RandomizedJSCCCode.{u} m n k where
  Seed := PUnit.{u + 1}
  seedLaw := Measure.dirac PUnit.unit
  encKernel := Kernel.deterministic (fun q ↦ C.enc q.2) (C.measurable_enc.comp measurable_snd)
  decKernel := Kernel.deterministic (fun q ↦ C.dec q.2)
    (Measurable.of_discrete.comp measurable_snd)

@[simp]
theorem DeterministicJSCCCode.toRandomized_excessDistortionProb.{u} {m n k : ℕ}
    (C : DeterministicJSCCCode m n k) (p : Fin n → ℝ) (σ d : ℝ) :
    (C.toRandomized.{u}).excessDistortionProb p σ d = C.excessDistortionProb p σ d := by
  have hmeas_dec : Measurable C.dec := Measurable.of_discrete
  have hE :
      MeasurableSet
        {w :
            ((((PUnit.{u + 1} × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m)) ×
                (Fin n → ErasureSymbol m)) ×
              EuclideanSpace ℝ (Fin k)) |
          (k : ℝ) * d < ‖w.1.1.1.2 - w.2‖ ^ 2} :=
    measurableSet_lt measurable_const
      (((continuous_norm.pow 2).measurable).comp
        ((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).sub
          measurable_snd))
  have hE' :
      MeasurableSet
        {sy : EuclideanSpace ℝ (Fin k) × (Fin n → ErasureSymbol m) |
          (k : ℝ) * d < ‖sy.1 - C.dec sy.2‖ ^ 2} :=
    measurableSet_lt measurable_const
      (((continuous_norm.pow 2).measurable).comp
        (measurable_fst.sub (hmeas_dec.comp measurable_snd)))
  rw [RandomizedJSCCCode.excessDistortionProb, DeterministicJSCCCode.excessDistortionProb,
    measureReal_def, measureReal_def]
  congr 1
  unfold RandomizedJSCCCode.jointLaw DeterministicJSCCCode.toRandomized
  dsimp
  rw [Measure.compProd_apply hE]
  have h1 :
      MeasurableSet
        {u :
            ((PUnit.{u + 1} × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m)) ×
              (Fin n → ErasureSymbol m) |
          (k : ℝ) * d < ‖u.1.1.2 - C.dec u.2‖ ^ 2} :=
    measurableSet_lt measurable_const
      (((continuous_norm.pow 2).measurable).comp
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub
          (hmeas_dec.comp measurable_snd)))
  simp_rw [Kernel.comap_apply, Kernel.deterministic_apply]
  have hpre1 :
      ∀ u :
          ((PUnit.{u + 1} × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m)) ×
            (Fin n → ErasureSymbol m),
        Measure.dirac (C.dec u.2)
            (Prod.mk u ⁻¹' {w | (k : ℝ) * d < ‖w.1.1.1.2 - w.2‖ ^ 2}) =
          ({u' | (k : ℝ) * d < ‖u'.1.1.2 - C.dec u'.2‖ ^ 2} : Set _).indicator 1 u := by
    intro u
    rw [Measure.dirac_apply' _ (hE.preimage measurable_prodMk_left)]
    rfl
  simp_rw [hpre1]
  rw [lintegral_indicator_one h1, Measure.compProd_apply h1]
  simp_rw [Kernel.comap_apply]
  have hf_meas :
      Measurable fun a : (PUnit.{u + 1} × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m) ↦
        blecBlockKernel m n p a.2
          (Prod.mk a ⁻¹' {u | (k : ℝ) * d < ‖u.1.1.2 - C.dec u.2‖ ^ 2}) := by
    have hsec2 :
        MeasurableSet
          {ay : ((PUnit.{u + 1} × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m)) ×
              (Fin n → ErasureSymbol m) |
            (k : ℝ) * d < ‖ay.1.1.2 - C.dec ay.2‖ ^ 2} := h1
    exact (Kernel.measurable_kernel_prodMk_left
      (κ := (blecBlockKernel m n p).comap Prod.snd measurable_snd) hsec2)
  rw [Measure.lintegral_compProd hf_meas]
  simp_rw [Kernel.deterministic_apply]
  have hdirac_int :
      ∀ qs : PUnit.{u + 1} × EuclideanSpace ℝ (Fin k),
        (∫⁻ x, blecBlockKernel m n p x
            (Prod.mk (qs, x) ⁻¹' {u | (k : ℝ) * d < ‖u.1.1.2 - C.dec u.2‖ ^ 2})
          ∂Measure.dirac (C.enc qs.2)) =
          blecBlockKernel m n p (C.enc qs.2)
            {y | (k : ℝ) * d < ‖qs.2 - C.dec y‖ ^ 2} := by
    intro qs
    have hsec :
        MeasurableSet
          {xy : (Fin n → BlockSymbol m) × (Fin n → ErasureSymbol m) |
            (k : ℝ) * d < ‖qs.2 - C.dec xy.2‖ ^ 2} :=
      measurableSet_lt measurable_const
        (((continuous_norm.pow 2).measurable).comp
          (measurable_const.sub (hmeas_dec.comp measurable_snd)))
    have hm :
        Measurable fun x : Fin n → BlockSymbol m ↦
          blecBlockKernel m n p x {y | (k : ℝ) * d < ‖qs.2 - C.dec y‖ ^ 2} :=
      Kernel.measurable_kernel_prodMk_left hsec
    exact lintegral_dirac' _ hm
  simp_rw [hdirac_int]
  have hprod_meas :
      Measurable fun a : PUnit.{u + 1} × EuclideanSpace ℝ (Fin k) ↦
        blecBlockKernel m n p (C.enc a.2) {y | (k : ℝ) * d < ‖a.2 - C.dec y‖ ^ 2} :=
    (Kernel.measurable_kernel_prodMk_left
      (κ := (blecBlockKernel m n p).comap C.enc C.measurable_enc) hE').comp measurable_snd
  rw [MeasureTheory.lintegral_prod _ hprod_meas.aemeasurable, lintegral_dirac,
    Measure.compProd_apply hE']
  rfl

/-- Existence of a deterministic $(d, \epsilon, n, k)$ source–channel code. -/
def ExistsDeterministicJSCCCode (m n k : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : Prop :=
  ∃ C : DeterministicJSCCCode m n k, C.IsAdmissible p σ d ε

/-- Existence of a (possibly randomized) $(d, \epsilon, n, k)$ source–channel code. -/
def ExistsJSCCCode.{u} (m n k : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : Prop :=
  ∃ C : RandomizedJSCCCode.{u} m n k, C.IsAdmissible p σ d ε

theorem ExistsDeterministicJSCCCode.existsJSCCCode.{u} {m n k : ℕ} {p : Fin n → ℝ} {σ d ε : ℝ}
    (h : ExistsDeterministicJSCCCode m n k p σ d ε) :
    ExistsJSCCCode.{u} m n k p σ d ε := by
  rcases h with ⟨C, hC⟩
  refine ⟨C.toRandomized.{u}, ?_⟩
  rwa [RandomizedJSCCCode.IsAdmissible, C.toRandomized_excessDistortionProb.{u}]

/-- A deterministic $(M, k)$ fixed-length source code with index alphabet `Fin M`. -/
structure DeterministicSourceCode (M k : ℕ) where
  /-- Measurable source encoder mapping `EuclideanSpace ℝ (Fin k)` to `Fin M`. -/
  enc : EuclideanSpace ℝ (Fin k) → Fin M
  /-- Measurability of `enc`. -/
  measurable_enc : Measurable enc
  /-- Source decoder mapping `Fin M` to `EuclideanSpace ℝ (Fin k)`. -/
  dec : Fin M → EuclideanSpace ℝ (Fin k)

/-- Excess-distortion probability
$\mathbb{P}[\|S^k - g_{\mathrm{s}}(f_{\mathrm{s}}(S^k))\|^2 > k d]$ of a deterministic $(M, k)$
source code. -/
def DeterministicSourceCode.excessDistortionProb {M k : ℕ} (C : DeterministicSourceCode M k)
    (σ d : ℝ) : ℝ :=
  (gaussianSourceMeasure k σ).real {s | (k : ℝ) * d < ‖s - C.dec (C.enc s)‖ ^ 2}

/-- Predicate that a deterministic $(M, k)$ source code is $(d, \epsilon_{\mathrm{s}}, M, k)$. -/
def DeterministicSourceCode.IsAdmissible {M k : ℕ} (C : DeterministicSourceCode M k)
    (σ d εs : ℝ) : Prop :=
  C.excessDistortionProb σ d ≤ εs

/-- A deterministic $(n, M)$ channel code for `n` uses of a block-size-`m` BLEC with message
alphabet `Fin M`, reusing `InformationTheory.ChannelBlockCode`. -/
abbrev DeterministicChannelCode (m n M : ℕ) : Type :=
  InformationTheory.ChannelBlockCode (BlockSymbol m) (ErasureSymbol m) n M

/-- Average correct-decoding probability $\mathbb{P}[\widehat{U} = U]$ of a deterministic $(n, M)$
BLEC channel code under a uniform message on `Fin M` (for $M \ge 1$). -/
def blecChannelSuccessProb {m n M : ℕ} (C : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ u : Fin M, (blecBlockChannel m n p (C.encoder u)).toMeasure.real {y | C.decoder y = u}

lemma blecChannelSuccessProb_def {m n M : ℕ} (C : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) :
    blecChannelSuccessProb C p =
      (1 / (M : ℝ)) *
        ∑ u : Fin M,
          (blecBlockChannel m n p (C.encoder u)).toMeasure.real {y | C.decoder y = u} :=
  rfl

/-- Average error probability $\mathbb{P}[\widehat{U} \neq U] = 1 - \mathbb{P}[\widehat{U} = U]$
of a deterministic $(n, M)$ BLEC channel code under a uniform message on `Fin M`
(for $M \ge 1$). -/
def blecChannelErrorProb {m n M : ℕ} (C : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) : ℝ :=
  1 - blecChannelSuccessProb C p

lemma blecChannelErrorProb_def {m n M : ℕ} (C : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) :
    blecChannelErrorProb C p = 1 - blecChannelSuccessProb C p :=
  rfl

/-- Predicate that a deterministic $(n, M)$ BLEC channel code is
$(\epsilon_{\mathrm{c}}, n, M)$. -/
def IsAdmissibleChannelCode {m n M : ℕ} (C : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) (εc : ℝ) : Prop :=
  blecChannelErrorProb C p ≤ εc

lemma isAdmissibleChannelCode_def {m n M : ℕ} (C : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) (εc : ℝ) :
    IsAdmissibleChannelCode C p εc = (blecChannelErrorProb C p ≤ εc) :=
  rfl

/-- Symmetrized separate source–channel code obtained by concatenating a deterministic $(M, k)$
source code `Cs` and a deterministic $(n, M)$ channel code `Cc` through an independent shared
uniform permutation $\Pi \in \mathrm{Perm}(\mathrm{Fin}\,M)$:
$s^k \mapsto f_{\mathrm{c}}(\Pi(f_{\mathrm{s}}(s^k)))$,
$y^n \mapsto g_{\mathrm{s}}(\Pi^{-1}(g_{\mathrm{c}}(y^n)))$. -/
def symmetrizedSSCCCode.{u} {m n k M : ℕ} (Cs : DeterministicSourceCode M k)
    (Cc : DeterministicChannelCode m n M) : RandomizedJSCCCode.{u} m n k :=
  let _ : MeasurableSpace (ULift.{u} (Equiv.Perm (Fin M))) := ⊤
  let _ : DiscreteMeasurableSpace (ULift.{u} (Equiv.Perm (Fin M))) := ⟨fun _ ↦ trivial⟩
  { Seed := ULift.{u} (Equiv.Perm (Fin M))
    seedLaw := (PMF.uniformFintype (ULift.{u} (Equiv.Perm (Fin M)))).toMeasure
    encKernel := Kernel.deterministic
      (fun q ↦ Cc.encoder (q.1.down (Cs.enc q.2)))
      (by
        have hm :
            Measurable fun q : ULift.{u} (Equiv.Perm (Fin M)) × EuclideanSpace ℝ (Fin k) ↦
              (q.1, Cs.enc q.2) :=
          measurable_fst.prodMk (Cs.measurable_enc.comp measurable_snd)
        exact Measurable.of_discrete.comp
          ((Measurable.of_discrete
            (f := fun p : ULift.{u} (Equiv.Perm (Fin M)) × Fin M ↦ p.1.down p.2)).comp hm))
    decKernel := Kernel.deterministic
      (fun q ↦ Cs.dec (q.1.down.symm (Cc.decoder q.2)))
      Measurable.of_discrete }

/-! ### 3. Erasure-mask representation of the BLEC and SSCC bound quantities -/

/-- Channel output sequence produced from input `x` when the set of unerased block positions is
`A ⊆ Fin n`. -/
def blecMaskOutput {m n : ℕ} (A : Finset (Fin n)) (x : Fin n → BlockSymbol m) :
    Fin n → ErasureSymbol m :=
  fun i ↦ if i ∈ A then .block (x i) else .erasure

lemma blecMaskOutput_def {m n : ℕ} (A : Finset (Fin n)) (x : Fin n → BlockSymbol m) :
    blecMaskOutput A x = fun i ↦ if i ∈ A then .block (x i) else .erasure :=
  rfl

@[simp]
theorem blecMaskOutput_apply {m n : ℕ} (A : Finset (Fin n)) (x : Fin n → BlockSymbol m)
    (i : Fin n) :
    blecMaskOutput A x i = if i ∈ A then .block (x i) else .erasure :=
  rfl

@[simp]
theorem unerasedPositions_blecMaskOutput {m n : ℕ} (A : Finset (Fin n))
    (x : Fin n → BlockSymbol m) :
    unerasedPositions (blecMaskOutput A x) = A := by
  ext i
  by_cases hi : i ∈ A <;> simp [blecMaskOutput_def, hi]

@[simp]
theorem unerasedCount_blecMaskOutput {m n : ℕ} (A : Finset (Fin n))
    (x : Fin n → BlockSymbol m) :
    unerasedCount (blecMaskOutput A x) = A.card := by
  rw [unerasedCount_def, unerasedPositions_blecMaskOutput]

theorem isDecoderConsistent_blecMaskOutput {m n : ℕ} (A : Finset (Fin n))
    (x : Fin n → BlockSymbol m) :
    IsDecoderConsistent x (blecMaskOutput A x) := by
  intro i z h
  by_cases hi : i ∈ A
  · simpa [hi] using h
  · simp [hi] at h

theorem eq_blecMaskOutput_unerasedPositions {m n : ℕ} {x : Fin n → BlockSymbol m}
    {y : Fin n → ErasureSymbol m} (h : IsDecoderConsistent x y) :
    y = blecMaskOutput (unerasedPositions y) x := by
  ext i
  cases hy : y i with
  | erasure => simp [hy]
  | block z =>
    have hx : x i = z := h i z hy
    simp [hy, hx]

/-- Probability mass function over the set `A : Finset (Fin n)` of unerased block positions across
`n` independent uses of $\mathrm{BLEC}(2^m, p_i)$ (with `p_i` clamped to `[0, 1]`). -/
def blecErasureSetPMF {n : ℕ} (p : Fin n → ℝ) : PMF (Finset (Fin n)) :=
  PMF.ofFintype
    (fun A ↦
      let q : Fin n → ℝ := fun i ↦ max 0 (min 1 (p i))
      ENNReal.ofReal ((∏ i ∈ A, (1 - q i)) * ∏ i ∈ Aᶜ, q i))
    (by
      let q : Fin n → ℝ := fun i ↦ max 0 (min 1 (p i))
      have hq : ∀ i, q i ∈ Icc (0 : ℝ) 1 :=
        fun i ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (p i))⟩
      have hnonneg : ∀ A : Finset (Fin n), 0 ≤ (∏ i ∈ A, (1 - q i)) * ∏ i ∈ Aᶜ, q i := fun A ↦
        mul_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hq i).2)
          (Finset.prod_nonneg fun i _ ↦ (hq i).1)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ ↦ hnonneg A)]
      have hsum :
          (∑ A : Finset (Fin n), (∏ i ∈ A, (1 - q i)) * ∏ i ∈ Aᶜ, q i) = 1 := by
        have hadd :=
          (Finset.prod_add (fun i : Fin n ↦ 1 - q i) (fun i : Fin n ↦ q i) Finset.univ).symm
        simpa [sub_add_cancel, Finset.powerset_univ, ← Finset.compl_eq_univ_sdiff] using hadd
      simp [q, hsum])

@[simp]
theorem blecErasureSetPMF_apply {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (A : Finset (Fin n)) :
    blecErasureSetPMF p A =
      ENNReal.ofReal ((∏ i ∈ A, (1 - p i)) * ∏ i ∈ Aᶜ, p i) := by
  rw [blecErasureSetPMF, PMF.ofFintype_apply]
  have hclamp : ∀ i, max 0 (min 1 (p i)) = p i := fun i ↦ by
    rw [min_eq_right (hp i).2, max_eq_right (hp i).1]
  simp only [hclamp]

/-- Every `n`-block erasure channel transition `blecBlockChannel m n p x` is the pushforward of the
input-independent erasure-set law `blecErasureSetPMF p` under `A ↦ blecMaskOutput A x`. -/
theorem blecBlockChannel_eq_map_blecMaskOutput (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (x : Fin n → BlockSymbol m) :
    blecBlockChannel m n p x = (blecErasureSetPMF p).map (fun A ↦ blecMaskOutput A x) := by
  ext y
  rw [blecBlockChannel_apply, PMF.map_apply, tsum_fintype]
  by_cases hcons : IsDecoderConsistent x y
  · rw [Fintype.sum_eq_single (unerasedPositions y)]
    · split_ifs with hyA
      · rw [blecErasureSetPMF_apply hp]
        rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp i).2),
          ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hp i).2),
          ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hp i).1),
          ← Finset.prod_compl_mul_prod (unerasedPositions y), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          cases hy : y i with
          | erasure => exact absurd hy (mem_unerasedPositions.mp hi)
          | block z =>
            have hx : x i = z := hcons i z hy
            subst hx
            exact blecChannel_apply_block_self (hp i) (x i)
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hy : y i = .erasure := by
            simpa [mem_unerasedPositions] using Finset.mem_compl.mp hi
          rw [hy, blecChannel_apply_erasure (hp i) (x i)]
      · exact absurd (eq_blecMaskOutput_unerasedPositions hcons) hyA
    · intro A hA
      split_ifs with hyA
      · refine absurd ?_ hA
        rw [hyA, unerasedPositions_blecMaskOutput]
      · rfl
  · rw [Finset.sum_eq_zero]
    · simp only [isDecoderConsistent_iff, not_forall] at hcons
      rcases hcons with ⟨i, z, hyi, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hyi, blecChannel_apply_block_of_ne _ (Ne.symm hne)]
    · intro A _
      split_ifs with hyA
      · refine absurd ?_ hcons
        rw [hyA]
        exact isDecoderConsistent_blecMaskOutput A x
      · rfl

/-- Under `blecBlockChannel m n p x`, the number of unerased blocks `unerasedCount` has the
Poisson–binomial probability mass function `erasureCountPMF p`. -/
theorem map_unerasedCount_blecBlockChannel {m n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (x : Fin n → BlockSymbol m) (j : ℕ) :
    ((blecBlockChannel m n p x).map unerasedCount) j = ENNReal.ofReal (erasureCountPMF p j) := by
  rw [blecBlockChannel_eq_map_blecMaskOutput m n hp x, PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp only [Function.comp_apply, unerasedCount_blecMaskOutput, blecErasureSetPMF_apply hp]
  rw [erasureCountPMF_eq_sum, ENNReal.ofReal_sum_of_nonneg (fun A _ ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp i).2)
      (Finset.prod_nonneg fun i _ ↦ (hp i).1))]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext A
  simp [Finset.mem_powersetCard, eq_comm]

/-- Product factorization $P_{Y^n} = \bigotimes_{i=1}^n P_{Y_i}$ of the marginal output law of a
nonstationary BLEC under uniform channel input. -/
theorem blecMarginalOutput_eq_pi (m n : ℕ) (p : Fin n → ℝ) :
    blecMarginalOutput m n p = PMF.pi fun i ↦ blecSingleMarginal m (p i) := by
  ext y
  rw [blecMarginalOutput_def, channelOutputPMF_apply_fintype, PMF.pi_apply]
  have hcard : (((2 : ℝ≥0∞) ^ m)⁻¹) ^ n = ((2 : ℝ≥0∞) ^ (m * n))⁻¹ := by
    rw [← ENNReal.inv_pow, ← pow_mul]
  have hunif1 :
      ∀ x : BlockSymbol m, PMF.uniformFintype (BlockSymbol m) x = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    intro x
    rw [PMF.uniformFintype_apply, card_blockSymbol, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [blecSingleMarginal_def, channelOutputPMF_apply_fintype, hunif1, blecBlockChannel_apply,
    blecUniformInput_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard]

/-- Ensemble-average excess-distortion probability $A_{\mathrm{s}}(M; k, d) = \int_0^\infty
p_\Upsilon(\upsilon)(1 - \rho_{k, d}(\upsilon))^M\,d\upsilon$ of the size-`M` spherical source
code. -/
def ssccSourceBound (M k : ℕ) (σ d : ℝ) : ℝ :=
  ∫ υ in Ioi (0 : ℝ), sourceEnergyPDF k υ * (1 - sphericalCapProb k σ d υ) ^ M

lemma ssccSourceBound_def (M k : ℕ) (σ d : ℝ) :
    ssccSourceBound M k σ d =
      ∫ υ in Ioi (0 : ℝ), sourceEnergyPDF k υ * (1 - sphericalCapProb k σ d υ) ^ M :=
  rfl

/-- Single-reproduction covering probability $b_{\mathrm{s}}(k, d) = \int_0^\infty
p_\Upsilon(\upsilon)\rho_{k, d}(\upsilon)\,d\upsilon$ for any codeword on the sphere
$\|z^k\|^2 = k(\sigma^2 - d)$. -/
def singleBallCoverProb (k : ℕ) (σ d : ℝ) : ℝ :=
  ∫ υ in Ioi (0 : ℝ), sourceEnergyPDF k υ * sphericalCapProb k σ d υ

lemma singleBallCoverProb_def (k : ℕ) (σ d : ℝ) :
    singleBallCoverProb k σ d =
      ∫ υ in Ioi (0 : ℝ), sourceEnergyPDF k υ * sphericalCapProb k σ d υ :=
  rfl

/-- Ensemble-average uniform-message success probability
$H_{\mathrm{A}}(M; n) = \sum_{j=0}^n \pi_j \frac{1 - (1 - 2^{-mj})^M}{M 2^{-mj}}$ of the random
$(n, M)$ BLEC channel code. -/
def ssccChannelSuccess (m n M : ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    erasureCountPMF p j *
      ((1 - (1 - ((2 : ℝ) ^ (m * j))⁻¹) ^ M) / ((M : ℝ) * ((2 : ℝ) ^ (m * j))⁻¹))

lemma ssccChannelSuccess_def (m n M : ℕ) (p : Fin n → ℝ) :
    ssccChannelSuccess m n M p =
      ∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ((1 - (1 - ((2 : ℝ) ^ (m * j))⁻¹) ^ M) / ((M : ℝ) * ((2 : ℝ) ^ (m * j))⁻¹)) :=
  rfl

/-- Affine symmetrized-channel fidelity weight
$\eta_{\mathrm{A}}(M; n) = \frac{M H_{\mathrm{A}}(M; n) - 1}{M - 1}$ for $M \ge 2$. -/
def ssccEta (m n M : ℕ) (p : Fin n → ℝ) : ℝ :=
  ((M : ℝ) * ssccChannelSuccess m n M p - 1) / ((M : ℝ) - 1)

lemma ssccEta_def (m n M : ℕ) (p : Fin n → ℝ) :
    ssccEta m n M p = ((M : ℝ) * ssccChannelSuccess m n M p - 1) / ((M : ℝ) - 1) :=
  rfl

/-- Exact ensemble-average excess-distortion probability $A_{\mathrm{sep}}(M; n, k, d)$ of the
symmetrized separate source–channel coding construction (`M = 1` uses the zero reproduction,
`M ≥ 2` uses spherical source and uniform channel codebooks with an independent uniform
permutation). -/
def ssccAchievabilityBound (m n k M : ℕ) (p : Fin n → ℝ) (σ d : ℝ) : ℝ :=
  if M = 1 then
    1 - cdf (TauCeti.Probability.chiSquaredMeasure k) ((k : ℝ) * (d / σ ^ 2))
  else
    ssccEta m n M p * ssccSourceBound M k σ d +
      (1 - ssccEta m n M p) * (1 - singleBallCoverProb k σ d)

lemma ssccAchievabilityBound_def (m n k M : ℕ) (p : Fin n → ℝ) (σ d : ℝ) :
    ssccAchievabilityBound m n k M p σ d =
      if M = 1 then
        1 - cdf (TauCeti.Probability.chiSquaredMeasure k) ((k : ℝ) * (d / σ ^ 2))
      else
        ssccEta m n M p * ssccSourceBound M k σ d +
          (1 - ssccEta m n M p) * (1 - singleBallCoverProb k σ d) :=
  rfl

end Papers.arxiv_2609_38725
