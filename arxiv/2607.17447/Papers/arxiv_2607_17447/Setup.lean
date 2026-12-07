module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew F. Dixon, "Calibrating Semantic
   Uncertainty from Observable Language-Model Probabilities", arXiv:2607.17447 (v2),
   https://arxiv.org/abs/2607.17447v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.MapComap
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.MeasureTheory.MeasurableSpace.List
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.Distributions.Dirichlet.Basic

/-!
# Statistical Setup for Calibrating Semantic Uncertainty

This module formalizes the measure-theoretic setup and statistical estimator definitions of
Matthew F. Dixon, *Calibrating Semantic Uncertainty from Observable Language-Model Probabilities*
(`arXiv:2607.17447v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17447.referenceKernel`, `referenceKernel_def`,
  `referenceKernel_ae_eq_condExp`, `referenceKernel_compProd`,
  `referenceKernel_ae_unique`, `referenceKernel_ae_unique_of_compProd`: the reference conditional
  distribution kernel $\Pi^\star$ of the discrete latent state $X$ given observed evidence $Y$,
  its conditional-expectation characterization, disintegration identity, and almost everywhere
  uniqueness.
* `Papers.arxiv_2607_17447.posteriorVec`, `posteriorVec_def`, `posteriorVec_apply`,
  `posteriorVec_nonneg`, `posteriorVec_le_one`, `sum_posteriorVec`,
  `posteriorVec_mem_stdSimplex`, `measurable_posteriorVec`: the reference posterior vector
  $\boldsymbol{\pi}^\star(y)$ on the standard simplex and its measurability.
* `Papers.arxiv_2607_17447.semanticPushforward`, `semanticPushforward_def`,
  `semanticPushforward_apply`, `semanticPushforward_apply'`, `semanticPushforward_apply_some`,
  `semanticPushforward_apply_none`: the pushforward kernel $\phi_\# Q$ on the augmented state space
  $\mathcal{X}_0 = \mathcal{X} \cup \{x_0\}$ modeled by `Option 𝒳`.
* `Papers.arxiv_2607_17447.tokenContinuationSpace`, `tokenContinuationSpace_def`,
  `discreteMeasurableSpace_tokenContinuationSpace`,
  `tokenContinuationSpace_eq_listMeasurableSpace`, `continuationKernel_apply_eq_tsum`,
  `continuationKernel_real_apply_eq_tsum`: the canonical discrete measurable structure on finite
  token sequences `List 𝒱` and countable singleton decomposition of continuation probabilities.
* `Papers.arxiv_2607_17447.stateMass`, `stateMass_eq_semanticPushforward`, `expressedMass`,
  `expressedMass_eq_one_sub_unexpressed`, `posExpressedDomain`, `lexicalComposition`,
  `lexicalComposition_mem_stdSimplex`: declared-state masses, expressed mass, the positive-mass
  domain $\mathcal{C}_u^+$, and the normalized lexical composition $\boldsymbol{p}_u(c)$.
* `Papers.arxiv_2607_17447.measurable_stateMass`, `measurable_expressedMass`,
  `measurableSet_posExpressedDomain`, `measurable_lexicalComposition`,
  `measurable_lexicalComposition_subtype`, `measurable_lexicalComposition_comp_subtype`:
  measurability of the lexical measurement pipeline.
* `Papers.arxiv_2607_17447.calibratedPosterior`, `calibratedPosterior_def`,
  `calibratedPosterior_apply`, `calibratedPosterior_mem_stdSimplex`,
  `measurable_calibratedPosterior_comp_subtype`: the held-out calibrated posterior estimator
  $\widehat{\boldsymbol{\pi}}_u(y)$ and its measurability on the positive-expressed evidence
  domain.

## Source correspondence

Correspondence with `arXiv:2607.17447v2` (`BeliefLens_Measure_Theory_Primer.tex` compiled with
`\BeliefLensSetupOnly=1`):
* Section 2.1 (Reference probability model and estimand): `referenceKernel`,
  `referenceKernel_ae_eq_condExp`, `referenceKernel_compProd`, `referenceKernel_ae_unique`,
  `referenceKernel_ae_unique_of_compProd`, `posteriorVec`, `posteriorVec_mem_stdSimplex`,
  `measurable_posteriorVec`.
* Section 2.2 (Prompts, conditional continuation laws, and semantic pushforward; Figure
  `fig:semantic-bridge`): `tokenContinuationSpace`,
  `discreteMeasurableSpace_tokenContinuationSpace`, `tokenContinuationSpace_eq_listMeasurableSpace`,
  `continuationKernel_apply_eq_tsum`, `continuationKernel_real_apply_eq_tsum`,
  `semanticPushforward`, `semanticPushforward_apply'`, `instIsMarkovKernelSemanticPushforward`.
* Sections 3.1–3.2 (Declared-state normalization, measurability, and calibrated estimator; Table
  `tab:notation-guide`): `stateMass`, `expressedMass`, `expressedMass_eq_one_sub_unexpressed`,
  `posExpressedDomain`, `lexicalComposition`, `lexicalComposition_mem_stdSimplex`,
  `measurable_stateMass`, `measurable_expressedMass`, `measurableSet_posExpressedDomain`,
  `measurable_lexicalComposition_subtype`, `measurable_lexicalComposition_comp_subtype`,
  `calibratedPosterior`, `calibratedPosterior_mem_stdSimplex`,
  `measurable_calibratedPosterior_comp_subtype`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2607_17447

private lemma measurableSet_singleton_some {𝒳 : Type*} [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] (x : 𝒳) :
    MeasurableSet ({some x} : Set (Option 𝒳)) := by
  simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
    (MeasurableSet.of_discrete (s := ({x} : Set 𝒳)))

/-! ### Reference probability model and regular conditional distribution -/

/-- Regular conditional distribution kernel of the latent finite state `X` given observed
evidence `Y` under the reference measure `P`. -/
noncomputable def referenceKernel {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒳] [Nonempty 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → 𝒳) (Y : Ω → 𝒴) : Kernel 𝒴 𝒳 :=
  ProbabilityTheory.condDistrib X Y P

/-- Defining equation of `referenceKernel` as `ProbabilityTheory.condDistrib`. -/
theorem referenceKernel_def {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒳] [Nonempty 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → 𝒳) (Y : Ω → 𝒴) :
    referenceKernel P X Y = ProbabilityTheory.condDistrib X Y P := by
  rfl

/-- The reference conditional distribution kernel is a Markov kernel. -/
noncomputable instance instIsMarkovKernelReferenceKernel {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒳] [Nonempty 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → 𝒳) (Y : Ω → 𝒴) :
    IsMarkovKernel (referenceKernel P X Y) := by
  rw [referenceKernel_def]
  infer_instance

/-- Almost sure agreement between the reference conditional kernel evaluated at `Y` and the
conditional expectation given the `σ`-algebra generated by `Y`. -/
theorem referenceKernel_ae_eq_condExp {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒳] [Nonempty 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒴} (hX : Measurable X) (hY : Measurable Y) (A : Set 𝒳) :
    (fun ω ↦ (referenceKernel P X Y (Y ω)).real A) =ᵐ[P]
      P⟦X ⁻¹' A | MeasurableSpace.comap Y inferInstance⟧ := by
  rw [referenceKernel_def]
  exact ProbabilityTheory.condDistrib_ae_eq_condExp hY hX MeasurableSet.of_discrete

/-- Disintegration identity for the reference conditional distribution kernel. -/
theorem referenceKernel_compProd {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒳] [Nonempty 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒴} (hX : Measurable X) (hY : Measurable Y) :
    P.map Y ⊗ₘ referenceKernel P X Y = P.map (fun ω ↦ (Y ω, X ω)) := by
  rw [referenceKernel_def]
  exact ProbabilityTheory.compProd_map_condDistrib hY.aemeasurable hX.aemeasurable

/-- `P.map Y`-almost everywhere uniqueness of any Markov kernel satisfying the regular
conditional distribution property with respect to `(X, Y)` under `P`. -/
theorem referenceKernel_ae_unique {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒳] [Nonempty 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒴} (hX : Measurable X) (hY : Measurable Y)
    (Pi_star : Kernel 𝒴 𝒳) [IsMarkovKernel Pi_star]
    (hPi : ∀ A : Set 𝒳, (fun ω ↦ (Pi_star (Y ω)).real A) =ᵐ[P]
      P⟦X ⁻¹' A | MeasurableSpace.comap Y inferInstance⟧) :
    Pi_star =ᵐ[P.map Y] referenceKernel P X Y := by
  have hset : ∀ A : Set 𝒳, ∀ᵐ y ∂(P.map Y), Pi_star y A = referenceKernel P X Y y A := by
    intro A
    have hmeas₁ : Measurable (fun y ↦ (Pi_star y A).toReal) :=
      (Kernel.measurable_coe Pi_star MeasurableSet.of_discrete).ennreal_toReal
    have hmeas₂ : Measurable (fun y ↦ (referenceKernel P X Y y A).toReal) :=
      (Kernel.measurable_coe (referenceKernel P X Y) MeasurableSet.of_discrete).ennreal_toReal
    have hae : (fun ω ↦ (Pi_star (Y ω)).real A) =ᵐ[P]
        (fun ω ↦ (referenceKernel P X Y (Y ω)).real A) :=
      (hPi A).trans (referenceKernel_ae_eq_condExp P hX hY A).symm
    have hmap : ∀ᵐ y ∂(P.map Y),
        (Pi_star y).real A = (referenceKernel P X Y y).real A :=
      (ae_map_iff hY.aemeasurable (measurableSet_eq_fun hmeas₁ hmeas₂)).mpr hae
    filter_upwards [hmap] with y hy
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (Pi_star y) A)
      (measure_ne_top (referenceKernel P X Y y) A)).mp hy
  filter_upwards [ae_all_iff.mpr hset] with y hy
  ext A _
  exact hy A

/-- `P.map Y`-almost everywhere uniqueness of any finite kernel satisfying the disintegration
identity with respect to `(X, Y)` under `P`. -/
theorem referenceKernel_ae_unique_of_compProd {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒳] [Nonempty 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒴} (hX : Measurable X) (hY : Measurable Y)
    (Pi_star : Kernel 𝒴 𝒳) [IsFiniteKernel Pi_star]
    (hPi : P.map (fun ω ↦ (Y ω, X ω)) = P.map Y ⊗ₘ Pi_star) :
    referenceKernel P X Y =ᵐ[P.map Y] Pi_star := by
  rw [referenceKernel_def]
  exact ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hY hX hPi

/-- Finite-dimensional reference posterior probability vector on the declared state space `𝒳`. -/
noncomputable def posteriorVec {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (Pi_star : Kernel 𝒴 𝒳) (y : 𝒴) : EuclideanSpace ℝ 𝒳 :=
  WithLp.toLp 2 (fun x ↦ (Pi_star y {x}).toReal)

/-- Defining equation of `posteriorVec`. -/
theorem posteriorVec_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (Pi_star : Kernel 𝒴 𝒳) (y : 𝒴) :
    posteriorVec Pi_star y = WithLp.toLp 2 (fun x ↦ (Pi_star y {x}).toReal) := by
  rfl

/-- Coordinate evaluation of the reference posterior vector. -/
@[simp]
theorem posteriorVec_apply {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (Pi_star : Kernel 𝒴 𝒳) (y : 𝒴) (x : 𝒳) :
    posteriorVec Pi_star y x = (Pi_star y {x}).toReal := by
  rfl

/-- Every coordinate of the reference posterior vector is nonnegative. -/
theorem posteriorVec_nonneg {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (Pi_star : Kernel 𝒴 𝒳) (y : 𝒴) (x : 𝒳) :
    0 ≤ posteriorVec Pi_star y x := by
  rw [posteriorVec_apply]
  exact ENNReal.toReal_nonneg

/-- Every coordinate of the reference posterior vector for a Markov kernel is at most one. -/
theorem posteriorVec_le_one {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (Pi_star : Kernel 𝒴 𝒳) [IsMarkovKernel Pi_star] (y : 𝒴) (x : 𝒳) :
    posteriorVec Pi_star y x ≤ 1 := by
  rw [posteriorVec_apply]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := Pi_star y))

/-- The coordinates of the reference posterior vector for a Markov kernel sum to one. -/
theorem sum_posteriorVec {𝒳 𝒴 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Pi_star : Kernel 𝒴 𝒳) [IsMarkovKernel Pi_star] (y : 𝒴) :
    ∑ x : 𝒳, posteriorVec Pi_star y x = 1 := by
  simp_rw [posteriorVec_apply]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top (Pi_star y) {x})]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset 𝒳) (fun x : 𝒳 ↦ ({x} : Set 𝒳)) :=
    fun x _ x' _ hxx' ↦ Set.disjoint_singleton.mpr hxx'
  have hunion : (⋃ x ∈ (Finset.univ : Finset 𝒳), ({x} : Set 𝒳)) = Set.univ := by
    ext x
    simp
  rw [← measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete), hunion, measure_univ,
    ENNReal.toReal_one]

/-- The reference posterior vector of a Markov kernel lies in the standard simplex. -/
theorem posteriorVec_mem_stdSimplex {𝒳 𝒴 : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Pi_star : Kernel 𝒴 𝒳) [IsMarkovKernel Pi_star] (y : 𝒴) :
    ⇑(posteriorVec Pi_star y) ∈
      Set.range (fun s : Convexity.StdSimplex ℝ 𝒳 ↦ ⇑s.weights) := by
  cases nonempty_fintype 𝒳
  exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun x ↦ posteriorVec_nonneg Pi_star y x, sum_posteriorVec Pi_star y⟩

/-- The reference posterior vector map `y ↦ posteriorVec Pi_star y` is measurable. -/
@[fun_prop]
theorem measurable_posteriorVec {𝒳 𝒴 : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] [MeasurableSpace 𝒴] (Pi_star : Kernel 𝒴 𝒳) :
    Measurable (posteriorVec Pi_star) := by
  cases nonempty_fintype 𝒳
  refine (EuclideanSpace.equiv 𝒳 ℝ).symm.continuous.measurable.comp (measurable_pi_iff.mpr ?_)
  intro x
  exact (Kernel.measurable_coe Pi_star MeasurableSet.of_discrete).ennreal_toReal

/-! ### Continuation space, augmented state space, and semantic pushforward -/

/-- Semantic pushforward kernel on the augmented state space `Option 𝒳` (with `none` representing
the unexpressed category $x_0$ and `some x` representing declared state $x \in \mathcal{X}$). -/
noncomputable def semanticPushforward {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [MeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) : Kernel 𝒞 (Option 𝒳) :=
  Kernel.mapOfMeasurable Q φ hφ

/-- Defining equation of `semanticPushforward` as `Kernel.map`. -/
theorem semanticPushforward_def {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [MeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) :
    semanticPushforward Q φ hφ = Kernel.map Q φ :=
  Kernel.mapOfMeasurable_eq_map Q hφ

/-- Evaluation of the semantic pushforward kernel on a context `c` as a pushforward measure. -/
@[simp]
theorem semanticPushforward_apply {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [MeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) :
    semanticPushforward Q φ hφ c = (Q c).map φ := by
  rw [semanticPushforward_def, Kernel.map_apply Q hφ c]

/-- Evaluation of the semantic pushforward kernel on a measurable event `B`. -/
theorem semanticPushforward_apply' {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [MeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞)
    {B : Set (Option 𝒳)} (hB : MeasurableSet B) :
    semanticPushforward Q φ hφ c B = Q c (φ ⁻¹' B) := by
  rw [semanticPushforward_def, Kernel.map_apply' Q hφ c hB]

/-- Evaluation of the semantic pushforward kernel on a declared-state singleton `{some x}`. -/
theorem semanticPushforward_apply_some {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) (x : 𝒳) :
    semanticPushforward Q φ hφ c {some x} = Q c (φ ⁻¹' {some x}) :=
  semanticPushforward_apply' Q φ hφ c (measurableSet_singleton_some x)

/-- Evaluation of the semantic pushforward kernel on the unexpressed singleton `{none}`. -/
theorem semanticPushforward_apply_none {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [MeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) :
    semanticPushforward Q φ hφ c {none} = Q c (φ ⁻¹' {none}) :=
  semanticPushforward_apply' Q φ hφ c Option.measurableSet_none

/-- The semantic pushforward of a Markov kernel along a measurable semantic map is a Markov
kernel. -/
noncomputable instance instIsMarkovKernelSemanticPushforward {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [MeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ) :
    IsMarkovKernel (semanticPushforward Q φ hφ) := by
  rw [semanticPushforward_def]
  exact Kernel.IsMarkovKernel.map Q hφ

/-- Canonical discrete measurable structure on finite token sequences `List 𝒱` over an arbitrary
token vocabulary `𝒱`. -/
@[instance_reducible]
def tokenContinuationSpace (𝒱 : Type*) : MeasurableSpace (List 𝒱) := ⊤

/-- Defining equation of `tokenContinuationSpace`. -/
theorem tokenContinuationSpace_def (𝒱 : Type*) :
    tokenContinuationSpace 𝒱 = ⊤ := by
  rfl

/-- Under `tokenContinuationSpace 𝒱`, every set of finite token sequences is measurable. -/
theorem discreteMeasurableSpace_tokenContinuationSpace (𝒱 : Type*) :
    @DiscreteMeasurableSpace (List 𝒱) (tokenContinuationSpace 𝒱) := by
  exact @DiscreteMeasurableSpace.mk (List 𝒱) (tokenContinuationSpace 𝒱) fun _ ↦ trivial

/-- For a countable discrete vocabulary `𝒱`, `tokenContinuationSpace 𝒱` coincides with the
length-indexed measurable structure on `List 𝒱`. -/
theorem tokenContinuationSpace_eq_listMeasurableSpace (𝒱 : Type*)
    [Countable 𝒱] [MeasurableSpace 𝒱] [DiscreteMeasurableSpace 𝒱] :
    tokenContinuationSpace 𝒱 = TauCeti.instMeasurableSpaceList := by
  ext s
  exact ⟨fun _ ↦ MeasurableSet.of_discrete, fun _ ↦ trivial⟩

/-- On any countable discrete continuation space `ℛ`, the conditional continuation probability of
an event `A` equals the countable sum of singleton continuation probabilities over `r ∈ A`. -/
theorem continuationKernel_apply_eq_tsum {𝒞 ℛ : Type*}
    [MeasurableSpace 𝒞] [Countable ℛ] [MeasurableSpace ℛ] [DiscreteMeasurableSpace ℛ]
    (Q : Kernel 𝒞 ℛ) (c : 𝒞) (A : Set ℛ) :
    Q c A = ∑' r : A, Q c {r.1} := by
  have hunion : A = ⋃ r : A, ({r.1} : Set ℛ) := by
    ext x
    simp
  have hdisj : Pairwise (Function.onFun Disjoint (fun r : A ↦ ({r.1} : Set ℛ))) :=
    fun r₁ r₂ hne ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hne)
  conv_lhs => rw [hunion]
  exact measure_iUnion hdisj fun _ ↦ MeasurableSet.of_discrete

/-- Real-valued countable singleton decomposition $Q_u(A \mid c) = \sum_{r \in A} Q_u(\{r\} \mid c)$
for any finite continuation kernel on a countable discrete continuation space `ℛ`. -/
theorem continuationKernel_real_apply_eq_tsum {𝒞 ℛ : Type*}
    [MeasurableSpace 𝒞] [Countable ℛ] [MeasurableSpace ℛ] [DiscreteMeasurableSpace ℛ]
    (Q : Kernel 𝒞 ℛ) [IsFiniteKernel Q] (c : 𝒞) (A : Set ℛ) :
    (Q c).real A = ∑' r : A, (Q c).real {r.1} := by
  simp only [measureReal_def]
  rw [continuationKernel_apply_eq_tsum Q c A, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top (Q c) _]

/-! ### Lexical state masses, expressed mass, and normalized lexical composition -/

/-- Declared-state lexical mass $\mu_u(c, x) = Q_u(\phi^{-1}(\{x\}) \mid c)$ assigned by kernel
`Q` and semantic map `φ` to state `x` at context `c`. -/
noncomputable def stateMass {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) (x : 𝒳) : ℝ :=
  ((Q c) (φ ⁻¹' {some x})).toReal

/-- Defining equation of `stateMass`. -/
theorem stateMass_def {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) (x : 𝒳) :
    stateMass Q φ c x = ((Q c) (φ ⁻¹' {some x})).toReal := by
  rfl

/-- Declared-state lexical mass expressed via the semantic pushforward kernel. -/
theorem stateMass_eq_semanticPushforward {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) (x : 𝒳) :
    stateMass Q φ c x = (semanticPushforward Q φ hφ c {some x}).toReal := by
  rw [stateMass_def, semanticPushforward_apply_some Q φ hφ c x]

/-- Every declared-state lexical mass is nonnegative. -/
theorem stateMass_nonneg {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) (x : 𝒳) :
    0 ≤ stateMass Q φ c x := by
  rw [stateMass_def]
  exact ENNReal.toReal_nonneg

/-- Total expressed lexical mass $M_u(c) = \sum_{x \in \mathcal{X}} \mu_u(c, x)$ covered by
declared states at context `c`. -/
noncomputable def expressedMass {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) : ℝ :=
  ∑ x : 𝒳, stateMass Q φ c x

/-- Defining equation of `expressedMass`. -/
theorem expressedMass_def {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) :
    expressedMass Q φ c = ∑ x : 𝒳, stateMass Q φ c x := by
  rfl

/-- Total expressed lexical mass is nonnegative. -/
theorem expressedMass_nonneg {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) :
    0 ≤ expressedMass Q φ c := by
  rw [expressedMass_def]
  exact Finset.sum_nonneg fun x _ ↦ stateMass_nonneg Q φ c x

/-- Complement identity relating total expressed lexical mass to the unexpressed category `none`:
$M_u(c) = 1 - Q_u(\phi^{-1}(\{x_0\}) \mid c)$. -/
theorem expressedMass_eq_one_sub_unexpressed {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) :
    expressedMass Q φ c = 1 - ((Q c) (φ ⁻¹' {none})).toReal := by
  rw [expressedMass_def]
  simp_rw [stateMass_def]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top (Q c) (φ ⁻¹' {some x}))]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset 𝒳)
      (fun x : 𝒳 ↦ φ ⁻¹' ({some x} : Set (Option 𝒳))) :=
    fun x _ x' _ hxx' ↦ Set.disjoint_left.mpr fun r hx hx' ↦
      hxx' (Option.some.inj ((Set.mem_preimage.mp hx).symm.trans (Set.mem_preimage.mp hx')))
  have hmeas : ∀ x ∈ (Finset.univ : Finset 𝒳),
      MeasurableSet (φ ⁻¹' ({some x} : Set (Option 𝒳))) :=
    fun x _ ↦ hφ (measurableSet_singleton_some x)
  have hunion : (⋃ x ∈ (Finset.univ : Finset 𝒳), φ ⁻¹' ({some x} : Set (Option 𝒳))) =
      (φ ⁻¹' ({none} : Set (Option 𝒳)))ᶜ := by
    ext r
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_preimage, Set.mem_singleton_iff,
      exists_true_left, Set.mem_compl_iff]
    cases φ r <;> simp
  rw [← measure_biUnion_finset hdisj hmeas, hunion,
    measure_compl (hφ Option.measurableSet_none) (measure_ne_top (Q c) _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Total expressed lexical mass for a Markov kernel is at most one. -/
theorem expressedMass_le_one {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) :
    expressedMass Q φ c ≤ 1 := by
  rw [expressedMass_eq_one_sub_unexpressed Q φ hφ c]
  exact sub_le_self 1 ENNReal.toReal_nonneg

/-- Positive-expressed-mass context domain $\mathcal{C}_u^+ = \{c \in \mathcal{C} : M_u(c) > 0\}$.
-/
noncomputable def posExpressedDomain {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) : Set 𝒞 :=
  {c : 𝒞 | 0 < expressedMass Q φ c}

/-- Defining equation of `posExpressedDomain`. -/
theorem posExpressedDomain_def {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) :
    posExpressedDomain Q φ = {c : 𝒞 | 0 < expressedMass Q φ c} := by
  rfl

/-- Membership characterization for `posExpressedDomain`. -/
@[simp]
theorem mem_posExpressedDomain_iff {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) :
    c ∈ posExpressedDomain Q φ ↔ 0 < expressedMass Q φ c := by
  rfl

/-- Normalized lexical composition vector $\boldsymbol{p}_u(c) \in \Delta_K$ obtained by
normalizing declared-state masses by `expressedMass`. -/
noncomputable def lexicalComposition {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) : EuclideanSpace ℝ 𝒳 :=
  TauCeti.Probability.dirichletNormalize (stateMass Q φ c)

/-- Defining equation of `lexicalComposition`. -/
theorem lexicalComposition_def {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) :
    lexicalComposition Q φ c = TauCeti.Probability.dirichletNormalize (stateMass Q φ c) := by
  rfl

/-- Coordinate evaluation of the normalized lexical composition. -/
@[simp]
theorem lexicalComposition_apply {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) (x : 𝒳) :
    lexicalComposition Q φ c x = stateMass Q φ c x / expressedMass Q φ c := by
  rw [lexicalComposition_def, TauCeti.Probability.dirichletNormalize_apply, expressedMass_def]

/-- Every coordinate of the normalized lexical composition is nonnegative. -/
theorem lexicalComposition_nonneg {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) (x : 𝒳) :
    0 ≤ lexicalComposition Q φ c x := by
  rw [lexicalComposition_apply]
  exact div_nonneg (stateMass_nonneg Q φ c x) (expressedMass_nonneg Q φ c)

/-- On the positive-expressed-mass domain, the coordinates of `lexicalComposition` sum to one. -/
theorem sum_lexicalComposition {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) {c : 𝒞}
    (hc : c ∈ posExpressedDomain Q φ) :
    ∑ x : 𝒳, lexicalComposition Q φ c x = 1 := by
  rw [lexicalComposition_def]
  exact TauCeti.Probability.sum_dirichletNormalize
    (by simpa [expressedMass_def] using (mem_posExpressedDomain_iff Q φ c |>.mp hc).ne')

/-- On the positive-expressed-mass domain, `lexicalComposition` lies in the standard simplex. -/
theorem lexicalComposition_mem_stdSimplex {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞]
    [MeasurableSpace ℛ] [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) {c : 𝒞}
    (hc : c ∈ posExpressedDomain Q φ) :
    ⇑(lexicalComposition Q φ c) ∈
      Set.range (fun s : Convexity.StdSimplex ℝ 𝒳 ↦ ⇑s.weights) := by
  rw [lexicalComposition_def]
  exact TauCeti.Probability.dirichletNormalize_mem_stdSimplex
    (fun x ↦ stateMass_nonneg Q φ c x)
    (by simpa [expressedMass_def] using (mem_posExpressedDomain_iff Q φ c |>.mp hc).ne')

/-! ### Measurability of lexical measurements and calibrated posteriors -/

/-- The declared-state lexical mass map `c ↦ stateMass Q φ c` is measurable. -/
@[fun_prop]
theorem measurable_stateMass {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) :
    Measurable (stateMass Q φ) := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  simp_rw [stateMass_def]
  exact (Kernel.measurable_coe Q (hφ (measurableSet_singleton_some x))).ennreal_toReal

/-- The total expressed lexical mass `c ↦ expressedMass Q φ c` is measurable. -/
@[fun_prop]
theorem measurable_expressedMass {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) :
    Measurable (expressedMass Q φ) := by
  have hfun : expressedMass Q φ = fun c ↦ ∑ x : 𝒳, stateMass Q φ c x :=
    funext (expressedMass_def Q φ)
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun x _ ↦
    (measurable_pi_apply x).comp (measurable_stateMass Q φ hφ)

/-- The positive-expressed-mass domain $\mathcal{C}_u^+$ is measurable. -/
theorem measurableSet_posExpressedDomain {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞]
    [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) :
    MeasurableSet (posExpressedDomain Q φ) := by
  rw [posExpressedDomain_def]
  exact (measurable_expressedMass Q φ hφ) measurableSet_Ioi

/-- The normalized lexical composition map `c ↦ lexicalComposition Q φ c` is measurable. -/
@[fun_prop]
theorem measurable_lexicalComposition {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞]
    [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) :
    Measurable (lexicalComposition Q φ) := by
  have hfun : lexicalComposition Q φ =
      TauCeti.Probability.dirichletNormalize ∘ stateMass Q φ :=
    funext (lexicalComposition_def Q φ)
  rw [hfun]
  exact TauCeti.Probability.measurable_dirichletNormalize.comp (measurable_stateMass Q φ hφ)

/-- Restriction of the normalized lexical composition to the positive-expressed-mass domain
`posExpressedDomain Q φ` equipped with its trace `σ`-algebra is measurable. -/
theorem measurable_lexicalComposition_subtype {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞]
    [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ) :
    Measurable (fun c : posExpressedDomain Q φ ↦ lexicalComposition Q φ c) := by
  exact (measurable_lexicalComposition Q φ hφ).comp measurable_subtype_coe

/-- Composition of the normalized lexical composition with a measurable context map `C` is
measurable on the evidence domain `{y : 𝒴 // C y ∈ posExpressedDomain Q φ}` equipped with its
trace `σ`-algebra. -/
theorem measurable_lexicalComposition_comp_subtype {𝒞 ℛ 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    {C : 𝒴 → 𝒞} (hC : Measurable C) :
    Measurable (fun y : {y : 𝒴 // C y ∈ posExpressedDomain Q φ} ↦
      lexicalComposition Q φ (C y)) := by
  exact (measurable_lexicalComposition Q φ hφ).comp (hC.comp measurable_subtype_coe)

/-- Held-out calibrated posterior estimator $\widehat{\boldsymbol{\pi}}_u(y) =
\widehat{g}_u(\boldsymbol{p}_u(C_u(y)))$. -/
noncomputable def calibratedPosterior {𝒞 ℛ 𝒳 𝒴 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (gHat : EuclideanSpace ℝ 𝒳 → EuclideanSpace ℝ 𝒳)
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (C : 𝒴 → 𝒞) (y : 𝒴) : EuclideanSpace ℝ 𝒳 :=
  gHat (lexicalComposition Q φ (C y))

/-- Defining equation of `calibratedPosterior`. -/
theorem calibratedPosterior_def {𝒞 ℛ 𝒳 𝒴 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (gHat : EuclideanSpace ℝ 𝒳 → EuclideanSpace ℝ 𝒳)
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (C : 𝒴 → 𝒞) :
    calibratedPosterior gHat Q φ C = fun y ↦ gHat (lexicalComposition Q φ (C y)) := by
  rfl

/-- Evaluation equation of `calibratedPosterior`. -/
@[simp]
theorem calibratedPosterior_apply {𝒞 ℛ 𝒳 𝒴 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (gHat : EuclideanSpace ℝ 𝒳 → EuclideanSpace ℝ 𝒳)
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (C : 𝒴 → 𝒞) (y : 𝒴) :
    calibratedPosterior gHat Q φ C y = gHat (lexicalComposition Q φ (C y)) := by
  rfl

/-- If the calibration map `gHat` takes values in the standard simplex on `P_u` and
`lexicalComposition Q φ (C y) ∈ P_u`, then `calibratedPosterior gHat Q φ C y` lies in the
standard simplex. -/
theorem calibratedPosterior_mem_stdSimplex {𝒞 ℛ 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    (gHat : EuclideanSpace ℝ 𝒳 → EuclideanSpace ℝ 𝒳)
    (P_u : Set (EuclideanSpace ℝ 𝒳))
    (hg : ∀ p ∈ P_u, ⇑(gHat p) ∈
      Set.range (fun s : Convexity.StdSimplex ℝ 𝒳 ↦ ⇑s.weights))
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (C : 𝒴 → 𝒞) {y : 𝒴}
    (hy : lexicalComposition Q φ (C y) ∈ P_u) :
    ⇑(calibratedPosterior gHat Q φ C y) ∈
      Set.range (fun s : Convexity.StdSimplex ℝ 𝒳 ↦ ⇑s.weights) := by
  rw [calibratedPosterior_apply]
  exact hg (lexicalComposition Q φ (C y)) hy

/-- Measurability of the calibrated posterior estimator on the positive-expressed evidence domain
when `gHat` is measurable on a calibration domain `P_u` containing the image of
`lexicalComposition Q φ ∘ C` on that domain. -/
theorem measurable_calibratedPosterior_comp_subtype {𝒞 ℛ 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴]
    (gHat : EuclideanSpace ℝ 𝒳 → EuclideanSpace ℝ 𝒳)
    (P_u : Set (EuclideanSpace ℝ 𝒳))
    (hg : Measurable (fun p : P_u ↦ gHat p))
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    {C : 𝒴 → 𝒞} (hC : Measurable C)
    (himg : ∀ y : {y : 𝒴 // C y ∈ posExpressedDomain Q φ},
      lexicalComposition Q φ (C y) ∈ P_u) :
    Measurable (fun y : {y : 𝒴 // C y ∈ posExpressedDomain Q φ} ↦
      calibratedPosterior gHat Q φ C y) := by
  have hsub : Measurable (fun y : {y : 𝒴 // C y ∈ posExpressedDomain Q φ} ↦
      (⟨lexicalComposition Q φ (C y), himg y⟩ : P_u)) :=
    (measurable_lexicalComposition_comp_subtype Q φ hφ hC).subtype_mk
  exact hg.comp hsub

end Papers.arxiv_2607_17447
