module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Papers.arxiv_2604_22055.TubularConvergence

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.Probability.Kernel.Composition.ParallelComp
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Replica-Exchange State Space, Exchange Kernels, and Reversibility (`arXiv:2604.22055v1`)

Constructs the joint manifold-ambient state space `StateSpace ξ = ↥(implicitManifold ξ) × ℝ^n`,
target measures `manifoldTargetMeasure` and `jointTargetMeasure`, the manifold exchange involution
`manifoldExchangeMap`, exact and Gram Metropolis–Hastings exchange kernels (`exactExchangeKernel`
and `gramExchangeKernel`), independent cold/hot evolution kernels (`indepEvolutionKernel`), the
full replica-exchange kernel `replicaExchangeKernel`, symmetrized kernel
`symmetrizedReplicaExchangeKernel`, and Gram-approximated kernel `gramReplicaExchangeKernel` for
Section 4.3–4.4 of `arXiv:2604.22055v1`.

## Main declarations

- `Papers.arxiv_2604_22055.StateSpace`,
  `Papers.arxiv_2604_22055.manifoldTargetMeasure`,
  `Papers.arxiv_2604_22055.jointTargetMeasure`,
  `Papers.arxiv_2604_22055.isProbabilityMeasure_manifoldTargetMeasure`,
  `Papers.arxiv_2604_22055.isProbabilityMeasure_jointTargetMeasure`: joint state space and
  target probability measures on `↥M × ℝ^n`.
- `Papers.arxiv_2604_22055.manifoldInvolutiveTube`,
  `Papers.arxiv_2604_22055.manifoldExchangeMap`,
  `Papers.arxiv_2604_22055.manifoldExchangeMap_involutive`,
  `Papers.arxiv_2604_22055.lintegral_comp_manifoldExchangeMap_jointTargetMeasure`: exchange
  involution and change-of-variables on `↥M × ℝ^n`.
- `Papers.arxiv_2604_22055.exactExchangeAcceptProb`,
  `Papers.arxiv_2604_22055.gramExchangeAcceptProb`,
  `Papers.arxiv_2604_22055.exactExchangeKernel`,
  `Papers.arxiv_2604_22055.gramExchangeKernel`,
  `Papers.arxiv_2604_22055.exactExchangeKernel_isReversible`: Metropolis–Hastings exchange
  kernels and detailed balance of `exactExchangeKernel` with respect to `jointTargetMeasure`.
- `Papers.arxiv_2604_22055.indepEvolutionKernel`,
  `Papers.arxiv_2604_22055.indepEvolutionKernel_isReversible`,
  `Papers.arxiv_2604_22055.replicaExchangeKernel`,
  `Papers.arxiv_2604_22055.symmetrizedReplicaExchangeKernel`,
  `Papers.arxiv_2604_22055.gramReplicaExchangeKernel`,
  `Papers.arxiv_2604_22055.replicaExchangeKernel_invariant`: independent cold/hot evolution,
  full and symmetrized replica-exchange transition kernels, and `Π`-invariance of `P` (see
  `ReplicaExchangeMarkov.lean` for `Π`-reversibility of `Q ∘ P_ε ∘ Q` and Theorems 4.4–4.5).

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Theorem 4.4 (reversibility/invariance steps).

## Formalization Notes

See `README.md#formalization-notes` and `ErrataMarkovAndC3.lean` (Counterexample 3a):
`replicaExchangeKernel = exactExchangeKernel ∘ₖ indepEvolutionKernel` is invariant for
`jointTargetMeasure`, not reversible in general; `symmetrizedReplicaExchangeKernel` is reversible.
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

section StateSpaceAndTargetMeasures

variable {n m : ℕ}

/-- Joint state space `↥(implicitManifold ξ) × ℝ^n` for the cold chain `q ∈ M` and hot chain
`x ∈ ℝ^n` in Algorithm 3–4 and Theorem 4.4–4.5. -/
abbrev StateSpace (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Type :=
  ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)

lemma StateSpace_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    StateSpace ξ = (↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)) := by
  rfl

private lemma measurable_stateToAmbient
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    Measurable (fun z : StateSpace ξ ↦ (z.1.1, z.2)) :=
  ((measurable_subtype_coe : Measurable (Subtype.val : ↥(implicitManifold ξ) → _)).comp
    measurable_fst).prodMk measurable_snd

/-- `targetMeasure V ξ` assigns zero mass to the complement of `implicitManifold ξ`. -/
theorem targetMeasure_compl_eq_zero
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : Continuous ξ) :
    targetMeasure V ξ (implicitManifold ξ)ᶜ = 0 := by
  have hM_meas : MeasurableSet (implicitManifold ξ) :=
    (isClosed_implicitManifold hξ).measurableSet
  have hsurf0 : surfaceMeasure n m (implicitManifold ξ) (implicitManifold ξ)ᶜ = 0 := by
    rw [surfaceMeasure_def, Measure.restrict_apply hM_meas.compl, compl_inter_self, measure_empty]
  have hres0 : (surfaceMeasure n m (implicitManifold ξ)).restrict (implicitManifold ξ)ᶜ = 0 :=
    Measure.restrict_eq_zero.mpr hsurf0
  rw [targetMeasure_def, normalizedDensityMeasure_apply _ _ hM_meas.compl, hres0,
    lintegral_zero_measure, mul_zero]

theorem surfaceMeasure_image_pos_of_manifoldTargetMeasure_pos
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : Continuous ξ) {S : Set (↥(implicitManifold ξ))} (hS : MeasurableSet S)
    (hpos : 0 < manifoldTargetMeasure V ξ S) :
    0 < surfaceMeasure n m (implicitManifold ξ) (Subtype.val '' S) := by
  have hM_meas : MeasurableSet (implicitManifold ξ) :=
    (isClosed_implicitManifold hξ).measurableSet
  have himg_meas : MeasurableSet (Subtype.val '' S) :=
    (MeasurableEmbedding.subtype_coe hM_meas).measurableSet_image.mpr hS
  rw [manifoldTargetMeasure_apply hξ S, targetMeasure_def,
    normalizedDensityMeasure_apply _ _ himg_meas] at hpos
  by_contra hle
  have h0 : surfaceMeasure n m (implicitManifold ξ) (Subtype.val '' S) = 0 :=
    le_antisymm (not_lt.mp hle) bot_le
  have hres0 : (surfaceMeasure n m (implicitManifold ξ)).restrict (Subtype.val '' S) = 0 :=
    Measure.restrict_eq_zero.mpr h0
  rw [hres0, lintegral_zero_measure, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Pushing `manifoldTargetMeasure V ξ` forward along `Subtype.val` recovers `targetMeasure V ξ`.
-/
theorem map_coe_manifoldTargetMeasure
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : Continuous ξ) :
    (manifoldTargetMeasure V ξ).map Subtype.val = targetMeasure V ξ := by
  have hM_meas : MeasurableSet (implicitManifold ξ) :=
    (isClosed_implicitManifold hξ).measurableSet
  have hemb : MeasurableEmbedding
      (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n)) :=
    MeasurableEmbedding.subtype_coe hM_meas
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, manifoldTargetMeasure_def,
    hemb.comap_apply, Subtype.image_preimage_coe]
  have hdisj : Disjoint (s ∩ implicitManifold ξ) (s ∩ (implicitManifold ξ)ᶜ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hunion : (s ∩ implicitManifold ξ) ∪ (s ∩ (implicitManifold ξ)ᶜ) = s := by
    ext x; by_cases hx : x ∈ implicitManifold ξ <;> simp
  have hcompl0 : targetMeasure V ξ (s ∩ (implicitManifold ξ)ᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right (targetMeasure_compl_eq_zero hξ)
  calc targetMeasure V ξ (implicitManifold ξ ∩ s)
    _ = targetMeasure V ξ (s ∩ implicitManifold ξ) := by rw [inter_comm]
    _ = targetMeasure V ξ (s ∩ implicitManifold ξ) +
          targetMeasure V ξ (s ∩ (implicitManifold ξ)ᶜ) := by rw [hcompl0, add_zero]
    _ = targetMeasure V ξ ((s ∩ implicitManifold ξ) ∪ (s ∩ (implicitManifold ξ)ᶜ)) :=
        (measure_union hdisj (hs.inter hM_meas.compl)).symm
    _ = targetMeasure V ξ s := by rw [hunion]

theorem integrable_exp_neg_of_isCompact
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : Continuous V) :
    Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)) := by
  have : IsFiniteMeasure (surfaceMeasure n m (implicitManifold ξ)) :=
    isFiniteMeasure_surfaceMeasure_of_isCompact hξ hM_comp
  obtain ⟨q_min, _, hq_min⟩ := hM_comp.exists_isMinOn hM hV.continuousOn
  have hexp_meas : Measurable (fun q ↦ Real.exp (-V q)) :=
    Real.measurable_exp.comp hV.neg.measurable
  refine (integrable_const (Real.exp (-V q_min))).mono' hexp_meas.aestronglyMeasurable ?_
  rw [surfaceMeasure_def]
  refine (ae_restrict_iff' (isClosed_implicitManifold hξ.smooth.continuous).measurableSet).mpr
    (Filter.Eventually.of_forall fun q hq ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (neg_le_neg (hq_min hq))

theorem isProbabilityMeasure_manifoldTargetMeasure
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ))) :
    IsProbabilityMeasure (manifoldTargetMeasure V ξ) := by
  have : IsProbabilityMeasure (targetMeasure V ξ) :=
    isProbabilityMeasure_targetMeasure_of_integrable hξ hM hV hint
  refine ⟨?_⟩
  have hmap := map_coe_manifoldTargetMeasure (V := V) hξ.smooth.continuous
  calc manifoldTargetMeasure V ξ univ
    _ = ((manifoldTargetMeasure V ξ).map Subtype.val) univ := by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
    _ = targetMeasure V ξ univ := by rw [hmap]
    _ = 1 := measure_univ

theorem isProbabilityMeasure_manifoldTargetMeasure_of_isCompact
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : Continuous V) :
    IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
  isProbabilityMeasure_manifoldTargetMeasure hξ hM hV
    (integrable_exp_neg_of_isCompact hξ hM hM_comp hV)

theorem lintegral_manifoldTargetMeasure
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : Continuous ξ) {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q : ↥(implicitManifold ξ), f q.1 ∂(manifoldTargetMeasure V ξ) =
      ∫⁻ q, f q ∂(targetMeasure V ξ) := by
  rw [← map_coe_manifoldTargetMeasure (V := V) hξ,
    lintegral_map hf measurable_subtype_coe]

theorem integral_manifoldTargetMeasure
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : Continuous ξ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f (targetMeasure V ξ)) :
    ∫ q : ↥(implicitManifold ξ), f q.1 ∂(manifoldTargetMeasure V ξ) =
      ∫ q, f q ∂(targetMeasure V ξ) := by
  rw [← map_coe_manifoldTargetMeasure (V := V) hξ] at hf ⊢
  exact (integral_map measurable_subtype_coe.aemeasurable hf).symm

/-- Joint product target measure `Π(dq, dx) = μ(dq) π_ε(dx)` on `↥M × ℝ^n`. -/
noncomputable def jointTargetMeasure
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    Measure (StateSpace ξ) :=
  (manifoldTargetMeasure V ξ).prod (relaxedMeasure V ξ ε)

lemma jointTargetMeasure_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    jointTargetMeasure V ξ ε = (manifoldTargetMeasure V ξ).prod (relaxedMeasure V ξ ε) := by
  rfl

theorem isProbabilityMeasure_jointTargetMeasure
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (jointTargetMeasure V ξ ε) := by
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  rw [jointTargetMeasure_def]
  infer_instance

theorem isProbabilityMeasure_jointTargetMeasure_of_isCompact
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
  isProbabilityMeasure_jointTargetMeasure hξ hM hV
    (integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous) hε

theorem measurePreserving_prodMap_coe_id
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    {ε : ℝ} (hε : 0 < ε) :
    MeasurePreserving
      (Prod.map (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n)) id)
      (jointTargetMeasure V ξ ε) ((targetMeasure V ξ).prod (relaxedMeasure V ξ ε)) := by
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  have h1 : MeasurePreserving (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n))
      (manifoldTargetMeasure V ξ) (targetMeasure V ξ) :=
    ⟨measurable_subtype_coe, map_coe_manifoldTargetMeasure hξ.smooth.continuous⟩
  have h2 : MeasurePreserving (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (relaxedMeasure V ξ ε) (relaxedMeasure V ξ ε) := MeasurePreserving.id _
  exact h1.prod h2

end StateSpaceAndTargetMeasures

section ManifoldExchangeInvolution

variable {n m : ℕ}

/-- Admissible involutive tube `D_M` lifted to `StateSpace ξ = ↥M × ℝ^n`. -/
def manifoldInvolutiveTube
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    Set (StateSpace ξ) :=
  {z | (z.1.1, z.2) ∈ involutiveTube ξ τ}

lemma manifoldInvolutiveTube_def
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    manifoldInvolutiveTube ξ τ = {z | (z.1.1, z.2) ∈ involutiveTube ξ τ} := by
  rfl

@[simp]
lemma mem_manifoldInvolutiveTube_iff
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {τ : ℝ}
    {z : StateSpace ξ} :
    z ∈ manifoldInvolutiveTube ξ τ ↔ (z.1.1, z.2) ∈ involutiveTube ξ τ := by
  rfl

theorem measurableSet_manifoldInvolutiveTube
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    MeasurableSet (manifoldInvolutiveTube ξ τ) :=
  (measurableSet_involutiveTube hξ hM hτ hreach).preimage measurable_stateToAmbient

/-- Exchange involution `S` restricted to `StateSpace ξ = ↥M × ℝ^n`. -/
noncomputable def manifoldExchangeMap
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℝ)
    (z : StateSpace ξ) : StateSpace ξ :=
  @dite _ (z ∈ manifoldInvolutiveTube ξ τ ∧
      (exchangeMap ξ τ (z.1.1, z.2)).1 ∈ implicitManifold ξ) (Classical.propDecidable _)
    (fun h ↦ (⟨(exchangeMap ξ τ (z.1.1, z.2)).1, h.2⟩, (exchangeMap ξ τ (z.1.1, z.2)).2))
    (fun _ ↦ z)

lemma manifoldExchangeMap_def
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℝ) (z : StateSpace ξ) :
    manifoldExchangeMap ξ τ z =
      @dite _ (z ∈ manifoldInvolutiveTube ξ τ ∧
          (exchangeMap ξ τ (z.1.1, z.2)).1 ∈ implicitManifold ξ) (Classical.propDecidable _)
        (fun h ↦ (⟨(exchangeMap ξ τ (z.1.1, z.2)).1, h.2⟩, (exchangeMap ξ τ (z.1.1, z.2)).2))
        (fun _ ↦ z) := by
  rfl

theorem coe_manifoldExchangeMap
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (z : StateSpace ξ) :
    ((manifoldExchangeMap ξ τ z).1.1, (manifoldExchangeMap ξ τ z).2) =
      exchangeMap ξ τ (z.1.1, z.2) := by
  by_cases hz : z ∈ manifoldInvolutiveTube ξ τ
  · have hmem : exchangeMap ξ τ (z.1.1, z.2) ∈ involutiveTube ξ τ :=
      exchangeMap_mem_involutiveTube hξ hM hτ hreach hz
    have hm1 : (exchangeMap ξ τ (z.1.1, z.2)).1 ∈ implicitManifold ξ :=
      (mem_involutiveTube_iff.mp hmem).1
    rw [manifoldExchangeMap_def, dite_eq_left ⟨hz, hm1⟩]
  · rw [manifoldExchangeMap_def, dite_eq_right (fun h ↦ hz h.1), exchangeMap_of_not_mem hz]

theorem manifoldExchangeMap_mem_manifoldInvolutiveTube
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {z : StateSpace ξ} (hz : z ∈ manifoldInvolutiveTube ξ τ) :
    manifoldExchangeMap ξ τ z ∈ manifoldInvolutiveTube ξ τ := by
  rw [mem_manifoldInvolutiveTube_iff, coe_manifoldExchangeMap hξ hM hτ hreach]
  exact exchangeMap_mem_involutiveTube hξ hM hτ hreach hz

theorem manifoldExchangeMap_of_not_mem
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {τ : ℝ}
    {z : StateSpace ξ} (hz : z ∉ manifoldInvolutiveTube ξ τ) :
    manifoldExchangeMap ξ τ z = z := by
  rw [manifoldExchangeMap_def, dite_eq_right (fun h ↦ hz h.1)]

theorem manifoldExchangeMap_involutive
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    Function.Involutive (manifoldExchangeMap ξ τ) := by
  intro z
  have hinv := (exchangeMap_involutive hξ hM hτ hreach).1
  apply Prod.ext
  · apply Subtype.ext
    calc (manifoldExchangeMap ξ τ (manifoldExchangeMap ξ τ z)).1.1
      _ = (exchangeMap ξ τ ((manifoldExchangeMap ξ τ z).1.1,
            (manifoldExchangeMap ξ τ z).2)).1 :=
          congrArg Prod.fst (coe_manifoldExchangeMap hξ hM hτ hreach _)
      _ = (exchangeMap ξ τ (exchangeMap ξ τ (z.1.1, z.2))).1 := by
          rw [coe_manifoldExchangeMap hξ hM hτ hreach]
      _ = z.1.1 := congrArg Prod.fst (hinv (z.1.1, z.2))
  · calc (manifoldExchangeMap ξ τ (manifoldExchangeMap ξ τ z)).2
      _ = (exchangeMap ξ τ ((manifoldExchangeMap ξ τ z).1.1,
            (manifoldExchangeMap ξ τ z).2)).2 :=
          congrArg Prod.snd (coe_manifoldExchangeMap hξ hM hτ hreach _)
      _ = (exchangeMap ξ τ (exchangeMap ξ τ (z.1.1, z.2))).2 := by
          rw [coe_manifoldExchangeMap hξ hM hτ hreach]
      _ = z.2 := congrArg Prod.snd (hinv (z.1.1, z.2))

theorem measurable_manifoldExchangeMap
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    Measurable (manifoldExchangeMap ξ τ) := by
  have hS₀ : Measurable (exchangeMap ξ τ) := measurable_exchangeMap hξ hM hτ hreach
  have h1 : Measurable fun z : StateSpace ξ ↦ (manifoldExchangeMap ξ τ z).1 := by
    have hbase : Measurable fun z : StateSpace ξ ↦ (exchangeMap ξ τ (z.1.1, z.2)).1 :=
      measurable_fst.comp (hS₀.comp measurable_stateToAmbient)
    have hfun : (fun z : StateSpace ξ ↦ (manifoldExchangeMap ξ τ z).1) =
        fun z ↦ ⟨(exchangeMap ξ τ (z.1.1, z.2)).1, by
          have hm := (manifoldExchangeMap ξ τ z).1.2
          rwa [← congrArg Prod.fst (coe_manifoldExchangeMap hξ hM hτ hreach z)]⟩ := by
      funext z
      exact Subtype.ext (congrArg Prod.fst (coe_manifoldExchangeMap hξ hM hτ hreach z))
    rw [hfun]
    exact hbase.subtype_mk
  have h2 : Measurable fun z : StateSpace ξ ↦ (manifoldExchangeMap ξ τ z).2 := by
    have hfun : (fun z : StateSpace ξ ↦ (manifoldExchangeMap ξ τ z).2) =
        fun z ↦ (exchangeMap ξ τ (z.1.1, z.2)).2 := by
      funext z; exact congrArg Prod.snd (coe_manifoldExchangeMap hξ hM hτ hreach z)
    rw [hfun]
    exact measurable_snd.comp (hS₀.comp measurable_stateToAmbient)
  exact h1.prodMk h2

private lemma measurable_extendStateFun
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : Continuous ξ) {G : StateSpace ξ → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      @dite _ (w.1 ∈ implicitManifold ξ) (Classical.propDecidable _)
        (fun h ↦ G (⟨w.1, h⟩, w.2)) (fun _ ↦ 0)) := by
  have hM_meas : MeasurableSet (implicitManifold ξ) :=
    (isClosed_implicitManifold hξ).measurableSet
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := implicitManifold ξ ×ˢ univ
  have hS : MeasurableSet S := hM_meas.prod MeasurableSet.univ
  have hemb : MeasurableEmbedding
      (Subtype.val : S → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    MeasurableEmbedding.subtype_coe hS
  let φ : S → StateSpace ξ := fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
  have hφ_meas : Measurable φ :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk
      (measurable_snd.comp measurable_subtype_coe)
  let G₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun w ↦
    @dite _ (w.1 ∈ implicitManifold ξ) (Classical.propDecidable _)
      (fun h ↦ G (⟨w.1, h⟩, w.2)) (fun _ ↦ 0)
  intro B hB
  by_cases h0 : (0 : ℝ≥0∞) ∈ B
  · have hpre : G₀ ⁻¹' B = ((Subtype.val : S → _) '' ((G ∘ φ) ⁻¹' B)) ∪ Sᶜ := by
      ext w
      by_cases hw : w.1 ∈ implicitManifold ξ
      · have hwS : w ∈ S := ⟨hw, mem_univ _⟩
        simp only [G₀, mem_preimage, dite_eq_left hw, mem_union, mem_image, Subtype.exists,
          Function.comp_apply, mem_compl_iff, hwS, not_true_eq_false, or_false]
        exact ⟨fun h ↦ ⟨w, hwS, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by subst heq; exact h⟩
      · have hwS : w ∉ S := fun h ↦ hw h.1
        simp only [G₀, mem_preimage, dite_eq_right hw, h0, mem_union, mem_image, Subtype.exists,
          Function.comp_apply, mem_compl_iff, hwS, not_false_eq_true, or_true]
    rw [hpre]
    exact (hemb.measurableSet_image.mpr ((hG.comp hφ_meas) hB)).union hS.compl
  · have hpre : G₀ ⁻¹' B = (Subtype.val : S → _) '' ((G ∘ φ) ⁻¹' B) := by
      ext w
      by_cases hw : w.1 ∈ implicitManifold ξ
      · have hwS : w ∈ S := ⟨hw, mem_univ _⟩
        simp only [G₀, mem_preimage, dite_eq_left hw, mem_image, Subtype.exists,
          Function.comp_apply]
        exact ⟨fun h ↦ ⟨w, hwS, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by subst heq; exact h⟩
      · have hwS : w ∉ S := fun h ↦ hw h.1
        simp only [G₀, mem_preimage, dite_eq_right hw, h0, mem_image, Subtype.exists,
          Function.comp_apply, false_iff]
        rintro ⟨w', hw', _, rfl⟩
        exact hwS hw'
    rw [hpre]
    exact hemb.measurableSet_image.mpr ((hG.comp hφ_meas) hB)

/-- Change-of-variables identity on `jointTargetMeasure V ξ ε` under `manifoldExchangeMap ξ τ`. -/
theorem lintegral_comp_manifoldExchangeMap_jointTargetMeasure
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    {ε : ℝ} (hε : 0 < ε)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {G : StateSpace ξ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z in manifoldInvolutiveTube ξ τ, G (manifoldExchangeMap ξ τ z)
      ∂(jointTargetMeasure V ξ ε) =
    ∫⁻ z in manifoldInvolutiveTube ξ τ,
      ENNReal.ofReal ((unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
          unnormProdDensity V ξ ε (z.1.1, z.2)) * exactExchangeJac ξ (z.1.1, z.2)) * G z
      ∂(jointTargetMeasure V ξ ε) := by
  let μ_T := targetMeasure V ξ
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  let π_ε := relaxedMeasure V ξ ε
  have : IsProbabilityMeasure μ_T :=
    isProbabilityMeasure_targetMeasure_of_integrable hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure π_ε := isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  have : SigmaFinite μ_S := sigmaFinite_surfaceMeasure_implicitManifold hξ
  let Z_M : ℝ≥0∞ := ∫⁻ q, targetWeight V q ∂μ_S
  let Z_ε : ℝ≥0∞ := ∫⁻ x, relaxedWeight V ξ ε x ∂volume
  have htw_meas : Measurable (targetWeight V) := by
    rw [show targetWeight V = fun q ↦ ENNReal.ofReal (Real.exp (-V q)) from
      funext (targetWeight_def V)]
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp hV.smooth.continuous.neg.measurable)
  have hrw_meas := measurable_relaxedWeight ε hV.smooth.continuous hξ.smooth.continuous
  let D := involutiveTube ξ τ
  let D_M := manifoldInvolutiveTube ξ τ
  have hD_meas : MeasurableSet D := measurableSet_involutiveTube hξ hM hτ hreach
  have hD_M_meas : MeasurableSet D_M := measurableSet_manifoldInvolutiveTube hξ hM hτ hreach
  have hS₀ : Measurable (exchangeMap ξ τ) := measurable_exchangeMap hξ hM hτ hreach
  let G₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun w ↦
    @dite _ (w.1 ∈ implicitManifold ξ) (Classical.propDecidable _)
      (fun h ↦ G (⟨w.1, h⟩, w.2)) (fun _ ↦ 0)
  have hG₀ : Measurable G₀ := measurable_extendStateFun hξ.smooth.continuous hG
  have hmp := measurePreserving_prodMap_coe_id (V := V) hξ hM hV hint hε
  have hlift : ∀ H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      Measurable H →
      ∫⁻ z in D_M, H (z.1.1, z.2) ∂(jointTargetMeasure V ξ ε) =
        (Z_M⁻¹ * Z_ε⁻¹) * ∫⁻ w in D,
          (targetWeight V w.1 * relaxedWeight V ξ ε w.2) * H w ∂(μ_S.prod volume) := by
    intro H hH
    have hcomp_ind :
        ∫⁻ z in D_M, H (z.1.1, z.2) ∂(jointTargetMeasure V ξ ε) =
          ∫⁻ w in D, H w ∂(μ_T.prod π_ε) := by
      rw [← lintegral_indicator hD_M_meas, ← lintegral_indicator hD_meas,
        ← hmp.lintegral_comp (hH.indicator hD_meas)]
      refine lintegral_congr fun z ↦ ?_
      have hmapz : Prod.map (Subtype.val : ↥(implicitManifold ξ) → _) id z = (z.1.1, z.2) := rfl
      by_cases hz : z ∈ D_M
      · have hwD : (z.1.1, z.2) ∈ D := hz
        rw [indicator_of_mem hz, hmapz, indicator_of_mem hwD]
      · have hwD : (z.1.1, z.2) ∉ D := hz
        rw [indicator_of_notMem hz, hmapz, indicator_of_notMem hwD]
    rw [hcomp_ind, ← lintegral_indicator hD_meas,
      MeasureTheory.lintegral_prod _ (hH.indicator hD_meas).aemeasurable]
    have hqx_m : ∀ q, Measurable fun x ↦ D.indicator H (q, x) := fun q ↦
      (hH.indicator hD_meas).comp measurable_prodMk_left
    have hinner1 : ∀ q, ∫⁻ x, D.indicator H (q, x) ∂π_ε =
        Z_ε⁻¹ * ∫⁻ x, relaxedWeight V ξ ε x * D.indicator H (q, x) ∂volume := fun q ↦ by
      rw [show π_ε = relaxedMeasure V ξ ε from rfl, relaxedMeasure_def,
        normalizedDensityMeasure_def, lintegral_smul_measure,
        lintegral_withDensity_eq_lintegral_mul volume hrw_meas (hqx_m q),
        smul_eq_mul]
      simp only [Pi.mul_apply, Z_ε]
    simp_rw [hinner1]
    have hinner_m2 : Measurable fun q ↦
        ∫⁻ x, relaxedWeight V ξ ε x * D.indicator H (q, x) ∂volume :=
      ((hrw_meas.comp measurable_snd).mul (hH.indicator hD_meas)).lintegral_prod_right'
    have hprod_meas : Measurable fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        D.indicator (fun w ↦ (targetWeight V w.1 * relaxedWeight V ξ ε w.2) * H w) w :=
      (((htw_meas.comp measurable_fst).mul (hrw_meas.comp measurable_snd)).mul hH).indicator
        hD_meas
    calc ∫⁻ q, Z_ε⁻¹ * ∫⁻ x, relaxedWeight V ξ ε x * D.indicator H (q, x) ∂volume ∂μ_T
      _ = Z_ε⁻¹ * ∫⁻ q, ∫⁻ x, relaxedWeight V ξ ε x * D.indicator H (q, x) ∂volume ∂μ_T :=
          lintegral_const_mul _ hinner_m2
      _ = Z_ε⁻¹ * (Z_M⁻¹ * ∫⁻ q, targetWeight V q *
            ∫⁻ x, relaxedWeight V ξ ε x * D.indicator H (q, x) ∂volume ∂μ_S) := by
          rw [show μ_T = targetMeasure V ξ from rfl, targetMeasure_def,
            normalizedDensityMeasure_def, lintegral_smul_measure,
            lintegral_withDensity_eq_lintegral_mul μ_S htw_meas hinner_m2, smul_eq_mul]
          simp only [Pi.mul_apply, Z_M, μ_S]
      _ = (Z_M⁻¹ * Z_ε⁻¹) * ∫⁻ q, ∫⁻ x,
            D.indicator (fun w ↦ (targetWeight V w.1 * relaxedWeight V ξ ε w.2) * H w) (q, x)
              ∂volume ∂μ_S := by
          rw [← mul_assoc, mul_comm Z_ε⁻¹ Z_M⁻¹]
          congr 1
          refine lintegral_congr fun q ↦ ?_
          have hprod_q : Measurable fun x ↦ relaxedWeight V ξ ε x * D.indicator H (q, x) :=
            hrw_meas.mul (hqx_m q)
          rw [← lintegral_const_mul _ hprod_q]
          refine lintegral_congr fun x ↦ ?_
          by_cases hw : (q, x) ∈ D <;> simp [hw, mul_assoc]
      _ = (Z_M⁻¹ * Z_ε⁻¹) * ∫⁻ w in D,
            (targetWeight V w.1 * relaxedWeight V ξ ε w.2) * H w ∂(μ_S.prod volume) := by
          rw [← MeasureTheory.lintegral_prod _ hprod_meas.aemeasurable, lintegral_indicator hD_meas]
  have hLHS_eq : ∫⁻ z in D_M, G (manifoldExchangeMap ξ τ z) ∂(jointTargetMeasure V ξ ε) =
      ∫⁻ z in D_M, (G₀ ∘ exchangeMap ξ τ) (z.1.1, z.2) ∂(jointTargetMeasure V ξ ε) := by
    refine setLIntegral_congr_fun hD_M_meas fun z hz ↦ ?_
    have hSwD : exchangeMap ξ τ (z.1.1, z.2) ∈ D :=
      exchangeMap_mem_involutiveTube hξ hM hτ hreach hz
    have hSw1 : (exchangeMap ξ τ (z.1.1, z.2)).1 ∈ implicitManifold ξ :=
      (mem_involutiveTube_iff.mp hSwD).1
    have hcoe := coe_manifoldExchangeMap hξ hM hτ hreach z
    have hpair : manifoldExchangeMap ξ τ z =
        (⟨(exchangeMap ξ τ (z.1.1, z.2)).1, hSw1⟩, (exchangeMap ξ τ (z.1.1, z.2)).2) :=
      Prod.ext (Subtype.ext (congrArg Prod.fst hcoe))
        (congrArg (Prod.snd : EuclideanSpace ℝ (Fin n) × _ → _) hcoe)
    simp only [Function.comp_apply, G₀, dite_eq_left hSw1, hpair]
  let H_R' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal ((unnormProdDensity V ξ ε (exchangeMap ξ τ w) /
        unnormProdDensity V ξ ε w) * D.indicator (exactExchangeJac ξ) w) * G₀ w
  have hex_meas : Measurable (D.indicator (exactExchangeJac ξ)) :=
    measurable_indicator_of_continuousOn hD_meas
      (continuousOn_exactExchangeJac hξ hM hτ hreach hjac)
  have hupd := measurable_unnormProdDensity ε hV.smooth.continuous hξ.smooth.continuous
  have hH_R' : Measurable H_R' :=
    (ENNReal.measurable_ofReal.comp
      (((hupd.comp hS₀).div hupd).mul hex_meas)).mul hG₀
  have hRHS_eq :
      ∫⁻ z in D_M,
        ENNReal.ofReal ((unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
            unnormProdDensity V ξ ε (z.1.1, z.2)) * exactExchangeJac ξ (z.1.1, z.2)) * G z
        ∂(jointTargetMeasure V ξ ε) =
      ∫⁻ z in D_M, H_R' (z.1.1, z.2) ∂(jointTargetMeasure V ξ ε) := by
    refine setLIntegral_congr_fun hD_M_meas fun z hz ↦ ?_
    have hwD : (z.1.1, z.2) ∈ D := hz
    have hqM : z.1.1 ∈ implicitManifold ξ := z.1.2
    simp only [H_R', indicator_of_mem hwD, G₀, dite_eq_left hqM]
  rw [hLHS_eq, hRHS_eq, hlift _ (hG₀.comp hS₀), hlift H_R' hH_R']
  congr 1
  let F_cov : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun w ↦
    (targetWeight V (exchangeMap ξ τ w).1 * relaxedWeight V ξ ε (exchangeMap ξ τ w).2) * G₀ w
  have hF_cov : Measurable F_cov :=
    ((htw_meas.comp (measurable_fst.comp hS₀)).mul
      (hrw_meas.comp (measurable_snd.comp hS₀))).mul hG₀
  have hcov := lintegral_comp_exchangeMap hξ hM hτ hreach hjac hF_cov
  have hcov_lhs : ∫⁻ w in D, F_cov (exchangeMap ξ τ w) ∂(μ_S.prod volume) =
      ∫⁻ w in D, (targetWeight V w.1 * relaxedWeight V ξ ε w.2) * (G₀ ∘ exchangeMap ξ τ) w
        ∂(μ_S.prod volume) := by
    refine setLIntegral_congr_fun hD_meas fun w _ ↦ ?_
    simp only [F_cov, Function.comp_apply, (exchangeMap_involutive hξ hM hτ hreach).1 w]
  have hcov_rhs : ∫⁻ w in D, ENNReal.ofReal (exactExchangeJac ξ w) * F_cov w ∂(μ_S.prod volume) =
      ∫⁻ w in D, (targetWeight V w.1 * relaxedWeight V ξ ε w.2) * H_R' w ∂(μ_S.prod volume) := by
    refine setLIntegral_congr_fun hD_meas fun w hw ↦ ?_
    have hpi_w : targetWeight V w.1 * relaxedWeight V ξ ε w.2 =
        ENNReal.ofReal (unnormProdDensity V ξ ε w) := by
      rw [targetWeight_def, relaxedWeight_def, unnormProdDensity_def,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hpi_Sw : targetWeight V (exchangeMap ξ τ w).1 *
          relaxedWeight V ξ ε (exchangeMap ξ τ w).2 =
        ENNReal.ofReal (unnormProdDensity V ξ ε (exchangeMap ξ τ w)) := by
      rw [targetWeight_def, relaxedWeight_def, unnormProdDensity_def,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hmul_id : unnormProdDensity V ξ ε w *
          ((unnormProdDensity V ξ ε (exchangeMap ξ τ w) / unnormProdDensity V ξ ε w) *
            exactExchangeJac ξ w) =
        exactExchangeJac ξ w * unnormProdDensity V ξ ε (exchangeMap ξ τ w) := by
      have hpos := (unnormProdDensity_pos V ξ ε w).ne'
      field_simp [hpos]
    dsimp only [F_cov, H_R']
    rw [indicator_of_mem hw, ← mul_assoc _ _ (G₀ w), ← mul_assoc _ _ (G₀ w)]
    congr 1
    rw [hpi_Sw, hpi_w, ← ENNReal.ofReal_mul (exactExchangeJac_nonneg ξ w),
      ← ENNReal.ofReal_mul (unnormProdDensity_pos V ξ ε w).le, hmul_id]
  rw [← hcov_lhs, hcov, hcov_rhs]

end ManifoldExchangeInvolution

section ExchangeKernelsAndSymmetrization

variable {n m : ℕ}

private noncomputable def exchangeAcceptProbAux
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (J : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : StateSpace ξ) : ℝ≥0∞ :=
  @ite _ (z ∈ manifoldInvolutiveTube ξ τ) (Classical.propDecidable _)
    (ENNReal.ofReal (min 1
      ((unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
        unnormProdDensity V ξ ε (z.1.1, z.2)) * J (z.1.1, z.2))))
    0

private lemma exchangeAcceptProbAux_le_one
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (J : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : StateSpace ξ) :
    exchangeAcceptProbAux V ξ τ ε J z ≤ 1 := by
  by_cases hz : z ∈ manifoldInvolutiveTube ξ τ
  · simp only [exchangeAcceptProbAux, ite_eq_left hz]
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one
  · simp only [exchangeAcceptProbAux, ite_eq_right hz]
    exact zero_le_one

private lemma measurable_exchangeAcceptProbAux
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {J : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : Measurable ((involutiveTube ξ τ).indicator J)) :
    Measurable (exchangeAcceptProbAux V ξ τ ε J) := by
  have hD_M : MeasurableSet (manifoldInvolutiveTube ξ τ) :=
    measurableSet_manifoldInvolutiveTube hξ hM hτ hreach
  have hS₀ := measurable_exchangeMap hξ hM hτ hreach
  have hupd := measurable_unnormProdDensity ε hV hξ.smooth.continuous
  let raw : StateSpace ξ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (min 1
    ((unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
      unnormProdDensity V ξ ε (z.1.1, z.2)) *
      (involutiveTube ξ τ).indicator J (z.1.1, z.2)))
  have hraw : Measurable raw :=
    ENNReal.measurable_ofReal.comp (measurable_const.min
      (((hupd.comp (hS₀.comp measurable_stateToAmbient)).div
        (hupd.comp measurable_stateToAmbient)).mul (hJ.comp measurable_stateToAmbient)))
  have heq : exchangeAcceptProbAux V ξ τ ε J = (manifoldInvolutiveTube ξ τ).indicator raw := by
    ext z
    by_cases hz : z ∈ manifoldInvolutiveTube ξ τ
    · have hwD : (z.1.1, z.2) ∈ involutiveTube ξ τ := hz
      simp only [exchangeAcceptProbAux, ite_eq_left hz, indicator_of_mem hz, raw,
        indicator_of_mem hwD]
    · simp only [exchangeAcceptProbAux, ite_eq_right hz, indicator_of_notMem hz]
  rw [heq]
  exact hraw.indicator hD_M

/-- Exact replica-exchange acceptance probability `α(z, S(z))`. -/
noncomputable def exactExchangeAcceptProb
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (z : StateSpace ξ) : ℝ≥0∞ :=
  exchangeAcceptProbAux V ξ τ ε (exactExchangeJac ξ) z

lemma exactExchangeAcceptProb_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (z : StateSpace ξ) :
    exactExchangeAcceptProb V ξ τ ε z =
      @ite _ (z ∈ manifoldInvolutiveTube ξ τ) (Classical.propDecidable _)
        (ENNReal.ofReal (min 1
          ((unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
            unnormProdDensity V ξ ε (z.1.1, z.2)) * exactExchangeJac ξ (z.1.1, z.2))))
        0 := by
  rfl

lemma exactExchangeAcceptProb_of_mem
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {τ ε : ℝ} {z : StateSpace ξ} (hz : z ∈ manifoldInvolutiveTube ξ τ) :
    exactExchangeAcceptProb V ξ τ ε z = ENNReal.ofReal (min 1
      ((unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
        unnormProdDensity V ξ ε (z.1.1, z.2)) * exactExchangeJac ξ (z.1.1, z.2))) :=
  ite_eq_left hz

lemma exactExchangeAcceptProb_of_not_mem
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {τ ε : ℝ} {z : StateSpace ξ} (hz : z ∉ manifoldInvolutiveTube ξ τ) :
    exactExchangeAcceptProb V ξ τ ε z = 0 :=
  ite_eq_right hz

lemma exactExchangeAcceptProb_le_one
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (z : StateSpace ξ) :
    exactExchangeAcceptProb V ξ τ ε z ≤ 1 :=
  exchangeAcceptProbAux_le_one V ξ τ ε (exactExchangeJac ξ) z

lemma exactExchangeAcceptProb_ne_top
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (z : StateSpace ξ) :
    exactExchangeAcceptProb V ξ τ ε z ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (exactExchangeAcceptProb_le_one V ξ τ ε z)

theorem measurable_exactExchangeAcceptProb
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v) :
    Measurable (exactExchangeAcceptProb V ξ τ ε) :=
  measurable_exchangeAcceptProbAux hξ hM hV ε hτ hreach
    (measurable_indicator_of_continuousOn (measurableSet_involutiveTube hξ hM hτ hreach)
      (continuousOn_exactExchangeJac hξ hM hτ hreach hjac))

/-- Gram-approximated replica-exchange acceptance probability `\widehat{α}(z, S(z))`. -/
noncomputable def gramExchangeAcceptProb
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (z : StateSpace ξ) : ℝ≥0∞ :=
  exchangeAcceptProbAux V ξ τ ε (gramExchangeJac ξ) z

lemma gramExchangeAcceptProb_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (z : StateSpace ξ) :
    gramExchangeAcceptProb V ξ τ ε z =
      @ite _ (z ∈ manifoldInvolutiveTube ξ τ) (Classical.propDecidable _)
        (ENNReal.ofReal (min 1
          ((unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
            unnormProdDensity V ξ ε (z.1.1, z.2)) * gramExchangeJac ξ (z.1.1, z.2))))
        0 := by
  rfl

lemma gramExchangeAcceptProb_of_mem
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {τ ε : ℝ} {z : StateSpace ξ} (hz : z ∈ manifoldInvolutiveTube ξ τ) :
    gramExchangeAcceptProb V ξ τ ε z = ENNReal.ofReal (min 1
      ((unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
        unnormProdDensity V ξ ε (z.1.1, z.2)) * gramExchangeJac ξ (z.1.1, z.2))) :=
  ite_eq_left hz

lemma gramExchangeAcceptProb_of_not_mem
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {τ ε : ℝ} {z : StateSpace ξ} (hz : z ∉ manifoldInvolutiveTube ξ τ) :
    gramExchangeAcceptProb V ξ τ ε z = 0 :=
  ite_eq_right hz

lemma gramExchangeAcceptProb_le_one
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (z : StateSpace ξ) :
    gramExchangeAcceptProb V ξ τ ε z ≤ 1 :=
  exchangeAcceptProbAux_le_one V ξ τ ε (gramExchangeJac ξ) z

lemma gramExchangeAcceptProb_ne_top
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (z : StateSpace ξ) :
    gramExchangeAcceptProb V ξ τ ε z ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (gramExchangeAcceptProb_le_one V ξ τ ε z)

theorem measurable_gramExchangeAcceptProb
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    Measurable (gramExchangeAcceptProb V ξ τ ε) :=
  measurable_exchangeAcceptProbAux hξ hM hV ε hτ hreach
    (measurable_indicator_of_continuousOn (measurableSet_involutiveTube hξ hM hτ hreach)
      (continuousOn_gramExchangeJac hξ hM hτ hreach))

private lemma acceptRejectKernel_det_apply
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {α : StateSpace ξ → ℝ≥0∞} (hα : Measurable α) (z : StateSpace ξ) :
    acceptRejectKernel
        (Kernel.deterministic (manifoldExchangeMap ξ τ)
          (measurable_manifoldExchangeMap hξ hM hτ hreach))
        (fun w _ ↦ α w) z =
      α z • Measure.dirac (manifoldExchangeMap ξ τ z) + (1 - α z) • Measure.dirac z := by
  have hα2 : Measurable (Function.uncurry fun w (_ : StateSpace ξ) ↦ α w) :=
    hα.comp measurable_fst
  rw [acceptRejectKernel_apply _ hα2 z, Kernel.deterministic_apply,
    acceptRejectRejectionProb_apply, Kernel.deterministic_apply, lintegral_const,
    measure_univ, mul_one]
  congr 1
  ext s hs
  rw [withDensity_apply _ hs, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul,
    setLIntegral_const, Measure.dirac_apply' _ hs, mul_comm]

/-- Exact Metropolis–Hastings exchange transition kernel `P_ε` on `↥M × ℝ^n`. -/
noncomputable def exactExchangeKernel
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) : Kernel (StateSpace ξ) (StateSpace ξ) :=
  @dite _ (Measurable (manifoldExchangeMap ξ τ)) (Classical.propDecidable _)
    (fun h ↦ acceptRejectKernel (Kernel.deterministic (manifoldExchangeMap ξ τ) h)
      (fun z _ ↦ exactExchangeAcceptProb V ξ τ ε z))
    (fun _ ↦ 0)

lemma exactExchangeKernel_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) :
    exactExchangeKernel V ξ τ ε =
      @dite _ (Measurable (manifoldExchangeMap ξ τ)) (Classical.propDecidable _)
        (fun h ↦ acceptRejectKernel (Kernel.deterministic (manifoldExchangeMap ξ τ) h)
          (fun z _ ↦ exactExchangeAcceptProb V ξ τ ε z))
        (fun _ ↦ 0) := by
  rfl

theorem exactExchangeKernel_eq_acceptRejectKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    exactExchangeKernel V ξ τ ε =
      acceptRejectKernel
        (Kernel.deterministic (manifoldExchangeMap ξ τ)
          (measurable_manifoldExchangeMap hξ hM hτ hreach))
        (fun z _ ↦ exactExchangeAcceptProb V ξ τ ε z) :=
  dite_eq_left (measurable_manifoldExchangeMap hξ hM hτ hreach)

theorem exactExchangeKernel_apply
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    (z : StateSpace ξ) :
    exactExchangeKernel V ξ τ ε z =
      exactExchangeAcceptProb V ξ τ ε z • Measure.dirac (manifoldExchangeMap ξ τ z) +
        (1 - exactExchangeAcceptProb V ξ τ ε z) • Measure.dirac z := by
  rw [exactExchangeKernel_eq_acceptRejectKernel hξ hM ε hτ hreach]
  exact acceptRejectKernel_det_apply hξ hM hτ hreach
    (measurable_exactExchangeAcceptProb hξ hM hV ε hτ hreach hjac) z

theorem isMarkovKernel_exactExchangeKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v) :
    IsMarkovKernel (exactExchangeKernel V ξ τ ε) := by
  rw [exactExchangeKernel_eq_acceptRejectKernel hξ hM ε hτ hreach]
  exact isMarkovKernel_acceptRejectKernel _
    ((measurable_exactExchangeAcceptProb hξ hM hV ε hτ hreach hjac).comp measurable_fst)
    (fun z _ ↦ exactExchangeAcceptProb_le_one V ξ τ ε z)

theorem exactExchangeKernel_apply_not_mem
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {z : StateSpace ξ} (hz : z ∉ manifoldInvolutiveTube ξ τ) :
    exactExchangeKernel V ξ τ ε z = Measure.dirac z := by
  rw [exactExchangeKernel_apply hξ hM hV ε hτ hreach hjac,
    exactExchangeAcceptProb_of_not_mem hz, zero_smul, zero_add, tsub_zero, one_smul]

private lemma measurable_ind1 {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable (fun x : α ↦ S.indicator (1 : α → ℝ≥0∞) x) :=
  measurable_one.indicator hS

private lemma measurable_ind_mul_ind {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : γ → α} {g : γ → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : γ ↦ A.indicator (1 : α → ℝ≥0∞) (f x) * B.indicator 1 (g x)) := by
  have h1 : Measurable fun x : γ ↦ A.indicator (1 : α → ℝ≥0∞) (f x) := (measurable_ind1 hA).comp hf
  have h2 : Measurable fun x : γ ↦ B.indicator (1 : β → ℝ≥0∞) (g x) := (measurable_ind1 hB).comp hg
  change Measurable ((fun x : γ ↦ A.indicator (1 : α → ℝ≥0∞) (f x)) *
    (fun x : γ ↦ B.indicator (1 : β → ℝ≥0∞) (g x)))
  exact h1.mul h2

private lemma setLIntegral_eq_lintegral_ind_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X : Set α} (hX : MeasurableSet X) (f : α → ℝ≥0∞) :
    ∫⁻ x in X, f x ∂μ = ∫⁻ x, X.indicator (1 : α → ℝ≥0∞) x * f x ∂μ := by
  rw [← lintegral_indicator hX]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ X <;> simp [hx]

/-- **Detailed balance of `exactExchangeKernel`** with respect to `jointTargetMeasure V ξ ε`. -/
theorem exactExchangeKernel_isReversible
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    {ε : ℝ} (hε : 0 < ε)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v) :
    (exactExchangeKernel V ξ τ ε).IsReversible (jointTargetMeasure V ξ ε) := by
  rw [exactExchangeKernel_eq_acceptRejectKernel hξ hM ε hτ hreach]
  have hα_meas := measurable_exactExchangeAcceptProb hξ hM hV.smooth.continuous ε hτ hreach hjac
  have hα2 : Measurable (Function.uncurry fun z (_ : StateSpace ξ) ↦
      exactExchangeAcceptProb V ξ τ ε z) :=
    hα_meas.comp measurable_fst
  have hS_M := measurable_manifoldExchangeMap hξ hM hτ hreach
  have hD_M : MeasurableSet (manifoldInvolutiveTube ξ τ) :=
    measurableSet_manifoldInvolutiveTube hξ hM hτ hreach
  refine isReversible_acceptRejectKernel_of_accepted hα2 ?_
  intro A B hA hB
  have hrewrite : ∀ (X Y : Set (StateSpace ξ)), MeasurableSet X → MeasurableSet Y →
      ∫⁻ z in X, ∫⁻ _z' in Y, exactExchangeAcceptProb V ξ τ ε z
        ∂(Kernel.deterministic (manifoldExchangeMap ξ τ) hS_M z) ∂(jointTargetMeasure V ξ ε) =
      ∫⁻ z in manifoldInvolutiveTube ξ τ,
        X.indicator 1 z * Y.indicator 1 (manifoldExchangeMap ξ τ z) *
          exactExchangeAcceptProb V ξ τ ε z ∂(jointTargetMeasure V ξ ε) := by
    intro X Y hX hY
    have hinner : ∀ z, ∫⁻ _z' in Y, exactExchangeAcceptProb V ξ τ ε z
          ∂(Kernel.deterministic (manifoldExchangeMap ξ τ) hS_M z) =
        Y.indicator 1 (manifoldExchangeMap ξ τ z) * exactExchangeAcceptProb V ξ τ ε z := fun z ↦ by
      rw [Kernel.deterministic_apply, ← lintegral_indicator hY,
        lintegral_dirac' _ (measurable_const.indicator hY)]
      by_cases hy : manifoldExchangeMap ξ τ z ∈ Y <;> simp [hy]
    simp_rw [hinner]
    rw [setLIntegral_eq_lintegral_ind_mul hX, ← lintegral_indicator hD_M]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ manifoldInvolutiveTube ξ τ
    · rw [indicator_of_mem hz, mul_assoc]
    · rw [indicator_of_notMem hz, exactExchangeAcceptProb_of_not_mem hz, mul_zero, mul_zero]
  rw [hrewrite A B hA hB, hrewrite B A hB hA]
  let G : StateSpace ξ → ℝ≥0∞ := fun z ↦
    A.indicator 1 (manifoldExchangeMap ξ τ z) * B.indicator 1 z *
      exactExchangeAcceptProb V ξ τ ε (manifoldExchangeMap ξ τ z)
  have hG : Measurable G :=
    (measurable_ind_mul_ind hA hB hS_M measurable_id).mul (hα_meas.comp hS_M)
  have hcov := lintegral_comp_manifoldExchangeMap_jointTargetMeasure
    hξ hM hV hint hε hτ hreach hjac hG
  have hlhs_eq : ∫⁻ z in manifoldInvolutiveTube ξ τ,
        A.indicator 1 z * B.indicator 1 (manifoldExchangeMap ξ τ z) *
          exactExchangeAcceptProb V ξ τ ε z ∂(jointTargetMeasure V ξ ε) =
      ∫⁻ z in manifoldInvolutiveTube ξ τ, G (manifoldExchangeMap ξ τ z)
        ∂(jointTargetMeasure V ξ ε) := by
    refine setLIntegral_congr_fun hD_M fun z _ ↦ ?_
    simp [G, manifoldExchangeMap_involutive hξ hM hτ hreach z]
  have hrhs_eq :
      ∫⁻ z in manifoldInvolutiveTube ξ τ,
        ENNReal.ofReal ((unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
            unnormProdDensity V ξ ε (z.1.1, z.2)) * exactExchangeJac ξ (z.1.1, z.2)) * G z
        ∂(jointTargetMeasure V ξ ε) =
      ∫⁻ z in manifoldInvolutiveTube ξ τ,
        B.indicator 1 z * A.indicator 1 (manifoldExchangeMap ξ τ z) *
          exactExchangeAcceptProb V ξ τ ε z ∂(jointTargetMeasure V ξ ε) := by
    obtain ⟨_, _, _, _, _, hright⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
    refine setLIntegral_congr_fun hD_M fun z hz ↦ ?_
    have hwD : (z.1.1, z.2) ∈ involutiveTube ξ τ := hz
    have hSz : manifoldExchangeMap ξ τ z ∈ manifoldInvolutiveTube ξ τ :=
      manifoldExchangeMap_mem_manifoldInvolutiveTube hξ hM hτ hreach hz
    have hcoe := coe_manifoldExchangeMap hξ hM hτ hreach z
    have hSinv := (exchangeMap_involutive hξ hM hτ hreach).1 (z.1.1, z.2)
    rcases (mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach).mp hwD with
      ⟨hz1, hz2, hng1⟩
    obtain ⟨hqx, hng2, _⟩ := hright z.2 hz2
    have hjac1 : 0 < tubularJac ξ z.1.1 (tubularNormalCoord ξ z.2) := hjac _ hz1 _ hng1
    have hjac2 : 0 < tubularJac ξ (tubularProj ξ z.2) (tubularNormalCoord ξ z.2) :=
      hjac _ hqx _ hng2
    have hjmul := exactExchangeJac_involutive_mul hξ hwD hjac1 hjac2
    let r : ℝ := (unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
      unnormProdDensity V ξ ε (z.1.1, z.2)) * exactExchangeJac ξ (z.1.1, z.2)
    have hJpos : 0 < exactExchangeJac ξ (z.1.1, z.2) := by
      rw [exactExchangeJac_def]; exact div_pos hjac1 hjac2
    have hr_pos : 0 < r := mul_pos
      (div_pos (unnormProdDensity_pos _ _ _ _) (unnormProdDensity_pos _ _ _ _)) hJpos
    have hr_inv : (unnormProdDensity V ξ ε (exchangeMap ξ τ (exchangeMap ξ τ (z.1.1, z.2))) /
          unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2))) *
          exactExchangeJac ξ (exchangeMap ξ τ (z.1.1, z.2)) = r⁻¹ := by
      rw [hSinv, eq_inv_of_mul_eq_one_right hjmul]
      dsimp only [r]
      have hp1 : unnormProdDensity V ξ ε (z.1.1, z.2) ≠ 0 := (unnormProdDensity_pos _ _ _ _).ne'
      have hp2 : unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) ≠ 0 :=
        (unnormProdDensity_pos _ _ _ _).ne'
      field_simp [hp1, hp2, hJpos.ne']
    have hmin_eq : r * min (1 : ℝ) r⁻¹ = min (1 : ℝ) r := by
      rcases le_total 1 r with h1 | h1
      · rw [min_eq_right (inv_le_one_of_one_le₀ h1), min_eq_left h1, mul_inv_cancel₀ hr_pos.ne']
      · rw [min_eq_left ((one_le_inv₀ hr_pos).mpr h1), min_eq_right h1, mul_one]
    have hprob_eq : ENNReal.ofReal r * exactExchangeAcceptProb V ξ τ ε (manifoldExchangeMap ξ τ z) =
        exactExchangeAcceptProb V ξ τ ε z := by
      rw [exactExchangeAcceptProb_of_mem hSz, exactExchangeAcceptProb_of_mem hz, hcoe, hr_inv,
        ← ENNReal.ofReal_mul hr_pos.le, hmin_eq]
    dsimp only [G]
    calc ENNReal.ofReal r * (A.indicator 1 (manifoldExchangeMap ξ τ z) * B.indicator 1 z *
            exactExchangeAcceptProb V ξ τ ε (manifoldExchangeMap ξ τ z))
      _ = B.indicator 1 z * A.indicator 1 (manifoldExchangeMap ξ τ z) *
            (ENNReal.ofReal r * exactExchangeAcceptProb V ξ τ ε (manifoldExchangeMap ξ τ z)) := by
          ring
      _ = B.indicator 1 z * A.indicator 1 (manifoldExchangeMap ξ τ z) *
            exactExchangeAcceptProb V ξ τ ε z := by rw [hprob_eq]
  rw [hlhs_eq, hcov, hrhs_eq]

theorem exactExchangeKernel_invariant
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    {ε : ℝ} (hε : 0 < ε)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v) :
    (exactExchangeKernel V ξ τ ε).Invariant (jointTargetMeasure V ξ ε) := by
  have : IsMarkovKernel (exactExchangeKernel V ξ τ ε) :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  exact (exactExchangeKernel_isReversible hξ hM hV hint hε hτ hreach hjac).invariant

/-- Gram-approximated Metropolis–Hastings exchange transition kernel `\widehat{P}_ε`. -/
noncomputable def gramExchangeKernel
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) : Kernel (StateSpace ξ) (StateSpace ξ) :=
  @dite _ (Measurable (manifoldExchangeMap ξ τ)) (Classical.propDecidable _)
    (fun h ↦ acceptRejectKernel (Kernel.deterministic (manifoldExchangeMap ξ τ) h)
      (fun z _ ↦ gramExchangeAcceptProb V ξ τ ε z))
    (fun _ ↦ 0)

lemma gramExchangeKernel_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) :
    gramExchangeKernel V ξ τ ε =
      @dite _ (Measurable (manifoldExchangeMap ξ τ)) (Classical.propDecidable _)
        (fun h ↦ acceptRejectKernel (Kernel.deterministic (manifoldExchangeMap ξ τ) h)
          (fun z _ ↦ gramExchangeAcceptProb V ξ τ ε z))
        (fun _ ↦ 0) := by
  rfl

theorem gramExchangeKernel_eq_acceptRejectKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    gramExchangeKernel V ξ τ ε =
      acceptRejectKernel
        (Kernel.deterministic (manifoldExchangeMap ξ τ)
          (measurable_manifoldExchangeMap hξ hM hτ hreach))
        (fun z _ ↦ gramExchangeAcceptProb V ξ τ ε z) :=
  dite_eq_left (measurable_manifoldExchangeMap hξ hM hτ hreach)

theorem gramExchangeKernel_apply
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (z : StateSpace ξ) :
    gramExchangeKernel V ξ τ ε z =
      gramExchangeAcceptProb V ξ τ ε z • Measure.dirac (manifoldExchangeMap ξ τ z) +
        (1 - gramExchangeAcceptProb V ξ τ ε z) • Measure.dirac z := by
  rw [gramExchangeKernel_eq_acceptRejectKernel hξ hM ε hτ hreach]
  exact acceptRejectKernel_det_apply hξ hM hτ hreach
    (measurable_gramExchangeAcceptProb hξ hM hV ε hτ hreach) z

theorem isMarkovKernel_gramExchangeKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    IsMarkovKernel (gramExchangeKernel V ξ τ ε) := by
  rw [gramExchangeKernel_eq_acceptRejectKernel hξ hM ε hτ hreach]
  exact isMarkovKernel_acceptRejectKernel _
    ((measurable_gramExchangeAcceptProb hξ hM hV ε hτ hreach).comp measurable_fst)
    (fun z _ ↦ gramExchangeAcceptProb_le_one V ξ τ ε z)

theorem gramExchangeKernel_apply_not_mem
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {z : StateSpace ξ} (hz : z ∉ manifoldInvolutiveTube ξ τ) :
    gramExchangeKernel V ξ τ ε z = Measure.dirac z := by
  rw [gramExchangeKernel_apply hξ hM hV ε hτ hreach,
    gramExchangeAcceptProb_of_not_mem hz, zero_smul, zero_add, tsub_zero, one_smul]

/-- Independent `K`-step cold/hot evolution product kernel `P_μ^K ∥ₖ P_{π_ε}^K` on
`StateSpace ξ = ↥M × ℝ^n`. -/
noncomputable def indepEvolutionKernel
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    Kernel (StateSpace ξ) (StateSpace ξ) :=
  (P_cold ^ K) ∥ₖ (P_hot ^ K)

lemma indepEvolutionKernel_def
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    indepEvolutionKernel P_cold P_hot K = (P_cold ^ K) ∥ₖ (P_hot ^ K) := by
  rfl

theorem indepEvolutionKernel_apply
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    [IsSFiniteKernel P_cold] [IsSFiniteKernel P_hot] (z : StateSpace ξ) :
    indepEvolutionKernel P_cold P_hot K z = ((P_cold ^ K) z.1).prod ((P_hot ^ K) z.2) := by
  rw [indepEvolutionKernel_def, Kernel.parallelComp_apply]

theorem isMarkovKernel_indepEvolutionKernel
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot] :
    IsMarkovKernel (indepEvolutionKernel P_cold P_hot K) := by
  rw [indepEvolutionKernel_def]
  infer_instance

private lemma lintegral_reversible_swap
    {α : Type*} [MeasurableSpace α] {κ : Kernel α α} [IsFiniteKernel κ]
    {μ : Measure α} [SigmaFinite μ] (hrev : κ.IsReversible μ)
    {f : α → α → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ x, ∫⁻ y, f x y ∂(κ x) ∂μ = ∫⁻ y, ∫⁻ x, f x y ∂(κ y) ∂μ := by
  have hswap := isReversible_iff_map_swap_compProd.mp hrev
  have hm : Measurable fun p : α × α ↦ f p.1 p.2 := hf
  have hm_swap : Measurable fun p : α × α ↦ f p.2 p.1 := hm.comp measurable_swap
  have h1 := Measure.lintegral_compProd (μ := μ) (κ := κ) hm
  have h2 : ∫⁻ p : α × α, f p.1 p.2 ∂(μ ⊗ₘ κ) = ∫⁻ p : α × α, f p.2 p.1 ∂(μ ⊗ₘ κ) := by
    conv_lhs => rw [← hswap]
    rw [lintegral_map hm measurable_swap]
    rfl
  rw [← h1, h2, Measure.lintegral_compProd (μ := μ) (κ := κ) hm_swap]

private lemma isReversible_pow
    {α : Type*} [MeasurableSpace α] {κ : Kernel α α} [IsMarkovKernel κ]
    {μ : Measure α} [SigmaFinite μ] (hrev : κ.IsReversible μ) (K : ℕ) :
    (κ ^ K).IsReversible μ := by
  induction K with
  | zero =>
    intro A B hA hB
    rw [pow_zero, Kernel.one_def]
    simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hA]
    rw [← lintegral_indicator hA, ← lintegral_indicator hB]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  | succ K ih =>
    intro A B hA hB
    have hpow_l : κ ^ (K + 1) = (κ ^ K) ∘ₖ κ := by rw [Kernel.pow_add, pow_one]
    have hpow_r : κ ^ (K + 1) = κ ∘ₖ (κ ^ K) := by
      rw [show K + 1 = 1 + K from Nat.add_comm K 1, Kernel.pow_add, pow_one]
    have hleft : ∫⁻ x in A, (κ ^ (K + 1)) x B ∂μ =
        ∫⁻ x, ∫⁻ y, ∫⁻ z, A.indicator 1 x * B.indicator 1 z ∂((κ ^ K) y) ∂(κ x) ∂μ := by
      rw [setLIntegral_eq_lintegral_ind_mul hA]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ A
      · simp only [indicator_of_mem hx, Pi.one_apply, one_mul, hpow_l,
          Kernel.comp_apply' _ _ _ hB]
        exact lintegral_congr fun y ↦ (lintegral_indicator_one hB).symm
      · simp [hx]
    have hright : ∫⁻ z in B, (κ ^ (K + 1)) z A ∂μ =
        ∫⁻ z, ∫⁻ y, ∫⁻ x, A.indicator 1 x * B.indicator 1 z ∂(κ y) ∂((κ ^ K) z) ∂μ := by
      rw [setLIntegral_eq_lintegral_ind_mul hB]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ B
      · simp only [indicator_of_mem hz, Pi.one_apply, one_mul, mul_one, hpow_r,
          Kernel.comp_apply' _ _ _ hA]
        exact lintegral_congr fun y ↦ (lintegral_indicator_one hA).symm
      · simp [hz]
    rw [hleft, hright]
    have hf1 : Measurable (Function.uncurry fun x y ↦
        ∫⁻ z, A.indicator 1 x * B.indicator 1 z ∂((κ ^ K) y)) :=
      (measurable_ind_mul_ind hA hB (measurable_fst.comp measurable_fst)
        measurable_snd).lintegral_kernel_prod_right' (κ := (κ ^ K).comap Prod.snd measurable_snd)
    rw [lintegral_reversible_swap hrev hf1]
    have hmid : (∫⁻ y, ∫⁻ x, ∫⁻ z, A.indicator 1 x * B.indicator 1 z ∂((κ ^ K) y) ∂(κ y) ∂μ) =
        ∫⁻ y, ∫⁻ z, ∫⁻ x, A.indicator 1 x * B.indicator 1 z ∂(κ y) ∂((κ ^ K) y) ∂μ :=
      lintegral_congr fun _ ↦ lintegral_lintegral_swap
        (measurable_ind_mul_ind hA hB measurable_fst measurable_snd).aemeasurable
    rw [hmid]
    have hf2 : Measurable (Function.uncurry fun y z ↦
        ∫⁻ x, A.indicator 1 x * B.indicator 1 z ∂(κ y)) :=
      (measurable_ind_mul_ind hA hB measurable_snd
        (measurable_snd.comp measurable_fst)).lintegral_kernel_prod_right'
        (κ := κ.comap Prod.fst measurable_fst)
    exact lintegral_reversible_swap ih hf2

theorem indepEvolutionKernel_isReversible
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot]
    {μ : Measure (↥(implicitManifold ξ))} {π : Measure (EuclideanSpace ℝ (Fin n))}
    [SigmaFinite μ] [SigmaFinite π]
    (h_cold : P_cold.IsReversible μ) (h_hot : P_hot.IsReversible π) (K : ℕ) :
    (indepEvolutionKernel P_cold P_hot K).IsReversible (μ.prod π) := by
  have h1 := isReversible_pow h_cold K
  have h2 := isReversible_pow h_hot K
  intro A B hA hB
  have hexp : ∀ (X Y : Set (StateSpace ξ)), MeasurableSet X → MeasurableSet Y →
      ∫⁻ z in X, indepEvolutionKernel P_cold P_hot K z Y ∂(μ.prod π) =
        ∫⁻ q₁, ∫⁻ x₁, ∫⁻ q₂, ∫⁻ x₂,
          X.indicator 1 (q₁, x₁) * Y.indicator 1 (q₂, x₂)
          ∂((P_hot ^ K) x₁) ∂((P_cold ^ K) q₁) ∂π ∂μ := by
    intro X Y hX hY
    rw [setLIntegral_eq_lintegral_ind_mul hX]
    have hm1 : Measurable fun z : StateSpace ξ ↦
        X.indicator 1 z * indepEvolutionKernel P_cold P_hot K z Y :=
      (measurable_ind1 hX).mul ((indepEvolutionKernel P_cold P_hot K).measurable_coe hY)
    rw [MeasureTheory.lintegral_prod _ hm1.aemeasurable]
    refine lintegral_congr fun q₁ ↦ lintegral_congr fun x₁ ↦ ?_
    rw [indepEvolutionKernel_apply]
    by_cases hz : (q₁, x₁) ∈ X
    · simp only [indicator_of_mem hz, Pi.one_apply, one_mul]
      rw [← lintegral_indicator_one hY,
        MeasureTheory.lintegral_prod _ (measurable_ind1 hY).aemeasurable]
    · simp [hz]
  rw [hexp A B hA hB, hexp B A hB hA]
  have hswap1 : ∀ q₁, (∫⁻ x₁, ∫⁻ q₂, ∫⁻ x₂,
        A.indicator 1 (q₁, x₁) * B.indicator 1 (q₂, x₂)
        ∂((P_hot ^ K) x₁) ∂((P_cold ^ K) q₁) ∂π) =
      ∫⁻ q₂, ∫⁻ x₁, ∫⁻ x₂,
        A.indicator 1 (q₁, x₁) * B.indicator 1 (q₂, x₂)
        ∂((P_hot ^ K) x₁) ∂π ∂((P_cold ^ K) q₁) := fun q₁ ↦ by
    refine lintegral_lintegral_swap ?_
    exact ((measurable_ind_mul_ind hA hB
      (measurable_const.prodMk (measurable_fst.comp measurable_fst))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).lintegral_kernel_prod_right'
      (κ := (P_hot ^ K).comap Prod.fst measurable_fst)).aemeasurable
  simp_rw [hswap1]
  have hhot_step : ∀ q₁ q₂, (∫⁻ x₁, ∫⁻ x₂,
        A.indicator 1 (q₁, x₁) * B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) x₁) ∂π) =
      ∫⁻ x₂, ∫⁻ x₁,
        A.indicator 1 (q₁, x₁) * B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) x₂) ∂π := fun q₁ q₂ ↦ by
    exact lintegral_reversible_swap h2 (measurable_ind_mul_ind hA hB
      (measurable_const.prodMk measurable_fst) (measurable_const.prodMk measurable_snd))
  simp_rw [hhot_step]
  have hcold_step :
      (∫⁻ q₁, ∫⁻ q₂, ∫⁻ x₂, ∫⁻ x₁,
          A.indicator 1 (q₁, x₁) * B.indicator 1 (q₂, x₂)
            ∂((P_hot ^ K) x₂) ∂π ∂((P_cold ^ K) q₁) ∂μ) =
        ∫⁻ q₂, ∫⁻ q₁, ∫⁻ x₂, ∫⁻ x₁,
          A.indicator 1 (q₁, x₁) * B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) x₂) ∂π ∂((P_cold ^ K) q₂)
          ∂μ := by
    have hm : Measurable (Function.uncurry fun q₁ q₂ ↦
        ∫⁻ x₂, ∫⁻ x₁, A.indicator 1 (q₁, x₁) * B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) x₂) ∂π) :=
      ((measurable_ind_mul_ind hA hB
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))).lintegral_kernel_prod_right'
        (κ := (P_hot ^ K).comap Prod.snd measurable_snd)).lintegral_prod_right'
    exact lintegral_reversible_swap h1 hm
  rw [hcold_step]
  refine lintegral_congr fun q₂ ↦ ?_
  have hsw : (∫⁻ q₁, ∫⁻ x₂, ∫⁻ x₁,
        A.indicator 1 (q₁, x₁) * B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) x₂) ∂π ∂((P_cold ^ K) q₂)) =
      ∫⁻ x₂, ∫⁻ q₁, ∫⁻ x₁,
        A.indicator 1 (q₁, x₁) * B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) x₂) ∂((P_cold ^ K) q₂) ∂π :=
    lintegral_lintegral_swap ((measurable_ind_mul_ind hA hB
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      (measurable_const.prodMk (measurable_snd.comp measurable_fst))).lintegral_kernel_prod_right'
      (κ := (P_hot ^ K).comap Prod.snd measurable_snd)).aemeasurable
  rw [hsw]
  refine lintegral_congr fun x₁ ↦ lintegral_congr fun q₁ ↦ lintegral_congr fun x₂ ↦ mul_comm _ _

theorem indepEvolutionKernel_invariant
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    [IsSFiniteKernel P_cold] [IsSFiniteKernel P_hot]
    {μ : Measure (↥(implicitManifold ξ))} {π : Measure (EuclideanSpace ℝ (Fin n))}
    (h_cold : P_cold.Invariant μ) (h_hot : P_hot.Invariant π) (K : ℕ) :
    (indepEvolutionKernel P_cold P_hot K).Invariant (μ.prod π) := by
  rw [indepEvolutionKernel_def]
  exact (h_cold.pow K).parallelComp (h_hot.pow K)

/-- Full replica-exchange transition kernel `P := P_ε ∘ (P_μ^K ∥ₖ P_{π_ε}^K)`. -/
noncomputable def replicaExchangeKernel
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ)
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    Kernel (StateSpace ξ) (StateSpace ξ) :=
  exactExchangeKernel V ξ τ ε ∘ₖ indepEvolutionKernel P_cold P_hot K

lemma replicaExchangeKernel_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ)
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    replicaExchangeKernel V ξ τ ε P_cold P_hot K =
      exactExchangeKernel V ξ τ ε ∘ₖ indepEvolutionKernel P_cold P_hot K := by
  rfl

/-- Symmetrized replica-exchange kernel `Q ∘ P_ε ∘ Q` (`Q = P_μ^K ∥ₖ P_{π_ε}^K`), which is
reversible with respect to `Π = μ ⊗ π_ε` (whereas `P = P_ε ∘ Q` is in general non-reversible, per
Counterexample 3a in `ErrataMarkovAndC3.lean`). -/
noncomputable def symmetrizedReplicaExchangeKernel
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ)
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    Kernel (StateSpace ξ) (StateSpace ξ) :=
  indepEvolutionKernel P_cold P_hot K ∘ₖ
    (exactExchangeKernel V ξ τ ε ∘ₖ indepEvolutionKernel P_cold P_hot K)

lemma symmetrizedReplicaExchangeKernel_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ)
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    symmetrizedReplicaExchangeKernel V ξ τ ε P_cold P_hot K =
      indepEvolutionKernel P_cold P_hot K ∘ₖ
        (exactExchangeKernel V ξ τ ε ∘ₖ indepEvolutionKernel P_cold P_hot K) := by
  rfl

/-- Gram-approximated replica-exchange transition kernel
`\widehat{P} := \widehat{P}_ε ∘ (P_μ^K ∥ₖ P_{π_ε}^K)`. -/
noncomputable def gramReplicaExchangeKernel
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ)
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    Kernel (StateSpace ξ) (StateSpace ξ) :=
  gramExchangeKernel V ξ τ ε ∘ₖ indepEvolutionKernel P_cold P_hot K

lemma gramReplicaExchangeKernel_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ)
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    gramReplicaExchangeKernel V ξ τ ε P_cold P_hot K =
      gramExchangeKernel V ξ τ ε ∘ₖ indepEvolutionKernel P_cold P_hot K := by
  rfl

theorem isMarkovKernel_replicaExchangeKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot] :
    IsMarkovKernel (replicaExchangeKernel V ξ τ ε P_cold P_hot K) := by
  have : IsMarkovKernel (exactExchangeKernel V ξ τ ε) :=
    isMarkovKernel_exactExchangeKernel hξ hM hV ε hτ hreach hjac
  have : IsMarkovKernel (indepEvolutionKernel P_cold P_hot K) :=
    isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  rw [replicaExchangeKernel_def]
  infer_instance

theorem isMarkovKernel_gramReplicaExchangeKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot] :
    IsMarkovKernel (gramReplicaExchangeKernel V ξ τ ε P_cold P_hot K) := by
  have : IsMarkovKernel (gramExchangeKernel V ξ τ ε) :=
    isMarkovKernel_gramExchangeKernel hξ hM hV ε hτ hreach
  have : IsMarkovKernel (indepEvolutionKernel P_cold P_hot K) :=
    isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  rw [gramReplicaExchangeKernel_def]
  infer_instance

theorem replicaExchangeKernel_invariant
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    {ε : ℝ} (hε : 0 < ε)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} (K : ℕ)
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot]
    (h_cold : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (h_hot : P_hot.Invariant (relaxedMeasure V ξ ε)) :
    (replicaExchangeKernel V ξ τ ε P_cold P_hot K).Invariant (jointTargetMeasure V ξ ε) := by
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  exact (exactExchangeKernel_invariant hξ hM hV hint hε hτ hreach hjac).comp
    (indepEvolutionKernel_invariant h_cold h_hot K)

end ExchangeKernelsAndSymmetrization

end Papers.arxiv_2604_22055
