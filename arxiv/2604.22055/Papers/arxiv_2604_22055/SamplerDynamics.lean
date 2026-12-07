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

public import Papers.arxiv_2604_22055.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Papers.arxiv_2604_22055.TubularIntegration
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Algorithm 1 (Relaxed HMC) and Algorithm 2 (Constrained HMC) Kernels

Formalizes the penalized relaxed potential and Algorithm 1 transition kernel
targeting `relaxedMeasure V ξ ε`, together with Algorithm 2 cotangent-projected
reversibility-checked RATTLE Metropolis kernel on `↥(implicitManifold ξ)`.

## Main declarations

- `Papers.arxiv_2604_22055.relaxedPotential`,
  `Papers.arxiv_2604_22055.relaxedHmcKernel`,
  `Papers.arxiv_2604_22055.relaxedHmcKernel_acceptProb_eq`,
  `Papers.arxiv_2604_22055.isMarkovKernel_relaxedHmcKernel`,
  `Papers.arxiv_2604_22055.relaxedHmcKernel_isReversible`,
  `Papers.arxiv_2604_22055.relaxedHmcKernel_invariant`: Algorithm 1
  Markovity, detailed balance, and invariance with respect to `relaxedMeasure V ξ ε`.
- `Papers.arxiv_2604_22055.chmcReversibleLocus`,
  `Papers.arxiv_2604_22055.chmcCheckedProposal`,
  `Papers.arxiv_2604_22055.chmcSubtypeProposal`,
  `Papers.arxiv_2604_22055.chmcPhaseKernel`,
  `Papers.arxiv_2604_22055.chmcKernel`,
  `Papers.arxiv_2604_22055.isMarkovKernel_chmcPhaseKernel`,
  `Papers.arxiv_2604_22055.isMarkovKernel_chmcKernel`,
  `Papers.arxiv_2604_22055.chmcPhaseKernel_acceptProb_eq`,
  `Papers.arxiv_2604_22055.chmcPhaseKernel_abort_of_not_mem`,
  `Papers.arxiv_2604_22055.cotangentGaussianKernel`,
  `Papers.arxiv_2604_22055.cotangentTargetMeasure`,
  `Papers.arxiv_2604_22055.cotangentLiouvilleMeasure`,
  `Papers.arxiv_2604_22055.chmcPhaseKernel_isReversible`,
  `Papers.arxiv_2604_22055.chmcKernel_isReversible`,
  `Papers.arxiv_2604_22055.chmcKernel_invariant`,
  `Papers.arxiv_2604_22055.chmcKernel_isReversible_circle_witness`: Algorithm 2
  reversibility check, involution proposal, acceptance probability, abort behavior, intrinsic
  cotangent Liouville measure, detailed balance/invariance with respect to `manifoldTargetMeasure`,
  and a non-trivial `S¹` witness.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Sections 3.1–3.2 (Algorithms 1 and 2).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement discrepancies in
downstream theorems.
-/

public section

namespace Papers.arxiv_2604_22055

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal InnerProductSpace

section Algorithm1HMCAndAlgorithm2CHMC

variable {n m : ℕ}

private lemma measurable_gradient (U : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (gradient U) := by
  have heq : gradient U =
      fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ U x) :=
    funext fun _ ↦ rfl
  rw [heq]
  borelize (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
    (measurable_fderiv ℝ U)

/-- Penalized relaxed potential `U_ε(x) = V(x) + ‖ξ(x)‖² / ε` targeting `relaxedMeasure V ξ ε`. -/
noncomputable def relaxedPotential (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  V x + ‖ξ x‖ ^ 2 / ε

lemma relaxedPotential_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    relaxedPotential V ξ ε x = V x + ‖ξ x‖ ^ 2 / ε := by
  rfl

@[simp]
lemma hmcBoltzmannDensity_relaxedPotential_eq (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    ProbabilityTheory.hmcBoltzmannDensity (relaxedPotential V ξ ε) = relaxedWeight V ξ ε := by
  ext x
  rw [ProbabilityTheory.hmcBoltzmannDensity_def, relaxedPotential_def, relaxedWeight_def]
  congr 2
  ring

/-- Algorithm 1: standard HMC Markov kernel targeting `relaxedMeasure V ξ ε`
with identity mass matrix, leapfrog step size `δ`, and `L` leapfrog steps, constructed directly
from `ProbabilityTheory.hmcBoltzmannKernel`. -/
noncomputable def relaxedHmcKernel (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε δ : ℝ) (L : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.hmcBoltzmannKernel (1 : Matrix (Fin n) (Fin n) ℝ)
    (relaxedPotential V ξ ε) (gradient (relaxedPotential V ξ ε)) δ L

lemma relaxedHmcKernel_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε δ : ℝ) (L : ℕ) :
    relaxedHmcKernel V ξ ε δ L =
      ProbabilityTheory.hmcBoltzmannKernel (1 : Matrix (Fin n) (Fin n) ℝ)
        (relaxedPotential V ξ ε) (gradient (relaxedPotential V ξ ε)) δ L := by
  rfl

/-- Algorithm 1's phase-space Metropolis–Hastings acceptance ratio equals
`min(1, exp(-H_ε(q', p') + H_ε(q, p)))` (Algorithm 1, line 10). -/
theorem relaxedHmcKernel_acceptProb_eq (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (z z' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.hmcPhaseAcceptProb (1 : Matrix (Fin n) (Fin n) ℝ)
        (ProbabilityTheory.hmcBoltzmannDensity (relaxedPotential V ξ ε)) z z' =
      min 1 (ENNReal.ofReal (Real.exp
        (-hamiltonian (relaxedPotential V ξ ε) z'.1 z'.2 +
          hamiltonian (relaxedPotential V ξ ε) z.1 z.2))) := by
  rw [ProbabilityTheory.hmcPhaseAcceptProb_hmcBoltzmannDensity_eq_hmcHamiltonianAcceptProb
    Matrix.PosDef.one (relaxedPotential V ξ ε),
    ProbabilityTheory.hmcHamiltonianAcceptProb_def]
  congr 3
  have hz : ProbabilityTheory.separableHamiltonian (1 : Matrix (Fin n) (Fin n) ℝ)
      (relaxedPotential V ξ ε) z = hamiltonian (relaxedPotential V ξ ε) z.1 z.2 := rfl
  have hz' : ProbabilityTheory.separableHamiltonian (1 : Matrix (Fin n) (Fin n) ℝ)
      (relaxedPotential V ξ ε) z' = hamiltonian (relaxedPotential V ξ ε) z'.1 z'.2 := rfl
  rw [hz, hz']
  ring

/-- `relaxedHmcKernel V ξ ε δ L` is a Markov kernel whenever `V` and `ξ` are measurable. -/
theorem isMarkovKernel_relaxedHmcKernel {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (ε δ : ℝ) (L : ℕ)
    (hV : Measurable V) (hξ : Measurable ξ) :
    IsMarkovKernel (relaxedHmcKernel V ξ ε δ L) := by
  have hU : Measurable (relaxedPotential V ξ ε) :=
    hV.add ((hξ.norm.pow_const 2).div_const ε)
  exact ProbabilityTheory.isMarkovKernel_hmcBoltzmannKernel _ hU
    (measurable_gradient (relaxedPotential V ξ ε)) δ L

/-- **Algorithm 1 detailed balance** (`.tex:186`, `.tex:1045-1046`):
`relaxedHmcKernel V ξ ε δ L` is reversible with respect to `relaxedMeasure V ξ ε`. -/
theorem relaxedHmcKernel_isReversible {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (ε δ : ℝ) (L : ℕ)
    (hV : Measurable V) (hξ : Measurable ξ) :
    (relaxedHmcKernel V ξ ε δ L).IsReversible (relaxedMeasure V ξ ε) := by
  have hU : Measurable (relaxedPotential V ξ ε) :=
    hV.add ((hξ.norm.pow_const 2).div_const ε)
  have hrev_unnorm := ProbabilityTheory.isReversible_hmcBoltzmannKernel Matrix.PosDef.one hU
    (measurable_gradient (relaxedPotential V ξ ε)) δ L
  rw [hmcBoltzmannDensity_relaxedPotential_eq] at hrev_unnorm
  rw [relaxedMeasure_def, normalizedDensityMeasure_def]
  exact ProbabilityTheory.isReversible_smul_measure hrev_unnorm _

/-- **Algorithm 1 stationarity** (`.tex:186`, `.tex:1045-1046`):
`relaxedMeasure V ξ ε` is invariant under `relaxedHmcKernel V ξ ε δ L`. -/
theorem relaxedHmcKernel_invariant {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (ε δ : ℝ) (L : ℕ)
    (hV : Measurable V) (hξ : Measurable ξ) :
    (relaxedHmcKernel V ξ ε δ L).Invariant (relaxedMeasure V ξ ε) := by
  have : IsMarkovKernel (relaxedHmcKernel V ξ ε δ L) :=
    isMarkovKernel_relaxedHmcKernel ε δ L hV hξ
  exact (relaxedHmcKernel_isReversible ε δ L hV hξ).invariant

/-- Reversibility-check domain (Algorithm 2, line 7) for a constrained phase-space integrator
`Φ : ℝ^n × ℝ^n → ℝ^n × ℝ^n`: both `z` and `Φ(z)` lie in the cotangent bundle `T^* M`, and
running `Φ` backward via momentum flip `R ∘ Φ ∘ R` recovers `z`. -/
def chmcReversibleLocus
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {z | z.1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ z.1 z.2 = 0 ∧
    (Φ z).1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ (Φ z).1 (Φ z).2 = 0 ∧
    ProbabilityTheory.momentumFlip (Φ (ProbabilityTheory.momentumFlip (Φ z))) = z}

lemma chmcReversibleLocus_def
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chmcReversibleLocus ξ Φ =
      {z | z.1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ z.1 z.2 = 0 ∧
        (Φ z).1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ (Φ z).1 (Φ z).2 = 0 ∧
        ProbabilityTheory.momentumFlip (Φ (ProbabilityTheory.momentumFlip (Φ z))) = z} := by
  rfl

@[simp]
lemma mem_chmcReversibleLocus_iff
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    z ∈ chmcReversibleLocus ξ Φ ↔
      z.1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ z.1 z.2 = 0 ∧
      (Φ z).1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ (Φ z).1 (Φ z).2 = 0 ∧
      ProbabilityTheory.momentumFlip (Φ (ProbabilityTheory.momentumFlip (Φ z))) = z := by
  rfl

theorem measurableSet_chmcReversibleLocus
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (hΦ : Measurable Φ) :
    MeasurableSet (chmcReversibleLocus ξ Φ) := by
  have hm_M : MeasurableSet (implicitManifold ξ) := by
    rw [implicitManifold_def]
    exact (measurableSet_singleton 0).preimage hξ
  have hm_fd : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ ξ z.1 z.2 := TauCeti.measurable_fderiv_apply ℝ ξ
  have hm_flip : Measurable
      (ProbabilityTheory.momentumFlip : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    measurable_fst.prodMk measurable_snd.neg
  have h1 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      z.1 ∈ implicitManifold ξ} := hm_M.preimage measurable_fst
  have h2 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      fderiv ℝ ξ z.1 z.2 = 0} := (measurableSet_singleton 0).preimage hm_fd
  have h3 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      (Φ z).1 ∈ implicitManifold ξ} := hm_M.preimage (measurable_fst.comp hΦ)
  have h4 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      fderiv ℝ ξ (Φ z).1 (Φ z).2 = 0} :=
    (measurableSet_singleton 0).preimage (hm_fd.comp hΦ)
  have h5 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      ProbabilityTheory.momentumFlip (Φ (ProbabilityTheory.momentumFlip (Φ z))) = z} :=
    measurableSet_eq_fun (hm_flip.comp (hΦ.comp (hm_flip.comp hΦ))) measurable_id
  simpa only [chmcReversibleLocus_def, Set.ofPred_and] using
    h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- Reversibility-checked CHMC phase proposal (Algorithm 2, lines 7 & 9): proposes
`momentumFlip (Φ z) = (q_L, -p_L)` when `z ∈ chmcReversibleLocus ξ Φ`, and aborts back to `z`
otherwise. -/
noncomputable def chmcCheckedProposal
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  @ite _ (z ∈ chmcReversibleLocus ξ Φ) (Classical.propDecidable _)
    (ProbabilityTheory.momentumFlip (Φ z)) z

lemma chmcCheckedProposal_def
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chmcCheckedProposal ξ Φ z =
      @ite _ (z ∈ chmcReversibleLocus ξ Φ) (Classical.propDecidable _)
        (ProbabilityTheory.momentumFlip (Φ z)) z := by
  rfl

private lemma momentumFlip_mem_chmcReversibleLocus_of_mem
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ chmcReversibleLocus ξ Φ) :
    ProbabilityTheory.momentumFlip (Φ z) ∈ chmcReversibleLocus ξ Φ := by
  rcases hz with ⟨hzM, hzp, hΦM, hΦp, hrev⟩
  have hΦ_rev : Φ (ProbabilityTheory.momentumFlip (Φ z)) =
      ProbabilityTheory.momentumFlip z := by
    simpa [ProbabilityTheory.momentumFlip_momentumFlip] using
      congrArg ProbabilityTheory.momentumFlip hrev
  have hΦ_rev' : Φ ((Φ z).1, -(Φ z).2) = (z.1, -z.2) := hΦ_rev
  refine ⟨hΦM, ?_, ?_, ?_, ?_⟩
  · simp [ProbabilityTheory.momentumFlip_def, map_neg, hΦp]
  · change (Φ ((Φ z).1, -(Φ z).2)).1 ∈ implicitManifold ξ
    rw [hΦ_rev']
    exact hzM
  · change fderiv ℝ ξ (Φ ((Φ z).1, -(Φ z).2)).1 (Φ ((Φ z).1, -(Φ z).2)).2 = 0
    rw [hΦ_rev', map_neg, hzp, neg_zero]
  · simp [hΦ_rev]

theorem chmcCheckedProposal_involutive
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Function.Involutive (chmcCheckedProposal ξ Φ) := by
  intro z
  by_cases hz : z ∈ chmcReversibleLocus ξ Φ
  · have hz' : ProbabilityTheory.momentumFlip (Φ z) ∈ chmcReversibleLocus ξ Φ :=
      momentumFlip_mem_chmcReversibleLocus_of_mem hz
    have h1 : chmcCheckedProposal ξ Φ z = ProbabilityTheory.momentumFlip (Φ z) := by
      rw [chmcCheckedProposal_def, ite_eq_left hz]
    rw [h1, chmcCheckedProposal_def, ite_eq_left hz']
    exact hz.2.2.2.2
  · have h1 : chmcCheckedProposal ξ Φ z = z := by
      rw [chmcCheckedProposal_def, ite_eq_right hz]
    rw [h1, h1]

theorem measurable_chmcCheckedProposal
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (hΦ : Measurable Φ) :
    Measurable (chmcCheckedProposal ξ Φ) := by
  classical
  have hm_flip : Measurable
      (ProbabilityTheory.momentumFlip : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    measurable_fst.prodMk measurable_snd.neg
  have heq : chmcCheckedProposal ξ Φ =
      (chmcReversibleLocus ξ Φ).piecewise (ProbabilityTheory.momentumFlip ∘ Φ) id := by
    funext z
    by_cases hz : z ∈ chmcReversibleLocus ξ Φ
    · simp only [chmcCheckedProposal_def, ite_eq_left hz, Set.piecewise, Function.comp_apply]
    · simp only [chmcCheckedProposal_def, ite_eq_right hz, Set.piecewise, id_eq]
  rw [heq]
  exact Measurable.piecewise (measurableSet_chmcReversibleLocus hξ hΦ) (hm_flip.comp hΦ)
    measurable_id

/-- Subtype-valued reversibility-checked CHMC phase proposal on `↥(implicitManifold ξ) × ℝ^n`. -/
noncomputable def chmcSubtypeProposal
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)) :
    ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : (z.1.1, z.2) ∈ chmcReversibleLocus ξ Φ then
    (⟨(Φ (z.1.1, z.2)).1, h.2.2.1⟩, -(Φ (z.1.1, z.2)).2)
  else z

lemma chmcSubtypeProposal_coe
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)) :
    ((chmcSubtypeProposal ξ Φ z).1.1, (chmcSubtypeProposal ξ Φ z).2) =
      chmcCheckedProposal ξ Φ (z.1.1, z.2) := by
  classical
  by_cases h : (z.1.1, z.2) ∈ chmcReversibleLocus ξ Φ
  · simp [chmcSubtypeProposal, chmcCheckedProposal_def, h, ProbabilityTheory.momentumFlip_def]
  · simp [chmcSubtypeProposal, chmcCheckedProposal_def, h]

theorem chmcSubtypeProposal_involutive
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Function.Involutive (chmcSubtypeProposal ξ Φ) := by
  intro z
  have hcoe : ((chmcSubtypeProposal ξ Φ (chmcSubtypeProposal ξ Φ z)).1.1,
      (chmcSubtypeProposal ξ Φ (chmcSubtypeProposal ξ Φ z)).2) = (z.1.1, z.2) := by
    rw [chmcSubtypeProposal_coe, chmcSubtypeProposal_coe]
    exact chmcCheckedProposal_involutive ξ Φ (z.1.1, z.2)
  exact Prod.ext
    (Subtype.ext (congrArg
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1) hcoe))
    (congrArg (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2) hcoe)

theorem measurable_chmcSubtypeProposal
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (hΦ : Measurable Φ) :
    Measurable (chmcSubtypeProposal ξ Φ) := by
  have hm_coe : Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      chmcCheckedProposal ξ Φ (z.1.1, z.2) :=
    (measurable_chmcCheckedProposal hξ hΦ).comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      measurable_snd)
  have hfst_val : Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      (chmcSubtypeProposal ξ Φ z).1.1 := by
    have heq : (fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
        (chmcSubtypeProposal ξ Φ z).1.1) =
        fun z ↦ (chmcCheckedProposal ξ Φ (z.1.1, z.2)).1 :=
      funext fun z ↦ congrArg
        (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1)
        (chmcSubtypeProposal_coe ξ Φ z)
    rw [heq]
    exact measurable_fst.comp hm_coe
  have hfst : Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      (chmcSubtypeProposal ξ Φ z).1 :=
    hfst_val.subtype_mk
  have hsnd : Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      (chmcSubtypeProposal ξ Φ z).2 := by
    have heq : (fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
        (chmcSubtypeProposal ξ Φ z).2) =
        fun z ↦ (chmcCheckedProposal ξ Φ (z.1.1, z.2)).2 :=
      funext fun z ↦ congrArg
        (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2)
        (chmcSubtypeProposal_coe ξ Φ z)
    rw [heq]
    exact measurable_snd.comp hm_coe
  exact hfst.prodMk hsnd

/-- Phase-space CHMC Metropolis kernel on `↥(implicitManifold ξ) × ℝ^n` (Algorithm 2,
lines 7–11), built via `ProbabilityTheory.involutionMetropolisKernel`. -/
noncomputable def chmcPhaseKernel
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Kernel (↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n))
      (↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.involutionMetropolisKernel (chmcSubtypeProposal ξ Φ)
    (fun z ↦ ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
      (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2))

lemma chmcPhaseKernel_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chmcPhaseKernel V ξ Φ =
      ProbabilityTheory.involutionMetropolisKernel (chmcSubtypeProposal ξ Φ)
        (fun z ↦ ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
          (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2)) := by
  rfl

theorem measurable_chmcProj
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      (z.1, momentumProj ξ z.1.1 z.2) := by
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ momentumProj ξ p.1 p.2
  let f : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun z ↦ (z.1.1, z.2)
  have hg : Measurable g := measurable_momentumProj_apply ξ
  have hf : Measurable f := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  exact measurable_fst.prodMk (hg.comp hf)

/-- Algorithm 2: full Constrained Hamiltonian Monte Carlo transition kernel
on `↥(implicitManifold ξ)` drawing `p̃ ~ 𝒩(0, I_n)`, projecting `p₀ = momentumProj ξ q p̃`,
running `chmcPhaseKernel V ξ Φ`, and marginalizing out momentum. -/
noncomputable def chmcKernel
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)) :=
  ProbabilityTheory.marginalAuxKernel
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
    ((chmcPhaseKernel V ξ Φ).comp
      (Kernel.deterministic _ (measurable_chmcProj ξ)))

lemma chmcKernel_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chmcKernel V ξ Φ =
      ProbabilityTheory.marginalAuxKernel
        (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
        ((chmcPhaseKernel V ξ Φ).comp
          (Kernel.deterministic _ (measurable_chmcProj ξ))) := by
  rfl

theorem isMarkovKernel_chmcPhaseKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hV : Measurable V) (hξ : Measurable ξ) (hΦ : Measurable Φ) :
    IsMarkovKernel (chmcPhaseKernel V ξ Φ) := by
  have hdens : Measurable (fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
        (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2)) :=
    (ProbabilityTheory.measurable_hmcPhaseDensity _
      (ProbabilityTheory.measurable_hmcBoltzmannDensity hV)).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  exact ProbabilityTheory.isMarkovKernel_involutionMetropolisKernel
    (measurable_chmcSubtypeProposal hξ hΦ) hdens

/-- Algorithm 2's `chmcKernel V ξ Φ` is a Markov kernel on `↥(implicitManifold ξ)` whenever
`V`, `ξ`, and the RATTLE map `Φ` are measurable. -/
theorem isMarkovKernel_chmcKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hV : Measurable V) (hξ : Measurable ξ) (hΦ : Measurable Φ) :
    IsMarkovKernel (chmcKernel V ξ Φ) := by
  have : IsMarkovKernel (chmcPhaseKernel V ξ Φ) := isMarkovKernel_chmcPhaseKernel hV hξ hΦ
  rw [chmcKernel_def]
  exact ProbabilityTheory.isMarkovKernel_marginalAuxKernel _ _

/-- On `chmcReversibleLocus ξ Φ`, Algorithm 2's Metropolis–Hastings acceptance probability reduces
to `min(1, exp(-H(q', p') + H(q₀, p₀)))` (Algorithm 2, line 10). -/
theorem chmcPhaseKernel_acceptProb_eq
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    {z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)}
    (hz : (z.1.1, z.2) ∈ chmcReversibleLocus ξ Φ) :
    ProbabilityTheory.targetRatioAcceptProb
        (fun w : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
          ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
            (ProbabilityTheory.hmcBoltzmannDensity V) (w.1.1, w.2))
        z (chmcSubtypeProposal ξ Φ z) =
      min 1 (ENNReal.ofReal (Real.exp
        (-hamiltonian V (Φ (z.1.1, z.2)).1 (-(Φ (z.1.1, z.2)).2) +
          hamiltonian V z.1.1 z.2))) := by
  have hcoe : ((chmcSubtypeProposal ξ Φ z).1.1, (chmcSubtypeProposal ξ Φ z).2) =
      ProbabilityTheory.momentumFlip (Φ (z.1.1, z.2)) := by
    rw [chmcSubtypeProposal_coe, chmcCheckedProposal_def, ite_eq_left hz]
  change ProbabilityTheory.hmcPhaseAcceptProb (1 : Matrix (Fin n) (Fin n) ℝ)
      (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2)
      ((chmcSubtypeProposal ξ Φ z).1.1, (chmcSubtypeProposal ξ Φ z).2) = _
  rw [hcoe, ProbabilityTheory.hmcPhaseAcceptProb_hmcBoltzmannDensity_eq_hmcHamiltonianAcceptProb
    Matrix.PosDef.one V, ProbabilityTheory.hmcHamiltonianAcceptProb_def,
    ProbabilityTheory.momentumFlip_def]
  congr 3
  have hz1 : ProbabilityTheory.separableHamiltonian (1 : Matrix (Fin n) (Fin n) ℝ) V
      (z.1.1, z.2) = hamiltonian V z.1.1 z.2 := rfl
  have hz2 : ProbabilityTheory.separableHamiltonian (1 : Matrix (Fin n) (Fin n) ℝ) V
      ((Φ (z.1.1, z.2)).1, -(Φ (z.1.1, z.2)).2) =
      hamiltonian V (Φ (z.1.1, z.2)).1 (-(Φ (z.1.1, z.2)).2) := rfl
  rw [hz1, hz2]
  ring

/-- When `(q, momentumProj ξ q p̃)` fails the reversibility check (`∉ chmcReversibleLocus ξ Φ`),
`chmcPhaseKernel` aborts the trajectory and remains at `(q, momentumProj ξ q p̃)` with
probability `1` (Algorithm 2, line 7). -/
theorem chmcPhaseKernel_abort_of_not_mem
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hV : Measurable V) (hξ : Measurable ξ) (hΦ : Measurable Φ)
    {z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)}
    (hz : (z.1.1, z.2) ∉ chmcReversibleLocus ξ Φ) :
    chmcPhaseKernel V ξ Φ z = Measure.dirac z := by
  let ρ : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun w ↦
    ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
      (ProbabilityTheory.hmcBoltzmannDensity V) (w.1.1, w.2)
  have hdens : Measurable ρ :=
    (ProbabilityTheory.measurable_hmcPhaseDensity _
      (ProbabilityTheory.measurable_hmcBoltzmannDensity hV)).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hprop : chmcSubtypeProposal ξ Φ z = z := by
    classical
    simp [chmcSubtypeProposal, hz]
  have hz_top : ρ z ≠ ⊤ :=
    ProbabilityTheory.hmcPhaseDensity_ne_top _
      (ProbabilityTheory.hmcBoltzmannDensity_ne_top _ _)
  rw [chmcPhaseKernel_def,
    ProbabilityTheory.involutionMetropolisKernel_apply (measurable_chmcSubtypeProposal hξ hΦ)
      hdens z,
    hprop, ProbabilityTheory.targetRatioAcceptProb_self hz_top]
  simp

section CHMCReversibility

open scoped Real

/-- Cotangent-space projected Gaussian momentum refresh kernel `q ↦ (𝓝(0, I_n)).map (Π_q)`. -/
noncomputable def cotangentGaussianKernel
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Kernel (↥(implicitManifold ξ)) (EuclideanSpace ℝ (Fin n)) where
  toFun q := (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map
    (momentumProj ξ q.1)
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    have hm_proj : Measurable fun p : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
        momentumProj ξ p.1.1 p.2 :=
      (measurable_momentumProj_apply ξ).comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
    have hm_ind : Measurable fun p : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
        B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (momentumProj ξ p.1.1 p.2) :=
      (measurable_one.indicator hB).comp hm_proj
    have heq : (fun q : ↥(implicitManifold ξ) ↦
        ((ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map
          (momentumProj ξ q.1)) B) =
        fun q ↦ ∫⁻ p, B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
          (momentumProj ξ q.1 p)
          ∂(ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      ext q
      have hm_q : Measurable (momentumProj ξ q.1 : EuclideanSpace ℝ (Fin n) → _) :=
        ContinuousLinearMap.measurable _
      rw [Measure.map_apply hm_q hB, ← lintegral_indicator_one (hB.preimage hm_q)]
      rfl
    rw [heq]
    exact hm_ind.lintegral_prod_right'

lemma cotangentGaussianKernel_apply
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q : ↥(implicitManifold ξ)) :
    cotangentGaussianKernel ξ q =
      (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map
        (momentumProj ξ q.1) := by
  rfl

instance isMarkovKernel_cotangentGaussianKernel
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsMarkovKernel (cotangentGaussianKernel ξ) := by
  refine ⟨fun q ↦ ?_⟩
  rw [cotangentGaussianKernel_apply]
  have hm : Measurable (momentumProj ξ q.1 : EuclideanSpace ℝ (Fin n) → _) :=
    ContinuousLinearMap.measurable _
  exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Joint target measure `μ(dq) ⊗ 𝓝_{T_q^* M}(0, I)(dp)` on the cotangent bundle `↥M × ℝ^n`. -/
noncomputable def cotangentTargetMeasure
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measure (↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)) :=
  (manifoldTargetMeasure V ξ) ⊗ₘ (cotangentGaussianKernel ξ)

lemma cotangentTargetMeasure_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    cotangentTargetMeasure V ξ = (manifoldTargetMeasure V ξ) ⊗ₘ (cotangentGaussianKernel ξ) := by
  rfl

/-- Surface Hausdorff measure `σ_M` pulled back to the manifold subtype `↥(implicitManifold ξ)`. -/
noncomputable def manifoldSurfaceMeasure
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measure (↥(implicitManifold ξ)) :=
  Measure.comap Subtype.val (surfaceMeasure n m (implicitManifold ξ))

lemma manifoldSurfaceMeasure_def
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    manifoldSurfaceMeasure ξ =
      Measure.comap Subtype.val (surfaceMeasure n m (implicitManifold ξ)) := by
  rfl

private lemma isFiniteMeasure_manifoldTargetMeasure
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsFiniteMeasure (manifoldTargetMeasure V ξ) := by
  refine ⟨?_⟩
  rw [manifoldTargetMeasure_def]
  have hle : Measure.comap (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n))
        (targetMeasure V ξ) Set.univ ≤
      targetMeasure V ξ ((Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n)) ''
        Set.univ) :=
    Measure.comap_apply_le _ _ MeasurableSet.univ.nullMeasurableSet
  have hlt : targetMeasure V ξ Set.univ ≤ 1 := by
    rw [targetMeasure_def, normalizedDensityMeasure_apply _ _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact ENNReal.inv_mul_le_one _
  exact (hle.trans (measure_mono (Set.subset_univ _))).trans_lt (hlt.trans_lt ENNReal.one_lt_top)

private lemma sigmaFinite_manifoldSurfaceMeasure
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) :
    SigmaFinite (manifoldSurfaceMeasure ξ) := by
  have : SigmaFinite (surfaceMeasure n m (implicitManifold ξ)) :=
    sigmaFinite_surfaceMeasure_implicitManifold hξ
  refine ⟨⟨fun k ↦ Subtype.val ⁻¹' spanningSets (surfaceMeasure n m (implicitManifold ξ)) k,
      fun _ ↦ Set.mem_univ _, fun k ↦ ?_, ?_⟩⟩
  · rw [manifoldSurfaceMeasure_def]
    have hle : Measure.comap (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n))
          (surfaceMeasure n m (implicitManifold ξ))
          (Subtype.val ⁻¹' spanningSets (surfaceMeasure n m (implicitManifold ξ)) k) ≤
        surfaceMeasure n m (implicitManifold ξ)
          ((Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n)) ''
            (Subtype.val ⁻¹' spanningSets (surfaceMeasure n m (implicitManifold ξ)) k)) :=
      Measure.comap_apply_le _ _
        ((measurableSet_spanningSets _ k).preimage measurable_subtype_coe).nullMeasurableSet
    exact (hle.trans (measure_mono (Set.image_preimage_subset _ _))).trans_lt
      (measure_spanningSets_lt_top _ k)
  · rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]

private lemma map_withDensity_of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : β → ℝ≥0∞} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity (fun x ↦ f (g x))).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hs.preimage hg), withDensity_apply _ hs,
    ← setLIntegral_map hs hf hg]

/-- Pushing standard Gaussian forward by `momentumProj ξ q` yields `(n - m)`-dimensional
Euclidean Hausdorff measure restricted to `cotangentSpace ξ q` weighted by the `(n - m)`-dim
isotropic Gaussian density. -/
theorem cotangentGaussianKernel_eq_withDensity
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (q : ↥(implicitManifold ξ)) :
    cotangentGaussianKernel ξ q =
      ((μHE[n - m]).restrict (cotangentSpace ξ q.1 : Set (EuclideanSpace ℝ (Fin n)))).withDensity
        fun p ↦ ENNReal.ofReal
          ((2 * Real.pi) ^ (-(((n - m : ℕ) : ℝ) / 2)) * Real.exp (-‖p‖ ^ 2 / 2)) := by
  let K := cotangentSpace ξ q.1
  have hK_fin : Module.finrank ℝ K = n - m := (finrank_cotangentSpace_of_mem hξ q.2).2
  have hproj_eq : (momentumProj ξ q.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      Subtype.val ∘ (K.orthogonalProjectionOnto : EuclideanSpace ℝ (Fin n) → K) := by
    ext p i
    change (momentumProj ξ q.1 p) i = (K.starProjection p) i
    rw [momentumProj_eq_starProjection hξ q.2 p]
  have hw_meas : Measurable fun p : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(((n - m : ℕ) : ℝ) / 2)) * Real.exp (-‖p‖ ^ 2 / 2)) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
    exact ((continuous_norm.pow 2).neg.div_const 2).measurable
  have hvol_map : (volume : Measure K).map (Subtype.val : K → EuclideanSpace ℝ (Fin n)) =
      (μHE[n - m]).restrict (K : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← hK_fin, ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := K),
      isometry_subtype_coe.map_euclideanHausdorffMeasure, Subtype.range_coe]
  rw [cotangentGaussianKernel_apply, ProbabilityTheory.multivariateGaussian_zero_one, hproj_eq,
    ← Measure.map_map measurable_subtype_coe K.orthogonalProjectionOnto.continuous.measurable,
    Submodule.map_orthogonalProjectionOnto_stdGaussian,
    TauCeti.Probability.stdGaussian_eq_withDensity_norm K, hK_fin]
  have hwd_eq : (volume : Measure K).withDensity (fun x : K ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-( (n - m : ℕ) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) =
      (volume : Measure K).withDensity (fun x : K ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-(((n - m : ℕ) : ℝ) / 2)) *
          Real.exp (-‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 / 2))) := by
    congr 1; ext x; simp only [Submodule.norm_coe, neg_div]
  rw [hwd_eq, map_withDensity_of_measurable _ hw_meas measurable_subtype_coe, hvol_map]

/-- Intrinsic Liouville measure `dσ_M(q) ⊗ dμ_{T_q^* M}(p)` on the cotangent bundle `↥M × ℝ^n`. -/
noncomputable def cotangentLiouvilleMeasure
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measure (↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)) :=
  (manifoldSurfaceMeasure ξ ⊗ₘ cotangentGaussianKernel ξ).withDensity fun z ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) * Real.exp (‖z.2‖ ^ 2 / 2))

lemma cotangentLiouvilleMeasure_def
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    cotangentLiouvilleMeasure ξ =
      (manifoldSurfaceMeasure ξ ⊗ₘ cotangentGaussianKernel ξ).withDensity fun z ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) * Real.exp (‖z.2‖ ^ 2 / 2)) := by
  rfl

private lemma cotangentGaussianKernel_withDensity_surface
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (q : ↥(implicitManifold ξ)) :
    (cotangentGaussianKernel ξ q).withDensity (fun p ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) * Real.exp (‖p‖ ^ 2 / 2))) =
      (μHE[n - m]).restrict (cotangentSpace ξ q.1 : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [cotangentGaussianKernel_eq_withDensity hξ q]
  let w₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(((n - m : ℕ) : ℝ) / 2)) * Real.exp (-‖p‖ ^ 2 / 2))
  let w₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) * Real.exp (‖p‖ ^ 2 / 2))
  have hw₁ : Measurable w₁ := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
    exact ((continuous_norm.pow 2).neg.div_const 2).measurable
  have hw₂ : Measurable w₂ := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
    exact ((continuous_norm.pow 2).div_const 2).measurable
  rw [← withDensity_mul _ hw₁ hw₂]
  have hprod : w₁ * w₂ = 1 := by
    ext p
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hw1_nn : 0 ≤ (2 * Real.pi) ^ (-(((n - m : ℕ) : ℝ) / 2)) * Real.exp (-‖p‖ ^ 2 / 2) :=
      mul_nonneg (Real.rpow_nonneg h2pi.le _) (Real.exp_pos _).le
    have hpi_inv : (2 * Real.pi) ^ (-(((n - m : ℕ) : ℝ) / 2)) *
        (2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h2pi, neg_add_cancel, Real.rpow_zero]
    have hexp_inv : Real.exp (-‖p‖ ^ 2 / 2) * Real.exp (‖p‖ ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show -‖p‖ ^ 2 / 2 + ‖p‖ ^ 2 / 2 = 0 by ring, Real.exp_zero]
    simp only [Pi.mul_apply, Pi.one_apply, w₁, w₂, ← ENNReal.ofReal_mul hw1_nn]
    rw [show ((2 * Real.pi) ^ (-(((n - m : ℕ) : ℝ) / 2)) * Real.exp (-‖p‖ ^ 2 / 2)) *
        ((2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) * Real.exp (‖p‖ ^ 2 / 2)) =
        ((2 * Real.pi) ^ (-(((n - m : ℕ) : ℝ) / 2)) *
          (2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2)) *
        (Real.exp (-‖p‖ ^ 2 / 2) * Real.exp (‖p‖ ^ 2 / 2)) by ring,
      hpi_inv, hexp_inv, mul_one, ENNReal.ofReal_one]
  rw [hprod, withDensity_one]

/-- Lebesgue integration against `cotangentLiouvilleMeasure ξ` unfolds explicitly to
`∫⁻ q, ∫⁻ p in T_q^* M, f(q, p) ∂μHE[n - m] ∂(manifoldSurfaceMeasure ξ)`. -/
theorem lintegral_cotangentLiouvilleMeasure
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {f : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂(cotangentLiouvilleMeasure ξ) =
      ∫⁻ q, ∫⁻ p in (cotangentSpace ξ q.1 : Set (EuclideanSpace ℝ (Fin n))),
        f (q, p) ∂μHE[n - m] ∂(manifoldSurfaceMeasure ξ) := by
  have : SigmaFinite (manifoldSurfaceMeasure ξ) := sigmaFinite_manifoldSurfaceMeasure hξ
  let w₂ : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) * Real.exp (‖z.2‖ ^ 2 / 2))
  have hw₂ : Measurable w₂ := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
    exact ((continuous_norm.comp continuous_snd).pow 2 |>.div_const 2).measurable
  rw [cotangentLiouvilleMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hw₂ hf,
    Measure.lintegral_compProd (hw₂.mul hf)]
  refine lintegral_congr fun q ↦ ?_
  have hw₂_q : Measurable fun p : EuclideanSpace ℝ (Fin n) ↦ w₂ (q, p) :=
    hw₂.comp (measurable_const.prodMk measurable_id)
  have hf_q : Measurable fun p : EuclideanSpace ℝ (Fin n) ↦ f (q, p) :=
    hf.comp (measurable_const.prodMk measurable_id)
  change ∫⁻ p, ((fun p ↦ w₂ (q, p)) * fun p ↦ f (q, p)) p ∂(cotangentGaussianKernel ξ q) = _
  rw [← lintegral_withDensity_eq_lintegral_mul _ hw₂_q hf_q]
  exact congrArg (lintegral · (fun p ↦ f (q, p))) (cotangentGaussianKernel_withDensity_surface hξ q)

private lemma cotangentLiouvilleMeasure_withDensity_hmcPhaseDensity
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty) (hV : Measurable V)
    (hZ_top : (∫⁻ q, targetWeight V q ∂(surfaceMeasure n m (implicitManifold ξ))) ≠ ⊤) :
    (cotangentLiouvilleMeasure ξ).withDensity
        (fun z ↦ ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
          (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2)) =
      (ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2)) *
          ∫⁻ q, targetWeight V q ∂(surfaceMeasure n m (implicitManifold ξ))) •
        cotangentTargetMeasure V ξ := by
  have : SigmaFinite (manifoldSurfaceMeasure ξ) := sigmaFinite_manifoldSurfaceMeasure hξ
  have : IsFiniteMeasure (manifoldTargetMeasure V ξ) := isFiniteMeasure_manifoldTargetMeasure V ξ
  have hmn : m ≤ n := (finrank_cotangentSpace_of_mem hξ hM.some_mem).1
  let cπ : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2))
  let w₂ : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) * Real.exp (‖z.2‖ ^ 2 / 2))
  let ρ : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦
    ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
      (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2)
  have hw₂ : Measurable w₂ := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
    exact ((continuous_norm.comp continuous_snd).pow 2 |>.div_const 2).measurable
  have hρ : Measurable ρ :=
    (ProbabilityTheory.measurable_hmcPhaseDensity _
      (ProbabilityTheory.measurable_hmcBoltzmannDensity hV)).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hprod : w₂ * ρ = fun z ↦ cπ * targetWeight V z.1.1 := by
    ext ⟨q, p⟩
    have h1lin : (1⁻¹ : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin p = p := by
      rw [inv_one]
      ext i
      simp [Matrix.toEuclideanLin]
    have hw2_nn : 0 ≤ (2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) * Real.exp (‖p‖ ^ 2 / 2) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    simp only [Pi.mul_apply, w₂, ρ, cπ, ProbabilityTheory.hmcPhaseDensity_mk,
      ProbabilityTheory.hmcBoltzmannDensity_def,
      TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def, targetWeight_def, Fintype.card_fin,
      Matrix.det_one, sub_zero, h1lin, real_inner_self_eq_norm_sq, Real.one_rpow, mul_one]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hw2_nn,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    congr 1
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hpi_pow : (2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) *
        (2 * Real.pi) ^ (-(n : ℝ) / 2) = (2 * Real.pi) ^ (-(m : ℝ) / 2) := by
      rw [← Real.rpow_add h2pi]
      congr 1
      have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
      rw [hcast]
      ring
    have hexp_inv : Real.exp (‖p‖ ^ 2 / 2) * Real.exp (-‖p‖ ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show ‖p‖ ^ 2 / 2 + -‖p‖ ^ 2 / 2 = 0 by ring, Real.exp_zero]
    calc ((2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) * Real.exp (‖p‖ ^ 2 / 2)) *
          (Real.exp (-V q.1) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖p‖ ^ 2 / 2)))
      _ = ((2 * Real.pi) ^ (((n - m : ℕ) : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
            (Real.exp (‖p‖ ^ 2 / 2) * Real.exp (-‖p‖ ^ 2 / 2)) * Real.exp (-V q.1) := by ring
      _ = (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-V q.1) := by rw [hpi_pow, hexp_inv, mul_one]
  let Z : ℝ≥0∞ := ∫⁻ q, targetWeight V q ∂(surfaceMeasure n m (implicitManifold ξ))
  have htw_meas : Measurable (targetWeight V) := by
    rw [show targetWeight V = fun q ↦ ENNReal.ofReal (Real.exp (-V q)) from
      funext (targetWeight_def V)]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hV.neg)
  have htw_sub : Measurable fun q : ↥(implicitManifold ξ) ↦ targetWeight V q.1 :=
    htw_meas.comp measurable_subtype_coe
  have hZ_pos : 0 < Z := by
    rw [lintegral_pos_iff_support htw_meas]
    have hsupp : Function.support (targetWeight V) = Set.univ := by
      ext q; simp [(targetWeight_pos V q).ne']
    rw [hsupp]
    exact surfaceMeasure_univ_pos hξ hM
  have hmanifold_eq : manifoldTargetMeasure V ξ =
      Z⁻¹ • (manifoldSurfaceMeasure ξ).withDensity (fun q ↦ targetWeight V q.1) := by
    have hemb : MeasurableEmbedding
        (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n)) :=
      MeasurableEmbedding.subtype_coe (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
    ext S hS
    have himg : MeasurableSet (Subtype.val '' S) := hemb.measurableSet_image.mpr hS
    rw [manifoldTargetMeasure_def, hemb.comap_apply, targetMeasure_def,
      normalizedDensityMeasure_apply _ _ himg, smul_apply, smul_eq_mul,
      withDensity_apply _ hS, manifoldSurfaceMeasure_def]
    congr 1
    rw [← lintegral_indicator himg, ← lintegral_indicator hS]
    have hmap_ind : (S.indicator fun q : ↥(implicitManifold ξ) ↦ targetWeight V q.1) =
        fun q ↦ (Subtype.val '' S).indicator (targetWeight V) q.1 := by
      ext q
      by_cases hq : q ∈ S
      · simp [hq, Set.mem_image_of_mem Subtype.val hq]
      · have hnot : q.1 ∉ Subtype.val '' S := by
          rintro ⟨q', hq', hqq'⟩; exact hq ((Subtype.ext hqq'.symm) ▸ hq')
        simp [hq, hnot]
    rw [hmap_ind, ← lintegral_map (htw_meas.indicator himg) measurable_subtype_coe]
    have hmap_coe : (Measure.comap
          (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n))
          (surfaceMeasure n m (implicitManifold ξ))).map
          (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n)) =
        (surfaceMeasure n m (implicitManifold ξ)).restrict (implicitManifold ξ) := by
      ext B hB
      rw [Measure.map_apply measurable_subtype_coe hB, hemb.comap_apply,
        Measure.restrict_apply hB, Set.image_preimage_eq_inter_range, Subtype.range_coe]
    rw [hmap_coe, surfaceMeasure_def, Measure.restrict_restrict
      (isClosed_implicitManifold hξ.smooth.continuous).measurableSet, Set.inter_self]
  ext A hA
  have hA_pre : ∀ q : ↥(implicitManifold ξ), MeasurableSet (Prod.mk q ⁻¹' A) :=
    fun q ↦ hA.preimage (measurable_const.prodMk measurable_id)
  have hm_sec : Measurable fun q : ↥(implicitManifold ξ) ↦
      cotangentGaussianKernel ξ q (Prod.mk q ⁻¹' A) :=
    Kernel.measurable_kernel_prodMk_left hA
  have hm_w : Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      A.indicator (fun z ↦ cπ * targetWeight V z.1.1) z :=
    (measurable_const.mul (htw_sub.comp measurable_fst)).indicator hA
  rw [cotangentLiouvilleMeasure_def, ← withDensity_mul _ hw₂ hρ, hprod, withDensity_apply _ hA,
    ← lintegral_indicator hA, Measure.lintegral_compProd hm_w]
  have hLHS_congr : (∫⁻ q : ↥(implicitManifold ξ), ∫⁻ p,
        A.indicator (fun z ↦ cπ * targetWeight V z.1.1) (q, p) ∂(cotangentGaussianKernel ξ q)
        ∂(manifoldSurfaceMeasure ξ)) =
      cπ * ∫⁻ q : ↥(implicitManifold ξ), targetWeight V q.1 *
        cotangentGaussianKernel ξ q (Prod.mk q ⁻¹' A) ∂(manifoldSurfaceMeasure ξ) := by
    have hpull : (∫⁻ q : ↥(implicitManifold ξ), ∫⁻ p,
        A.indicator (fun z ↦ cπ * targetWeight V z.1.1) (q, p) ∂(cotangentGaussianKernel ξ q)
        ∂(manifoldSurfaceMeasure ξ)) =
        ∫⁻ q : ↥(implicitManifold ξ), cπ * (targetWeight V q.1 *
          cotangentGaussianKernel ξ q (Prod.mk q ⁻¹' A)) ∂(manifoldSurfaceMeasure ξ) := by
      refine lintegral_congr fun q ↦ ?_
      have heq_in : (fun p ↦ A.indicator (fun z ↦ cπ * targetWeight V z.1.1) (q, p)) =
          fun p ↦ (cπ * targetWeight V q.1) * (Prod.mk q ⁻¹' A).indicator 1 p := by
        ext p
        by_cases hqp : (q, p) ∈ A
        · simp [hqp, Set.mem_preimage]
        · simp [hqp, Set.mem_preimage]
      rw [heq_in, lintegral_const_mul _ (measurable_one.indicator (hA_pre q)),
        lintegral_indicator (hA_pre q)]
      simp only [Pi.one_apply, setLIntegral_one, mul_assoc]
    rw [hpull]
    exact lintegral_const_mul cπ (htw_sub.mul hm_sec)
  have hwd_rhs : ∫⁻ q : ↥(implicitManifold ξ),
        cotangentGaussianKernel ξ q (Prod.mk q ⁻¹' A)
        ∂((manifoldSurfaceMeasure ξ).withDensity (fun q ↦ targetWeight V q.1)) =
      ∫⁻ q : ↥(implicitManifold ξ),
        targetWeight V q.1 * cotangentGaussianKernel ξ q (Prod.mk q ⁻¹' A)
        ∂(manifoldSurfaceMeasure ξ) := by
    change ∫⁻ q : ↥(implicitManifold ξ), _
        ∂((manifoldSurfaceMeasure ξ).withDensity (fun q ↦ targetWeight V q.1)) =
      ∫⁻ q : ↥(implicitManifold ξ), ((fun q : ↥(implicitManifold ξ) ↦ targetWeight V q.1) *
        fun q ↦ cotangentGaussianKernel ξ q (Prod.mk q ⁻¹' A)) q ∂(manifoldSurfaceMeasure ξ)
    exact lintegral_withDensity_eq_lintegral_mul _ htw_sub hm_sec
  rw [hLHS_congr, smul_apply, smul_eq_mul, cotangentTargetMeasure_def, Measure.compProd_apply hA,
    hmanifold_eq, lintegral_smul_measure, hwd_rhs, smul_eq_mul]
  have hinv_cancel : Z * Z⁻¹ = 1 := ENNReal.mul_inv_cancel hZ_pos.ne' hZ_top
  calc cπ * ∫⁻ q, targetWeight V q.1 * cotangentGaussianKernel ξ q (Prod.mk q ⁻¹' A)
        ∂(manifoldSurfaceMeasure ξ)
    _ = cπ * (Z * Z⁻¹) * ∫⁻ q, targetWeight V q.1 * cotangentGaussianKernel ξ q (Prod.mk q ⁻¹' A)
          ∂(manifoldSurfaceMeasure ξ) := by rw [hinv_cancel, mul_one]
    _ = cπ * Z * (Z⁻¹ * ∫⁻ q, targetWeight V q.1 * cotangentGaussianKernel ξ q (Prod.mk q ⁻¹' A)
          ∂(manifoldSurfaceMeasure ξ)) := by ring

/-- **CHMC phase-space detailed balance** (Algorithm 2): if the subtype proposal
`chmcSubtypeProposal ξ Φ` preserves `cotangentLiouvilleMeasure ξ` and the target Boltzmann
normalizer on `implicitManifold ξ` is finite, `chmcPhaseKernel V ξ Φ` is reversible with respect
to `cotangentTargetMeasure V ξ`. -/
theorem chmcPhaseKernel_isReversible
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Measurable V)
    (hZ_top : (∫⁻ q, targetWeight V q ∂(surfaceMeasure n m (implicitManifold ξ))) ≠ ⊤)
    (hpres : MeasurePreserving (chmcSubtypeProposal ξ Φ)
      (cotangentLiouvilleMeasure ξ) (cotangentLiouvilleMeasure ξ)) :
    (chmcPhaseKernel V ξ Φ).IsReversible (cotangentTargetMeasure V ξ) := by
  let ρ : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦
    ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
      (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2)
  have hρ : Measurable ρ :=
    (ProbabilityTheory.measurable_hmcPhaseDensity _
      (ProbabilityTheory.measurable_hmcBoltzmannDensity hV)).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hρ_top : ∀ z, ρ z ≠ ⊤ := fun z ↦
    ProbabilityTheory.hmcPhaseDensity_ne_top _
      (ProbabilityTheory.hmcBoltzmannDensity_ne_top _ _)
  have hrev_wd : (chmcPhaseKernel V ξ Φ).IsReversible
      ((cotangentLiouvilleMeasure ξ).withDensity ρ) := by
    rw [chmcPhaseKernel_def]
    exact ProbabilityTheory.isReversible_involutionMetropolisKernel hpres
      (chmcSubtypeProposal_involutive ξ Φ) hρ hρ_top
  rw [cotangentLiouvilleMeasure_withDensity_hmcPhaseDensity hξ hM hV hZ_top] at hrev_wd
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2)) *
    ∫⁻ q, targetWeight V q ∂(surfaceMeasure n m (implicitManifold ξ))
  have htw_meas : Measurable (targetWeight V) := by
    rw [show targetWeight V = fun q ↦ ENNReal.ofReal (Real.exp (-V q)) from
      funext (targetWeight_def V)]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hV.neg)
  have hZ_pos : 0 < ∫⁻ q, targetWeight V q ∂(surfaceMeasure n m (implicitManifold ξ)) := by
    rw [lintegral_pos_iff_support htw_meas]
    have hsupp : Function.support (targetWeight V) = Set.univ := by
      ext q; simp [(targetWeight_pos V q).ne']
    rw [hsupp]
    exact surfaceMeasure_univ_pos hξ hM
  have hc_pos : 0 < c := ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne' hZ_pos.ne'
  have hc_top : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ_top
  have hrev_smul := ProbabilityTheory.isReversible_smul_measure hrev_wd c⁻¹
  rwa [smul_smul, ENNReal.inv_mul_cancel hc_pos.ne' hc_top, one_smul] at hrev_smul

/-- Marginalizing cotangent-bundle detailed balance yields `manifoldTargetMeasure V ξ`-detailed
balance of `chmcKernel V ξ Φ`. -/
theorem chmcKernel_isReversible_of_phase
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hV : Measurable V) (hξ : Measurable ξ) (hΦ : Measurable Φ)
    (hrev_phase : (chmcPhaseKernel V ξ Φ).IsReversible (cotangentTargetMeasure V ξ)) :
    (chmcKernel V ξ Φ).IsReversible (manifoldTargetMeasure V ξ) := by
  have : IsMarkovKernel (chmcPhaseKernel V ξ Φ) := isMarkovKernel_chmcPhaseKernel hV hξ hΦ
  have : IsFiniteMeasure (manifoldTargetMeasure V ξ) := isFiniteMeasure_manifoldTargetMeasure V ξ
  let μ0 : Measure (EuclideanSpace ℝ (Fin n)) :=
    ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)
  have hchmc_eq : ∀ q (B : Set ↥(implicitManifold ξ)), MeasurableSet B →
      chmcKernel V ξ Φ q B =
        ∫⁻ p, chmcPhaseKernel V ξ Φ (q, p) (B ×ˢ Set.univ) ∂(cotangentGaussianKernel ξ q) := by
    intro q B hB
    rw [chmcKernel_def, ProbabilityTheory.marginalAuxKernel_apply' μ0 _ q hB]
    have hdet : ∀ ptilde : EuclideanSpace ℝ (Fin n),
        ((chmcPhaseKernel V ξ Φ).comp (Kernel.deterministic _ (measurable_chmcProj ξ)))
            (q, ptilde) (B ×ˢ Set.univ) =
          chmcPhaseKernel V ξ Φ (q, momentumProj ξ q.1 ptilde) (B ×ˢ Set.univ) := by
      intro ptilde
      rw [Kernel.comp_apply' _ _ _ (hB.prod MeasurableSet.univ),
        Kernel.lintegral_deterministic']
      exact Kernel.measurable_coe _ (hB.prod MeasurableSet.univ)
    simp_rw [hdet]
    rw [cotangentGaussianKernel_apply]
    have hm_ker : Measurable fun p : EuclideanSpace ℝ (Fin n) ↦
        chmcPhaseKernel V ξ Φ (q, p) (B ×ˢ Set.univ) :=
      (Kernel.measurable_coe _ (hB.prod MeasurableSet.univ)).comp
        (measurable_const.prodMk measurable_id)
    rw [lintegral_map hm_ker (ContinuousLinearMap.measurable _)]
  have hside : ∀ (A B : Set ↥(implicitManifold ξ)), MeasurableSet A → MeasurableSet B →
      (∫⁻ q in A, chmcKernel V ξ Φ q B ∂(manifoldTargetMeasure V ξ)) =
        ∫⁻ z in A ×ˢ Set.univ, chmcPhaseKernel V ξ Φ z (B ×ˢ Set.univ)
          ∂(cotangentTargetMeasure V ξ) := by
    intro A B hA hB
    have hcongr : (∫⁻ q in A, chmcKernel V ξ Φ q B ∂(manifoldTargetMeasure V ξ)) =
        ∫⁻ q in A, ∫⁻ p, chmcPhaseKernel V ξ Φ (q, p) (B ×ˢ Set.univ)
          ∂(cotangentGaussianKernel ξ q) ∂(manifoldTargetMeasure V ξ) :=
      setLIntegral_congr_fun hA (fun q _ ↦ hchmc_eq q B hB)
    rw [hcongr, ← lintegral_indicator hA]
    have h_ind_eq : (fun q : ↥(implicitManifold ξ) ↦ A.indicator (fun q ↦
        ∫⁻ p, chmcPhaseKernel V ξ Φ (q, p) (B ×ˢ Set.univ) ∂(cotangentGaussianKernel ξ q)) q) =
        fun q ↦ ∫⁻ p, (A ×ˢ Set.univ).indicator (fun z ↦
          chmcPhaseKernel V ξ Φ z (B ×ˢ Set.univ)) (q, p) ∂(cotangentGaussianKernel ξ q) := by
      ext q
      by_cases hq : q ∈ A
      · simp [hq, Set.mem_prod]
      · simp [hq, Set.mem_prod]
    rw [h_ind_eq]
    have hm_ind : Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
        (A ×ˢ Set.univ).indicator (fun z ↦ chmcPhaseKernel V ξ Φ z (B ×ˢ Set.univ)) z :=
      (Kernel.measurable_coe _ (hB.prod MeasurableSet.univ)).indicator (hA.prod MeasurableSet.univ)
    rw [← Measure.lintegral_compProd hm_ind, lintegral_indicator (hA.prod MeasurableSet.univ),
      cotangentTargetMeasure_def]
  intro A B hA hB
  rw [hside A B hA hB, hside B A hB hA]
  exact hrev_phase (hA.prod MeasurableSet.univ) (hB.prod MeasurableSet.univ)

/-- **Algorithm 2 (CHMC) detailed balance** (Section 3.2): under Liouville preservation of
`chmcSubtypeProposal ξ Φ` and finite target Boltzmann mass on `M`, `chmcKernel V ξ Φ` is
reversible with respect to `manifoldTargetMeasure V ξ`. -/
theorem chmcKernel_isReversible
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Measurable V) (hΦ : Measurable Φ)
    (hZ_top : (∫⁻ q, targetWeight V q ∂(surfaceMeasure n m (implicitManifold ξ))) ≠ ⊤)
    (hpres : MeasurePreserving (chmcSubtypeProposal ξ Φ)
      (cotangentLiouvilleMeasure ξ) (cotangentLiouvilleMeasure ξ)) :
    (chmcKernel V ξ Φ).IsReversible (manifoldTargetMeasure V ξ) :=
  chmcKernel_isReversible_of_phase hV hξ.smooth.continuous.measurable hΦ
    (chmcPhaseKernel_isReversible hξ hM hV hZ_top hpres)

/-- **Algorithm 2 (CHMC) stationarity** (Section 3.2): `manifoldTargetMeasure V ξ` is
invariant under `chmcKernel V ξ Φ`. -/
theorem chmcKernel_invariant
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Measurable V) (hΦ : Measurable Φ)
    (hZ_top : (∫⁻ q, targetWeight V q ∂(surfaceMeasure n m (implicitManifold ξ))) ≠ ⊤)
    (hpres : MeasurePreserving (chmcSubtypeProposal ξ Φ)
      (cotangentLiouvilleMeasure ξ) (cotangentLiouvilleMeasure ξ)) :
    (chmcKernel V ξ Φ).Invariant (manifoldTargetMeasure V ξ) := by
  have : IsMarkovKernel (chmcKernel V ξ Φ) :=
    isMarkovKernel_chmcKernel hV hξ.smooth.continuous.measurable hΦ
  exact (chmcKernel_isReversible hξ hM hV hΦ hZ_top hpres).invariant

section CircleWitness

/-- Unit-circle constraint `ξ(x) = (‖x‖² - 1) e₀` on `ℝ²` (`m = 1, n = 2`). -/
noncomputable def circleConstraint (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  (‖x‖ ^ 2 - 1) • EuclideanSpace.single 0 1

/-- Zero potential `V = 0` on `ℝ²` targeting the uniform probability measure on `S¹`. -/
noncomputable def circlePotential (_x : EuclideanSpace ℝ (Fin 2)) : ℝ := 0

/-- Reflection integrator `Φ(q, p) = (-q, -p)` on `ℝ² × ℝ²` preserving `T^* S¹` and energy. -/
noncomputable def circleFlipIntegrator
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (-z.1, -z.2)

private lemma circleConstraint_neg (x : EuclideanSpace ℝ (Fin 2)) :
    circleConstraint (-x) = circleConstraint x := by
  simp [circleConstraint]

private lemma mem_implicitManifold_circleConstraint_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ implicitManifold circleConstraint ↔ ‖x‖ = 1 := by
  rw [mem_implicitManifold_iff, circleConstraint]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one,
      PiLp.zero_apply] at h0
    have hsq : ‖x‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg x]
  · intro hx
    simp [hx]

private lemma hasFDerivAt_circleConstraint (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt circleConstraint
      (((2 : ℝ) • innerSL ℝ x).smulRight (EuclideanSpace.single 0 (1 : ℝ))) x := by
  have hd_norm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have hi := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    convert hi using 1
    · ext y; simp
    · ext u; simp [two_smul, real_inner_comm]
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (‖y‖ ^ 2 - 1) • EuclideanSpace.single 0 (1 : ℝ)) _ x
  exact (hd_norm.sub_const 1).smul_const (EuclideanSpace.single 0 (1 : ℝ))

private lemma fderiv_circleConstraint_apply (x u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ circleConstraint x u = (2 * ⟪x, u⟫_ℝ) • EuclideanSpace.single 0 1 := by
  rw [(hasFDerivAt_circleConstraint x).fderiv]
  simp [two_mul, add_smul]

private lemma normalGrad_circleConstraint (x : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 1)) :
    normalGrad circleConstraint x v = (2 * v 0) • x := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [normalGrad_def, ContinuousLinearMap.adjoint_inner_right, fderiv_circleConstraint_apply,
    inner_smul_left, inner_smul_right]
  have hs : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), v⟫_ℝ = v 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [hs, real_inner_comm x u]
  simp only [starRingEnd_apply, star_trivial]
  ring

private lemma circleConstraint_constraintAssumptions : ConstraintAssumptions circleConstraint where
  smooth := by
    change ContDiff ℝ (⊤ : ℕ∞) fun x : EuclideanSpace ℝ (Fin 2) ↦
      (‖x‖ ^ 2 - 1) • EuclideanSpace.single 0 (1 : ℝ)
    have hsm : ContDiff ℝ (⊤ : ℕ∞) fun x : EuclideanSpace ℝ (Fin 2) ↦
        (⟪x, x⟫_ℝ - 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
      ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).smul contDiff_const
    simpa only [real_inner_self_eq_norm_sq] using hsm
  exists_gram_lower_bound := by
    refine ⟨4, by norm_num, fun q hq v ↦ ?_⟩
    have hq1 : ‖q‖ = 1 := mem_implicitManifold_circleConstraint_iff.mp hq
    rw [normalGrad_circleConstraint, norm_smul, Real.norm_eq_abs, hq1, mul_one, sq_abs]
    have hv : ‖v‖ ^ 2 = (v 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hv]
    linarith
  exists_hessian_bound := by
    refine ⟨2, by norm_num, fun q _ i ↦ ?_⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    have hcoord : coordConstraint circleConstraint 0 = fun x ↦ ‖x‖ ^ 2 - 1 := by
      ext x
      rw [coordConstraint_apply]
      simp [circleConstraint]
    have hgrad : gradient (coordConstraint circleConstraint 0) = fun x ↦ (2 : ℝ) • x := by
      funext x
      refine ext_inner_right ℝ fun u ↦ ?_
      have hd : HasFDerivAt (coordConstraint circleConstraint 0) ((2 : ℝ) • innerSL ℝ x) x := by
        rw [hcoord]
        have hi := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
        convert hi.sub_const 1 using 1
        · ext y; simp
        · ext u; simp [two_smul, real_inner_comm]
      rw [gradient, InnerProductSpace.toDual_symm_apply, hd.fderiv]
      simp [inner_smul_left, two_mul]
    rw [hgrad]
    have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q :=
      (hasFDerivAt_id q).const_smul (2 : ℝ)
    rw [hfd.fderiv]
    exact (norm_smul_le (2 : ℝ) _).trans (by
      rw [Real.norm_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le)

private lemma cotangentSpace_circleConstraint_neg (q : EuclideanSpace ℝ (Fin 2)) :
    (cotangentSpace circleConstraint (-q) : Set (EuclideanSpace ℝ (Fin 2))) =
      (cotangentSpace circleConstraint q : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p
  simp only [SetLike.mem_coe, mem_cotangentSpace_iff, fderiv_circleConstraint_apply, inner_neg_left]
  constructor
  · intro h
    have hneg : -(2 * ⟪q, p⟫_ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 := by
      simpa [mul_neg, neg_smul] using h
    simpa [neg_smul] using neg_eq_zero.mp (by simpa [neg_smul] using hneg)
  · intro h
    have heq : (2 * -⟪q, p⟫_ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
        -((2 * ⟪q, p⟫_ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rw [mul_neg, neg_smul]
    rw [heq, h, neg_zero]

private noncomputable def circleSubNeg (q : ↥(implicitManifold circleConstraint)) :
    ↥(implicitManifold circleConstraint) :=
  ⟨-q.1, mem_implicitManifold_circleConstraint_iff.mpr (by
    rw [norm_neg]; exact mem_implicitManifold_circleConstraint_iff.mp q.2)⟩

private lemma measurable_circleSubNeg : Measurable circleSubNeg :=
  continuous_subtype_val.neg.subtype_mk _ |>.measurable

private lemma measurePreserving_circleSubNeg :
    MeasurePreserving circleSubNeg (manifoldSurfaceMeasure circleConstraint)
      (manifoldSurfaceMeasure circleConstraint) := by
  refine ⟨measurable_circleSubNeg, ?_⟩
  have hξ := circleConstraint_constraintAssumptions
  have hM_meas : MeasurableSet (implicitManifold circleConstraint) :=
    (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hemb : MeasurableEmbedding
      (Subtype.val : ↥(implicitManifold circleConstraint) → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe hM_meas
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
    (LinearIsometryEquiv.neg ℝ).toIsometryEquiv
  have he_mp : MeasurePreserving e μHE[2 - 1] μHE[2 - 1] :=
    e.measurePreserving_euclideanHausdorffMeasure 1
  have he_pre : e ⁻¹' implicitManifold circleConstraint = implicitManifold circleConstraint := by
    rw [Set.ext_iff]
    intro x
    simp [e, mem_implicitManifold_iff, circleConstraint_neg]
  ext S hS
  rw [Measure.map_apply measurable_circleSubNeg hS, manifoldSurfaceMeasure_def,
    hemb.comap_apply, hemb.comap_apply, surfaceMeasure_def]
  have himg_eq : (Subtype.val : ↥(implicitManifold circleConstraint) → _) '' (circleSubNeg ⁻¹' S) =
      e ⁻¹' ((Subtype.val : ↥(implicitManifold circleConstraint) → _) '' S) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨circleSubNeg q, hq, ?_⟩
      simp [e, circleSubNeg]
    · rintro ⟨q, hq, hy⟩
      have hx_neg : x = -q.1 := by
        have h1 : e x = q.1 := hy.symm
        have h2 := congrArg e h1
        simpa [e] using h2
      refine ⟨circleSubNeg q, ?_, ?_⟩
      · simpa [circleSubNeg] using hq
      · exact hx_neg.symm
  rw [himg_eq, Measure.restrict_apply
      ((hemb.measurableSet_image.mpr hS).preimage e.continuous.measurable),
    Measure.restrict_apply (hemb.measurableSet_image.mpr hS)]
  have hpre_eq : e ⁻¹' ((Subtype.val : ↥(implicitManifold circleConstraint) → _) '' S) ∩
      implicitManifold circleConstraint =
      e ⁻¹' ((Subtype.val : ↥(implicitManifold circleConstraint) → _) '' S ∩
        implicitManifold circleConstraint) := by
    rw [Set.preimage_inter, he_pre]
  rw [hpre_eq]
  exact he_mp.measure_preimage
    ((hemb.measurableSet_image.mpr hS).inter hM_meas).nullMeasurableSet

/-- Concrete `S¹` witness proving `chmcKernel_isReversible`, `chmcKernel_invariant`, and
non-triviality (`chmcKernel ≠ Kernel.id`) under standard Lean axioms. -/
theorem chmcKernel_isReversible_circle_witness :
    (chmcKernel circlePotential circleConstraint circleFlipIntegrator).IsReversible
        (manifoldTargetMeasure circlePotential circleConstraint) ∧
      (chmcKernel circlePotential circleConstraint circleFlipIntegrator).Invariant
        (manifoldTargetMeasure circlePotential circleConstraint) ∧
      chmcKernel circlePotential circleConstraint circleFlipIntegrator ≠ Kernel.id := by
  have hξ := circleConstraint_constraintAssumptions
  have hq0_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ implicitManifold circleConstraint := by
    rw [mem_implicitManifold_circleConstraint_iff, PiLp.norm_single, norm_one]
  have hM : (implicitManifold circleConstraint).Nonempty := ⟨_, hq0_mem⟩
  have hM_comp : IsCompact (implicitManifold circleConstraint) := by
    have hM_eq : implicitManifold circleConstraint = Metric.sphere 0 1 := by
      rw [Set.ext_iff]
      intro x
      rw [mem_implicitManifold_circleConstraint_iff, Metric.mem_sphere, dist_zero_right]
    rw [hM_eq]
    exact isCompact_sphere 0 1
  have hV : Measurable circlePotential := measurable_const
  have hΦ : Measurable circleFlipIntegrator :=
    (continuous_fst.neg.prodMk continuous_snd.neg).measurable
  have hZ_top : (∫⁻ q, targetWeight circlePotential q
      ∂(surfaceMeasure 2 1 (implicitManifold circleConstraint))) ≠ ⊤ := by
    have heq1 : (fun q ↦ targetWeight circlePotential q) = fun _ ↦ (1 : ℝ≥0∞) := by
      ext q; simp [targetWeight_def, circlePotential]
    rw [heq1, lintegral_one]
    exact (surfaceMeasure_univ_lt_top hξ hM_comp).ne
  let circlePhaseNeg :
      ↥(implicitManifold circleConstraint) × EuclideanSpace ℝ (Fin 2) →
      ↥(implicitManifold circleConstraint) × EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ (circleSubNeg z.1, z.2)
  have hm_neg : Measurable circlePhaseNeg :=
    (measurable_circleSubNeg.comp measurable_fst).prodMk measurable_snd
  have hmp_neg : MeasurePreserving circlePhaseNeg
      (cotangentLiouvilleMeasure circleConstraint)
      (cotangentLiouvilleMeasure circleConstraint) := by
    have hcot_eq : ∀ q : ↥(implicitManifold circleConstraint),
        cotangentGaussianKernel circleConstraint (circleSubNeg q) =
          cotangentGaussianKernel circleConstraint q := by
      intro q
      rw [cotangentGaussianKernel_apply, cotangentGaussianKernel_apply]
      have hm_eq : momentumProj circleConstraint (circleSubNeg q).1 =
          momentumProj circleConstraint q.1 := by
        have hsub_eq : cotangentSpace circleConstraint (-q.1) =
            cotangentSpace circleConstraint q.1 :=
          SetLike.coe_injective (cotangentSpace_circleConstraint_neg q.1)
        refine ContinuousLinearMap.ext fun p ↦ ?_
        rw [momentumProj_eq_starProjection hξ (circleSubNeg q).2 p,
          momentumProj_eq_starProjection hξ q.2 p,
          show (circleSubNeg q).1 = -q.1 from rfl, hsub_eq]
      rw [hm_eq]
    refine ⟨hm_neg, ?_⟩
    have : SigmaFinite (manifoldSurfaceMeasure circleConstraint) :=
      sigmaFinite_manifoldSurfaceMeasure hξ
    let w₂ : ↥(implicitManifold circleConstraint) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal ((2 * Real.pi) ^ (((2 - 1 : ℕ) : ℝ) / 2) * Real.exp (‖z.2‖ ^ 2 / 2))
    have hw₂ : Measurable w₂ := by
      refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
      exact ((continuous_norm.comp continuous_snd).pow 2 |>.div_const 2).measurable
    ext A hA
    rw [Measure.map_apply hm_neg hA, cotangentLiouvilleMeasure_def,
      withDensity_apply _ (hA.preimage hm_neg), withDensity_apply _ hA,
      ← lintegral_indicator (hA.preimage hm_neg), ← lintegral_indicator hA,
      Measure.lintegral_compProd (hw₂.indicator (hA.preimage hm_neg)),
      Measure.lintegral_compProd (hw₂.indicator hA)]
    have hstep1 : (∫⁻ q, ∫⁻ p, (circlePhaseNeg ⁻¹' A).indicator w₂ (q, p)
          ∂(cotangentGaussianKernel circleConstraint q)
          ∂(manifoldSurfaceMeasure circleConstraint)) =
        ∫⁻ q, ∫⁻ p, A.indicator w₂ (circleSubNeg q, p)
          ∂(cotangentGaussianKernel circleConstraint (circleSubNeg q))
          ∂(manifoldSurfaceMeasure circleConstraint) := by
      refine lintegral_congr fun q ↦ ?_
      rw [hcot_eq q]
      refine lintegral_congr fun p ↦ ?_
      by_cases hqp : (circleSubNeg q, p) ∈ A
      · simp [circlePhaseNeg, w₂, hqp]
      · simp [circlePhaseNeg, w₂, hqp]
    rw [hstep1]
    have hm_outer : Measurable fun q : ↥(implicitManifold circleConstraint) ↦
        ∫⁻ p, A.indicator w₂ (q, p) ∂(cotangentGaussianKernel circleConstraint q) :=
      (hw₂.indicator hA).lintegral_kernel_prod_right'
    exact measurePreserving_circleSubNeg.lintegral_comp hm_outer
  let B_cot : Set (↥(implicitManifold circleConstraint) × EuclideanSpace ℝ (Fin 2)) :=
    {z | z.2 ∈ cotangentSpace circleConstraint z.1.1}
  have hB_cot : MeasurableSet B_cot := by
    have hm_fd : Measurable fun z :
        ↥(implicitManifold circleConstraint) × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ circleConstraint z.1.1 z.2 :=
      (TauCeti.measurable_fderiv_apply ℝ circleConstraint).comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
    have hB_eq : B_cot = {z | fderiv ℝ circleConstraint z.1.1 z.2 = 0} := by
      ext z; exact mem_cotangentSpace_iff
    rw [hB_eq]
    exact (measurableSet_singleton 0).preimage hm_fd
  have hprop_on_B : ∀ z ∈ B_cot,
      chmcSubtypeProposal circleConstraint circleFlipIntegrator z = circlePhaseNeg z := by
    intro z hz
    have hzp : fderiv ℝ circleConstraint z.1.1 z.2 = 0 := mem_cotangentSpace_iff.mp hz
    have hneg_p : fderiv ℝ circleConstraint (-z.1.1) (-z.2) = 0 := by
      have hp_mem : z.2 ∈ cotangentSpace circleConstraint (-z.1.1) := by
        rw [← SetLike.mem_coe, cotangentSpace_circleConstraint_neg]
        exact hz
      rw [map_neg, mem_cotangentSpace_iff.mp hp_mem, neg_zero]
    have hloc : (z.1.1, z.2) ∈ chmcReversibleLocus circleConstraint circleFlipIntegrator := by
      refine ⟨z.1.2, hzp, (circleSubNeg z.1).2, hneg_p, ?_⟩
      simp [circleFlipIntegrator, ProbabilityTheory.momentumFlip_def]
    classical
    simp only [chmcSubtypeProposal, hloc, ↓reduceDIte, circleFlipIntegrator, neg_neg,
      circlePhaseNeg, circleSubNeg]
  have hae : chmcSubtypeProposal circleConstraint circleFlipIntegrator =ᵐ[
      cotangentLiouvilleMeasure circleConstraint] circlePhaseNeg := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (t := B_cotᶜ) (fun z hz ↦ ?_) ?_
    · exact fun hmem ↦ hz (hprop_on_B z hmem)
    · rw [← lintegral_indicator_one hB_cot.compl,
        lintegral_cotangentLiouvilleMeasure hξ (measurable_one.indicator hB_cot.compl)]
      have hzero : ∀ q : ↥(implicitManifold circleConstraint),
          ∫⁻ p in (cotangentSpace circleConstraint q.1 : Set _),
            B_cotᶜ.indicator (1 : ↥(implicitManifold circleConstraint) ×
              EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (q, p) ∂μHE[2 - 1] = 0 := fun q ↦ by
        have hm_p : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦
            B_cotᶜ.indicator (1 : ↥(implicitManifold circleConstraint) ×
              EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (q, p) :=
          (measurable_one.indicator hB_cot.compl).comp (measurable_const.prodMk measurable_id)
        rw [setLIntegral_eq_zero_iff'
          (Submodule.isClosed_of_finiteDimensional
            (cotangentSpace circleConstraint q.1)).measurableSet hm_p.aemeasurable]
        refine Filter.Eventually.of_forall fun p hp ↦ ?_
        have hmem : (q, p) ∈ B_cot := hp
        simp [hmem]
      simp [hzero]
  have hpres : MeasurePreserving (chmcSubtypeProposal circleConstraint circleFlipIntegrator)
      (cotangentLiouvilleMeasure circleConstraint)
      (cotangentLiouvilleMeasure circleConstraint) :=
    ⟨measurable_chmcSubtypeProposal hξ.smooth.continuous.measurable hΦ, by
      rw [Measure.map_congr hae, hmp_neg.map_eq]⟩
  refine ⟨chmcKernel_isReversible hξ hM hV hΦ hZ_top hpres,
    chmcKernel_invariant hξ hM hV hΦ hZ_top hpres, ?_⟩
  let q₀ : ↥(implicitManifold circleConstraint) := ⟨EuclideanSpace.single 0 1, hq0_mem⟩
  let q₁ : ↥(implicitManifold circleConstraint) := circleSubNeg q₀
  let B : Set ↥(implicitManifold circleConstraint) := {q₁}
  have hB : MeasurableSet B := measurableSet_singleton q₁
  have hq0_ne : q₀ ∉ B := by
    intro hmem
    have h0 := congrArg (fun q : ↥(implicitManifold circleConstraint) ↦ q.1 0)
      (Set.mem_singleton_iff.mp hmem)
    simp [q₀, q₁, circleSubNeg] at h0
    linarith
  have hid_zero : (Kernel.id : Kernel _ _) q₀ B = 0 := by
    rw [Kernel.id_apply, Measure.dirac_apply' _ hB, Set.indicator_of_notMem hq0_ne]
  have hker_one :
      chmcKernel circlePotential circleConstraint circleFlipIntegrator q₀ B = 1 := by
    let μ0 : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [chmcKernel_def, ProbabilityTheory.marginalAuxKernel_apply' μ0 _ q₀ hB]
    have hpt : ∀ ptilde : EuclideanSpace ℝ (Fin 2),
        ((chmcPhaseKernel circlePotential circleConstraint circleFlipIntegrator).comp
            (Kernel.deterministic _ (measurable_chmcProj circleConstraint)))
            (q₀, ptilde) (B ×ˢ Set.univ) = 1 := by
      intro ptilde
      rw [Kernel.comp_apply' _ _ _ (hB.prod MeasurableSet.univ), Kernel.lintegral_deterministic']
      swap
      · exact Kernel.measurable_coe _ (hB.prod MeasurableSet.univ)
      let p : EuclideanSpace ℝ (Fin 2) := momentumProj circleConstraint q₀.1 ptilde
      change chmcPhaseKernel circlePotential circleConstraint circleFlipIntegrator (q₀, p)
        (B ×ˢ Set.univ) = 1
      have hp_mem : (q₀, p) ∈ B_cot := momentumProj_mem_cotangentSpace hξ q₀.2 ptilde
      have hprop_eq : chmcSubtypeProposal circleConstraint circleFlipIntegrator (q₀, p) =
          (q₁, p) := hprop_on_B (q₀, p) hp_mem
      let ρ : ↥(implicitManifold circleConstraint) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
        fun z ↦ ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (ProbabilityTheory.hmcBoltzmannDensity circlePotential) (z.1.1, z.2)
      have hρ : Measurable ρ :=
        (ProbabilityTheory.measurable_hmcPhaseDensity _
          (ProbabilityTheory.measurable_hmcBoltzmannDensity hV)).comp
          ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
      have hdens_eq : ρ (q₁, p) = ρ (q₀, p) := by
        simp [ρ, ProbabilityTheory.hmcPhaseDensity_mk, ProbabilityTheory.hmcBoltzmannDensity_def,
          circlePotential]
      have hacc : ProbabilityTheory.targetRatioAcceptProb ρ (q₀, p)
          (chmcSubtypeProposal circleConstraint circleFlipIntegrator (q₀, p)) = 1 := by
        rw [hprop_eq, ProbabilityTheory.targetRatioAcceptProb_def, hdens_eq,
          ← ProbabilityTheory.targetRatioAcceptProb_def]
        have htop : ρ (q₀, p) ≠ ⊤ :=
          ProbabilityTheory.hmcPhaseDensity_ne_top _
            (ProbabilityTheory.hmcBoltzmannDensity_ne_top _ _)
        exact ProbabilityTheory.targetRatioAcceptProb_self htop
      rw [chmcPhaseKernel_def, ProbabilityTheory.involutionMetropolisKernel_apply'
        (measurable_chmcSubtypeProposal hξ.smooth.continuous.measurable hΦ) hρ (q₀, p)
        (hB.prod MeasurableSet.univ), hacc, hprop_eq]
      have hin : (q₁, p) ∈ B ×ˢ Set.univ := ⟨Set.mem_singleton q₁, Set.mem_univ p⟩
      simp [hin]
    simp_rw [hpt, lintegral_one]
    exact measure_univ
  intro heq
  have h1 := congrArg (fun k : Kernel _ _ ↦ k q₀ B) heq
  rw [hker_one, hid_zero] at h1
  exact one_ne_zero h1

end CircleWitness

end CHMCReversibility

end Algorithm1HMCAndAlgorithm2CHMC

end Papers.arxiv_2604_22055
