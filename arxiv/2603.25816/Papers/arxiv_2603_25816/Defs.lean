module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Luca Laurenti, Morteza
   Lahijanian, "Time-Varying Reach-Avoid Control Certificates for Stochastic Systems",
   arXiv:2603.25816 (v1), https://arxiv.org/abs/2603.25816. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.MeasureTheory.Integral.Bind
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Stochastic System Dynamics, Reach-Avoid Probability, and Dynamic Programming Value Function

Formalizes the discrete-time continuous-space stochastic control system, one-step transition
kernel, trajectory probability measure on path space, finite- and infinite-horizon probabilistic
reach-avoid verification and synthesis problems, and the Bellman dynamic programming value
recursions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_25816.IsMeasurableDynamics`, `Papers.arxiv_2603_25816.closedLoopStep`,
  `Papers.arxiv_2603_25816.transitionKernel`: Borel-measurable dynamics, closed-loop step map,
  and stochastic transition kernel `T(· | x, π)` on `Fin n → ℝ`.
* `Papers.arxiv_2603_25816.nextStateExpectation`: one-step conditional expectation and its
  Bochner integral bridge to `transitionKernel`.
* `Papers.arxiv_2603_25816.trajMeasure`: path-space probability measure `Pr^{x₀}` on
  `ℕ → (Fin n → ℝ)` built via `TauCeti.Probability.markovChainLaw`.
* `Papers.arxiv_2603_25816.reachAvoidEvent`, `Papers.arxiv_2603_25816.reachAvoidProb`,
  `Papers.arxiv_2603_25816.VerifiesReachAvoid`,
  `Papers.arxiv_2603_25816.SynthesizesReachAvoidController`: trajectory reach-avoid event,
  worst-case initial-set probability, verification, and controller synthesis.
* `Papers.arxiv_2603_25816.reachAvoidValue`, `Papers.arxiv_2603_25816.staySafeDiffProb`:
  finite-horizon dynamic programming value function `V_k(x)` and safe-region survival probability,
  with their Bellman recursions and infinite-horizon monotone limit.
* `Papers.arxiv_2603_25816.timeVaryingTrajMeasure`,
  `Papers.arxiv_2603_25816.timeVaryingReachAvoidProb`,
  `Papers.arxiv_2603_25816.VerifiesTimeVaryingReachAvoid`,
  `Papers.arxiv_2603_25816.SynthesizesTimeVaryingReachAvoidController`,
  `Papers.arxiv_2603_25816.timeVaryingReachAvoidValue`: nonhomogeneous path-space trajectory
  law, reach-avoid probability, verification, controller synthesis, and Bellman DP value function
  for time-dependent feedback policies `π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)`.

## Source correspondence

* `arXiv:2603.25816v1`, Eq. (2) (`TAC/sections/2_problem.tex:15-18`):
  `closedLoopStep`, `transitionKernel`, `transitionKernel_apply`,
  `transitionKernel_real_eq_integral_indicator`.
* `arXiv:2603.25816v1`, Eq. (3a)–(3b) (`TAC/sections/2_problem.tex:22-28`):
  `trajMeasure`, `isProbabilityMeasure_trajMeasure`, `trajMeasure_eval_zero_real`,
  `trajMeasure_map_pair_succ`, `trajMeasure_inter_eval_succ`, `trajMeasure_map_shift`,
  `timeVaryingTrajMeasure`, `timeVaryingTrajMeasure_map_shift`.
* `arXiv:2603.25816v1`, Definition 1, Problem 1, and Problem 2 (`TAC/sections/2_problem.tex:37-77`):
  `reachAvoidEvent`, `reachAvoidProb`, `VerifiesReachAvoid`, `SynthesizesReachAvoidController`,
  `timeVaryingReachAvoidProb`, `VerifiesTimeVaryingReachAvoid`,
  `SynthesizesTimeVaryingReachAvoidController`.
* `arXiv:2603.25816v1`, Eq. (6) (`TAC/sections/4_reach.tex:49-58`):
  `reachAvoidValue`, `reachAvoidValue_of_mem_reach`, `reachAvoidValue_of_mem_unsafe`,
  `reachAvoidValue_zero_of_mem_safe_diff`, `reachAvoidValue_succ_of_mem_safe_diff`,
  `tendsto_reachAvoidValue_atTop`, `timeVaryingReachAvoidValue`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_25816

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### Closed-loop step map and transition kernel -/

section TransitionKernelDefs
variable {n m w : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ))
  (μw : Measure (Fin w → ℝ)) (π : (Fin n → ℝ) → (Fin m → ℝ))

/-- Joint Borel measurability of the discrete-time system map `(x, u, v) ↦ f x u v`. -/
@[nolint defsWithUnderscore]
def IsMeasurableDynamics : Prop :=
  Measurable fun q : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) ↦ f q.1 q.2.1 q.2.2

theorem isMeasurableDynamics_def : IsMeasurableDynamics f =
    Measurable fun q : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) ↦ f q.1 q.2.1 q.2.2 := by rfl

/-- One-step closed-loop state transition map `(x, w) ↦ f(x, π(x), w)`. -/
@[nolint defsWithUnderscore]
def closedLoopStep (p : (Fin n → ℝ) × (Fin w → ℝ)) : Fin n → ℝ := f p.1 (π p.1) p.2

theorem closedLoopStep_def : closedLoopStep f π = fun p ↦ f p.1 (π p.1) p.2 := by rfl

@[simp, grind =] theorem closedLoopStep_apply (p : (Fin n → ℝ) × (Fin w → ℝ)) :
    closedLoopStep f π p = f p.1 (π p.1) p.2 := by rfl

/-- Stochastic one-step state transition kernel `T(· | x, π)` on `Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def transitionKernel : Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (Fin n → ℝ) μw).map (closedLoopStep f π)

theorem transitionKernel_def : transitionKernel f μw π =
    (Kernel.id ×ₖ Kernel.const (Fin n → ℝ) μw).map (closedLoopStep f π) := by rfl
end TransitionKernelDefs

section TransitionKernelAPI
variable {n m w : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ)}
  {μw : Measure (Fin w → ℝ)} {π : (Fin n → ℝ) → (Fin m → ℝ)}

@[simp, grind =] theorem isMeasurableDynamics_iff : IsMeasurableDynamics f ↔
    Measurable fun q : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) ↦ f q.1 q.2.1 q.2.2 := by rfl

/-- Jointly continuous dynamics on `(Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ)` are measurable. -/
theorem isMeasurableDynamics_of_continuous
    (hf : Continuous fun q : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) ↦ f q.1 q.2.1 q.2.2) :
    IsMeasurableDynamics f := hf.measurable

/-- Equivalence between `IsMeasurableDynamics f` and measurability of the uncurried map. -/
theorem isMeasurableDynamics_iff_uncurry :
    IsMeasurableDynamics f ↔ Measurable (Function.uncurry (Function.uncurry f)) := by
  rw [isMeasurableDynamics_iff]
  exact ⟨fun hf ↦ hf.comp MeasurableEquiv.prodAssoc.measurable,
    fun hf ↦ hf.comp MeasurableEquiv.prodAssoc.symm.measurable⟩

/-- `closedLoopStep f π` is measurable whenever `f` is jointly measurable and `π` is measurable. -/
theorem measurable_closedLoopStep (hf : IsMeasurableDynamics f) (hπ : Measurable π) :
    Measurable (closedLoopStep f π) :=
  hf.comp (measurable_fst.prodMk ((hπ.comp measurable_fst).prodMk measurable_snd))

/-- Joint continuity of `f` and measurability of `π` imply measurability of `closedLoopStep`. -/
theorem measurable_closedLoopStep_of_continuous
    (hf : Continuous fun q : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) ↦ f q.1 q.2.1 q.2.2)
    (hπ : Measurable π) : Measurable (closedLoopStep f π) :=
  measurable_closedLoopStep (isMeasurableDynamics_of_continuous hf) hπ

/-- `transitionKernel f μw π` is a Markov kernel for probability `μw` and measurable step map. -/
theorem isMarkovKernel_transitionKernel [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) : IsMarkovKernel (transitionKernel f μw π) :=
  Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const (Fin n → ℝ) μw) hfπ

/-- At state `x`, `transitionKernel f μw π x` pushes `μw` forward along `w ↦ f x (π x) w`. -/
theorem transitionKernel_apply_eq_map [SFinite μw]
    (hfπ : Measurable (closedLoopStep f π)) (x : Fin n → ℝ) :
    transitionKernel f μw π x = μw.map (fun w ↦ f x (π x) w) := by
  ext X' hX'
  have hstep_x : Measurable (fun w ↦ f x (π x) w) := hfπ.comp measurable_prodMk_left
  rw [transitionKernel, Kernel.map_apply' _ hfπ x hX', Kernel.id_prod_apply' _ x (hfπ hX'),
    Kernel.const_apply, Measure.map_apply hstep_x hX']; rfl

/-- Evaluation of `transitionKernel` on a measurable target region `X'`. -/
theorem transitionKernel_apply [SFinite μw] (hfπ : Measurable (closedLoopStep f π))
    (x : Fin n → ℝ) {X' : Set (Fin n → ℝ)} (hX' : MeasurableSet X') :
    transitionKernel f μw π x X' = μw {w | f x (π x) w ∈ X'} := by
  have hstep_x : Measurable (fun w ↦ f x (π x) w) := hfπ.comp measurable_prodMk_left
  rw [transitionKernel_apply_eq_map hfπ x, Measure.map_apply hstep_x hX']; rfl

/-- Real-valued transition probability `T(X' | x, π)` as the Bochner integral of `1_{X'}` composed
with the one-step dynamics against `μw`. -/
theorem transitionKernel_real_eq_integral_indicator [SFinite μw]
    (hfπ : Measurable (closedLoopStep f π))
    (x : Fin n → ℝ) {X' : Set (Fin n → ℝ)} (hX' : MeasurableSet X') :
    (transitionKernel f μw π x).real X' =
      ∫ w, X'.indicator (fun _ ↦ (1 : ℝ)) (f x (π x) w) ∂μw := by
  have hstep_x : Measurable (fun w ↦ f x (π x) w) := hfπ.comp measurable_prodMk_left
  rw [transitionKernel_apply_eq_map hfπ x, map_measureReal_apply hstep_x hX',
    ← integral_indicator_one (hX'.preimage hstep_x)]; rfl
end TransitionKernelAPI

/-! ### One-step conditional expectation -/

section NextStateExpectationDefs
variable {n m w : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ))
  (μw : Measure (Fin w → ℝ)) (π : (Fin n → ℝ) → (Fin m → ℝ))

/-- One-step conditional expectation `x ↦ ∫ w, g (f x (π x) w) ∂μw` of a state observable `g`. -/
@[nolint defsWithUnderscore]
noncomputable def nextStateExpectation (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ w, g (f x (π x) w) ∂μw

theorem nextStateExpectation_def (g : (Fin n → ℝ) → ℝ) :
    nextStateExpectation f μw π g = fun x ↦ ∫ w, g (f x (π x) w) ∂μw := by rfl

@[simp, grind =] theorem nextStateExpectation_apply (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    nextStateExpectation f μw π g x = ∫ w, g (f x (π x) w) ∂μw := by rfl

theorem nextStateExpectation_zero (x : Fin n → ℝ) :
    nextStateExpectation f μw π (fun _ ↦ (0 : ℝ)) x = 0 := by simp

/-- Under a probability disturbance measure, the one-step expectation of a constant `c` is `c`. -/
theorem nextStateExpectation_const [IsProbabilityMeasure μw] (c : ℝ) (x : Fin n → ℝ) :
    nextStateExpectation f μw π (fun _ ↦ c) x = c := by simp

theorem nextStateExpectation_const_mul (c : ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    nextStateExpectation f μw π (fun x' ↦ c * g x') x = c * nextStateExpectation f μw π g x := by
  simp [integral_const_mul]
end NextStateExpectationDefs

section NextStateExpectationAPI
variable {n m w : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ)}
  {μw : Measure (Fin w → ℝ)} {π : (Fin n → ℝ) → (Fin m → ℝ)}

/-- Linearity of `nextStateExpectation` with respect to addition of integrable observables. -/
theorem nextStateExpectation_add {g₁ g₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg₁ : Integrable (fun w ↦ g₁ (f x (π x) w)) μw)
    (hg₂ : Integrable (fun w ↦ g₂ (f x (π x) w)) μw) :
    nextStateExpectation f μw π (fun x' ↦ g₁ x' + g₂ x') x =
      nextStateExpectation f μw π g₁ x + nextStateExpectation f μw π g₂ x := by
  simp [integral_add hg₁ hg₂]

/-- Linearity of `nextStateExpectation` with respect to subtraction of integrable observables. -/
theorem nextStateExpectation_sub {g₁ g₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg₁ : Integrable (fun w ↦ g₁ (f x (π x) w)) μw)
    (hg₂ : Integrable (fun w ↦ g₂ (f x (π x) w)) μw) :
    nextStateExpectation f μw π (fun x' ↦ g₁ x' - g₂ x') x =
      nextStateExpectation f μw π g₁ x - nextStateExpectation f μw π g₂ x := by
  simp [integral_sub hg₁ hg₂]

theorem nextStateExpectation_sub_const [IsProbabilityMeasure μw] {g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hg : Integrable (fun w ↦ g (f x (π x) w)) μw) (c : ℝ) :
    nextStateExpectation f μw π (fun x' ↦ g x' - c) x = nextStateExpectation f μw π g x - c := by
  rw [nextStateExpectation_sub hg (integrable_const c), nextStateExpectation_const]

/-- Monotonicity of `nextStateExpectation` under pointwise dominance of observables. -/
theorem nextStateExpectation_mono {g₁ g₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg₁ : Integrable (fun w ↦ g₁ (f x (π x) w)) μw)
    (hg₂ : Integrable (fun w ↦ g₂ (f x (π x) w)) μw) (hle : ∀ x', g₁ x' ≤ g₂ x') :
    nextStateExpectation f μw π g₁ x ≤ nextStateExpectation f μw π g₂ x :=
  integral_mono hg₁ hg₂ fun w ↦ hle (f x (π x) w)

/-- Integrating an a.e. strongly measurable observable against `transitionKernel f μw π x` equals
`nextStateExpectation f μw π g x`. -/
theorem integral_transitionKernel [SFinite μw] (hfπ : Measurable (closedLoopStep f π))
    {g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hg : AEStronglyMeasurable g (transitionKernel f μw π x)) :
    ∫ x', g x' ∂(transitionKernel f μw π x) = nextStateExpectation f μw π g x := by
  rw [transitionKernel_apply_eq_map hfπ x] at hg ⊢
  exact integral_map (hfπ.comp measurable_prodMk_left).aemeasurable hg

/-- Integrating a Borel measurable observable against `transitionKernel f μw π x` equals
`nextStateExpectation f μw π g x`. -/
theorem integral_transitionKernel_of_measurable [SFinite μw]
    (hfπ : Measurable (closedLoopStep f π)) {g : (Fin n → ℝ) → ℝ}
    (hg : Measurable g) (x : Fin n → ℝ) :
    ∫ x', g x' ∂(transitionKernel f μw π x) = nextStateExpectation f μw π g x :=
  integral_transitionKernel hfπ x hg.aestronglyMeasurable
end NextStateExpectationAPI

/-! ### Trajectory probability measure on path space -/

section TrajMeasureDefs
variable {n m w : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ))
  (μw : Measure (Fin w → ℝ)) [IsProbabilityMeasure μw] (π : (Fin n → ℝ) → (Fin m → ℝ))

/-- Trajectory probability measure `Pr^{x₀}` on `ℕ → (Fin n → ℝ)` induced from initial state `x₀`
by iterating `transitionKernel f μw π` via `TauCeti.Probability.markovChainLaw`. -/
@[nolint defsWithUnderscore]
noncomputable def trajMeasure (x₀ : Fin n → ℝ) : Measure (ℕ → (Fin n → ℝ)) := by
  classical
  exact if hfπ : Measurable (closedLoopStep f π) then
    have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
    TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (transitionKernel f μw π)
  else 0

theorem trajMeasure_eq_zero_of_not_measurable (hfπ : ¬ Measurable (closedLoopStep f π))
    (x₀ : Fin n → ℝ) : trajMeasure f μw π x₀ = 0 := by
  classical simp [trajMeasure, hfπ]

/-- `trajMeasure f μw π x₀` is always a finite measure on path space. -/
instance instIsFiniteMeasureTrajMeasure (x₀ : Fin n → ℝ) :
    IsFiniteMeasure (trajMeasure f μw π x₀) := by
  classical
  rw [trajMeasure]; split_ifs with hfπ
  · have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
    infer_instance
  · infer_instance

/-- Real measure of any trajectory event under `trajMeasure` is at most `1`. -/
theorem trajMeasure_real_le_one (x₀ : Fin n → ℝ) (E : Set (ℕ → (Fin n → ℝ))) :
    (trajMeasure f μw π x₀).real E ≤ 1 := by
  classical
  rw [trajMeasure]; split_ifs with hfπ
  · have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
    exact (measureReal_mono (Set.subset_univ E)).trans probReal_univ.le
  · simp
end TrajMeasureDefs

section TrajMeasureAPI
variable {n m w : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ)}
  {μw : Measure (Fin w → ℝ)} [IsProbabilityMeasure μw] {π : (Fin n → ℝ) → (Fin m → ℝ)}

/-- When `closedLoopStep f π` is measurable, `trajMeasure f μw π x₀` coincides with
`TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (transitionKernel f μw π)`. -/
theorem trajMeasure_eq_markovChainLaw (hfπ : Measurable (closedLoopStep f π))
    [IsMarkovKernel (transitionKernel f μw π)] (x₀ : Fin n → ℝ) :
    trajMeasure f μw π x₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (transitionKernel f μw π) := by
  classical simp [trajMeasure, hfπ]

/-- When `closedLoopStep f π` is measurable, `trajMeasure f μw π x₀` is a probability measure. -/
theorem isProbabilityMeasure_trajMeasure (hfπ : Measurable (closedLoopStep f π))
    (x₀ : Fin n → ℝ) : IsProbabilityMeasure (trajMeasure f μw π x₀) := by
  have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
  rw [trajMeasure_eq_markovChainLaw hfπ x₀]; infer_instance

/-- The trajectory law `x₀ ↦ trajMeasure f μw π x₀` depends measurably on `x₀`. -/
theorem measurable_trajMeasure (hfπ : Measurable (closedLoopStep f π)) :
    Measurable (trajMeasure f μw π) := by
  have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
  have heq : trajMeasure f μw π = fun x₀ ↦
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (transitionKernel f μw π) :=
    funext (trajMeasure_eq_markovChainLaw hfπ)
  rw [heq]; exact Kernel.measurable_markovChainLaw_dirac (transitionKernel f μw π)

private theorem measurable_trajMeasure_real (hfπ : Measurable (closedLoopStep f π))
    {E : Set (ℕ → (Fin n → ℝ))} (hE : MeasurableSet E) :
    Measurable fun x ↦ (trajMeasure f μw π x).real E := by
  have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
  have heq : (fun x ↦ (trajMeasure f μw π x).real E) =
      fun x ↦ ((transitionKernel f μw π).markovChainKernel x E).toReal := by
    funext x
    rw [Kernel.markovChainKernel_apply, ← trajMeasure_eq_markovChainLaw hfπ x, measureReal_def]
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    (Kernel.measurable_coe (transitionKernel f μw π).markovChainKernel hE)

/-- Time-zero marginal of `trajMeasure f μw π x₀` is `Measure.dirac x₀`. -/
theorem trajMeasure_map_eval_zero (hfπ : Measurable (closedLoopStep f π)) (x₀ : Fin n → ℝ) :
    (trajMeasure f μw π x₀).map (fun ω ↦ ω 0) = Measure.dirac x₀ := by
  have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
  rw [trajMeasure_eq_markovChainLaw hfπ x₀]
  exact TauCeti.Probability.markovChainLaw_map_eval_zero (Measure.dirac x₀) _

/-- Under `trajMeasure f μw π x₀`, trajectories start at `x₀` almost surely. -/
theorem trajMeasure_ae_apply_zero (hfπ : Measurable (closedLoopStep f π)) (x₀ : Fin n → ℝ) :
    ∀ᵐ ω ∂(trajMeasure f μw π x₀), ω 0 = x₀ := by
  have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
  rw [trajMeasure_eq_markovChainLaw hfπ x₀]
  exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (transitionKernel f μw π) x₀

/-- Initial-time probability identity `Pr^{x₀}[X_0 ∈ X₀] = 1_{X₀}(x₀)` for measurable `X₀`. -/
theorem trajMeasure_eval_zero_real (hfπ : Measurable (closedLoopStep f π))
    (x₀ : Fin n → ℝ) {X₀ : Set (Fin n → ℝ)} (hX₀ : MeasurableSet X₀) :
    (trajMeasure f μw π x₀).real {ω | ω 0 ∈ X₀} = X₀.indicator (fun _ ↦ (1 : ℝ)) x₀ := by
  have hpre : {ω : ℕ → (Fin n → ℝ) | ω 0 ∈ X₀} = (fun ω ↦ ω 0) ⁻¹' X₀ := rfl
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hX₀,
    trajMeasure_map_eval_zero hfπ x₀, measureReal_def, Measure.dirac_apply' x₀ hX₀]
  by_cases hx : x₀ ∈ X₀ <;> simp [hx]

/-- Joint law of consecutive states `(X_k, X_{k+1})` under `trajMeasure`. -/
theorem trajMeasure_map_pair_succ (hfπ : Measurable (closedLoopStep f π))
    (x₀ : Fin n → ℝ) (k : ℕ) :
    (trajMeasure f μw π x₀).map (fun ω ↦ (ω k, ω (k + 1))) =
      ((trajMeasure f μw π x₀).map (fun ω ↦ ω k)) ⊗ₘ transitionKernel f μw π := by
  have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
  rw [trajMeasure_eq_markovChainLaw hfπ x₀]
  exact TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac x₀) _ k

/-- One-step Markov transition identity for measurable state-space events `A` and `B`. -/
theorem trajMeasure_inter_eval_succ (hfπ : Measurable (closedLoopStep f π))
    (x₀ : Fin n → ℝ) (k : ℕ) {A B : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    trajMeasure f μw π x₀ {ω | ω k ∈ A ∧ ω (k + 1) ∈ B} =
      ∫⁻ ω in {ω | ω k ∈ A}, transitionKernel f μw π (ω k) B ∂(trajMeasure f μw π x₀) := by
  have hpair : Measurable fun ω : ℕ → (Fin n → ℝ) ↦ (ω k, ω (k + 1)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  have hset : {ω : ℕ → (Fin n → ℝ) | ω k ∈ A ∧ ω (k + 1) ∈ B} =
      (fun ω ↦ (ω k, ω (k + 1))) ⁻¹' (A ×ˢ B) := rfl
  have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
  rw [hset, ← Measure.map_apply hpair (hA.prod hB), trajMeasure_map_pair_succ hfπ x₀ k,
    Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (Kernel.measurable_coe _ hB) (measurable_pi_apply k)]; rfl

/-- Forward marginal recursion for the state distribution at step `k + 1`. -/
theorem trajMeasure_map_eval_succ (hfπ : Measurable (closedLoopStep f π))
    (x₀ : Fin n → ℝ) (k : ℕ) :
    (trajMeasure f μw π x₀).map (fun ω ↦ ω (k + 1)) =
      transitionKernel f μw π ∘ₘ ((trajMeasure f μw π x₀).map (fun ω ↦ ω k)) := by
  have : IsMarkovKernel (transitionKernel f μw π) := isMarkovKernel_transitionKernel hfπ
  rw [trajMeasure_eq_markovChainLaw hfπ x₀]
  exact TauCeti.Probability.markovChainLaw_map_eval_succ (Measure.dirac x₀) _ k

/-- Homogeneous Markov shift law: shifting trajectories by one step under `trajMeasure` yields
the Markov chain started from initial distribution `transitionKernel f μw π x₀`. -/
theorem trajMeasure_map_shift (hfπ : Measurable (closedLoopStep f π))
    [IsMarkovKernel (transitionKernel f μw π)] (x₀ : Fin n → ℝ) :
    (trajMeasure f μw π x₀).map (fun ω k ↦ ω (k + 1)) =
      TauCeti.Probability.markovChainLaw
        (transitionKernel f μw π x₀) (transitionKernel f μw π) := by
  rw [trajMeasure_eq_markovChainLaw hfπ x₀, ← TauCeti.Probability.shift_iterate_eq_reindex 1,
    Measure.markovChainLaw_map_shift_iterate (Measure.dirac x₀) (transitionKernel f μw π) 1,
    pow_one, Measure.dirac_bind (Kernel.measurable _)]

/-- One-step Markov disintegration for real path probabilities of shifted trajectory events. -/
theorem trajMeasure_real_preimage_shift (hfπ : Measurable (closedLoopStep f π))
    (x₀ : Fin n → ℝ) {E : Set (ℕ → (Fin n → ℝ))} (hE : MeasurableSet E) :
    (trajMeasure f μw π x₀).real ((fun ω k ↦ ω (k + 1)) ⁻¹' E) =
      nextStateExpectation f μw π (fun x' ↦ (trajMeasure f μw π x').real E) x₀ := by
  let κ := transitionKernel f μw π
  have : IsMarkovKernel κ := isMarkovKernel_transitionKernel hfπ
  have hshift : Measurable (fun ω : ℕ → (Fin n → ℝ) ↦ fun k ↦ ω (k + 1)) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
  rw [← map_measureReal_apply hshift hE, trajMeasure_map_shift hfπ x₀,
    Measure.markovChainLaw_eq_comp,
    Measure.bind_apply_real κ.markovChainKernel.measurable.aemeasurable hE
      (Filter.Eventually.of_forall fun _ ↦ measure_ne_top _ _)]
  have hfun : (fun a ↦ (κ.markovChainKernel a).real E) =
      fun x' ↦ (trajMeasure f μw π x').real E := by
    funext x'; rw [Kernel.markovChainKernel_apply, trajMeasure_eq_markovChainLaw hfπ x']
  rw [hfun]
  exact integral_transitionKernel_of_measurable hfπ (measurable_trajMeasure_real hfπ hE) x₀
end TrajMeasureAPI

/-! ### Probabilistic reach-avoid and verification / synthesis specifications -/

section ReachAvoidDefs
variable {n m w : ℕ}

/-- Trajectory-space reach-avoid event over horizon `H ∈ ℕ∞`: reaching `Xr` at some step `k ≤ H`
while avoiding `Xu` at all strictly earlier steps `k' < k`. -/
@[nolint defsWithUnderscore]
def reachAvoidEvent (Xr Xu : Set (Fin n → ℝ)) (H : ℕ∞) : Set (ℕ → (Fin n → ℝ)) :=
  {ω | ∃ k : ℕ, (k : ℕ∞) ≤ H ∧ ω k ∈ Xr ∧ ∀ k' < k, ω k' ∉ Xu}

theorem reachAvoidEvent_def (Xr Xu : Set (Fin n → ℝ)) (H : ℕ∞) : reachAvoidEvent Xr Xu H =
    {ω | ∃ k : ℕ, (k : ℕ∞) ≤ H ∧ ω k ∈ Xr ∧ ∀ k' < k, ω k' ∉ Xu} := by rfl

@[simp, grind =] theorem mem_reachAvoidEvent {Xr Xu : Set (Fin n → ℝ)} {H : ℕ∞}
    {ω : ℕ → (Fin n → ℝ)} : ω ∈ reachAvoidEvent Xr Xu H ↔
      ∃ k : ℕ, (k : ℕ∞) ≤ H ∧ ω k ∈ Xr ∧ ∀ k' < k, ω k' ∉ Xu := by rfl

/-- `reachAvoidEvent Xr Xu H` is measurable whenever `Xr` and `Xu` are measurable. -/
theorem measurableSet_reachAvoidEvent {Xr Xu : Set (Fin n → ℝ)}
    (hXr : MeasurableSet Xr) (hXu : MeasurableSet Xu) (H : ℕ∞) :
    MeasurableSet (reachAvoidEvent Xr Xu H) := by
  classical
  have heq : reachAvoidEvent Xr Xu H = ⋃ k : ℕ, if (k : ℕ∞) ≤ H then
      ({ω : ℕ → (Fin n → ℝ) | ω k ∈ Xr} ∩ ⋂ k' : Fin k, {ω | ω k'.1 ∈ Xuᶜ}) else ∅ := by
    ext ω; simp only [mem_reachAvoidEvent, mem_iUnion]
    refine ⟨fun ⟨k, hk, hωk, havoid⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    · simp only [hk, ↓reduceIte, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff]
      exact ⟨hωk, fun k' ↦ havoid k'.1 k'.2⟩
    · by_cases hle : (k : ℕ∞) ≤ H
      · simp only [hle, ↓reduceIte, mem_inter_iff, mem_ofPred_eq, mem_iInter,
          mem_compl_iff] at hk
        exact ⟨k, hle, hk.1, fun k' hk' ↦ hk.2 ⟨k', hk'⟩⟩
      · simp [hle] at hk
  rw [heq]; refine MeasurableSet.iUnion fun k ↦ ?_; split_ifs
  · exact (hXr.preimage (measurable_pi_apply k)).inter
      (MeasurableSet.iInter fun k' ↦ hXu.compl.preimage (measurable_pi_apply k'.1))
  · exact MeasurableSet.empty

theorem reachAvoidEvent_mono {Xr Xu : Set (Fin n → ℝ)} {H₁ H₂ : ℕ∞} (hH : H₁ ≤ H₂) :
    reachAvoidEvent Xr Xu H₁ ⊆ reachAvoidEvent Xr Xu H₂ :=
  fun _ ⟨k, hk, hωk, havoid⟩ ↦ ⟨k, hk.trans hH, hωk, havoid⟩

@[simp] theorem iUnion_reachAvoidEvent_coe (Xr Xu : Set (Fin n → ℝ)) :
    (⋃ k : ℕ, reachAvoidEvent Xr Xu (k : ℕ∞)) = reachAvoidEvent Xr Xu ⊤ := by
  ext ω; simp only [mem_iUnion, mem_reachAvoidEvent, le_top, true_and]
  exact ⟨fun ⟨_, k, _, hωk, havoid⟩ ↦ ⟨k, hωk, havoid⟩,
    fun ⟨k, hωk, havoid⟩ ↦ ⟨k, k, le_rfl, hωk, havoid⟩⟩

variable (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ))
  (μw : Measure (Fin w → ℝ)) [IsProbabilityMeasure μw] (π : (Fin n → ℝ) → (Fin m → ℝ))

/-- Worst-case probabilistic reach-avoid satisfaction probability `P_r(Xr, Xu, X₀, H, π)` across
initial states `x₀ ∈ X₀` over horizon `H ∈ ℕ∞`. -/
@[nolint defsWithUnderscore]
noncomputable def reachAvoidProb (Xr Xu X₀ : Set (Fin n → ℝ)) (H : ℕ∞) : ℝ :=
  sInf ((fun x₀ ↦ (trajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H)) '' X₀)

theorem reachAvoidProb_def : reachAvoidProb f μw π = fun Xr Xu X₀ H ↦
    sInf ((fun x₀ ↦ (trajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H)) '' X₀) := by rfl

theorem reachAvoidProb_apply (Xr Xu X₀ : Set (Fin n → ℝ)) (H : ℕ∞) :
    reachAvoidProb f μw π Xr Xu X₀ H =
      sInf ((fun x₀ ↦ (trajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H)) '' X₀) := by rfl

@[simp] theorem reachAvoidProb_singleton (Xr Xu : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) (H : ℕ∞) :
    reachAvoidProb f μw π Xr Xu {x₀} H =
      (trajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H) := by simp [reachAvoidProb]

private theorem bddBelow_reachAvoidProb_image (Xr Xu X₀ : Set (Fin n → ℝ)) (H : ℕ∞) :
    BddBelow ((fun x₀ ↦ (trajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H)) '' X₀) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact measureReal_nonneg⟩

theorem reachAvoidProb_nonneg (Xr Xu X₀ : Set (Fin n → ℝ)) (H : ℕ∞) :
    0 ≤ reachAvoidProb f μw π Xr Xu X₀ H := by
  by_cases hX₀ : X₀.Nonempty
  · refine le_csInf (hX₀.image _) ?_; rintro _ ⟨_, -, rfl⟩; exact measureReal_nonneg
  · rw [Set.not_nonempty_iff_eq_empty.mp hX₀, reachAvoidProb, image_empty, Real.sInf_empty]

/-- Probabilistic reach-avoid verification specification for controller `π` at threshold `δ`. -/
@[nolint defsWithUnderscore]
def VerifiesReachAvoid (Xs X₀ Xr : Set (Fin n → ℝ)) (H : ℕ∞) (δ : ℝ) : Prop :=
  δ ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ H

theorem verifiesReachAvoid_def :
    VerifiesReachAvoid f μw π = fun Xs X₀ Xr H δ ↦ δ ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ H := by rfl
end ReachAvoidDefs

section SynthesisDef
variable {n m w : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ))
  (μw : Measure (Fin w → ℝ)) [IsProbabilityMeasure μw]

/-- Probabilistic reach-avoid controller synthesis specification for policy `π` into `U`. -/
@[nolint defsWithUnderscore]
def SynthesizesReachAvoidController (U : Set (Fin m → ℝ)) (Xs X₀ Xr : Set (Fin n → ℝ))
    (H : ℕ∞) (δ : ℝ) (π : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  Measurable π ∧ (∀ x, π x ∈ U) ∧ δ ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ H

theorem synthesizesReachAvoidController_def :
    SynthesizesReachAvoidController f μw = fun U Xs X₀ Xr H δ π ↦
      Measurable π ∧ (∀ x, π x ∈ U) ∧ δ ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ H := by rfl
end SynthesisDef

section ReachAvoidAPI
variable {n m w : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ)}
  {μw : Measure (Fin w → ℝ)} [IsProbabilityMeasure μw] {π : (Fin n → ℝ) → (Fin m → ℝ)}

theorem reachAvoidProb_le_of_mem {Xr Xu X₀ : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ X₀) (H : ℕ∞) : reachAvoidProb f μw π Xr Xu X₀ H ≤
      (trajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H) :=
  csInf_le (bddBelow_reachAvoidProb_image f μw π Xr Xu X₀ H) ⟨x₀, hx₀, rfl⟩

/-- When `X₀` is nonempty, `reachAvoidProb` is bounded above by `1`. -/
theorem reachAvoidProb_le_one {Xr Xu X₀ : Set (Fin n → ℝ)} (hX₀ : X₀.Nonempty) (H : ℕ∞) :
    reachAvoidProb f μw π Xr Xu X₀ H ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := hX₀
  exact (reachAvoidProb_le_of_mem hx₀ H).trans (trajMeasure_real_le_one f μw π x₀ _)

/-- `reachAvoidProb` is monotone with respect to the horizon `H`. -/
theorem reachAvoidProb_mono {Xr Xu X₀ : Set (Fin n → ℝ)} {H₁ H₂ : ℕ∞} (hH : H₁ ≤ H₂) :
    reachAvoidProb f μw π Xr Xu X₀ H₁ ≤ reachAvoidProb f μw π Xr Xu X₀ H₂ := by
  by_cases hX₀ : X₀.Nonempty
  · refine le_csInf (hX₀.image _) ?_; rintro _ ⟨x₀, hx₀, rfl⟩
    exact (reachAvoidProb_le_of_mem hx₀ H₁).trans (measureReal_mono (reachAvoidEvent_mono hH))
  · simp [Set.not_nonempty_iff_eq_empty.mp hX₀, reachAvoidProb]

/-- For nonempty `X₀`, `c ≤ reachAvoidProb` iff `c` lower bounds every `x₀ ∈ X₀` trajectory
reach-avoid probability. -/
theorem le_reachAvoidProb_iff {Xr Xu X₀ : Set (Fin n → ℝ)} (hX₀ : X₀.Nonempty)
    {H : ℕ∞} {c : ℝ} : c ≤ reachAvoidProb f μw π Xr Xu X₀ H ↔
      ∀ x₀ ∈ X₀, c ≤ (trajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H) := by
  rw [reachAvoidProb, le_csInf_iff (bddBelow_reachAvoidProb_image f μw π Xr Xu X₀ H) (hX₀.image _)]
  simp

@[simp, grind =] theorem verifiesReachAvoid_iff {Xs X₀ Xr : Set (Fin n → ℝ)} {H : ℕ∞} {δ : ℝ} :
    VerifiesReachAvoid f μw π Xs X₀ Xr H δ ↔ δ ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ H := by rfl

@[simp, grind =] theorem synthesizesReachAvoidController_iff {U : Set (Fin m → ℝ)}
    {Xs X₀ Xr : Set (Fin n → ℝ)} {H : ℕ∞} {δ : ℝ} :
    SynthesizesReachAvoidController f μw U Xs X₀ Xr H δ π ↔
      Measurable π ∧ (∀ x, π x ∈ U) ∧ δ ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ H := by rfl

theorem SynthesizesReachAvoidController.verifiesReachAvoid {U : Set (Fin m → ℝ)}
    {Xs X₀ Xr : Set (Fin n → ℝ)} {H : ℕ∞} {δ : ℝ}
    (h : SynthesizesReachAvoidController f μw U Xs X₀ Xr H δ π) :
    VerifiesReachAvoid f μw π Xs X₀ Xr H δ := h.2.2
end ReachAvoidAPI

/-! ### Dynamic programming value function and safe-diff survival probability -/

section DynamicProgrammingDefs
variable {n m w : ℕ}

/-- Three-way state-space partition into `Xr`, `Xsᶜ`, or `Xs \ Xr`. -/
theorem mem_reach_or_mem_compl_or_mem_sdiff (Xs Xr : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ Xr ∨ x ∈ Xsᶜ ∨ x ∈ Xs \ Xr := by
  by_cases hxr : x ∈ Xr
  · exact Or.inl hxr
  · by_cases hxs : x ∈ Xs
    · exact Or.inr (Or.inr ⟨hxs, hxr⟩)
    · exact Or.inr (Or.inl hxs)

variable (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ))
  (μw : Measure (Fin w → ℝ)) [IsProbabilityMeasure μw] (π : (Fin n → ℝ) → (Fin m → ℝ))

/-- Finite-horizon reach-avoid value function `V_k(x)` giving the probability of reaching `Xr`
within `k` steps from `x` without leaving `Xs` prior to reaching `Xr`. -/
@[nolint defsWithUnderscore]
noncomputable def reachAvoidValue (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (trajMeasure f μw π x).real (reachAvoidEvent Xr Xsᶜ (k : ℕ∞))

theorem reachAvoidValue_def (Xs Xr : Set (Fin n → ℝ)) : reachAvoidValue f μw π Xs Xr =
    fun (k : ℕ) x ↦ (trajMeasure f μw π x).real (reachAvoidEvent Xr Xsᶜ (k : ℕ∞)) := by rfl

theorem reachAvoidValue_apply (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    reachAvoidValue f μw π Xs Xr k x =
      (trajMeasure f μw π x).real (reachAvoidEvent Xr Xsᶜ (k : ℕ∞)) := by rfl

theorem reachAvoidValue_nonneg (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    0 ≤ reachAvoidValue f μw π Xs Xr k x := measureReal_nonneg

theorem reachAvoidValue_le_one (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    reachAvoidValue f μw π Xs Xr k x ≤ 1 := trajMeasure_real_le_one f μw π x _

theorem monotone_reachAvoidValue (Xs Xr : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    Monotone (fun k ↦ reachAvoidValue f μw π Xs Xr k x) :=
  fun _ _ hk ↦ measureReal_mono (reachAvoidEvent_mono (Nat.cast_le.mpr hk))

theorem reachAvoidProb_natCast_eq_sInf_reachAvoidValue (Xs Xr X₀ : Set (Fin n → ℝ)) (H : ℕ) :
    reachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) = sInf (reachAvoidValue f μw π Xs Xr H '' X₀) := by
  rfl

/-- Monotone convergence of `V_k(x)` as `k → ∞` to the infinite-horizon reach-avoid probability. -/
theorem tendsto_reachAvoidValue_atTop (Xs Xr : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    Tendsto (fun k ↦ reachAvoidValue f μw π Xs Xr k x) atTop
      (𝓝 ((trajMeasure f μw π x).real (reachAvoidEvent Xr Xsᶜ ⊤))) := by
  have hmono : Monotone (fun k : ℕ ↦ reachAvoidEvent Xr Xsᶜ (k : ℕ∞)) :=
    fun _ _ hk ↦ reachAvoidEvent_mono (Nat.cast_le.mpr hk)
  have htend := tendsto_measure_iUnion_atTop (μ := trajMeasure f μw π x) hmono
  rw [iUnion_reachAvoidEvent_coe] at htend
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend

/-- Probability `Pr^x(∀ j ≤ k, X_j ∈ Xs \ Xr)` that the trajectory started at `x` remains inside
`Xs \ Xr` at all steps `0, …, k`. -/
@[nolint defsWithUnderscore]
noncomputable def staySafeDiffProb (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (trajMeasure f μw π x).real {ω | ∀ j ≤ k, ω j ∈ Xs \ Xr}

theorem staySafeDiffProb_def (Xs Xr : Set (Fin n → ℝ)) : staySafeDiffProb f μw π Xs Xr =
    fun (k : ℕ) x ↦ (trajMeasure f μw π x).real {ω | ∀ j ≤ k, ω j ∈ Xs \ Xr} := by rfl

theorem staySafeDiffProb_apply (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    staySafeDiffProb f μw π Xs Xr k x =
      (trajMeasure f μw π x).real {ω | ∀ j ≤ k, ω j ∈ Xs \ Xr} := by rfl

theorem staySafeDiffProb_nonneg (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    0 ≤ staySafeDiffProb f μw π Xs Xr k x := measureReal_nonneg

theorem staySafeDiffProb_le_one (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    staySafeDiffProb f μw π Xs Xr k x ≤ 1 := trajMeasure_real_le_one f μw π x _

theorem antitone_staySafeDiffProb (Xs Xr : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    Antitone (fun k ↦ staySafeDiffProb f μw π Xs Xr k x) :=
  fun _ _ hk ↦ measureReal_mono fun _ hω j hj ↦ hω j (hj.trans hk)

/-- Any infinite-horizon reach-avoid trajectory either reaches `Xr` within `k` steps or stays
inside `Xs \ Xr` through step `k`. -/
theorem trajMeasure_reachAvoidEvent_top_le_add_staySafeDiffProb
    (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    (trajMeasure f μw π x).real (reachAvoidEvent Xr Xsᶜ ⊤) ≤
      reachAvoidValue f μw π Xs Xr k x + staySafeDiffProb f μw π Xs Xr k x := by
  have hsub : reachAvoidEvent Xr Xsᶜ ⊤ ⊆
      reachAvoidEvent Xr Xsᶜ (k : ℕ∞) ∪ {ω | ∀ j ≤ k, ω j ∈ Xs \ Xr} := by
    intro ω ⟨m, _, hωm, havoid⟩
    by_cases hreach : ω ∈ reachAvoidEvent Xr Xsᶜ (k : ℕ∞)
    · exact Or.inl hreach
    · refine Or.inr fun j hj ↦ ?_
      have hjm : j < m := by
        by_contra hge
        exact hreach ⟨m, Nat.cast_le.mpr ((not_lt.mp hge).trans hj), hωm, havoid⟩
      refine ⟨Classical.not_not.mp (havoid j hjm),
        fun hjr ↦ hreach ⟨j, Nat.cast_le.mpr hj, hjr, fun j' hj' ↦ havoid j' (hj'.trans hjm)⟩⟩
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
end DynamicProgrammingDefs

section DynamicProgrammingAPI
variable {n m w : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ)}
  {μw : Measure (Fin w → ℝ)} [IsProbabilityMeasure μw] {π : (Fin n → ℝ) → (Fin m → ℝ)}

theorem reachAvoidValue_mono {Xs Xr : Set (Fin n → ℝ)} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (x : Fin n → ℝ) :
    reachAvoidValue f μw π Xs Xr k₁ x ≤ reachAvoidValue f μw π Xs Xr k₂ x :=
  monotone_reachAvoidValue f μw π Xs Xr x hk

/-- State-space Borel measurability of `reachAvoidValue f μw π Xs Xr k`. -/
theorem measurable_reachAvoidValue (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (k : ℕ) :
    Measurable (reachAvoidValue f μw π Xs Xr k) :=
  measurable_trajMeasure_real hfπ (measurableSet_reachAvoidEvent hXr hXs.compl (k : ℕ∞))

/-- Next-state composition `w ↦ reachAvoidValue f μw π Xs Xr k (f x (π x) w)` is integrable. -/
theorem integrable_reachAvoidValue_step (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (k : ℕ) (x : Fin n → ℝ) :
    Integrable (fun w ↦ reachAvoidValue f μw π Xs Xr k (f x (π x) w)) μw := by
  refine Integrable.of_bound
    (((measurable_reachAvoidValue hfπ hXs hXr k).comp
      (hfπ.comp measurable_prodMk_left)).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (reachAvoidValue_nonneg f μw π Xs Xr k _)]
  exact reachAvoidValue_le_one f μw π Xs Xr k _

theorem le_reachAvoidProb_natCast_iff {Xs Xr X₀ : Set (Fin n → ℝ)}
    (hX₀ : X₀.Nonempty) {H : ℕ} {c : ℝ} :
    c ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) ↔
      ∀ x ∈ X₀, c ≤ reachAvoidValue f μw π Xs Xr H x := le_reachAvoidProb_iff hX₀

/-- Eventual lower bounds on `reachAvoidValue` across `x ∈ X₀` pass to infinite-horizon
`reachAvoidProb`. -/
theorem le_reachAvoidProb_top_of_eventually {Xs Xr X₀ : Set (Fin n → ℝ)}
    (hX₀ : X₀.Nonempty) {c : ℝ}
    (h : ∀ x ∈ X₀, ∀ᶠ k in atTop, c ≤ reachAvoidValue f μw π Xs Xr k x) :
    c ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤ := by
  rw [le_reachAvoidProb_iff hX₀]
  exact fun x hx ↦ ge_of_tendsto (tendsto_reachAvoidValue_atTop f μw π Xs Xr x) (h x hx)

/-- Bellman boundary case on the target set: `V_k(x) = 1` for every `x ∈ Xr`. -/
theorem reachAvoidValue_of_mem_reach (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} (k : ℕ) {x : Fin n → ℝ} (hx : x ∈ Xr) :
    reachAvoidValue f μw π Xs Xr k x = 1 := by
  have : IsProbabilityMeasure (trajMeasure f μw π x) := isProbabilityMeasure_trajMeasure hfπ x
  have hae : reachAvoidEvent Xr Xsᶜ (k : ℕ∞) =ᵐ[trajMeasure f μw π x] Set.univ := by
    filter_upwards [trajMeasure_ae_apply_zero hfπ x] with ω hω0
    simp only [mem_reachAvoidEvent, mem_univ, iff_true]
    exact ⟨0, zero_le, hω0 ▸ hx, fun _ hk' ↦ absurd hk' (Nat.not_lt_zero _)⟩
  rw [reachAvoidValue, measureReal_congr hae, probReal_univ]

/-- Bellman boundary case on the unsafe set: when `Xr ⊆ Xs`, `V_k(x) = 0` for every `x ∈ Xsᶜ`. -/
theorem reachAvoidValue_of_mem_unsafe (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} (hXr : Xr ⊆ Xs) (k : ℕ) {x : Fin n → ℝ} (hx : x ∈ Xsᶜ) :
    reachAvoidValue f μw π Xs Xr k x = 0 := by
  have hae : reachAvoidEvent Xr Xsᶜ (k : ℕ∞) =ᵐ[trajMeasure f μw π x] (∅ : Set _) := by
    filter_upwards [trajMeasure_ae_apply_zero hfπ x] with ω hω0
    simp only [mem_reachAvoidEvent, mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro (_ | m) _ hωm havoid
    · exact hx (hXr (hω0 ▸ hωm))
    · exact havoid 0 (Nat.zero_lt_succ m) (hω0 ▸ hx)
  rw [reachAvoidValue, measureReal_congr hae, measureReal_empty]

theorem reachAvoidValue_zero_of_notMem_reach (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∉ Xr) :
    reachAvoidValue f μw π Xs Xr 0 x = 0 := by
  have hae : reachAvoidEvent Xr Xsᶜ (0 : ℕ∞) =ᵐ[trajMeasure f μw π x] (∅ : Set _) := by
    filter_upwards [trajMeasure_ae_apply_zero hfπ x] with ω hω0
    simp only [mem_reachAvoidEvent, nonpos_iff_eq_zero, Nat.cast_eq_zero,
      mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro m rfl hω0r _; exact hx (hω0 ▸ hω0r)
  rw [reachAvoidValue, Nat.cast_zero, measureReal_congr hae, measureReal_empty]

/-- Bellman zero-step boundary case on `Xs \ Xr`: `V_0(x) = 0` for every `x ∈ Xs \ Xr`. -/
theorem reachAvoidValue_zero_of_mem_safe_diff (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ Xs \ Xr) :
    reachAvoidValue f μw π Xs Xr 0 x = 0 := reachAvoidValue_zero_of_notMem_reach hfπ hx.2

/-- Bellman dynamic programming step recursion on `Xs \ Xr`: for `x ∈ Xs \ Xr`,
`V_{k+1}(x) = nextStateExpectation f μw π (V_k) x`. -/
theorem reachAvoidValue_succ_of_mem_safe_diff (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (k : ℕ) {x : Fin n → ℝ} (hx : x ∈ Xs \ Xr) :
    reachAvoidValue f μw π Xs Xr (k + 1) x =
      nextStateExpectation f μw π (reachAvoidValue f μw π Xs Xr k) x := by
  have hae : reachAvoidEvent Xr Xsᶜ ((k + 1 : ℕ) : ℕ∞) =ᵐ[trajMeasure f μw π x]
      (fun ω j ↦ ω (j + 1)) ⁻¹' reachAvoidEvent Xr Xsᶜ (k : ℕ∞) := by
    filter_upwards [trajMeasure_ae_apply_zero hfπ x] with ω hω0
    simp only [mem_preimage, mem_reachAvoidEvent]; refine ⟨?_, ?_⟩
    · rintro ⟨_ | j, hj, hωj, havoid⟩
      · exact False.elim (hx.2 (hω0 ▸ hωj))
      · exact ⟨j, Nat.cast_le.mpr (Nat.le_of_succ_le_succ (Nat.cast_le.mp hj)), hωj,
          fun t ht ↦ havoid (t + 1) (Nat.succ_lt_succ ht)⟩
    · rintro ⟨j, hj, hωj, havoid⟩
      refine ⟨j + 1, Nat.cast_le.mpr (Nat.succ_le_succ (Nat.cast_le.mp hj)), hωj, ?_⟩
      rintro (_ | t) ht
      · exact fun hc ↦ hc (hω0 ▸ hx.1)
      · exact havoid t (Nat.lt_of_succ_lt_succ ht)
  rw [reachAvoidValue, measureReal_congr hae,
    trajMeasure_real_preimage_shift hfπ x (measurableSet_reachAvoidEvent hXr hXs.compl (k : ℕ∞))]
  rfl

private theorem measurableSet_staySafeDiffEvent {Xs Xr : Set (Fin n → ℝ)}
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (k : ℕ) :
    MeasurableSet {ω : ℕ → (Fin n → ℝ) | ∀ j ≤ k, ω j ∈ Xs \ Xr} := by
  have heq : {ω : ℕ → (Fin n → ℝ) | ∀ j ≤ k, ω j ∈ Xs \ Xr} =
      ⋂ j : Fin (k + 1), {ω | ω j.1 ∈ Xs \ Xr} := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h j ↦ h j.1 (Nat.lt_succ_iff.mp j.2),
      fun h j hj ↦ h ⟨j, Nat.lt_succ_iff.mpr hj⟩⟩
  rw [heq]; exact MeasurableSet.iInter fun j ↦ (hXs.diff hXr).preimage (measurable_pi_apply j.1)

/-- State-space Borel measurability of `staySafeDiffProb f μw π Xs Xr k`. -/
theorem measurable_staySafeDiffProb (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (k : ℕ) :
    Measurable (staySafeDiffProb f μw π Xs Xr k) :=
  measurable_trajMeasure_real hfπ (measurableSet_staySafeDiffEvent hXs hXr k)

/-- Next-state composition `w ↦ staySafeDiffProb f μw π Xs Xr k (f x (π x) w)` is integrable. -/
theorem integrable_staySafeDiffProb_step (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (k : ℕ) (x : Fin n → ℝ) :
    Integrable (fun w ↦ staySafeDiffProb f μw π Xs Xr k (f x (π x) w)) μw := by
  refine Integrable.of_bound
    (((measurable_staySafeDiffProb hfπ hXs hXr k).comp
      (hfπ.comp measurable_prodMk_left)).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (staySafeDiffProb_nonneg f μw π Xs Xr k _)]
  exact staySafeDiffProb_le_one f μw π Xs Xr k _

/-- Outside `Xs \ Xr`, the survival probability `staySafeDiffProb` is `0` at every horizon `k`. -/
theorem staySafeDiffProb_of_notMem_safe_diff (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} (k : ℕ) {x : Fin n → ℝ} (hx : x ∉ Xs \ Xr) :
    staySafeDiffProb f μw π Xs Xr k x = 0 := by
  have hae : {ω : ℕ → (Fin n → ℝ) | ∀ j ≤ k, ω j ∈ Xs \ Xr} =ᵐ[trajMeasure f μw π x]
      (∅ : Set _) := by
    filter_upwards [trajMeasure_ae_apply_zero hfπ x] with ω hω0
    simp only [mem_empty_iff_false, iff_false]
    exact fun h ↦ hx (hω0 ▸ h 0 (Nat.zero_le k))
  rw [staySafeDiffProb, measureReal_congr hae, measureReal_empty]

/-- Inside `Xs \ Xr`, the step-zero survival probability `staySafeDiffProb` is `1`. -/
theorem staySafeDiffProb_zero_of_mem_safe_diff (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ Xs \ Xr) :
    staySafeDiffProb f μw π Xs Xr 0 x = 1 := by
  have : IsProbabilityMeasure (trajMeasure f μw π x) := isProbabilityMeasure_trajMeasure hfπ x
  have hae : {ω : ℕ → (Fin n → ℝ) | ∀ j ≤ 0, ω j ∈ Xs \ Xr} =ᵐ[trajMeasure f μw π x]
      Set.univ := by
    filter_upwards [trajMeasure_ae_apply_zero hfπ x] with ω hω0
    simp only [nonpos_iff_eq_zero, forall_eq, mem_univ, iff_true]
    exact hω0.symm ▸ hx
  rw [staySafeDiffProb, measureReal_congr hae, probReal_univ]

/-- Dynamic programming step recursion for `staySafeDiffProb` on `Xs \ Xr`. -/
theorem staySafeDiffProb_succ_of_mem_safe_diff (hfπ : Measurable (closedLoopStep f π))
    {Xs Xr : Set (Fin n → ℝ)} (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (k : ℕ) {x : Fin n → ℝ} (hx : x ∈ Xs \ Xr) :
    staySafeDiffProb f μw π Xs Xr (k + 1) x =
      nextStateExpectation f μw π (staySafeDiffProb f μw π Xs Xr k) x := by
  have hae : {ω : ℕ → (Fin n → ℝ) | ∀ j ≤ k + 1, ω j ∈ Xs \ Xr} =ᵐ[trajMeasure f μw π x]
      (fun ω j ↦ ω (j + 1)) ⁻¹' {ω | ∀ j ≤ k, ω j ∈ Xs \ Xr} := by
    filter_upwards [trajMeasure_ae_apply_zero hfπ x] with ω hω0
    simp only [mem_preimage, mem_ofPred_eq]
    refine ⟨fun h j hj ↦ h (j + 1) (Nat.succ_le_succ hj), fun h j hj ↦ ?_⟩
    cases j with
    | zero => exact hω0.symm ▸ hx
    | succ t => exact h t (Nat.le_of_succ_le_succ hj)
  rw [staySafeDiffProb, measureReal_congr hae,
    trajMeasure_real_preimage_shift hfπ x (measurableSet_staySafeDiffEvent hXs hXr k)]; rfl
end DynamicProgrammingAPI

/-! ### Time-varying feedback controllers and nonhomogeneous trajectory laws -/

section TimeVaryingPolicies
variable {n m w : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ))
  (μw : Measure (Fin w → ℝ))

private noncomputable def stepHistoryKernel
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (t : ℕ) :
    Kernel (Π _ : Finset.Iic t, Fin n → ℝ) (Fin n → ℝ) :=
  (transitionKernel f μw (π t)).comap
    (fun h : Π _ : Finset.Iic t, Fin n → ℝ ↦ h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

private lemma isMarkovKernel_stepHistoryKernel [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    (t : ℕ) : IsMarkovKernel (stepHistoryKernel f μw π t) := by
  have : IsMarkovKernel (transitionKernel f μw (π t)) := isMarkovKernel_transitionKernel (hπ t)
  exact Kernel.IsMarkovKernel.comap _ _

/-- Path-space trajectory probability measure induced by a time-varying state-feedback policy
`π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)` via `ProbabilityTheory.Kernel.trajMeasure`. -/
@[nolint defsWithUnderscore]
noncomputable def timeVaryingTrajMeasure [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) : Measure (ℕ → (Fin n → ℝ)) := by
  classical
  exact if hπ : ∀ t, Measurable (closedLoopStep f (π t)) then
    have : ∀ t, IsMarkovKernel (stepHistoryKernel f μw π t) :=
      isMarkovKernel_stepHistoryKernel f μw π hπ
    ProbabilityTheory.Kernel.trajMeasure (Measure.dirac x₀) (stepHistoryKernel f μw π)
  else 0

instance instIsFiniteMeasureTimeVaryingTrajMeasure [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) :
    IsFiniteMeasure (timeVaryingTrajMeasure f μw π x₀) := by
  classical
  rw [timeVaryingTrajMeasure]; split_ifs with hπ
  · have : ∀ t, IsMarkovKernel (stepHistoryKernel f μw π t) :=
      isMarkovKernel_stepHistoryKernel f μw π hπ
    infer_instance
  · infer_instance

theorem timeVaryingTrajMeasure_real_le_one [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) (E : Set (ℕ → (Fin n → ℝ))) :
    (timeVaryingTrajMeasure f μw π x₀).real E ≤ 1 := by
  classical
  rw [timeVaryingTrajMeasure]; split_ifs with hπ
  · have : ∀ t, IsMarkovKernel (stepHistoryKernel f μw π t) :=
      isMarkovKernel_stepHistoryKernel f μw π hπ
    exact (measureReal_mono (Set.subset_univ E)).trans probReal_univ.le
  · simp

/-- Worst-case probabilistic reach-avoid satisfaction probability under a time-varying feedback
controller `π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def timeVaryingReachAvoidProb [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (Xr Xu X₀ : Set (Fin n → ℝ)) (H : ℕ∞) : ℝ :=
  sInf ((fun x₀ ↦ (timeVaryingTrajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H)) '' X₀)

theorem timeVaryingReachAvoidProb_def [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) :
    timeVaryingReachAvoidProb f μw π = fun Xr Xu X₀ H ↦
      sInf ((fun x₀ ↦
        (timeVaryingTrajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H)) '' X₀) := by
  rfl

theorem timeVaryingReachAvoidProb_apply [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (Xr Xu X₀ : Set (Fin n → ℝ)) (H : ℕ∞) :
    timeVaryingReachAvoidProb f μw π Xr Xu X₀ H =
      sInf ((fun x₀ ↦
        (timeVaryingTrajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H)) '' X₀) := by
  rfl

private theorem bddBelow_timeVaryingReachAvoidProb_image [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (Xr Xu X₀ : Set (Fin n → ℝ)) (H : ℕ∞) :
    BddBelow
      ((fun x₀ ↦ (timeVaryingTrajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H)) '' X₀) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact measureReal_nonneg⟩

theorem le_timeVaryingReachAvoidProb_iff [IsProbabilityMeasure μw]
    {π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {Xr Xu X₀ : Set (Fin n → ℝ)} (hX₀ : X₀.Nonempty)
    {H : ℕ∞} {c : ℝ} : c ≤ timeVaryingReachAvoidProb f μw π Xr Xu X₀ H ↔
      ∀ x₀ ∈ X₀, c ≤ (timeVaryingTrajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H) := by
  rw [timeVaryingReachAvoidProb,
    le_csInf_iff (bddBelow_timeVaryingReachAvoidProb_image f μw π Xr Xu X₀ H) (hX₀.image _)]
  simp

/-- Probabilistic reach-avoid verification specification for a time-varying feedback controller
`π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)` at threshold `δ`. -/
@[nolint defsWithUnderscore]
def VerifiesTimeVaryingReachAvoid [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (Xs X₀ Xr : Set (Fin n → ℝ)) (H : ℕ∞) (δ : ℝ) : Prop :=
  δ ≤ timeVaryingReachAvoidProb f μw π Xr Xsᶜ X₀ H

theorem verifiesTimeVaryingReachAvoid_def [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) :
    VerifiesTimeVaryingReachAvoid f μw π = fun Xs X₀ Xr H δ ↦
      δ ≤ timeVaryingReachAvoidProb f μw π Xr Xsᶜ X₀ H := by rfl

/-- Time-varying reach-avoid controller synthesis specification
(Eq. (1), `TAC/sections/2_problem.tex:12`, Remark 5) for a sequence of feedback controllers
`π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)`. -/
@[nolint defsWithUnderscore]
def SynthesizesTimeVaryingReachAvoidController [IsProbabilityMeasure μw]
    (U : Set (Fin m → ℝ)) (Xs X₀ Xr : Set (Fin n → ℝ))
    (H : ℕ∞) (δ : ℝ) (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  (∀ t, Measurable (π t)) ∧ (∀ t x, π t x ∈ U) ∧
    δ ≤ timeVaryingReachAvoidProb f μw π Xr Xsᶜ X₀ H

theorem synthesizesTimeVaryingReachAvoidController_def [IsProbabilityMeasure μw] :
    SynthesizesTimeVaryingReachAvoidController f μw = fun U Xs X₀ Xr H δ π ↦
      (∀ t, Measurable (π t)) ∧ (∀ t x, π t x ∈ U) ∧
        δ ≤ timeVaryingReachAvoidProb f μw π Xr Xsᶜ X₀ H := by rfl

/-- Finite-horizon dynamic programming value function `V_k(x; π)` under a time-varying policy. -/
@[nolint defsWithUnderscore]
noncomputable def timeVaryingReachAvoidValue [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (Xs Xr : Set (Fin n → ℝ)) (k : ℕ)
    (x : Fin n → ℝ) : ℝ :=
  (timeVaryingTrajMeasure f μw π x).real (reachAvoidEvent Xr Xsᶜ (k : ℕ∞))

theorem timeVaryingReachAvoidValue_def [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (Xs Xr : Set (Fin n → ℝ)) :
    timeVaryingReachAvoidValue f μw π Xs Xr = fun (k : ℕ) x ↦
      (timeVaryingTrajMeasure f μw π x).real (reachAvoidEvent Xr Xsᶜ (k : ℕ∞)) := by rfl

theorem timeVaryingReachAvoidValue_apply [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    timeVaryingReachAvoidValue f μw π Xs Xr k x =
      (timeVaryingTrajMeasure f μw π x).real (reachAvoidEvent Xr Xsᶜ (k : ℕ∞)) := by rfl

theorem timeVaryingReachAvoidValue_nonneg [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    0 ≤ timeVaryingReachAvoidValue f μw π Xs Xr k x := measureReal_nonneg

theorem timeVaryingReachAvoidValue_le_one [IsProbabilityMeasure μw]
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (Xs Xr : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    timeVaryingReachAvoidValue f μw π Xs Xr k x ≤ 1 :=
  timeVaryingTrajMeasure_real_le_one f μw π x _

end TimeVaryingPolicies

section TimeVaryingPoliciesAPI
variable {n m w : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ)}
  {μw : Measure (Fin w → ℝ)} [IsProbabilityMeasure μw] {π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)}

@[simp, grind =] theorem verifiesTimeVaryingReachAvoid_iff
    {Xs X₀ Xr : Set (Fin n → ℝ)} {H : ℕ∞} {δ : ℝ} :
    VerifiesTimeVaryingReachAvoid f μw π Xs X₀ Xr H δ ↔
      δ ≤ timeVaryingReachAvoidProb f μw π Xr Xsᶜ X₀ H := by rfl

@[simp, grind =] theorem synthesizesTimeVaryingReachAvoidController_iff
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)} {H : ℕ∞} {δ : ℝ} :
    SynthesizesTimeVaryingReachAvoidController f μw U Xs X₀ Xr H δ π ↔
      (∀ t, Measurable (π t)) ∧ (∀ t x, π t x ∈ U) ∧
        δ ≤ timeVaryingReachAvoidProb f μw π Xr Xsᶜ X₀ H := by rfl

theorem isProbabilityMeasure_timeVaryingTrajMeasure
    (hπ : ∀ t, Measurable (closedLoopStep f (π t))) (x₀ : Fin n → ℝ) :
    IsProbabilityMeasure (timeVaryingTrajMeasure f μw π x₀) := by
  classical
  have : ∀ t, IsMarkovKernel (stepHistoryKernel f μw π t) :=
    isMarkovKernel_stepHistoryKernel f μw π hπ
  rw [timeVaryingTrajMeasure, dite_eq_left hπ]; infer_instance

private lemma timeVaryingTrajMeasure_eq_trajMeasure
    (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    [∀ t, IsMarkovKernel (stepHistoryKernel f μw π t)] (x₀ : Fin n → ℝ) :
    timeVaryingTrajMeasure f μw π x₀ =
      ProbabilityTheory.Kernel.trajMeasure (Measure.dirac x₀) (stepHistoryKernel f μw π) := by
  classical rw [timeVaryingTrajMeasure, dite_eq_left hπ]

theorem timeVaryingTrajMeasure_ae_apply_zero
    (hπ : ∀ t, Measurable (closedLoopStep f (π t))) (x₀ : Fin n → ℝ) :
    ∀ᵐ ω ∂(timeVaryingTrajMeasure f μw π x₀), ω 0 = x₀ := by
  have : ∀ t, IsMarkovKernel (stepHistoryKernel f μw π t) :=
    isMarkovKernel_stepHistoryKernel f μw π hπ
  have h0 : (timeVaryingTrajMeasure f μw π x₀).map (fun ω : ℕ → (Fin n → ℝ) ↦ ω 0) =
      Measure.dirac x₀ := by
    rw [timeVaryingTrajMeasure_eq_trajMeasure hπ x₀, ProbabilityTheory.Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_pi_apply 0)]
    have hcomp : ((fun u : Π _ : Finset.Iic 0, Fin n → ℝ ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin n → ℝ)).symm) = id := by
      ext x; simp
    have hres : (ProbabilityTheory.Kernel.traj (stepHistoryKernel f μw π) 0).map
        (fun ω : ℕ → (Fin n → ℝ) ↦ ω 0) =
        Kernel.deterministic
          (fun u : Π _ : Finset.Iic 0, Fin n → ℝ ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
          (measurable_pi_apply _) := by
      ext u s hs
      rw [Kernel.map_apply _ (measurable_pi_apply 0), Kernel.deterministic_apply' _ _ hs]
      have hmap : Measure.map (fun ω : ℕ → (Fin n → ℝ) ↦ ω 0)
          ((ProbabilityTheory.Kernel.traj (stepHistoryKernel f μw π) 0) u) =
          Measure.map
            (fun v : Π _ : Finset.Iic 0, Fin n → ℝ ↦ v ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
            (((ProbabilityTheory.Kernel.traj (stepHistoryKernel f μw π) 0) u).map
              (Preorder.frestrictLe (π := fun _ : ℕ ↦ Fin n → ℝ) 0)) := by
        rw [Measure.map_map (measurable_pi_apply _)
          (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ Fin n → ℝ) 0)]; rfl
      rw [hmap, ProbabilityTheory.Kernel.traj_map_frestrictLe_apply,
        ProbabilityTheory.Kernel.partialTraj_self, Kernel.id_apply,
        Measure.map_dirac' (measurable_pi_apply _), Measure.dirac_apply' _ hs]; rfl
    rw [hres, Measure.deterministic_comp_eq_map, Measure.map_map (measurable_pi_apply _)
      (MeasurableEquiv.piUnique _).symm.measurable, hcomp, Measure.map_id]
  have hae : ∀ᵐ y ∂(Measure.dirac x₀), y = x₀ :=
    (ae_dirac_iff (measurableSet_singleton x₀)).mpr rfl
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable (h0.symm ▸ hae)

theorem measurable_timeVaryingTrajMeasure
    (hπ : ∀ t, Measurable (closedLoopStep f (π t))) :
    Measurable (timeVaryingTrajMeasure f μw π) := by
  have : ∀ t, IsMarkovKernel (stepHistoryKernel f μw π t) :=
    isMarkovKernel_stepHistoryKernel f μw π hπ
  have heq : timeVaryingTrajMeasure f μw π = fun x₀ ↦
      (ProbabilityTheory.Kernel.traj (stepHistoryKernel f μw π) 0)
        ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin n → ℝ)).symm x₀) := by
    funext x₀
    rw [timeVaryingTrajMeasure_eq_trajMeasure hπ x₀, ProbabilityTheory.Kernel.trajMeasure,
      Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable,
      Measure.dirac_bind (Kernel.measurable _)]
  rw [heq]
  exact (Kernel.measurable _).comp (MeasurableEquiv.piUnique _).symm.measurable

private theorem measurable_timeVaryingTrajMeasure_real
    (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    {E : Set (ℕ → (Fin n → ℝ))} (hE : MeasurableSet E) :
    Measurable fun x ↦ (timeVaryingTrajMeasure f μw π x).real E :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe hE).comp
    (measurable_timeVaryingTrajMeasure hπ))

private lemma timeVaryingTrajMeasure_map_shift_frestrictLe
    (hπ : ∀ t, Measurable (closedLoopStep f (π t))) (x₀ : Fin n → ℝ) (b : ℕ) :
    ((timeVaryingTrajMeasure f μw π x₀).map (fun ω k ↦ ω (k + 1))).map
        (Preorder.frestrictLe b) =
      (((timeVaryingTrajMeasure f μw (fun t ↦ π (t + 1))) ∘ₘ
        transitionKernel f μw (π 0) x₀)).map (Preorder.frestrictLe b) := by
  have hM₁ : ∀ t, IsMarkovKernel (stepHistoryKernel f μw π t) :=
    isMarkovKernel_stepHistoryKernel f μw π hπ
  have hM₂ : ∀ t, IsMarkovKernel (stepHistoryKernel f μw (fun s ↦ π (s + 1)) t) :=
    isMarkovKernel_stepHistoryKernel f μw (fun s ↦ π (s + 1)) (fun s ↦ hπ (s + 1))
  have hshift : Measurable (fun ω : ℕ → (Fin n → ℝ) ↦ fun k ↦ ω (k + 1)) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
  have hcomp_eq : ∀ k : ℕ, (((timeVaryingTrajMeasure f μw (fun t ↦ π (t + 1))) ∘ₘ
      transitionKernel f μw (π 0) x₀)).map (Preorder.frestrictLe k) =
      ((ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Fin n → ℝ)
        (stepHistoryKernel f μw (fun s ↦ π (s + 1))) 0 k) ∘ₘ
        ((transitionKernel f μw (π 0) x₀).map
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin n → ℝ)).symm)) := by
    intro k
    have hfun : (fun y ↦ (timeVaryingTrajMeasure f μw (fun t ↦ π (t + 1)) y).map
        (Preorder.frestrictLe k)) = fun y ↦
        ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Fin n → ℝ)
          (stepHistoryKernel f μw (fun s ↦ π (s + 1))) 0 k
          ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin n → ℝ)).symm y) := by
      funext y
      rw [timeVaryingTrajMeasure_eq_trajMeasure (f := f) (μw := μw) (fun s ↦ hπ (s + 1)) y,
        ProbabilityTheory.Kernel.trajMeasure,
        Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable,
        Measure.dirac_bind (Kernel.measurable _),
        ProbabilityTheory.Kernel.traj_map_frestrictLe_apply]
    change ((transitionKernel f μw (π 0) x₀).bind
        (timeVaryingTrajMeasure f μw (fun t ↦ π (t + 1)))).map (Preorder.frestrictLe k) =
      ((transitionKernel f μw (π 0) x₀).map
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin n → ℝ)).symm).bind
        (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Fin n → ℝ)
          (stepHistoryKernel f μw (fun s ↦ π (s + 1))) 0 k)
    rw [Measure.map_bind
      (measurable_timeVaryingTrajMeasure (f := f) (μw := μw)
        (fun s ↦ hπ (s + 1))).aemeasurable
      (Preorder.measurable_frestrictLe k).aemeasurable,
      Measure.bind_map (MeasurableEquiv.piUnique _).symm.measurable.aemeasurable
        (Kernel.measurable _).aemeasurable, hfun]
  rw [hcomp_eq b]
  induction b with
  | zero =>
    rw [Measure.map_map (Preorder.measurable_frestrictLe 0) hshift]
    have hlhs_comp : (Preorder.frestrictLe 0 ∘ fun ω : ℕ → (Fin n → ℝ) ↦ fun k ↦ ω (k + 1)) =
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin n → ℝ)).symm ∘
          (fun ω : ℕ → (Fin n → ℝ) ↦ ω 1) := by
      ext ω i; obtain ⟨j, hj⟩ := i
      have hj0 : j = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hj); subst hj0; rfl
    rw [hlhs_comp, ← Measure.map_map (MeasurableEquiv.piUnique _).symm.measurable
      (measurable_pi_apply 1), timeVaryingTrajMeasure_eq_trajMeasure hπ x₀,
      ProbabilityTheory.Kernel.trajMeasure,
      Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable,
      Measure.dirac_bind (Kernel.measurable _), ← Kernel.map_apply _ (measurable_pi_apply 1),
      ProbabilityTheory.Kernel.map_traj_succ_self, ProbabilityTheory.Kernel.partialTraj_self,
      Measure.id_comp]
    rfl
  | succ b ih =>
    let emb : (Π _ : Finset.Iic (b + 1), Fin n → ℝ) → (Π _ : Finset.Iic b, Fin n → ℝ) :=
      fun h i ↦ h ⟨i.1 + 1, Finset.mem_Iic.mpr (Nat.add_le_add_right (Finset.mem_Iic.mp i.2) 1)⟩
    have hemb_meas : Measurable emb := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    let equivB := MeasurableEquiv.IicProdIoc (X := fun _ : ℕ ↦ Fin n → ℝ) (Nat.le_succ b)
    let singB := MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Fin n → ℝ) b
    have hcomp_shift : (Preorder.frestrictLe (b + 1) ∘
        fun ω : ℕ → (Fin n → ℝ) ↦ fun k ↦ ω (k + 1)) =
        (equivB ∘ Prod.map emb singB) ∘
          (fun h : Π _ : Finset.Iic (b + 2), Fin n → ℝ ↦
            (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Fin n → ℝ) (Nat.le_succ (b + 1)) h,
              h ⟨b + 2, Finset.mem_Iic.mpr le_rfl⟩)) ∘
          Preorder.frestrictLe (b + 2) := by
      ext ω i; obtain ⟨j, hj⟩ := i; simp only [Function.comp_apply, Preorder.frestrictLe_apply]
      rcases Nat.eq_or_lt_of_le (Finset.mem_Iic.mp hj) with rfl | hlt
      · have hnot : ¬ (b + 1 ≤ b) := Nat.not_succ_le_self b
        simp [equivB, singB, MeasurableEquiv.IicProdIoc, hnot, MeasurableEquiv.piSingleton]
      · have hle : j ≤ b := Nat.lt_succ_iff.mp hlt
        simp [equivB, singB, MeasurableEquiv.IicProdIoc, hle, emb, Preorder.frestrictLe₂]
    have hm1 : Measurable (equivB ∘ Prod.map emb singB) :=
      equivB.measurable.comp (hemb_meas.prodMap singB.measurable)
    have hm2 : Measurable (fun h : Π _ : Finset.Iic (b + 2), Fin n → ℝ ↦
        (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Fin n → ℝ) (Nat.le_succ (b + 1)) h,
          h ⟨b + 2, Finset.mem_Iic.mpr le_rfl⟩)) :=
      (Preorder.measurable_frestrictLe₂
        (X := fun _ : ℕ ↦ Fin n → ℝ) (Nat.le_succ (b + 1))).prodMk (measurable_pi_apply _)
    rw [Measure.map_map (Preorder.measurable_frestrictLe (b + 1)) hshift, hcomp_shift,
      ← Measure.map_map hm1 (hm2.comp (Preorder.measurable_frestrictLe (b + 2))),
      ← Measure.map_map hm2 (Preorder.measurable_frestrictLe (b + 2))]
    have hstep_lhs : ((timeVaryingTrajMeasure f μw π x₀).map (Preorder.frestrictLe (b + 2))).map
        (fun h : Π _ : Finset.Iic (b + 2), Fin n → ℝ ↦
          (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Fin n → ℝ) (Nat.le_succ (b + 1)) h,
            h ⟨b + 2, Finset.mem_Iic.mpr le_rfl⟩)) =
        ((timeVaryingTrajMeasure f μw π x₀).map (Preorder.frestrictLe (b + 1))) ⊗ₘ
          stepHistoryKernel f μw π (b + 1) := by
      have hpair : (fun h : Π _ : Finset.Iic (b + 2), Fin n → ℝ ↦
          (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Fin n → ℝ) (Nat.le_succ (b + 1)) h,
            h ⟨b + 2, Finset.mem_Iic.mpr le_rfl⟩)) ∘ Preorder.frestrictLe (b + 2) =
          fun ω : ℕ → (Fin n → ℝ) ↦ (Preorder.frestrictLe (b + 1) ω, ω (b + 2)) := rfl
      rw [Measure.map_map hm2 (Preorder.measurable_frestrictLe (b + 2)), hpair,
        timeVaryingTrajMeasure_eq_trajMeasure hπ x₀,
        ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    have heqB : (IicProdIoc (X := fun _ : ℕ ↦ Fin n → ℝ) b (b + 1)) = equivB := rfl
    rw [hstep_lhs, ProbabilityTheory.Kernel.partialTraj_succ_of_le (Nat.zero_le b),
      heqB, ← Measure.map_map equivB.measurable (hemb_meas.prodMap singB.measurable),
      ← Measure.map_comp _ _ equivB.measurable, ← Measure.comp_assoc]
    have : IsMarkovKernel (transitionKernel f μw (π 0)) := isMarkovKernel_transitionKernel (hπ 0)
    refine congrArg (Measure.map ⇑equivB) ?_
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply (hemb_meas.prodMap singB.measurable) (hA.prod hB)]
    change ((Measure.map (Preorder.frestrictLe (b + 1)) (timeVaryingTrajMeasure f μw π x₀)) ⊗ₘ
      stepHistoryKernel f μw π (b + 1)) ((emb ⁻¹' A) ×ˢ (singB ⁻¹' B)) = _
    have hcomp_emb : emb ∘ Preorder.frestrictLe (b + 1) =
        Preorder.frestrictLe b ∘ (fun ω : ℕ → (Fin n → ℝ) ↦ fun k ↦ ω (k + 1)) := rfl
    have hmap_emb : (Measure.map (Preorder.frestrictLe (b + 1))
        (timeVaryingTrajMeasure f μw π x₀)).map emb =
        ⇑(ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Fin n → ℝ)
          (stepHistoryKernel f μw fun s ↦ π (s + 1)) 0 b) ∘ₘ
          Measure.map (⇑(MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ Fin n → ℝ).symm)
            ((transitionKernel f μw (π 0)) x₀) := by
      rw [Measure.map_map hemb_meas (Preorder.measurable_frestrictLe (b + 1)), hcomp_emb,
        ← Measure.map_map (Preorder.measurable_frestrictLe b) hshift, ih]
    rw [Measure.compProd_apply_prod (hemb_meas hA) (singB.measurable hB),
      ← Measure.compProd_eq_comp_prod,
      Measure.compProd_apply_prod hA hB,
      ← hmap_emb,
      setLIntegral_map hA (Kernel.measurable_coe _ hB) hemb_meas]
    refine setLIntegral_congr_fun (hemb_meas hA) fun u _ ↦ ?_
    simp only [singB, Kernel.map_apply _ singB.measurable,
      stepHistoryKernel, Kernel.comap_apply, emb]
    exact (Measure.map_apply singB.measurable hB).symm

private lemma isProbabilityMeasure_bind_timeVaryingTrajMeasure
    (hπ : ∀ t, Measurable (closedLoopStep f (π t))) (x₀ : Fin n → ℝ) :
    IsProbabilityMeasure ((timeVaryingTrajMeasure f μw (fun t ↦ π (t + 1))) ∘ₘ
      transitionKernel f μw (π 0) x₀) := by
  have : IsMarkovKernel (transitionKernel f μw (π 0)) := isMarkovKernel_transitionKernel (hπ 0)
  have hprob : ∀ x', IsProbabilityMeasure (timeVaryingTrajMeasure f μw (fun t ↦ π (t + 1)) x') :=
    fun x' ↦ isProbabilityMeasure_timeVaryingTrajMeasure (f := f) (μw := μw)
      (fun s ↦ hπ (s + 1)) x'
  have hmeas := measurable_timeVaryingTrajMeasure (f := f) (μw := μw) (fun s ↦ hπ (s + 1))
  refine ⟨?_⟩
  rw [Measure.bind_apply (m := transitionKernel f μw (π 0) x₀) MeasurableSet.univ
    (hmeas.aemeasurable (μ := transitionKernel f μw (π 0) x₀))]
  simp_rw [measure_univ]
  simp

theorem timeVaryingTrajMeasure_map_shift
    (hπ : ∀ t, Measurable (closedLoopStep f (π t))) (x₀ : Fin n → ℝ) :
    (timeVaryingTrajMeasure f μw π x₀).map (fun ω k ↦ ω (k + 1)) =
      (timeVaryingTrajMeasure f μw (fun t ↦ π (t + 1))) ∘ₘ
        transitionKernel f μw (π 0) x₀ := by
  have hprob_rhs := isProbabilityMeasure_bind_timeVaryingTrajMeasure (f := f) (μw := μw) hπ x₀
  let ν : Measure (ℕ → Fin n → ℝ) :=
    (timeVaryingTrajMeasure f μw (fun t ↦ π (t + 1))) ∘ₘ transitionKernel f μw (π 0) x₀
  have : IsProbabilityMeasure ν := hprob_rhs
  have : ∀ b, IsFiniteMeasure (Measure.map (Preorder.frestrictLe b) ν) := fun _ ↦ inferInstance
  have : ∀ i : Finset ℕ, IsFiniteMeasure
      (MeasureTheory.inducedFamily (X := fun _ : ℕ ↦ Fin n → ℝ)
        (fun b ↦ Measure.map (Preorder.frestrictLe b) ν) i) :=
    fun i ↦ ⟨by
      dsimp [MeasureTheory.inducedFamily]
      exact measure_lt_top _ _⟩
  have hproj : MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ Fin n → ℝ)
      (MeasureTheory.inducedFamily (X := fun _ : ℕ ↦ Fin n → ℝ)
        (fun b ↦ Measure.map (Preorder.frestrictLe b) ν)) :=
    MeasureTheory.isProjectiveMeasureFamily_inducedFamily
      (X := fun _ : ℕ ↦ Fin n → ℝ) (μ := fun b ↦ Measure.map (Preorder.frestrictLe b) ν)
      fun a b hab ↦ by
        rw [Measure.map_map (Preorder.measurable_frestrictLe₂ hab)
          (Preorder.measurable_frestrictLe b)]; rfl
  exact ((MeasureTheory.isProjectiveLimit_nat_iff (X := fun _ : ℕ ↦ Fin n → ℝ) hproj _).mpr
    fun b ↦ by
      rw [MeasureTheory.inducedFamily_Iic]
      exact timeVaryingTrajMeasure_map_shift_frestrictLe hπ x₀ b).unique
    ((MeasureTheory.isProjectiveLimit_nat_iff (X := fun _ : ℕ ↦ Fin n → ℝ) hproj _).mpr
      fun b ↦ (MeasureTheory.inducedFamily_Iic (X := fun _ : ℕ ↦ Fin n → ℝ)
        (fun k ↦ Measure.map (Preorder.frestrictLe k) ν) b).symm)

theorem timeVaryingTrajMeasure_real_preimage_shift
    (hπ : ∀ t, Measurable (closedLoopStep f (π t))) (x₀ : Fin n → ℝ)
    {E : Set (ℕ → (Fin n → ℝ))} (hE : MeasurableSet E) :
    (timeVaryingTrajMeasure f μw π x₀).real ((fun ω k ↦ ω (k + 1)) ⁻¹' E) =
      nextStateExpectation f μw (π 0)
        (fun x' ↦ (timeVaryingTrajMeasure f μw (fun t ↦ π (t + 1)) x').real E) x₀ := by
  have : IsMarkovKernel (transitionKernel f μw (π 0)) := isMarkovKernel_transitionKernel (hπ 0)
  have : ∀ x', IsProbabilityMeasure (timeVaryingTrajMeasure f μw (fun t ↦ π (t + 1)) x') :=
    fun x' ↦ isProbabilityMeasure_timeVaryingTrajMeasure (f := f) (μw := μw)
      (fun s ↦ hπ (s + 1)) x'
  have hshift : Measurable (fun ω : ℕ → (Fin n → ℝ) ↦ fun k ↦ ω (k + 1)) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
  have hmeas_law := measurable_timeVaryingTrajMeasure (f := f) (μw := μw) (fun t ↦ hπ (t + 1))
  rw [← map_measureReal_apply hshift hE, timeVaryingTrajMeasure_map_shift hπ x₀,
    Measure.bind_apply_real
      (hmeas_law.aemeasurable (μ := transitionKernel f μw (π 0) x₀)) hE
      (Filter.Eventually.of_forall fun _ ↦ measure_ne_top _ _)]
  exact integral_transitionKernel_of_measurable (hπ 0)
    (measurable_timeVaryingTrajMeasure_real (fun t ↦ hπ (t + 1)) hE) x₀

theorem timeVaryingReachAvoidValue_of_mem_reach
    (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    {Xs Xr : Set (Fin n → ℝ)} (k : ℕ) {x : Fin n → ℝ} (hx : x ∈ Xr) :
    timeVaryingReachAvoidValue f μw π Xs Xr k x = 1 := by
  have : IsProbabilityMeasure (timeVaryingTrajMeasure f μw π x) :=
    isProbabilityMeasure_timeVaryingTrajMeasure hπ x
  have hae : reachAvoidEvent Xr Xsᶜ (k : ℕ∞) =ᵐ[timeVaryingTrajMeasure f μw π x] Set.univ := by
    filter_upwards [timeVaryingTrajMeasure_ae_apply_zero hπ x] with ω hω0
    simp only [mem_reachAvoidEvent, mem_univ, iff_true]
    exact ⟨0, zero_le, hω0 ▸ hx, fun _ hk' ↦ absurd hk' (Nat.not_lt_zero _)⟩
  rw [timeVaryingReachAvoidValue, measureReal_congr hae, probReal_univ]

theorem timeVaryingReachAvoidValue_of_mem_unsafe
    (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    {Xs Xr : Set (Fin n → ℝ)} (hXr : Xr ⊆ Xs) (k : ℕ) {x : Fin n → ℝ} (hx : x ∈ Xsᶜ) :
    timeVaryingReachAvoidValue f μw π Xs Xr k x = 0 := by
  have hae : reachAvoidEvent Xr Xsᶜ (k : ℕ∞) =ᵐ[timeVaryingTrajMeasure f μw π x] (∅ : Set _) := by
    filter_upwards [timeVaryingTrajMeasure_ae_apply_zero hπ x] with ω hω0
    simp only [mem_reachAvoidEvent, mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro (_ | m) _ hωm havoid
    · exact hx (hXr (hω0 ▸ hωm))
    · exact havoid 0 (Nat.zero_lt_succ m) (hω0 ▸ hx)
  rw [timeVaryingReachAvoidValue, measureReal_congr hae, measureReal_empty]

theorem timeVaryingReachAvoidValue_zero_of_mem_safe_diff
    (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    {Xs Xr : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ Xs \ Xr) :
    timeVaryingReachAvoidValue f μw π Xs Xr 0 x = 0 := by
  have hae : reachAvoidEvent Xr Xsᶜ (0 : ℕ∞) =ᵐ[timeVaryingTrajMeasure f μw π x] (∅ : Set _) := by
    filter_upwards [timeVaryingTrajMeasure_ae_apply_zero hπ x] with ω hω0
    simp only [mem_reachAvoidEvent, nonpos_iff_eq_zero, Nat.cast_eq_zero,
      mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro m rfl hω0r _; exact hx.2 (hω0 ▸ hω0r)
  rw [timeVaryingReachAvoidValue, Nat.cast_zero, measureReal_congr hae, measureReal_empty]

theorem integrable_timeVaryingReachAvoidValue_step
    (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    {Xs Xr : Set (Fin n → ℝ)} (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (k : ℕ) (x : Fin n → ℝ) :
    Integrable (fun w ↦ timeVaryingReachAvoidValue f μw π Xs Xr k (f x (π 0 x) w)) μw := by
  have hmeas : Measurable (timeVaryingReachAvoidValue f μw π Xs Xr k) :=
    measurable_timeVaryingTrajMeasure_real hπ
      (measurableSet_reachAvoidEvent hXr hXs.compl (k : ℕ∞))
  refine Integrable.of_bound
    ((hmeas.comp ((hπ 0).comp measurable_prodMk_left)).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (timeVaryingReachAvoidValue_nonneg f μw π Xs Xr k _)]
  exact timeVaryingReachAvoidValue_le_one f μw π Xs Xr k _

/-- Bellman dynamic programming step recursion for `timeVaryingReachAvoidValue` on `Xs \ Xr`. -/
theorem timeVaryingReachAvoidValue_succ_of_mem_safe_diff
    (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    {Xs Xr : Set (Fin n → ℝ)} (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (k : ℕ) {x : Fin n → ℝ} (hx : x ∈ Xs \ Xr) :
    timeVaryingReachAvoidValue f μw π Xs Xr (k + 1) x =
      nextStateExpectation f μw (π 0)
        (timeVaryingReachAvoidValue f μw (fun t ↦ π (t + 1)) Xs Xr k) x := by
  have hae : reachAvoidEvent Xr Xsᶜ ((k + 1 : ℕ) : ℕ∞) =ᵐ[timeVaryingTrajMeasure f μw π x]
      (fun ω j ↦ ω (j + 1)) ⁻¹' reachAvoidEvent Xr Xsᶜ (k : ℕ∞) := by
    filter_upwards [timeVaryingTrajMeasure_ae_apply_zero hπ x] with ω hω0
    simp only [mem_preimage, mem_reachAvoidEvent]; refine ⟨?_, ?_⟩
    · rintro ⟨_ | j, hj, hωj, havoid⟩
      · exact False.elim (hx.2 (hω0 ▸ hωj))
      · exact ⟨j, Nat.cast_le.mpr (Nat.le_of_succ_le_succ (Nat.cast_le.mp hj)), hωj,
          fun t ht ↦ havoid (t + 1) (Nat.succ_lt_succ ht)⟩
    · rintro ⟨j, hj, hωj, havoid⟩
      refine ⟨j + 1, Nat.cast_le.mpr (Nat.succ_le_succ (Nat.cast_le.mp hj)), hωj, ?_⟩
      rintro (_ | t) ht
      · exact fun hc ↦ hc (hω0 ▸ hx.1)
      · exact havoid t (Nat.lt_of_succ_lt_succ ht)
  rw [timeVaryingReachAvoidValue, measureReal_congr hae,
    timeVaryingTrajMeasure_real_preimage_shift hπ x
      (measurableSet_reachAvoidEvent hXr hXs.compl (k : ℕ∞))]
  rfl

theorem SynthesizesTimeVaryingReachAvoidController.verifiesTimeVaryingReachAvoid
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)} {H : ℕ∞} {δ : ℝ}
    (h : SynthesizesTimeVaryingReachAvoidController f μw U Xs X₀ Xr H δ π) :
    VerifiesTimeVaryingReachAvoid f μw π Xs X₀ Xr H δ := h.2.2

theorem timeVaryingReachAvoidProb_le_of_mem {Xr Xu X₀ : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ X₀) (H : ℕ∞) :
    timeVaryingReachAvoidProb f μw π Xr Xu X₀ H ≤
      (timeVaryingTrajMeasure f μw π x₀).real (reachAvoidEvent Xr Xu H) :=
  csInf_le (bddBelow_timeVaryingReachAvoidProb_image f μw π Xr Xu X₀ H) ⟨x₀, hx₀, rfl⟩

theorem timeVaryingReachAvoidProb_le_one {Xr Xu X₀ : Set (Fin n → ℝ)} (hX₀ : X₀.Nonempty)
    (H : ℕ∞) : timeVaryingReachAvoidProb f μw π Xr Xu X₀ H ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := hX₀
  exact (timeVaryingReachAvoidProb_le_of_mem hx₀ H).trans
    (timeVaryingTrajMeasure_real_le_one f μw π x₀ _)

theorem timeVaryingReachAvoidProb_mono {Xr Xu X₀ : Set (Fin n → ℝ)} {H₁ H₂ : ℕ∞} (hH : H₁ ≤ H₂) :
    timeVaryingReachAvoidProb f μw π Xr Xu X₀ H₁ ≤
      timeVaryingReachAvoidProb f μw π Xr Xu X₀ H₂ := by
  by_cases hX₀ : X₀.Nonempty
  · refine le_csInf (hX₀.image _) ?_; rintro _ ⟨x₀, hx₀, rfl⟩
    exact (timeVaryingReachAvoidProb_le_of_mem hx₀ H₁).trans
      (measureReal_mono (reachAvoidEvent_mono hH))
  · simp [Set.not_nonempty_iff_eq_empty.mp hX₀, timeVaryingReachAvoidProb]

theorem timeVaryingReachAvoidProb_natCast_eq_sInf_timeVaryingReachAvoidValue
    (Xs Xr X₀ : Set (Fin n → ℝ)) (H : ℕ) :
    timeVaryingReachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) =
      sInf (timeVaryingReachAvoidValue f μw π Xs Xr H '' X₀) := by
  simp only [timeVaryingReachAvoidProb_apply, timeVaryingReachAvoidValue_apply]

theorem le_timeVaryingReachAvoidProb_natCast_iff {Xs Xr X₀ : Set (Fin n → ℝ)}
    (hX₀ : X₀.Nonempty) {H : ℕ} {c : ℝ} :
    c ≤ timeVaryingReachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) ↔
      ∀ x ∈ X₀, c ≤ timeVaryingReachAvoidValue f μw π Xs Xr H x := by
  rw [le_timeVaryingReachAvoidProb_iff (f := f) (μw := μw) hX₀]
  simp only [timeVaryingReachAvoidValue_apply]

end TimeVaryingPoliciesAPI

end Papers.arxiv_2603_25816

end
