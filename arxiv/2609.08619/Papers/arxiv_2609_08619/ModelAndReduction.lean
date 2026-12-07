module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
   Gulistan Iskenderoglu, Stephen Coombes, "Phase oscillator networks with multiple and
   state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
   arXiv:2609.08619, https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
Gulistan Iskenderoglu, and Stephen Coombes, "Phase oscillator networks with multiple and
state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
arXiv:2609.08619 (v1), https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PhaseLocking
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Oscillator Network Model, Weakly Coupled Phase Reduction, and Phase-Locked States

Formalizes the dynamical systems and weakly coupled phase reduction from Sections II–III and
Appendix A of Jolly, Nicks, Ruschel, Iskenderoglu, and Coombes,
"Phase oscillator networks with multiple and state-dependent delays: A framework for exploring
white matter plasticity in neurodynamics" (`arXiv:2609.08619v1`):

1. **Full oscillator network DDE**: the coupled $N$-oscillator delay differential system on a real
   inner-product space $E$ with weights $W_{ij}$ and delays $\tau_{ij}$, together with periodic
   limit-cycle orbits for uncoupled nodes ($\sigma = 0$).
2. **Weakly coupled phase reduction (Appendix A)**: the $2\pi$-periodic phase interaction function
   $H(\theta)$ defined via `Dynamics.pairwisePhaseCoupling`, the unaveraged instantaneous phase
   dynamics, exact period averaging in co-rotating slow-phase coordinates reducing delayed
   couplings
   to $H(\theta_j(t - \tau_{ij}) - \theta_i(t))$, and a concrete planar limit-cycle witness on
   `EuclideanSpace ℝ (Fin 2)` recovering $H(\theta) = \sin \theta$.
3. **Phase-reduced DDE and bi-harmonic interaction**: the phase-reduced DDE with uniform
   phase-shift invariance and the bi-harmonic interaction function
   $H(\theta) = -\sin(\theta - a) + r \sin(2\theta)$, including Kuramoto recovery at $(a, r) =
   (\pi, 0)$, periodicity, smoothness, derivative formula, and derivative bound.
4. **Phase-shift ODE approximation**: the non-delayed ODE approximation obtained by substituting
   $\theta_j(t - \tau_{ij}) \simeq \theta_j(t) - \omega \tau_{ij}$ and uniqueness of the emergent
   frequency $\Omega$ for fixed phases $\phi$.
5. **Phase-locked states**: the nonlinear emergent-frequency system for $\theta_i(t) = \Omega t +
   \phi_i$, equivalence with phase-locked trajectories of the full phase DDE, constant-shift
   invariance, unique reference-phase gauge normalization $\phi_{i_0} = 0$, and a two-frequency
   multiplicity witness contrasting the full phase DDE with the phase-shift ODE approximation.

## Main declarations

- `Papers.arxiv_2609_08619.fullNetworkRHS`,
  `Papers.arxiv_2609_08619.fullNetworkRHS_zero_coupling`,
  `Papers.arxiv_2609_08619.IsFullNetworkDDESolution`,
  `Papers.arxiv_2609_08619.IsPeriodicOrbit`,
  `Papers.arxiv_2609_08619.IsPeriodicOrbit.isFullNetworkDDESolution_zero_coupling`: full
  unreduced network DDE and uncoupled periodic-orbit solutions.
- `Papers.arxiv_2609_08619.phaseInteraction`,
  `Papers.arxiv_2609_08619.phaseInteraction_eq_integral`,
  `Papers.arxiv_2609_08619.periodic_rescaled_orbit`,
  `Papers.arxiv_2609_08619.periodic_phaseInteraction`,
  `Papers.arxiv_2609_08619.unaveragedPhaseRHS`,
  `Papers.arxiv_2609_08619.periodAverage_slowPhase_delayed_eq_phaseInteraction`,
  `Papers.arxiv_2609_08619.periodAverage_coRotating_delayed_eq_phaseInteraction`,
  `Papers.arxiv_2609_08619.isPeriodicOrbit_unitCircle`,
  `Papers.arxiv_2609_08619.phaseInteraction_unitCircle_diffusive`: weakly coupled phase
  reduction and planar unit-circle witness.
- `Papers.arxiv_2609_08619.phaseNetworkRHS`,
  `Papers.arxiv_2609_08619.phaseNetworkRHS_add_const`,
  `Papers.arxiv_2609_08619.IsPhaseNetworkDDESolution`,
  `Papers.arxiv_2609_08619.isPhaseNetworkDDESolution_add_const_iff`,
  `Papers.arxiv_2609_08619.omega_add_periodAverage_coRotating_eq_phaseNetworkRHS`,
  `Papers.arxiv_2609_08619.biharmonic`, `Papers.arxiv_2609_08619.biharmonic_pi_zero`,
  `Papers.arxiv_2609_08619.biharmonic_zero_at_zero`,
  `Papers.arxiv_2609_08619.biharmonic_zero_at_pi`,
  `Papers.arxiv_2609_08619.periodic_biharmonic`,
  `Papers.arxiv_2609_08619.contDiff_biharmonic`,
  `Papers.arxiv_2609_08619.differentiable_biharmonic`,
  `Papers.arxiv_2609_08619.hasDerivAt_biharmonic`,
  `Papers.arxiv_2609_08619.deriv_biharmonic`,
  `Papers.arxiv_2609_08619.abs_deriv_biharmonic_le`:
  phase-reduced DDE and bi-harmonic interaction API.
- `Papers.arxiv_2609_08619.phaseShiftODERHS`,
  `Papers.arxiv_2609_08619.IsPhaseShiftODESolution`,
  `Papers.arxiv_2609_08619.phaseLockedTrajectory`,
  `Papers.arxiv_2609_08619.isPhaseShiftODESolution_phaseLockedTrajectory_iff`,
  `Papers.arxiv_2609_08619.phaseShift_emergentFreq_unique`: phase-shift ODE approximation and
  emergent frequency uniqueness.
- `Papers.arxiv_2609_08619.IsPhaseLockedState`,
  `Papers.arxiv_2609_08619.isPhaseNetworkDDESolution_phaseLockedTrajectory_iff`,
  `Papers.arxiv_2609_08619.isPhaseLockedState_add_const_iff`,
  `Papers.arxiv_2609_08619.existsUnique_refGauge_of_isPhaseLockedState`,
  `Papers.arxiv_2609_08619.exists_two_emergentFreq_isPhaseLockedState`: phase-locked states of
  the phase DDE, reference-phase gauge normalization, and emergent-frequency multiplicity contrast.

## Source correspondence

Corresponds to `ChaosPaperPhaseDelays.tex`:
- Section II:
  - : `Papers.arxiv_2609_08619.fullNetworkRHS`,
    `Papers.arxiv_2609_08619.IsFullNetworkDDESolution`,
    `Papers.arxiv_2609_08619.IsPeriodicOrbit`,
    `Papers.arxiv_2609_08619.IsPeriodicOrbit.isFullNetworkDDESolution_zero_coupling`.
  - : `Papers.arxiv_2609_08619.phaseNetworkRHS`,
    `Papers.arxiv_2609_08619.IsPhaseNetworkDDESolution`.
  - : `Papers.arxiv_2609_08619.biharmonic` and its evaluation, periodicity,
    regularity, and derivative lemmas.
  - : `Papers.arxiv_2609_08619.phaseShiftODERHS`,
    `Papers.arxiv_2609_08619.IsPhaseShiftODESolution`,
    `Papers.arxiv_2609_08619.phaseShift_emergentFreq_unique`.
- Section III:
  - : `Papers.arxiv_2609_08619.phaseLockedTrajectory`,
    `Papers.arxiv_2609_08619.IsPhaseLockedState`,
    `Papers.arxiv_2609_08619.isPhaseNetworkDDESolution_phaseLockedTrajectory_iff`,
    `Papers.arxiv_2609_08619.existsUnique_refGauge_of_isPhaseLockedState`,
    `Papers.arxiv_2609_08619.exists_two_emergentFreq_isPhaseLockedState`.
- Appendix A:
  - : `Papers.arxiv_2609_08619.phaseInteraction`,
    `Papers.arxiv_2609_08619.phaseInteraction_eq_integral`,
    `Papers.arxiv_2609_08619.periodic_phaseInteraction`,
    `Papers.arxiv_2609_08619.unaveragedPhaseRHS`,
    `Papers.arxiv_2609_08619.periodAverage_slowPhase_delayed_eq_phaseInteraction`,
    `Papers.arxiv_2609_08619.periodAverage_coRotating_delayed_eq_phaseInteraction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08619

open MeasureTheory
open scoped RealInnerProductSpace

/-! ### Full unreduced oscillator network DDE -/

section FullNetwork

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Right-hand side
$f(x_i) + \sigma \sum_j W_{ij} G(x_i, x_{\mathrm{delayed}, ij})$
of the full unreduced oscillator network delay differential equation at node $i$. -/
def fullNetworkRHS (f : E → E) (σ : ℝ) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (G : E → E → E)
    (xNow : ι → E) (xDelayed : ι → ι → E) (i : ι) : E :=
  f (xNow i) + σ • ∑ j : ι, W i j • G (xNow i) (xDelayed i j)

theorem fullNetworkRHS_def (f : E → E) (σ : ℝ) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (G : E → E → E)
    (xNow : ι → E) (xDelayed : ι → ι → E) (i : ι) :
    fullNetworkRHS f σ W G xNow xDelayed i =
      f (xNow i) + σ • ∑ j : ι, W i j • G (xNow i) (xDelayed i j) :=
  by rfl

/-- At zero overall coupling ($\sigma = 0$), the full network vector field reduces to the local
node dynamics $f(x_i)$. -/
@[simp]
theorem fullNetworkRHS_zero_coupling (f : E → E) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (G : E → E → E)
    (xNow : ι → E) (xDelayed : ι → ι → E) (i : ι) :
    fullNetworkRHS f 0 W G xNow xDelayed i = f (xNow i) := by
  simp only [fullNetworkRHS_def, zero_smul, add_zero]

/-- Solution predicate for the full unreduced oscillator network delay differential equation
$\dot{x}_i(t) = f(x_i(t)) + \sigma \sum_j W_{ij} G(x_i(t), x_j(t - \tau_{ij}))$. -/
def IsFullNetworkDDESolution (f : E → E) (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (G : E → E → E) (x : ℝ → ι → E) : Prop :=
  ∀ (t : ℝ) (i : ι),
    HasDerivAt (fun r ↦ x r i)
      (fullNetworkRHS f σ W G (x t) (fun i' j' ↦ x (t - τ i' j') j') i) t

theorem isFullNetworkDDESolution_def (f : E → E) (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (G : E → E → E) (x : ℝ → ι → E) :
    IsFullNetworkDDESolution f σ W τ G x =
      (∀ (t : ℝ) (i : ι),
        HasDerivAt (fun r ↦ x r i)
          (fullNetworkRHS f σ W G (x t) (fun i' j' ↦ x (t - τ i' j') j') i) t) :=
  by rfl

@[simp]
theorem isFullNetworkDDESolution_iff (f : E → E) (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (G : E → E → E) (x : ℝ → ι → E) :
    IsFullNetworkDDESolution f σ W τ G x ↔
      ∀ (t : ℝ) (i : ι),
        HasDerivAt (fun r ↦ x r i)
          (fullNetworkRHS f σ W G (x t) (fun i' j' ↦ x (t - τ i' j') j') i) t :=
  Iff.rfl

/-- Predicate expressing that $s : \mathbb{R} \to E$ is a $T$-periodic orbit ($T > 0$) of the
local oscillator ODE $\dot{s} = f(s)$. -/
def IsPeriodicOrbit (f : E → E) (T : ℝ) (s : ℝ → E) : Prop :=
  0 < T ∧ Function.Periodic s T ∧ ∀ t : ℝ, HasDerivAt s (f (s t)) t

theorem isPeriodicOrbit_def (f : E → E) (T : ℝ) (s : ℝ → E) :
    IsPeriodicOrbit f T s =
      (0 < T ∧ Function.Periodic s T ∧ ∀ t : ℝ, HasDerivAt s (f (s t)) t) :=
  by rfl

@[simp]
theorem isPeriodicOrbit_iff (f : E → E) (T : ℝ) (s : ℝ → E) :
    IsPeriodicOrbit f T s ↔
      0 < T ∧ Function.Periodic s T ∧ ∀ t : ℝ, HasDerivAt s (f (s t)) t :=
  Iff.rfl

/-- For uncoupled nodes ($\sigma = 0$), any family of phase-shifted copies
$x_i(t) = s(t + c_i)$ of a periodic orbit $s$ of $\dot{s} = f(s)$ solves the full network DDE. -/
theorem IsPeriodicOrbit.isFullNetworkDDESolution_zero_coupling
    {f : E → E} {T : ℝ} {s : ℝ → E} (hs : IsPeriodicOrbit f T s)
    {ι : Type*} [Fintype ι] (W τ : ι → ι → ℝ) (G : E → E → E) (c : ι → ℝ) :
    IsFullNetworkDDESolution f 0 W τ G (fun t i ↦ s (t + c i)) := by
  intro t i
  rw [fullNetworkRHS_zero_coupling]
  have hlin : HasDerivAt (fun r : ℝ ↦ r + c i) 1 t := (hasDerivAt_id' t).add_const (c i)
  have hcomp : HasDerivAt (fun r ↦ s (r + c i)) ((1 : ℝ) • f (s (t + c i))) t :=
    (hs.2.2 (t + c i)).scomp t hlin
  simpa only [one_smul] using hcomp

end FullNetwork

/-! ### Weakly coupled phase reduction (Appendix A) -/

/-- Rescaling a $T$ -periodic function $s$ ($T > 0$) by $\omega = 2\pi / T$ yields a $2\pi$
-periodic
function $u \mapsto s(u / \omega)$. -/
theorem periodic_rescaled_orbit {E : Type*} {s : ℝ → E} {T ω : ℝ}
    (hT : 0 < T) (hω : ω = 2 * Real.pi / T) (hs : Function.Periodic s T) :
    Function.Periodic (fun u ↦ s (u / ω)) (2 * Real.pi) := by
  intro u
  have hdiv : 2 * Real.pi / ω = T := by
    rw [hω]
    field_simp [Real.pi_ne_zero, hT.ne']
  dsimp only
  rw [add_div, hdiv]
  exact hs (u / ω)

section PhaseReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Phase interaction function
$H(\theta) = (2\pi)^{-1} \int_0^{2\pi}
  \langle Q(t), G(s(t/\omega), s((t + \theta)/\omega)) \rangle\,\mathrm{d}t$
obtained by weakly coupled phase reduction along a limit cycle $s$ of frequency $\omega$ with
phase response curve $Q$. -/
noncomputable def phaseInteraction (Q s : ℝ → E) (ω : ℝ) (G : E → E → E) (θ : ℝ) : ℝ :=
  Dynamics.pairwisePhaseCoupling Q (fun u ↦ s (u / ω)) G θ

theorem phaseInteraction_def (Q s : ℝ → E) (ω : ℝ) (G : E → E → E) (θ : ℝ) :
    phaseInteraction Q s ω G θ =
      Dynamics.pairwisePhaseCoupling Q (fun u ↦ s (u / ω)) G θ :=
  by rfl

/-- Explicit integral formula for `Papers.arxiv_2609_08619.phaseInteraction`:
$H(\theta) = (2\pi)^{-1} \int_0^{2\pi}
  \langle Q(t), G(s(t/\omega), s((\theta + t)/\omega)) \rangle\,\mathrm{d}t$. -/
theorem phaseInteraction_eq_integral (Q s : ℝ → E) (ω : ℝ) (G : E → E → E) (θ : ℝ) :
    phaseInteraction Q s ω G θ =
      (2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), inner ℝ (Q t) (G (s (t / ω)) (s ((θ + t) / ω))) := by
  rw [phaseInteraction_def, Dynamics.pairwisePhaseCoupling_def, Dynamics.phaseAverage_def]
  congr 2
  funext t
  rw [add_comm t θ]

/-- If $s$ is $T$-periodic ($T > 0$) and $\omega = 2\pi / T$, then the phase interaction function
`Papers.arxiv_2609_08619.phaseInteraction Q s ω G` is $2\pi$-periodic. -/
theorem periodic_phaseInteraction (Q : ℝ → E) {s : ℝ → E} {T ω : ℝ} (G : E → E → E)
    (hT : 0 < T) (hω : ω = 2 * Real.pi / T) (hs : Function.Periodic s T) :
    Function.Periodic (phaseInteraction Q s ω G) (2 * Real.pi) := by
  intro θ
  rw [phaseInteraction_def, phaseInteraction_def]
  exact Dynamics.periodic_pairwisePhaseCoupling Q (periodic_rescaled_orbit hT hω hs) G θ

/-- Unaveraged instantaneous phase-evolution right-hand side
$\omega + \sigma \sum_j W_{ij} \langle Q(\theta_i),
  G(s(\theta_i / \omega), s(\theta_{\mathrm{delayed}, ij} / \omega)) \rangle$
before averaging over one oscillation period. -/
noncomputable def unaveragedPhaseRHS (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (Q s : ℝ → E) (G : E → E → E)
    (θNow : ι → ℝ) (θDelayed : ι → ι → ℝ) (i : ι) : ℝ :=
  ω + σ * ∑ j : ι, W i j * inner ℝ (Q (θNow i)) (G (s (θNow i / ω)) (s (θDelayed i j / ω)))

theorem unaveragedPhaseRHS_def (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (Q s : ℝ → E) (G : E → E → E)
    (θNow : ι → ℝ) (θDelayed : ι → ι → ℝ) (i : ι) :
    unaveragedPhaseRHS ω σ W Q s G θNow θDelayed i =
      ω + σ * ∑ j : ι,
        W i j * inner ℝ (Q (θNow i)) (G (s (θNow i / ω)) (s (θDelayed i j / ω))) :=
  by rfl

@[simp]
theorem unaveragedPhaseRHS_zero_coupling (ω : ℝ) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (Q s : ℝ → E) (G : E → E → E)
    (θNow : ι → ℝ) (θDelayed : ι → ι → ℝ) (i : ι) :
    unaveragedPhaseRHS ω 0 W Q s G θNow θDelayed i = ω := by
  simp only [unaveragedPhaseRHS_def, zero_mul, add_zero]

/-- Exact co-rotating slow-phase period averaging: for period $T > 0$, $\omega = 2\pi / T$,
continuous $2\pi$-periodic $Q$, continuous $T$-periodic $s$, and continuous coupling $G$, the
period average over $t' \in [0, T]$ of the frozen-slow-phase coupling equals
$\sigma \sum_j W_{ij} H(\phi_{\mathrm{del}, ij} - \phi_i - \omega \tau_{ij})$. -/
theorem periodAverage_slowPhase_delayed_eq_phaseInteraction
    {Q s : ℝ → E} {G : E → E → E} {T ω σ : ℝ} {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (ϕNow : ι → ℝ) (ϕDel : ι → ι → ℝ) (i : ι)
    (hT : 0 < T) (hω : ω = 2 * Real.pi / T)
    (hQ : Function.Periodic Q (2 * Real.pi)) (hs : Function.Periodic s T)
    (hQcont : Continuous Q) (hscont : Continuous s)
    (hGcont : Continuous (Function.uncurry G)) :
    Dynamics.periodAverage T
        (fun t' ↦ σ * ∑ j : ι, W i j *
          inner ℝ (Q (ϕNow i + ω * t'))
            (G (s (ϕNow i / ω + t')) (s (ϕDel i j / ω + t' - τ i j)))) =
      σ * ∑ j : ι, W i j * phaseInteraction Q s ω G (ϕDel i j - ϕNow i - ω * τ i j) := by
  have hω_pos : 0 < ω := by
    rw [hω]
    exact div_pos Real.two_pi_pos hT
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hT_eq : T = 2 * Real.pi / ω := by
    rw [hω]
    field_simp [Real.pi_ne_zero, hT.ne']
  have hχ : Function.Periodic (fun u ↦ s (u / ω)) (2 * Real.pi) :=
    periodic_rescaled_orbit hT hω hs
  have hint : ∀ j ∈ (Finset.univ : Finset ι), IntervalIntegrable
      (fun t' ↦ W i j *
        inner ℝ (Q (ϕNow i + ω * t'))
          (G (s (ϕNow i / ω + t')) (s (ϕDel i j / ω + t' - τ i j)))) volume 0 T := by
    intro j _
    have hcontQ : Continuous (fun t' ↦ Q (ϕNow i + ω * t')) :=
      hQcont.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hcontS1 : Continuous (fun t' ↦ s (ϕNow i / ω + t')) :=
      hscont.comp (continuous_const.add continuous_id)
    have hcontS2 : Continuous (fun t' ↦ s (ϕDel i j / ω + t' - τ i j)) :=
      hscont.comp ((continuous_const.add continuous_id).sub continuous_const)
    have hcontG : Continuous
        (fun t' ↦ G (s (ϕNow i / ω + t')) (s (ϕDel i j / ω + t' - τ i j))) :=
      hGcont.comp (hcontS1.prodMk hcontS2)
    exact (continuous_const.mul (hcontQ.inner hcontG)).intervalIntegrable 0 T
  rw [Dynamics.periodAverage_smul, Dynamics.periodAverage_sum hint]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Dynamics.periodAverage_smul]
  congr 1
  have hfun :
      (fun t' ↦ inner ℝ (Q (ϕNow i + ω * t'))
        (G (s (ϕNow i / ω + t')) (s (ϕDel i j / ω + t' - τ i j)))) =
      fun t' ↦ Dynamics.bivariateNetworkCoupling Q (fun u ↦ s (u / ω)) G
        (ω * t' + ϕNow i) (ω * t' + (ϕDel i j - ω * τ i j)) := by
    funext t'
    rw [Dynamics.bivariateNetworkCoupling_def]
    have h1 : ω * t' + ϕNow i = ϕNow i + ω * t' := add_comm _ _
    have h2 : (ω * t' + ϕNow i) / ω = ϕNow i / ω + t' := by
      field_simp [hω_ne]
      ring
    have h3 : (ω * t' + (ϕDel i j - ω * τ i j)) / ω = ϕDel i j / ω + t' - τ i j := by
      field_simp [hω_ne]
      ring
    rw [h2, h3, h1]
  rw [hfun,
    Dynamics.periodAverage_comp_mul_eq_phaseAverage hω_pos hT_eq
      (fun θ ↦ Dynamics.bivariateNetworkCoupling Q (fun u ↦ s (u / ω)) G
        (θ + ϕNow i) (θ + (ϕDel i j - ω * τ i j))),
    Dynamics.phaseAverage_bivariate_sub_eq_pairwisePhaseCoupling hQ hχ (ϕNow i)
      (ϕDel i j - ω * τ i j),
    ← phaseInteraction_def]
  congr 1
  ring

/-- Co-rotating substitution $\phi_k(r) = \theta_k(r) - \omega r$ in
`Papers.arxiv_2609_08619.periodAverage_slowPhase_delayed_eq_phaseInteraction` : the averaged
coupling
at time $t$ reduces to $\sigma \sum_j W_{ij} H(\theta_j(t - \tau_{ij}) - \theta_i(t))$. -/
theorem periodAverage_coRotating_delayed_eq_phaseInteraction
    {Q s : ℝ → E} {G : E → E → E} {T ω σ : ℝ} {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (θ : ℝ → ι → ℝ) (t : ℝ) (i : ι)
    (hT : 0 < T) (hω : ω = 2 * Real.pi / T)
    (hQ : Function.Periodic Q (2 * Real.pi)) (hs : Function.Periodic s T)
    (hQcont : Continuous Q) (hscont : Continuous s)
    (hGcont : Continuous (Function.uncurry G)) :
    Dynamics.periodAverage T
        (fun t' ↦ σ * ∑ j : ι, W i j *
          inner ℝ (Q ((θ t i - ω * t) + ω * t'))
            (G (s ((θ t i - ω * t) / ω + t'))
              (s ((θ (t - τ i j) j - ω * (t - τ i j)) / ω + t' - τ i j)))) =
      σ * ∑ j : ι, W i j * phaseInteraction Q s ω G (θ (t - τ i j) j - θ t i) := by
  have havg := periodAverage_slowPhase_delayed_eq_phaseInteraction (σ := σ) W τ
    (fun k ↦ θ t k - ω * t) (fun i' j' ↦ θ (t - τ i' j') j' - ω * (t - τ i' j')) i
    hT hω hQ hs hQcont hscont hGcont
  refine havg.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  ring

end PhaseReduction

/-! ### Planar unit-circle limit-cycle witness -/

section UnitCircleWitness

private lemma hasDerivAt_unitCircle_fun (ω t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (!₂[Real.cos (ω * r), Real.sin (ω * r)] : EuclideanSpace ℝ (Fin 2)))
      !₂[-ω * Real.sin (ω * t), ω * Real.cos (ω * t)] t := by
  have hpi : HasDerivAt (fun r : ℝ ↦ ![Real.cos (ω * r), Real.sin (ω * r)])
      ![-ω * Real.sin (ω * t), ω * Real.cos (ω * t)] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have hmul : HasDerivAt (fun r : ℝ ↦ ω * r) ω t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
      have hc := (Real.hasDerivAt_cos (ω * t)).comp t hmul
      refine hc.congr_deriv ?_
      change -Real.sin (ω * t) * ω = -ω * Real.sin (ω * t)
      ring
    · have hmul : HasDerivAt (fun r : ℝ ↦ ω * r) ω t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
      have hs := (Real.hasDerivAt_sin (ω * t)).comp t hmul
      refine hs.congr_deriv ?_
      change Real.cos (ω * t) * ω = ω * Real.cos (ω * t)
      ring
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

/-- On `EuclideanSpace ℝ (Fin 2)`, the circular trajectory
$s(t) = (\cos(\omega t), \sin(\omega t))$ is a periodic orbit of period $T = 2\pi / \omega$
($\omega > 0$) for the planar oscillator vector field $f(x) = (-\omega x_1, \omega x_0)$. -/
theorem isPeriodicOrbit_unitCircle {ω : ℝ} (hω : 0 < ω) :
    IsPeriodicOrbit
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[-ω * x 1, ω * x 0])
      (2 * Real.pi / ω)
      (fun t ↦ !₂[Real.cos (ω * t), Real.sin (ω * t)]) := by
  refine ⟨div_pos Real.two_pi_pos hω, ?_, ?_⟩
  · intro t
    have hmul : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
      field_simp [hω.ne']
    dsimp only
    rw [hmul, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t
    simpa only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hasDerivAt_unitCircle_fun ω t

/-- On `EuclideanSpace ℝ (Fin 2)`, the unit-circle limit cycle
$s(t) = (\cos(\omega t), \sin(\omega t))$ ($\omega \neq 0$) with phase response curve
$Q(\phi) = (-\sin\phi, \cos\phi)$ and diffusive coupling $G(x, y) = y - x$ yields the exact
Kuramoto interaction function $H(\theta) = \sin\theta$. -/
theorem phaseInteraction_unitCircle_diffusive {ω : ℝ} (hω : ω ≠ 0) (θ : ℝ) :
    phaseInteraction
      (fun φ : ℝ ↦ (!₂[-Real.sin φ, Real.cos φ] : EuclideanSpace ℝ (Fin 2)))
      (fun t : ℝ ↦ (!₂[Real.cos (ω * t), Real.sin (ω * t)] : EuclideanSpace ℝ (Fin 2)))
      ω (fun x y ↦ y - x) θ = Real.sin θ := by
  rw [phaseInteraction_def, Dynamics.pairwisePhaseCoupling_def]
  have hfun :
      (fun t ↦ inner ℝ
        (!₂[-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2))
        (!₂[Real.cos (ω * ((t + θ) / ω)), Real.sin (ω * ((t + θ) / ω))] -
          !₂[Real.cos (ω * (t / ω)), Real.sin (ω * (t / ω))])) =
      fun _ ↦ Real.sin θ := by
    funext t
    rw [mul_div_cancel₀ _ hω, mul_div_cancel₀ _ hω, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial, Real.cos_add, Real.sin_add]
    calc
      (Real.cos t * Real.cos θ - Real.sin t * Real.sin θ - Real.cos t) * -Real.sin t +
          (Real.sin t * Real.cos θ + Real.cos t * Real.sin θ - Real.sin t) * Real.cos t
          = (Real.cos t ^ 2 + Real.sin t ^ 2) * Real.sin θ := by ring
      _ = 1 * Real.sin θ := by rw [Real.cos_sq_add_sin_sq]
      _ = Real.sin θ := one_mul _
  rw [hfun, Dynamics.phaseAverage_const]

/-- Joint intended-domain witness on `EuclideanSpace ℝ (Fin 2)`: the unit-circle limit cycle and
phase response curve satisfy all periodicity and regularity hypotheses of
`Papers.arxiv_2609_08619.periodAverage_slowPhase_delayed_eq_phaseInteraction` , evaluating the
averaged
diffusive coupling to
$\sigma \sum_j W_{ij} \sin(\phi_{\mathrm{del}, ij} - \phi_i - \omega \tau_{ij})$. -/
theorem periodAverage_unitCircle_diffusive
    {ω σ : ℝ} {ι : Type*} [Fintype ι] (W τ : ι → ι → ℝ)
    (ϕNow : ι → ℝ) (ϕDel : ι → ι → ℝ) (i : ι) (hω : 0 < ω) :
    Dynamics.periodAverage (2 * Real.pi / ω)
        (fun t' ↦ σ * ∑ j : ι, W i j *
          inner ℝ
            (!₂[-Real.sin (ϕNow i + ω * t'), Real.cos (ϕNow i + ω * t')] :
              EuclideanSpace ℝ (Fin 2))
            (!₂[Real.cos (ω * (ϕDel i j / ω + t' - τ i j)),
                Real.sin (ω * (ϕDel i j / ω + t' - τ i j))] -
              !₂[Real.cos (ω * (ϕNow i / ω + t')),
                Real.sin (ω * (ϕNow i / ω + t'))])) =
      σ * ∑ j : ι, W i j * Real.sin (ϕDel i j - ϕNow i - ω * τ i j) := by
  let Q : ℝ → EuclideanSpace ℝ (Fin 2) := fun φ ↦ !₂[-Real.sin φ, Real.cos φ]
  let s : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[Real.cos (ω * t), Real.sin (ω * t)]
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ y - x
  have hT : 0 < 2 * Real.pi / ω := div_pos Real.two_pi_pos hω
  have hωeq : ω = 2 * Real.pi / (2 * Real.pi / ω) := by field_simp [Real.pi_ne_zero, hω.ne']
  have hQper : Function.Periodic Q (2 * Real.pi) := fun φ ↦ by
    simp only [Q, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hsper : Function.Periodic s (2 * Real.pi / ω) := (isPeriodicOrbit_unitCircle hω).2.1
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  have hQcont : Continuous Q := by
    have hvec : Continuous (fun φ : ℝ ↦ ![-Real.sin φ, Real.cos φ]) :=
      continuous_pi fun k ↦ by
        fin_cases k
        · exact Real.continuous_sin.neg
        · exact Real.continuous_cos
    exact e.continuous.comp hvec
  have hscont : Continuous s := by
    have hvec : Continuous (fun t : ℝ ↦ ![Real.cos (ω * t), Real.sin (ω * t)]) :=
      continuous_pi fun k ↦ by
        fin_cases k
        · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
        · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact e.continuous.comp hvec
  have hGcont : Continuous (Function.uncurry G) := continuous_snd.sub continuous_fst
  have havg := periodAverage_slowPhase_delayed_eq_phaseInteraction (Q := Q) (s := s) (G := G)
    (T := 2 * Real.pi / ω) (ω := ω) (σ := σ) W τ ϕNow ϕDel i
    hT hωeq hQper hsper hQcont hscont hGcont
  simpa only [Q, s, G, phaseInteraction_unitCircle_diffusive hω.ne'] using havg

end UnitCircleWitness

/-! ### Phase-reduced DDE and bi-harmonic interaction -/

section PhaseNetwork

/-- Right-hand side
$\omega + \sigma \sum_j W_{ij} H(\theta_{\mathrm{delayed}, ij} - \theta_i)$
of the phase-reduced oscillator network delay differential equation at node $i$. -/
def phaseNetworkRHS (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (H : ℝ → ℝ) (θNow : ι → ℝ) (θDelayed : ι → ι → ℝ) (i : ι) : ℝ :=
  ω + σ * ∑ j : ι, W i j * H (θDelayed i j - θNow i)

theorem phaseNetworkRHS_def (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (H : ℝ → ℝ) (θNow : ι → ℝ) (θDelayed : ι → ι → ℝ) (i : ι) :
    phaseNetworkRHS ω σ W H θNow θDelayed i =
      ω + σ * ∑ j : ι, W i j * H (θDelayed i j - θNow i) :=
  by rfl

@[simp]
theorem phaseNetworkRHS_zero_coupling (ω : ℝ) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (H : ℝ → ℝ) (θNow : ι → ℝ) (θDelayed : ι → ι → ℝ) (i : ι) :
    phaseNetworkRHS ω 0 W H θNow θDelayed i = ω := by
  simp only [phaseNetworkRHS_def, zero_mul, add_zero]

/-- Uniform phase translations leave `Papers.arxiv_2609_08619.phaseNetworkRHS` invariant. -/
@[simp]
theorem phaseNetworkRHS_add_const (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (H : ℝ → ℝ) (θNow : ι → ℝ) (θDelayed : ι → ι → ℝ) (c : ℝ) (i : ι) :
    phaseNetworkRHS ω σ W H (fun j ↦ θNow j + c) (fun i' j' ↦ θDelayed i' j' + c) i =
      phaseNetworkRHS ω σ W H θNow θDelayed i := by
  simp only [phaseNetworkRHS_def, add_sub_add_right_eq_sub]

/-- Solution predicate for the phase-reduced oscillator network delay differential equation
$\dot{\theta}_i(t) = \omega + \sigma \sum_j W_{ij} H(\theta_j(t - \tau_{ij}) - \theta_i(t))$. -/
def IsPhaseNetworkDDESolution (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) : Prop :=
  ∀ (t : ℝ) (i : ι),
    HasDerivAt (fun r ↦ θ r i)
      (phaseNetworkRHS ω σ W H (θ t) (fun i' j' ↦ θ (t - τ i' j') j') i) t

theorem isPhaseNetworkDDESolution_def (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) :
    IsPhaseNetworkDDESolution ω σ W τ H θ =
      (∀ (t : ℝ) (i : ι),
        HasDerivAt (fun r ↦ θ r i)
          (phaseNetworkRHS ω σ W H (θ t) (fun i' j' ↦ θ (t - τ i' j') j') i) t) :=
  by rfl

@[simp]
theorem isPhaseNetworkDDESolution_iff (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) :
    IsPhaseNetworkDDESolution ω σ W τ H θ ↔
      ∀ (t : ℝ) (i : ι),
        HasDerivAt (fun r ↦ θ r i)
          (phaseNetworkRHS ω σ W H (θ t) (fun i' j' ↦ θ (t - τ i' j') j') i) t :=
  Iff.rfl

/-- Uniform phase translations preserve solutions of the phase-reduced network DDE. -/
theorem isPhaseNetworkDDESolution_add_const_iff (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) (c : ℝ) :
    IsPhaseNetworkDDESolution ω σ W τ H (fun t i ↦ θ t i + c) ↔
      IsPhaseNetworkDDESolution ω σ W τ H θ := by
  simp only [isPhaseNetworkDDESolution_iff, phaseNetworkRHS_add_const]
  constructor <;> intro h t i
  · simpa only [add_sub_cancel_right] using (h t i).sub_const c
  · exact (h t i).add_const c

/-- Adding $\omega$ to the averaged co-rotating coupling yields the phase-reduced network DDE
right-hand side `Papers.arxiv_2609_08619.phaseNetworkRHS` with interaction function
`Papers.arxiv_2609_08619.phaseInteraction`. -/
theorem omega_add_periodAverage_coRotating_eq_phaseNetworkRHS
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q s : ℝ → E} {G : E → E → E} {T ω σ : ℝ} {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (θ : ℝ → ι → ℝ) (t : ℝ) (i : ι)
    (hT : 0 < T) (hω : ω = 2 * Real.pi / T)
    (hQ : Function.Periodic Q (2 * Real.pi)) (hs : Function.Periodic s T)
    (hQcont : Continuous Q) (hscont : Continuous s)
    (hGcont : Continuous (Function.uncurry G)) :
    ω + Dynamics.periodAverage T
        (fun t' ↦ σ * ∑ j : ι, W i j *
          inner ℝ (Q ((θ t i - ω * t) + ω * t'))
            (G (s ((θ t i - ω * t) / ω + t'))
              (s ((θ (t - τ i j) j - ω * (t - τ i j)) / ω + t' - τ i j)))) =
      phaseNetworkRHS ω σ W (phaseInteraction Q s ω G)
        (θ t) (fun i' j' ↦ θ (t - τ i' j') j') i := by
  rw [periodAverage_coRotating_delayed_eq_phaseInteraction W τ θ t i hT hω hQ hs
    hQcont hscont hGcont, phaseNetworkRHS_def]

/-- Bi-harmonic phase interaction function
$H(\theta) = -\sin(\theta - a) + r \sin(2\theta)$
with phase-shift parameter $a$ and second-harmonic amplitude $r$. -/
noncomputable def biharmonic (a r θ : ℝ) : ℝ :=
  -Real.sin (θ - a) + r * Real.sin (2 * θ)

theorem biharmonic_def (a r θ : ℝ) :
    biharmonic a r θ = -Real.sin (θ - a) + r * Real.sin (2 * θ) :=
  by rfl

/-- At $(a, r) = (\pi, 0)$, the bi-harmonic interaction reduces to the Kuramoto coupling
$\sin \theta$. -/
@[simp]
theorem biharmonic_pi_zero (θ : ℝ) :
    biharmonic Real.pi 0 θ = Real.sin θ := by
  simp only [biharmonic_def, Real.sin_sub_pi, neg_neg, zero_mul, add_zero]

@[simp]
theorem biharmonic_zero_at_zero (r : ℝ) :
    biharmonic 0 r 0 = 0 := by
  simp only [biharmonic_def, sub_zero, Real.sin_zero, mul_zero, neg_zero, add_zero]

@[simp]
theorem biharmonic_zero_at_pi (r : ℝ) :
    biharmonic 0 r Real.pi = 0 := by
  simp only [biharmonic_def, sub_zero, Real.sin_pi, Real.sin_two_pi, neg_zero, mul_zero, add_zero]

/-- The bi-harmonic interaction function is $2\pi$-periodic. -/
theorem periodic_biharmonic (a r : ℝ) :
    Function.Periodic (biharmonic a r) (2 * Real.pi) := by
  intro θ
  rw [biharmonic_def, biharmonic_def]
  have h1 : θ + 2 * Real.pi - a = (θ - a) + 2 * Real.pi := by ring
  have h2 : 2 * (θ + 2 * Real.pi) = (2 * θ + 2 * Real.pi) + 2 * Real.pi := by ring
  rw [h1, h2, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- The bi-harmonic interaction function is $C^n$-smooth for every
$n \in \mathbb{N} \cup \{\infty, \omega\}$. -/
@[fun_prop]
theorem contDiff_biharmonic (a r : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (biharmonic a r) := by
  have hfun : biharmonic a r = fun θ ↦ -Real.sin (θ - a) + r * Real.sin (2 * θ) := rfl
  rw [hfun]
  exact ((Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)).neg).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- The bi-harmonic interaction function is everywhere differentiable. -/
@[fun_prop]
theorem differentiable_biharmonic (a r : ℝ) :
    Differentiable ℝ (biharmonic a r) :=
  (contDiff_biharmonic a r (n := 1)).differentiable one_ne_zero

/-- Explicit derivative of the bi-harmonic interaction function:
$H'(\theta) = -\cos(\theta - a) + 2 r \cos(2\theta)$. -/
theorem hasDerivAt_biharmonic (a r θ : ℝ) :
    HasDerivAt (biharmonic a r) (-Real.cos (θ - a) + 2 * r * Real.cos (2 * θ)) θ := by
  have h1 : HasDerivAt (fun x ↦ -Real.sin (x - a)) (-Real.cos (θ - a)) θ := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - a) 1 θ := (hasDerivAt_id' θ).sub_const a
    have hs := ((Real.hasDerivAt_sin (θ - a)).comp θ hsub).fun_neg
    simpa only [Function.comp_def, mul_one] using hs
  have h2 : HasDerivAt (fun x ↦ r * Real.sin (2 * x)) (2 * r * Real.cos (2 * θ)) θ := by
    have hmul : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
      simpa only [mul_one] using (hasDerivAt_id' θ).const_mul 2
    have hs := ((Real.hasDerivAt_sin (2 * θ)).comp θ hmul).const_mul r
    refine hs.congr_deriv ?_
    ring
  exact h1.fun_add h2

@[simp]
theorem deriv_biharmonic (a r θ : ℝ) :
    deriv (biharmonic a r) θ = -Real.cos (θ - a) + 2 * r * Real.cos (2 * θ) :=
  (hasDerivAt_biharmonic a r θ).deriv

/-- Uniform derivative bound $|H'(\theta)| \le 1 + 2|r|$ for the bi-harmonic interaction
function. -/
theorem abs_deriv_biharmonic_le (a r θ : ℝ) :
    |deriv (biharmonic a r) θ| ≤ 1 + 2 * |r| := by
  rw [deriv_biharmonic]
  calc
    |-Real.cos (θ - a) + 2 * r * Real.cos (2 * θ)|
        ≤ |-Real.cos (θ - a)| + |2 * r * Real.cos (2 * θ)| := abs_add_le _ _
    _ = |Real.cos (θ - a)| + (2 * |r|) * |Real.cos (2 * θ)| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 1 + (2 * |r|) * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
    _ = 1 + 2 * |r| := by ring

end PhaseNetwork

/-! ### Phase-shift ODE approximation -/

section PhaseShift

/-- Right-hand side
$\omega + \sigma \sum_j W_{ij} H(\theta_j - \theta_i - \omega \tau_{ij})$
of the phase-shift ODE approximation at node $i$. -/
def phaseShiftODERHS (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θNow : ι → ℝ) (i : ι) : ℝ :=
  ω + σ * ∑ j : ι, W i j * H (θNow j - θNow i - ω * τ i j)

theorem phaseShiftODERHS_def (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θNow : ι → ℝ) (i : ι) :
    phaseShiftODERHS ω σ W τ H θNow i =
      ω + σ * ∑ j : ι, W i j * H (θNow j - θNow i - ω * τ i j) :=
  by rfl

@[simp]
theorem phaseShiftODERHS_zero_coupling (ω : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θNow : ι → ℝ) (i : ι) :
    phaseShiftODERHS ω 0 W τ H θNow i = ω := by
  simp only [phaseShiftODERHS_def, zero_mul, add_zero]

@[simp]
theorem phaseShiftODERHS_add_const (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θNow : ι → ℝ) (c : ℝ) (i : ι) :
    phaseShiftODERHS ω σ W τ H (fun j ↦ θNow j + c) i =
      phaseShiftODERHS ω σ W τ H θNow i := by
  simp only [phaseShiftODERHS_def, add_sub_add_right_eq_sub]

/-- Solution predicate for the phase-shift ODE approximation
$\dot{\theta}_i = \omega + \sigma \sum_j W_{ij} H(\theta_j - \theta_i - \omega \tau_{ij})$. -/
def IsPhaseShiftODESolution (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) : Prop :=
  ∀ (t : ℝ) (i : ι),
    HasDerivAt (fun r ↦ θ r i) (phaseShiftODERHS ω σ W τ H (θ t) i) t

theorem isPhaseShiftODESolution_def (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) :
    IsPhaseShiftODESolution ω σ W τ H θ =
      (∀ (t : ℝ) (i : ι),
        HasDerivAt (fun r ↦ θ r i) (phaseShiftODERHS ω σ W τ H (θ t) i) t) :=
  by rfl

@[simp]
theorem isPhaseShiftODESolution_iff (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) :
    IsPhaseShiftODESolution ω σ W τ H θ ↔
      ∀ (t : ℝ) (i : ι),
        HasDerivAt (fun r ↦ θ r i) (phaseShiftODERHS ω σ W τ H (θ t) i) t :=
  Iff.rfl

/-- Uniform phase translations preserve solutions of the phase-shift ODE approximation. -/
theorem isPhaseShiftODESolution_add_const_iff (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) (c : ℝ) :
    IsPhaseShiftODESolution ω σ W τ H (fun t i ↦ θ t i + c) ↔
      IsPhaseShiftODESolution ω σ W τ H θ := by
  simp only [isPhaseShiftODESolution_iff, phaseShiftODERHS_add_const]
  constructor <;> intro h t i
  · simpa only [add_sub_cancel_right] using (h t i).sub_const c
  · exact (h t i).add_const c

/-- Phase-locked trajectory $\theta_i(t) = \Omega t + \phi_i$ with emergent frequency $\Omega$
and constant phase offsets $\phi$. -/
def phaseLockedTrajectory (Ω : ℝ) {ι : Type*} (ϕ : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  Ω * t + ϕ i

theorem phaseLockedTrajectory_def (Ω : ℝ) {ι : Type*} (ϕ : ι → ℝ) (t : ℝ) (i : ι) :
    phaseLockedTrajectory Ω ϕ t i = Ω * t + ϕ i :=
  by rfl

@[simp]
theorem phaseLockedTrajectory_apply (Ω : ℝ) {ι : Type*} (ϕ : ι → ℝ) (t : ℝ) (i : ι) :
    phaseLockedTrajectory Ω ϕ t i = Ω * t + ϕ i :=
  by rfl

/-- Time derivative of `Papers.arxiv_2609_08619.phaseLockedTrajectory` :
$\dot{\theta}_i(t) = \Omega$ . -/
theorem hasDerivAt_phaseLockedTrajectory (Ω : ℝ) {ι : Type*} (ϕ : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun r ↦ phaseLockedTrajectory Ω ϕ r i) Ω t := by
  have hmul : HasDerivAt (fun r : ℝ ↦ Ω * r) Ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul Ω
  simpa only [phaseLockedTrajectory_apply, add_zero] using hmul.add_const (ϕ i)

/-- A phase-locked trajectory $\theta_i(t) = \Omega t + \phi_i$ solves the phase-shift ODE
approximation if and only if $\Omega$ satisfies the explicit relation
$\Omega = \omega + \sigma \sum_j W_{ij} H(\phi_j - \phi_i - \omega \tau_{ij})$
for every node $i$. -/
theorem isPhaseShiftODESolution_phaseLockedTrajectory_iff
    (ω σ Ω : ℝ) {ι : Type*} [Fintype ι] (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) :
    IsPhaseShiftODESolution ω σ W τ H (phaseLockedTrajectory Ω ϕ) ↔
      ∀ i : ι, Ω = ω + σ * ∑ j : ι, W i j * H (ϕ j - ϕ i - ω * τ i j) := by
  have hrhs : ∀ t i,
      phaseShiftODERHS ω σ W τ H (phaseLockedTrajectory Ω ϕ t) i =
        ω + σ * ∑ j : ι, W i j * H (ϕ j - ϕ i - ω * τ i j) := by
    intro t i
    simp only [phaseShiftODERHS_def, phaseLockedTrajectory_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    ring
  rw [isPhaseShiftODESolution_iff]
  constructor
  · intro h i
    have h0 := h 0 i
    rw [hrhs 0 i] at h0
    exact (hasDerivAt_phaseLockedTrajectory Ω ϕ 0 i).unique h0
  · intro h t i
    rw [hrhs t i, ← h i]
    exact hasDerivAt_phaseLockedTrajectory Ω ϕ t i

/-- Under the phase-shift ODE approximation on a nonempty network, a fixed set of phases $\phi$
admits at most one emergent frequency $\Omega$. -/
theorem phaseShift_emergentFreq_unique
    {ω σ Ω₁ Ω₂ : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {W τ : ι → ι → ℝ} {H : ℝ → ℝ} {ϕ : ι → ℝ}
    (h₁ : IsPhaseShiftODESolution ω σ W τ H (phaseLockedTrajectory Ω₁ ϕ))
    (h₂ : IsPhaseShiftODESolution ω σ W τ H (phaseLockedTrajectory Ω₂ ϕ)) :
    Ω₁ = Ω₂ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [isPhaseShiftODESolution_phaseLockedTrajectory_iff] at h₁ h₂
  exact (h₁ i).trans (h₂ i).symm

end PhaseShift

/-! ### Phase-locked states of the full phase DDE -/

section PhaseLocked

/-- Phase-locked state predicate for the phase-reduced delay differential equation:
$\Omega = \omega + \sigma \sum_j W_{ij} H(\phi_j - \phi_i - \Omega \tau_{ij})$
for every node $i$. -/
@[expose]
def IsPhaseLockedState (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) : Prop :=
  ∀ i : ι, Ω = ω + σ * ∑ j : ι, W i j * H (ϕ j - ϕ i - Ω * τ i j)

theorem isPhaseLockedState_def (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) :
    IsPhaseLockedState ω σ W τ H Ω ϕ =
      (∀ i : ι, Ω = ω + σ * ∑ j : ι, W i j * H (ϕ j - ϕ i - Ω * τ i j)) :=
  by rfl

@[simp]
theorem isPhaseLockedState_iff (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) :
    IsPhaseLockedState ω σ W τ H Ω ϕ ↔
      ∀ i : ι, Ω = ω + σ * ∑ j : ι, W i j * H (ϕ j - ϕ i - Ω * τ i j) :=
  Iff.rfl

/-- A phase-locked trajectory $\theta_i(t) = \Omega t + \phi_i$ solves the phase-reduced network
DDE if and only if $(\Omega, \phi)$ satisfies `Papers.arxiv_2609_08619.IsPhaseLockedState`. -/
theorem isPhaseNetworkDDESolution_phaseLockedTrajectory_iff
    (ω σ Ω : ℝ) {ι : Type*} [Fintype ι] (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) :
    IsPhaseNetworkDDESolution ω σ W τ H (phaseLockedTrajectory Ω ϕ) ↔
      IsPhaseLockedState ω σ W τ H Ω ϕ := by
  have hrhs : ∀ t i,
      phaseNetworkRHS ω σ W H (phaseLockedTrajectory Ω ϕ t)
          (fun i' j' ↦ phaseLockedTrajectory Ω ϕ (t - τ i' j') j') i =
        ω + σ * ∑ j : ι, W i j * H (ϕ j - ϕ i - Ω * τ i j) := by
    intro t i
    simp only [phaseNetworkRHS_def, phaseLockedTrajectory_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    ring
  rw [isPhaseNetworkDDESolution_iff, isPhaseLockedState_iff]
  constructor
  · intro h i
    have h0 := h 0 i
    rw [hrhs 0 i] at h0
    exact (hasDerivAt_phaseLockedTrajectory Ω ϕ 0 i).unique h0
  · intro h t i
    rw [hrhs t i, ← h i]
    exact hasDerivAt_phaseLockedTrajectory Ω ϕ t i

/-- Uniform constant shifts of the phases $\phi$ preserve
`Papers.arxiv_2609_08619.IsPhaseLockedState` . -/
theorem isPhaseLockedState_add_const_iff
    (ω σ Ω : ℝ) {ι : Type*} [Fintype ι] (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) (c : ℝ) :
    IsPhaseLockedState ω σ W τ H Ω (fun i ↦ ϕ i + c) ↔
      IsPhaseLockedState ω σ W τ H Ω ϕ := by
  simp only [isPhaseLockedState_iff, add_sub_add_right_eq_sub]

/-- Subtracting a uniform constant from the phases $\phi$ preserves
`Papers.arxiv_2609_08619.IsPhaseLockedState`. -/
theorem isPhaseLockedState_sub_const_iff
    (ω σ Ω : ℝ) {ι : Type*} [Fintype ι] (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) (c : ℝ) :
    IsPhaseLockedState ω σ W τ H Ω (fun i ↦ ϕ i - c) ↔
      IsPhaseLockedState ω σ W τ H Ω ϕ := by
  simp only [sub_eq_add_neg]
  exact isPhaseLockedState_add_const_iff ω σ Ω W τ H ϕ (-c)

/-- Reference-phase gauge normalization: given any phase-locked state $(\Omega, \phi)$ and any
reference node $i_0$, there exists a unique constant-shift representative $\phi' = \phi + c$
satisfying $\phi'_{i_0} = 0$ and `Papers.arxiv_2609_08619.IsPhaseLockedState` (namely
$\phi'_i = \phi_i - \phi_{i_0}$). -/
theorem existsUnique_refGauge_of_isPhaseLockedState
    {ω σ Ω : ℝ} {ι : Type*} [Fintype ι] {W τ : ι → ι → ℝ} {H : ℝ → ℝ} {ϕ : ι → ℝ}
    (i₀ : ι) (hlock : IsPhaseLockedState ω σ W τ H Ω ϕ) :
    ∃! ϕ' : ι → ℝ,
      (∃ c : ℝ, ϕ' = fun i ↦ ϕ i + c) ∧ ϕ' i₀ = 0 ∧
        IsPhaseLockedState ω σ W τ H Ω ϕ' := by
  refine ⟨fun i ↦ ϕ i - ϕ i₀, ⟨⟨-ϕ i₀, ?_⟩, sub_self (ϕ i₀), ?_⟩, ?_⟩
  · funext i
    rw [sub_eq_add_neg]
  · exact (isPhaseLockedState_sub_const_iff ω σ Ω W τ H ϕ (ϕ i₀)).mpr hlock
  · rintro ψ ⟨⟨c, rfl⟩, h0, _⟩
    have hc : c = -ϕ i₀ := eq_neg_of_add_eq_zero_right h0
    funext i
    rw [hc, sub_eq_add_neg]

/-- Contrast with `Papers.arxiv_2609_08619.phaseShift_emergentFreq_unique` : in the full
phase-reduced
DDE, the same phase configuration $\phi$ can support multiple distinct emergent frequencies
$\Omega$
(even on a single self-delayed Kuramoto node with $\phi = 0$, $\omega = 0$, $\sigma = 1$, and
$\tau = 3\pi / 2$ , where both $\Omega = 0$ and $\Omega = 1$ solve the emergent-frequency
equation).
-/
theorem exists_two_emergentFreq_isPhaseLockedState :
    ∃ (ω σ : ℝ) (W τ : Fin 1 → Fin 1 → ℝ) (H : ℝ → ℝ) (ϕ : Fin 1 → ℝ) (Ω₁ Ω₂ : ℝ),
      Ω₁ ≠ Ω₂ ∧
        IsPhaseLockedState ω σ W τ H Ω₁ ϕ ∧
        IsPhaseLockedState ω σ W τ H Ω₂ ϕ := by
  refine ⟨0, 1, (fun _ _ ↦ 1), (fun _ _ ↦ 3 * Real.pi / 2), biharmonic Real.pi 0,
    (fun _ ↦ 0), 0, 1, zero_ne_one, ?_, ?_⟩
  · intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, biharmonic_pi_zero,
      sub_zero, zero_mul, Real.sin_zero, mul_zero, add_zero]
  · intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, biharmonic_pi_zero,
      sub_zero, one_mul, zero_sub, Real.sin_neg, zero_add]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      have harg : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
      rw [harg, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      ring
    rw [hsin]
    norm_num

end PhaseLocked

end Papers.arxiv_2609_08619
