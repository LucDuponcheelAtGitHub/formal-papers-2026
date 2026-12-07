module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vajahat Karim Khan, "A Time-Varying
   Coefficient-Based Fixed-Time Neurodynamic Approach for Generalized Monotone Inclusion
   Problems and Its Applications", arXiv:2610.05142v1, https://arxiv.org/abs/2610.05142v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Conditions for Lyapunov and Fixed-Time Stability with Time-Varying Gain Primitives

This module formalizes the nonautonomous stability concepts, the bi-exponent time-varying
fixed-time Lyapunov comparison principle, and explicit gain-primitive evaluations in Lean with
standard axioms for `arXiv:2610.05142` (Section 2.2 and the gain-primitive formulas underlying
Section 3), over an arbitrary real normed or inner product space `H`.

## Main declarations

* `Papers.«arxiv-2610.05142».IsForwardTrajectory`, `Papers.«arxiv-2610.05142».IsEquilibriumAfter`,
  `Papers.«arxiv-2610.05142».IsEquilibriumOn`: forward trajectories and equilibria.
* `Papers.«arxiv-2610.05142».IsLyapunovStableAt`, `Papers.«arxiv-2610.05142».IsFiniteTimeStableAt`,
  `Papers.«arxiv-2610.05142».IsFixedTimeStableAt`: Lyapunov, finite-time, and fixed-time stability.
* `Papers.«arxiv-2610.05142».gainPrimitive`, `Papers.«arxiv-2610.05142».gainPrimitiveInv`,
  `Papers.«arxiv-2610.05142».lyapunovSettlingBound`: gain primitive, inverse, and settling bound.
* `Papers.«arxiv-2610.05142».fixedTime_scalar_lyapunov_eq_zero`,
  `Papers.«arxiv-2610.05142».fixedTime_lyapunov_comparison`,
  `Papers.«arxiv-2610.05142».isFixedTimeStableAt_of_half_norm_sq_odi`: fixed-time comparison.
* `Papers.«arxiv-2610.05142».lyapunovSettlingBound_const_const`,
  `Papers.«arxiv-2610.05142».lyapunovSettlingBound_harmonic_harmonic`,
  `Papers.«arxiv-2610.05142».lyapunovSettlingBound_const_harmonic`,
  `Papers.«arxiv-2610.05142».lyapunovSettlingBound_power_power`: closed-form settling bounds.

## Source correspondence

- `\label{eq:system}`, `\label{eq:equilibrium}`: `IsForwardTrajectory`, `IsEquilibriumAfter`,
  `IsEquilibriumOn`, `isEquilibriumAfter_iff_isEquilibriumOn`.
- `\label{EPdef1}`, `\label{eq:lyapunov_stable}`: `IsLyapunovStableAt`, `IsFiniteTimeConvergentAt`,
  `IsFiniteTimeStableAt`, `IsFixedTimeStableAt`, `isFixedTimeStableAt_iff_csSup`.
- `\label{lem2}`, `\label{eq_lemma_condition}`, `\label{eq_T_bound_lemma}`: `gainPrimitive`,
  `gainPrimitiveInv`, `lyapunovSettlingBound`, `fixedTime_scalar_lyapunov_eq_zero`,
  `fixedTime_lyapunov_comparison`.
- `\label{IncCL1}`, `\label{T1}`, `\label{T2}`, `\label{T3}`, `\label{T4}`:
  `lyapunovSettlingBound_const_const`, `lyapunovSettlingBound_harmonic_harmonic`,
  `lyapunovSettlingBound_const_harmonic`, `lyapunovSettlingBound_power_power`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace intervalIntegral

namespace Papers.arxiv_2610_05142

/-! ### 1. Nonautonomous Forward Trajectories, Equilibria, and Stability Predicates -/

section Equilibria

variable {H : Type*} [NormedAddCommGroup H]

/-- Strict-after equilibrium predicate: `vf s wStar = 0` for all `s > s₀`. -/
def IsEquilibriumAfter (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) : Prop := ∀ s > s₀, vf s wStar = 0

/-- Definitional unfolding of `IsEquilibriumAfter`. -/
theorem isEquilibriumAfter_def (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsEquilibriumAfter vf s₀ wStar = (∀ s > s₀, vf s wStar = 0) := rfl

/-- Equivalence characterization of `IsEquilibriumAfter`. -/
@[simp, grind =] theorem isEquilibriumAfter_iff (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsEquilibriumAfter vf s₀ wStar ↔ ∀ s > s₀, vf s wStar = 0 := Iff.rfl

/-- Closed-ray equilibrium predicate: `vf s wStar = 0` for all `s ≥ s₀`. -/
def IsEquilibriumOn (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) : Prop := ∀ s ≥ s₀, vf s wStar = 0

/-- Definitional unfolding of `IsEquilibriumOn`. -/
theorem isEquilibriumOn_def (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsEquilibriumOn vf s₀ wStar = (∀ s ≥ s₀, vf s wStar = 0) := rfl

/-- Equivalence characterization of `IsEquilibriumOn`. -/
@[simp, grind =] theorem isEquilibriumOn_iff (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsEquilibriumOn vf s₀ wStar ↔ ∀ s ≥ s₀, vf s wStar = 0 := Iff.rfl

/-- Every equilibrium on `[s₀, +∞)` is an equilibrium on `(s₀, +∞)`. -/
theorem IsEquilibriumOn.isEquilibriumAfter {vf : ℝ → H → H} {s₀ : ℝ} {wStar : H}
    (heq : IsEquilibriumOn vf s₀ wStar) : IsEquilibriumAfter vf s₀ wStar := fun s hs ↦ heq s hs.le

/-- Under continuity of `s ↦ vf s wStar` on `[s₀, +∞)`, vanishing on `(s₀, +∞)` is equivalent to
vanishing on `[s₀, +∞)`. -/
theorem isEquilibriumAfter_iff_isEquilibriumOn {vf : ℝ → H → H} {s₀ : ℝ} {wStar : H}
    (hcont : ContinuousOn (fun s ↦ vf s wStar) (Set.Ici s₀)) :
    IsEquilibriumAfter vf s₀ wStar ↔ IsEquilibriumOn vf s₀ wStar := by
  refine ⟨fun ha s hs ↦ hs.eq_or_lt.elim (fun heq ↦ heq ▸ ?_) (ha s),
    IsEquilibriumOn.isEquilibriumAfter⟩
  exact tendsto_nhds_unique ((hcont s₀ self_mem_Ici).mono Ioi_subset_Ici_self)
    (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t (ht : s₀ < t) ↦ (ha t ht).symm))

end Equilibria

section StabilityDefinitions

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Forward trajectory of `w'(s) = vf s (w s)` on `[s₀, +∞)` starting from `w s₀ = w₀`. -/
def IsForwardTrajectory (vf : ℝ → H → H) (s₀ : ℝ) (w₀ : H) (w : ℝ → H) : Prop :=
  ContinuousOn w (Set.Ici s₀) ∧ w s₀ = w₀ ∧
    ∀ s ∈ Set.Ici s₀, HasDerivWithinAt w (vf s (w s)) (Set.Ici s₀) s

/-- Definitional unfolding of `IsForwardTrajectory`. -/
theorem isForwardTrajectory_def (vf : ℝ → H → H) (s₀ : ℝ) (w₀ : H) (w : ℝ → H) :
    IsForwardTrajectory vf s₀ w₀ w = (ContinuousOn w (Set.Ici s₀) ∧ w s₀ = w₀ ∧
      ∀ s ∈ Set.Ici s₀, HasDerivWithinAt w (vf s (w s)) (Set.Ici s₀) s) := rfl

/-- Equivalence characterization of `IsForwardTrajectory`. -/
@[simp, grind =] theorem isForwardTrajectory_iff (vf : ℝ → H → H) (s₀ : ℝ) (w₀ : H) (w : ℝ → H) :
    IsForwardTrajectory vf s₀ w₀ w ↔ ContinuousOn w (Set.Ici s₀) ∧ w s₀ = w₀ ∧
      ∀ s ∈ Set.Ici s₀, HasDerivWithinAt w (vf s (w s)) (Set.Ici s₀) s := Iff.rfl

/-- Continuity on `[s₀, +∞)` of a forward trajectory. -/
theorem IsForwardTrajectory.continuousOn {vf : ℝ → H → H} {s₀ : ℝ} {w₀ : H} {w : ℝ → H}
    (hw : IsForwardTrajectory vf s₀ w₀ w) : ContinuousOn w (Set.Ici s₀) := hw.1

/-- Initial-value identity `w s₀ = w₀` of a forward trajectory. -/
theorem IsForwardTrajectory.init_eq {vf : ℝ → H → H} {s₀ : ℝ} {w₀ : H} {w : ℝ → H}
    (hw : IsForwardTrajectory vf s₀ w₀ w) : w s₀ = w₀ := hw.2.1

/-- Derivative within `Set.Ici s₀` at `s ≥ s₀` along a forward trajectory. -/
theorem IsForwardTrajectory.hasDerivWithinAt_Ici_init {vf : ℝ → H → H} {s₀ s : ℝ} {w₀ : H}
    {w : ℝ → H} (hw : IsForwardTrajectory vf s₀ w₀ w) (hs : s₀ ≤ s) :
    HasDerivWithinAt w (vf s (w s)) (Set.Ici s₀) s := hw.2.2 s hs

/-- Two-sided derivative `HasDerivAt w (vf s (w s)) s` at every `s > s₀`. -/
theorem IsForwardTrajectory.hasDerivAt {vf : ℝ → H → H} {s₀ s : ℝ} {w₀ : H} {w : ℝ → H}
    (hw : IsForwardTrajectory vf s₀ w₀ w) (hs : s₀ < s) : HasDerivAt w (vf s (w s)) s :=
  (hw.hasDerivWithinAt_Ici_init hs.le).hasDerivAt (Ici_mem_nhds hs)

/-- Right-hand derivative `HasDerivWithinAt w (vf s (w s)) (Set.Ici s) s` at every `s ≥ s₀`. -/
theorem IsForwardTrajectory.hasDerivWithinAt_Ici {vf : ℝ → H → H} {s₀ s : ℝ} {w₀ : H}
    {w : ℝ → H} (hw : IsForwardTrajectory vf s₀ w₀ w) (hs : s₀ ≤ s) :
    HasDerivWithinAt w (vf s (w s)) (Set.Ici s) s :=
  (hw.hasDerivWithinAt_Ici_init hs).mono (Ici_subset_Ici.mpr hs)

/-- The constant curve `fun _ ↦ wStar` is a forward trajectory whenever `IsEquilibriumOn` holds. -/
theorem isForwardTrajectory_const_of_isEquilibriumOn {vf : ℝ → H → H} {s₀ : ℝ} {wStar : H}
    (heq : IsEquilibriumOn vf s₀ wStar) : IsForwardTrajectory vf s₀ wStar (fun _ ↦ wStar) :=
  ⟨continuousOn_const, rfl, fun s hs ↦ by simpa [heq s hs] using hasDerivWithinAt_const s _ wStar⟩

/-- Under time continuity at `wStar`, the constant curve `fun _ ↦ wStar` is a forward trajectory
whenever `IsEquilibriumAfter vf s₀ wStar` holds. -/
theorem isForwardTrajectory_const_of_isEquilibriumAfter {vf : ℝ → H → H} {s₀ : ℝ} {wStar : H}
    (hcont : ContinuousOn (fun s ↦ vf s wStar) (Set.Ici s₀))
    (heq : IsEquilibriumAfter vf s₀ wStar) : IsForwardTrajectory vf s₀ wStar (fun _ ↦ wStar) :=
  isForwardTrajectory_const_of_isEquilibriumOn
    ((isEquilibriumAfter_iff_isEquilibriumOn hcont).mp heq)

/-- Lyapunov stability of an equilibrium `wStar` at initial time `s₀`. -/
def IsLyapunovStableAt (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) : Prop :=
  IsEquilibriumAfter vf s₀ wStar ∧ ∀ ε > 0, ∃ χ > 0, ∀ (w₀ : H) (w : ℝ → H),
    IsForwardTrajectory vf s₀ w₀ w → ‖w₀ - wStar‖ < χ → ∀ s > s₀, ‖w s - wStar‖ < ε

/-- Definitional unfolding of `IsLyapunovStableAt`. -/
theorem isLyapunovStableAt_def (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsLyapunovStableAt vf s₀ wStar = (IsEquilibriumAfter vf s₀ wStar ∧
      ∀ ε > 0, ∃ χ > 0, ∀ (w₀ : H) (w : ℝ → H),
        IsForwardTrajectory vf s₀ w₀ w → ‖w₀ - wStar‖ < χ → ∀ s > s₀, ‖w s - wStar‖ < ε) := rfl

/-- Equivalence characterization of `IsLyapunovStableAt`. -/
@[simp, grind =] theorem isLyapunovStableAt_iff (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsLyapunovStableAt vf s₀ wStar ↔ IsEquilibriumAfter vf s₀ wStar ∧
      ∀ ε > 0, ∃ χ > 0, ∀ (w₀ : H) (w : ℝ → H),
        IsForwardTrajectory vf s₀ w₀ w → ‖w₀ - wStar‖ < χ → ∀ s > s₀, ‖w s - wStar‖ < ε := Iff.rfl

/-- Finite-time convergence to `wStar` from `s₀` with settling time `T w₀ > s₀` for `w₀ ≠ wStar`. -/
def IsFiniteTimeConvergentAt (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) : Prop :=
  ∃ T : H → ℝ, (∀ w₀ ≠ wStar, s₀ < T w₀) ∧
    ∀ (w₀ : H) (w : ℝ → H), w₀ ≠ wStar → IsForwardTrajectory vf s₀ w₀ w → ∀ s ≥ T w₀, w s = wStar

/-- Definitional unfolding of `IsFiniteTimeConvergentAt`. -/
theorem isFiniteTimeConvergentAt_def (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsFiniteTimeConvergentAt vf s₀ wStar = (∃ T : H → ℝ, (∀ w₀ ≠ wStar, s₀ < T w₀) ∧
      ∀ (w₀ : H) (w : ℝ → H), w₀ ≠ wStar →
        IsForwardTrajectory vf s₀ w₀ w → ∀ s ≥ T w₀, w s = wStar) := rfl

/-- Equivalence characterization of `IsFiniteTimeConvergentAt`. -/
@[simp, grind =] theorem isFiniteTimeConvergentAt_iff (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsFiniteTimeConvergentAt vf s₀ wStar ↔ ∃ T : H → ℝ, (∀ w₀ ≠ wStar, s₀ < T w₀) ∧
      ∀ (w₀ : H) (w : ℝ → H), w₀ ≠ wStar →
        IsForwardTrajectory vf s₀ w₀ w → ∀ s ≥ T w₀, w s = wStar := Iff.rfl

/-- Specialization of `IsFiniteTimeConvergentAt` to `s₀ = 0`, where `0 < T w₀` for `w₀ ≠ wStar`. -/
theorem isFiniteTimeConvergentAt_zero_iff (vf : ℝ → H → H) (wStar : H) :
    IsFiniteTimeConvergentAt vf 0 wStar ↔ ∃ T : H → ℝ, (∀ w₀ ≠ wStar, 0 < T w₀) ∧
      ∀ (w₀ : H) (w : ℝ → H), w₀ ≠ wStar →
        IsForwardTrajectory vf 0 w₀ w → ∀ s ≥ T w₀, w s = wStar := Iff.rfl

/-- Finite-time stability at `wStar`: Lyapunov stability and global finite-time convergence. -/
def IsFiniteTimeStableAt (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) : Prop :=
  IsLyapunovStableAt vf s₀ wStar ∧ IsFiniteTimeConvergentAt vf s₀ wStar

/-- Definitional unfolding of `IsFiniteTimeStableAt`. -/
theorem isFiniteTimeStableAt_def (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsFiniteTimeStableAt vf s₀ wStar =
      (IsLyapunovStableAt vf s₀ wStar ∧ IsFiniteTimeConvergentAt vf s₀ wStar) := rfl

/-- Equivalence characterization of `IsFiniteTimeStableAt`. -/
@[simp, grind =] theorem isFiniteTimeStableAt_iff (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsFiniteTimeStableAt vf s₀ wStar ↔
      IsLyapunovStableAt vf s₀ wStar ∧ IsFiniteTimeConvergentAt vf s₀ wStar := Iff.rfl

/-- Fixed-time stability of `wStar` from `s₀`: Lyapunov stability with a uniformly bounded
finite-time settling function `T : H → ℝ`. -/
def IsFixedTimeStableAt (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) : Prop :=
  IsLyapunovStableAt vf s₀ wStar ∧
    ∃ (T : H → ℝ) (Tmax : ℝ), (∀ w₀ ≠ wStar, s₀ < T w₀) ∧ (∀ w₀, T w₀ ≤ Tmax) ∧
      ∀ (w₀ : H) (w : ℝ → H), w₀ ≠ wStar → IsForwardTrajectory vf s₀ w₀ w → ∀ s ≥ T w₀, w s = wStar

/-- Definitional unfolding of `IsFixedTimeStableAt`. -/
theorem isFixedTimeStableAt_def (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsFixedTimeStableAt vf s₀ wStar = (IsLyapunovStableAt vf s₀ wStar ∧
      ∃ (T : H → ℝ) (Tmax : ℝ), (∀ w₀ ≠ wStar, s₀ < T w₀) ∧ (∀ w₀, T w₀ ≤ Tmax) ∧
        ∀ (w₀ : H) (w : ℝ → H), w₀ ≠ wStar →
          IsForwardTrajectory vf s₀ w₀ w → ∀ s ≥ T w₀, w s = wStar) := rfl

/-- Equivalence characterization of `IsFixedTimeStableAt`. -/
@[simp, grind =] theorem isFixedTimeStableAt_iff (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsFixedTimeStableAt vf s₀ wStar ↔ IsLyapunovStableAt vf s₀ wStar ∧
      ∃ (T : H → ℝ) (Tmax : ℝ), (∀ w₀ ≠ wStar, s₀ < T w₀) ∧ (∀ w₀, T w₀ ≤ Tmax) ∧
        ∀ (w₀ : H) (w : ℝ → H), w₀ ≠ wStar →
          IsForwardTrajectory vf s₀ w₀ w → ∀ s ≥ T w₀, w s = wStar := Iff.rfl

/-- Fixed-time stability implies Lyapunov stability. -/
theorem IsFixedTimeStableAt.isLyapunovStableAt {vf : ℝ → H → H} {s₀ : ℝ} {wStar : H}
    (h : IsFixedTimeStableAt vf s₀ wStar) : IsLyapunovStableAt vf s₀ wStar := h.1

/-- Fixed-time stability implies global finite-time convergence. -/
theorem IsFixedTimeStableAt.isFiniteTimeConvergentAt {vf : ℝ → H → H} {s₀ : ℝ} {wStar : H}
    (h : IsFixedTimeStableAt vf s₀ wStar) : IsFiniteTimeConvergentAt vf s₀ wStar := by
  rcases h.2 with ⟨T, _, hT_gt, _, hT_eq⟩; exact ⟨T, hT_gt, hT_eq⟩

/-- Fixed-time stability implies finite-time stability. -/
theorem IsFixedTimeStableAt.isFiniteTimeStableAt {vf : ℝ → H → H} {s₀ : ℝ} {wStar : H}
    (h : IsFixedTimeStableAt vf s₀ wStar) : IsFiniteTimeStableAt vf s₀ wStar :=
  ⟨h.isLyapunovStableAt, h.isFiniteTimeConvergentAt⟩

/-- On a nonempty domain, `∀ x, T x ≤ Tmax` is equivalent to `BddAbove (Set.range T)` together with
`sSup (Set.range T) ≤ Tmax`. -/
theorem forall_le_iff_bddAbove_and_csSup_le {α : Type*} [Nonempty α] (T : α → ℝ) (Tmax : ℝ) :
    (∀ x, T x ≤ Tmax) ↔ BddAbove (Set.range T) ∧ sSup (Set.range T) ≤ Tmax := by
  refine ⟨fun h ↦ ⟨⟨Tmax, by rintro _ ⟨x, rfl⟩; exact h x⟩,
    csSup_le (Set.range_nonempty T) (by rintro _ ⟨x, rfl⟩; exact h x)⟩, ?_⟩
  rintro ⟨hbdd, hsup⟩ x; exact (le_csSup hbdd (Set.mem_range_self x)).trans hsup

/-- Equivalence between `IsFixedTimeStableAt` and the guarded `sSup` formulation. -/
theorem isFixedTimeStableAt_iff_csSup (vf : ℝ → H → H) (s₀ : ℝ) (wStar : H) :
    IsFixedTimeStableAt vf s₀ wStar ↔ IsLyapunovStableAt vf s₀ wStar ∧
      ∃ (T : H → ℝ) (Tmax : ℝ), (∀ w₀ ≠ wStar, s₀ < T w₀) ∧
        BddAbove (Set.range T) ∧ sSup (Set.range T) ≤ Tmax ∧
        ∀ (w₀ : H) (w : ℝ → H), w₀ ≠ wStar →
          IsForwardTrajectory vf s₀ w₀ w → ∀ s ≥ T w₀, w s = wStar := by
  refine and_congr_right' (exists_congr fun T ↦ exists_congr fun Tmax ↦ and_congr_right' ?_)
  rw [← and_assoc, ← forall_le_iff_bddAbove_and_csSup_le]

/-- Sufficient criterion for fixed-time stability from nonexpansiveness and uniform settling. -/
theorem isFixedTimeStableAt_of_uniform_settling {vf : ℝ → H → H} {s₀ Tmax : ℝ} {wStar : H}
    (heq : IsEquilibriumAfter vf s₀ wStar) (hTmax : s₀ < Tmax)
    (h_nonexp : ∀ (w₀ : H) (w : ℝ → H),
      IsForwardTrajectory vf s₀ w₀ w → ∀ s > s₀, ‖w s - wStar‖ ≤ ‖w₀ - wStar‖)
    (h_settle : ∀ (w₀ : H) (w : ℝ → H),
      w₀ ≠ wStar → IsForwardTrajectory vf s₀ w₀ w → ∀ s ≥ Tmax, w s = wStar) :
    IsFixedTimeStableAt vf s₀ wStar :=
  ⟨⟨heq, fun ε hε ↦ ⟨ε, hε, fun w₀ w hw hlt s hs ↦ (h_nonexp w₀ w hw s hs).trans_lt hlt⟩⟩,
    fun _ ↦ Tmax, Tmax, fun _ _ ↦ hTmax, fun _ ↦ le_rfl, h_settle⟩

end StabilityDefinitions

/-! ### 2. Time-Varying Gain Primitives and Inverse Primitives -/

section GainPrimitives

/-- The primitive `∫ x in s₀..s, φ x` of a scalar gain function `φ : ℝ → ℝ` anchored at `s₀`. -/
noncomputable def gainPrimitive (φ : ℝ → ℝ) (s₀ s : ℝ) : ℝ := ∫ x in s₀..s, φ x

/-- Definitional unfolding of `gainPrimitive`. -/
theorem gainPrimitive_def (φ : ℝ → ℝ) (s₀ s : ℝ) : gainPrimitive φ s₀ s = ∫ x in s₀..s, φ x := rfl

/-- At the anchor `s₀`, the gain primitive vanishes. -/
@[simp, grind =] theorem gainPrimitive_self (φ : ℝ → ℝ) (s₀ : ℝ) : gainPrimitive φ s₀ s₀ = 0 :=
  intervalIntegral.integral_same

private lemma intervalIntegrable_of_continuousOn_Ici {φ : ℝ → ℝ} {s₀ a b : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (ha : s₀ ≤ a) (hb : s₀ ≤ b) :
    IntervalIntegrable φ volume a b := by
  refine (hφ.mono ?_).intervalIntegrable; rw [uIcc_eq_union]; rintro x (hx | hx)
  · exact ha.trans hx.1
  · exact hb.trans hx.1

/-- Nonnegativity of `gainPrimitive φ s₀ s` for `s ≥ s₀` when `φ` is nonnegative on `[s₀, +∞)`. -/
theorem gainPrimitive_nonneg {φ : ℝ → ℝ} {s₀ s : ℝ} (hφ_nn : ∀ x ≥ s₀, 0 ≤ φ x) (hs : s₀ ≤ s) :
    0 ≤ gainPrimitive φ s₀ s := intervalIntegral.integral_nonneg hs fun x hx ↦ hφ_nn x hx.1

/-- Continuity of `gainPrimitive φ s₀` on `[s₀, +∞)` whenever `φ` is continuous on `[s₀, +∞)`. -/
theorem continuousOn_gainPrimitive {φ : ℝ → ℝ} {s₀ : ℝ} (hφ : ContinuousOn φ (Set.Ici s₀)) :
    ContinuousOn (gainPrimitive φ s₀) (Set.Ici s₀) := fun t (ht0 : s₀ ≤ t) ↦ by
  have hint := intervalIntegrable_of_continuousOn_Ici hφ le_rfl (by linarith : s₀ ≤ t + 1)
  have hcont_uIcc : ContinuousOn (gainPrimitive φ s₀) (uIcc s₀ (t + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le (by linarith : s₀ ≤ t + 1)] at hcont_uIcc
  exact (hcont_uIcc t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩)

/-- Right-hand derivative of `gainPrimitive φ s₀` within `Set.Ici s` at `s ≥ s₀`. -/
theorem hasDerivWithinAt_gainPrimitive_Ici {φ : ℝ → ℝ} {s₀ s : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (hs : s₀ ≤ s) :
    HasDerivWithinAt (gainPrimitive φ s₀) (φ s) (Set.Ici s) s := by
  have hsub : Set.Ioc s (s + 1) ⊆ Set.Ici s₀ := fun _ hx ↦ hs.trans hx.1.le
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_of_continuousOn_Ici hφ le_rfl hs)
    ⟨Set.Ioc s (s + 1), Ioc_mem_nhdsGT (lt_add_one s),
      (hφ.mono hsub).aestronglyMeasurable measurableSet_Ioc⟩
    ((hφ s hs).mono fun _ hx ↦ hs.trans hx.le)

/-- Two-sided derivative `HasDerivAt (gainPrimitive φ s₀) (φ s) s` at every `s > s₀`. -/
theorem hasDerivAt_gainPrimitive {φ : ℝ → ℝ} {s₀ s : ℝ} (hφ : ContinuousOn φ (Set.Ici s₀))
    (hs : s₀ < s) : HasDerivAt (gainPrimitive φ s₀) (φ s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_continuousOn_Ici hφ le_rfl hs.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hφ.mono Ioi_subset_Ici_self) s hs)
    ((hφ s hs.le).continuousAt (Ici_mem_nhds hs))

/-- Derivative within `Set.Ici s₀` at every `s ≥ s₀` for continuous `φ`. -/
theorem hasDerivWithinAt_gainPrimitive {φ : ℝ → ℝ} {s₀ s : ℝ} (hφ : ContinuousOn φ (Set.Ici s₀))
    (hs : s₀ ≤ s) : HasDerivWithinAt (gainPrimitive φ s₀) (φ s) (Set.Ici s₀) s :=
  hs.eq_or_lt.elim (fun h ↦ h ▸ hasDerivWithinAt_gainPrimitive_Ici hφ le_rfl)
    fun hgt ↦ (hasDerivAt_gainPrimitive hφ hgt).hasDerivWithinAt

/-- Strict monotonicity of `gainPrimitive φ s₀` on `[s₀, +∞)` for continuous positive `φ`. -/
theorem strictMonoOn_gainPrimitive {φ : ℝ → ℝ} {s₀ : ℝ} (hφ : ContinuousOn φ (Set.Ici s₀))
    (hφ_pos : ∀ x ≥ s₀, 0 < φ x) : StrictMonoOn (gainPrimitive φ s₀) (Set.Ici s₀) := by
  intro a ha b hb hab
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Ici hφ le_rfl ha)
    (intervalIntegrable_of_continuousOn_Ici hφ ha hb)
  have hpos := intervalIntegral.integral_pos hab
    (hφ.mono fun _ (hx : _ ∈ Set.Icc a b) ↦ ha.trans hx.1)
    (fun x hx ↦ (hφ_pos x (ha.trans hx.1.le)).le) ⟨a, left_mem_Icc.mpr hab.le, hφ_pos a ha⟩
  rw [gainPrimitive_def, gainPrimitive_def]; linarith

/-- Strict positivity of `gainPrimitive φ s₀ s` for `s > s₀` for continuous positive `φ`. -/
theorem gainPrimitive_pos {φ : ℝ → ℝ} {s₀ s : ℝ} (hφ : ContinuousOn φ (Set.Ici s₀))
    (hφ_pos : ∀ x ≥ s₀, 0 < φ x) (hs : s₀ < s) : 0 < gainPrimitive φ s₀ s := by
  simpa [gainPrimitive_self] using strictMonoOn_gainPrimitive hφ hφ_pos self_mem_Ici hs.le hs

/-- Identity between `ENNReal.ofReal (gainPrimitive φ s₀ s)` and the Lebesgue integral of
`ENNReal.ofReal ∘ φ` over `(s₀, s]` for `s ≥ s₀`. -/
theorem ofReal_gainPrimitive_eq_lintegral {φ : ℝ → ℝ} {s₀ s : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (hφ_nn : ∀ x ≥ s₀, 0 ≤ φ x) (hs : s₀ ≤ s) :
    ENNReal.ofReal (gainPrimitive φ s₀ s) = ∫⁻ x in Set.Ioc s₀ s, ENNReal.ofReal (φ x) := by
  rw [gainPrimitive_def, intervalIntegral.integral_of_le hs]
  exact ofReal_integral_eq_lintegral_ofReal
    ((hφ.mono (Icc_subset_Ici_self : Set.Icc s₀ s ⊆ Set.Ici s₀)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hφ_nn x hx.1.le)

/-- Junk-free equivalence for the improper gain integral: for continuous positive `φ` on `[s₀, +∞)`
and `A ≥ 0`, `ENNReal.ofReal A < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ x)` holds iff
`A < gainPrimitive φ s₀ s` for some `s > s₀`. -/
theorem ofReal_lt_lintegral_iff_exists_lt_gainPrimitive {φ : ℝ → ℝ} {s₀ A : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (hφ_pos : ∀ x ≥ s₀, 0 < φ x) (hA : 0 ≤ A) :
    ENNReal.ofReal A < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ x) ↔
      ∃ s > s₀, A < gainPrimitive φ s₀ s := by
  have hφ_nn : ∀ x ≥ s₀, 0 ≤ φ x := fun x hx ↦ (hφ_pos x hx).le
  constructor
  · intro hlt
    let S : ℕ → Set ℝ := fun k ↦ Set.Ioc (s₀ + (k : ℝ)) (s₀ + ((k : ℝ) + 1))
    have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
      intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
      rcases lt_trichotomy i j with hlt_ij | rfl | hgt_ij
      · linarith [hxi.2, hxj.1, (by exact_mod_cast Nat.succ_le_of_lt hlt_ij : (i : ℝ) + 1 ≤ j)]
      · exact hij rfl
      · linarith [hxj.2, hxi.1, (by exact_mod_cast Nat.succ_le_of_lt hgt_ij : (j : ℝ) + 1 ≤ i)]
    have hS_union : (⋃ k : ℕ, S k) = Set.Ioi s₀ := by
      ext x; simp only [mem_iUnion, S, mem_Ioc, mem_Ioi]
      refine ⟨fun ⟨k, hk1, _⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k], fun hx ↦ ?_⟩
      set n : ℕ := ⌊x - s₀⌋₊ with hn_def
      rcases (Nat.floor_le (sub_pos.mpr hx).le).eq_or_lt with heq | hlt_fl
      · have hn_pos : 1 ≤ n := by
          by_contra hn0
          rw [← hn_def, Nat.lt_one_iff.mp (not_le.mp hn0), Nat.cast_zero] at heq; linarith
        exact ⟨n - 1, by rw [Nat.cast_sub hn_pos, Nat.cast_one]; exact ⟨by linarith, by linarith⟩⟩
      · exact ⟨n, by linarith, by linarith [Nat.lt_floor_add_one (x - s₀)]⟩
    have hsum_eq : ∀ n : ℕ, (∑ k ∈ Finset.range n, ∫⁻ x in S k, ENNReal.ofReal (φ x)) =
        ∫⁻ x in Set.Ioc s₀ (s₀ + (n : ℝ)), ENNReal.ofReal (φ x) := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih =>
        have hdisj : Disjoint (Set.Ioc s₀ (s₀ + (m : ℝ))) (S m) := by
          rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
        have hunion : Set.Ioc s₀ (s₀ + (m : ℝ)) ∪ S m =
            Set.Ioc s₀ (s₀ + ((m + 1 : ℕ) : ℝ)) := by
          ext x; simp only [S, mem_union, mem_Ioc, Nat.cast_add, Nat.cast_one]
          refine ⟨?_, fun ⟨h1, h2⟩ ↦ if hxm : x ≤ s₀ + (m : ℝ) then Or.inl ⟨h1, hxm⟩
              else Or.inr ⟨not_le.mp hxm, h2⟩⟩
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by linarith⟩
          · exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], h2⟩
        rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ioc hdisj, hunion]
    rw [← hS_union, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hS_disj,
      ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hlt
    rcases hlt with ⟨N, hN⟩
    rw [hsum_eq N, ← ofReal_gainPrimitive_eq_lintegral hφ hφ_nn
      (by linarith [Nat.cast_nonneg (α := ℝ) N])] at hN
    rcases N with _ | m
    · simp at hN
    · exact ⟨s₀ + ((m + 1 : ℕ) : ℝ), by linarith [Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos m)],
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hA).mp hN⟩
  · rintro ⟨s, hs, hAs⟩
    calc ENNReal.ofReal A < ENNReal.ofReal (gainPrimitive φ s₀ s) :=
          (ENNReal.ofReal_lt_ofReal_iff (gainPrimitive_pos hφ hφ_pos hs)).mpr hAs
      _ = ∫⁻ x in Set.Ioc s₀ s, ENNReal.ofReal (φ x) :=
          ofReal_gainPrimitive_eq_lintegral hφ hφ_nn hs.le
      _ ≤ ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ x) := lintegral_mono_set Ioc_subset_Ioi_self

/-- Order-theoretic right inverse of `gainPrimitive φ s₀` on `[s₀, +∞)`. -/
noncomputable def gainPrimitiveInv (φ : ℝ → ℝ) (s₀ y : ℝ) : ℝ :=
  max s₀ (sInf {s ∈ Set.Ici s₀ | y ≤ gainPrimitive φ s₀ s})

/-- Definitional unfolding of `gainPrimitiveInv`. -/
theorem gainPrimitiveInv_def (φ : ℝ → ℝ) (s₀ y : ℝ) :
    gainPrimitiveInv φ s₀ y = max s₀ (sInf {s ∈ Set.Ici s₀ | y ≤ gainPrimitive φ s₀ s}) := rfl

/-- Unconditional lower bound `s₀ ≤ gainPrimitiveInv φ s₀ y`. -/
theorem le_gainPrimitiveInv (φ : ℝ → ℝ) (s₀ y : ℝ) : s₀ ≤ gainPrimitiveInv φ s₀ y := le_max_left _ _

/-- Direct evaluation principle: if `t ≥ s₀` satisfies `gainPrimitive φ s₀ t = y` for continuous
positive `φ`, then `gainPrimitiveInv φ s₀ y = t`. -/
theorem gainPrimitiveInv_eq_of_gainPrimitive_eq {φ : ℝ → ℝ} {s₀ y t : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (hφ_pos : ∀ x ≥ s₀, 0 < φ x)
    (ht : s₀ ≤ t) (heq : gainPrimitive φ s₀ t = y) : gainPrimitiveInv φ s₀ y = t := by
  have hleast : IsLeast {s ∈ Set.Ici s₀ | y ≤ gainPrimitive φ s₀ s} t :=
    ⟨⟨ht, heq.symm.le⟩,
      fun _ hs ↦ ((strictMonoOn_gainPrimitive hφ hφ_pos).le_iff_le ht hs.1).mp (heq.trans_le hs.2)⟩
  rw [gainPrimitiveInv_def, hleast.csInf_eq, max_eq_right ht]

/-- Left-inverse identity `gainPrimitiveInv φ s₀ (gainPrimitive φ s₀ s) = s` on `[s₀, +∞)`. -/
@[simp] theorem gainPrimitiveInv_gainPrimitive {φ : ℝ → ℝ} {s₀ s : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (hφ_pos : ∀ x ≥ s₀, 0 < φ x) (hs : s₀ ≤ s) :
    gainPrimitiveInv φ s₀ (gainPrimitive φ s₀ s) = s :=
  gainPrimitiveInv_eq_of_gainPrimitive_eq hφ hφ_pos hs rfl

/-- At `y = 0`, `gainPrimitiveInv φ s₀ 0 = s₀` for continuous strictly positive `φ`. -/
@[simp] theorem gainPrimitiveInv_zero {φ : ℝ → ℝ} {s₀ : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (hφ_pos : ∀ x ≥ s₀, 0 < φ x) :
    gainPrimitiveInv φ s₀ 0 = s₀ :=
  gainPrimitiveInv_eq_of_gainPrimitive_eq hφ hφ_pos le_rfl (gainPrimitive_self φ s₀)

/-- Right-inverse identity `gainPrimitive φ s₀ (gainPrimitiveInv φ s₀ y) = y` whenever `0 ≤ y` and
`y ≤ gainPrimitive φ s₀ b` for some `b ≥ s₀`. -/
theorem gainPrimitive_gainPrimitiveInv_of_exists_le {φ : ℝ → ℝ} {s₀ y : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (hφ_pos : ∀ x ≥ s₀, 0 < φ x) (hy : 0 ≤ y)
    (hb : ∃ b ≥ s₀, y ≤ gainPrimitive φ s₀ b) :
    gainPrimitive φ s₀ (gainPrimitiveInv φ s₀ y) = y := by
  rcases hb with ⟨b, hb_ge, hyb⟩
  rcases intermediate_value_Icc hb_ge ((continuousOn_gainPrimitive hφ).mono Icc_subset_Ici_self)
    ⟨by simpa using hy, hyb⟩ with ⟨t, ht, hft⟩
  rw [gainPrimitiveInv_eq_of_gainPrimitive_eq hφ hφ_pos ht.1 hft, hft]

/-- Right-inverse identity `gainPrimitive φ s₀ (gainPrimitiveInv φ s₀ y) = y` under the improper
integral condition `ENNReal.ofReal y < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ x)`. -/
theorem gainPrimitive_gainPrimitiveInv {φ : ℝ → ℝ} {s₀ y : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (hφ_pos : ∀ x ≥ s₀, 0 < φ x) (hy : 0 ≤ y)
    (hint : ENNReal.ofReal y < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ x)) :
    gainPrimitive φ s₀ (gainPrimitiveInv φ s₀ y) = y := by
  rcases (ofReal_lt_lintegral_iff_exists_lt_gainPrimitive hφ hφ_pos hy).mp hint with ⟨b, hb, hyb⟩
  exact gainPrimitive_gainPrimitiveInv_of_exists_le hφ hφ_pos hy ⟨b, hb.le, hyb.le⟩

/-- Strict lower bound `s₀ < gainPrimitiveInv φ s₀ y` when `0 < y` lies below the improper integral
of `φ`. -/
theorem lt_gainPrimitiveInv {φ : ℝ → ℝ} {s₀ y : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (hφ_pos : ∀ x ≥ s₀, 0 < φ x) (hy : 0 < y)
    (hint : ENNReal.ofReal y < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ x)) :
    s₀ < gainPrimitiveInv φ s₀ y :=
  lt_of_le_of_ne (le_gainPrimitiveInv φ s₀ y) fun heq ↦ by
    have hval := gainPrimitive_gainPrimitiveInv hφ hφ_pos hy.le hint
    rw [← heq, gainPrimitive_self] at hval; linarith

/-- Galois equivalence `gainPrimitiveInv φ s₀ y ≤ s ↔ y ≤ gainPrimitive φ s₀ s` for `s ≥ s₀`. -/
theorem gainPrimitiveInv_le_iff {φ : ℝ → ℝ} {s₀ y s : ℝ}
    (hφ : ContinuousOn φ (Set.Ici s₀)) (hφ_pos : ∀ x ≥ s₀, 0 < φ x) (hy : 0 ≤ y)
    (hint : ENNReal.ofReal y < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ x)) (hs : s₀ ≤ s) :
    gainPrimitiveInv φ s₀ y ≤ s ↔ y ≤ gainPrimitive φ s₀ s := by
  rw [← (strictMonoOn_gainPrimitive hφ hφ_pos).le_iff_le (le_gainPrimitiveInv φ s₀ y) hs,
    gainPrimitive_gainPrimitiveInv hφ hφ_pos hy hint]

end GainPrimitives

/-! ### 3. Bi-Exponent Time-Varying Fixed-Time Lyapunov Comparison -/

section LyapunovComparison

/-- Explicit two-stage fixed-time settling upper bound
`F₁⁻¹ (F₁ (F₂⁻¹ (1 / (m₂ * (ϑ₂ - 1)))) + 1 / (m₁ * (1 - ϑ₁)))`. -/
noncomputable def lyapunovSettlingBound (φ₁ φ₂ : ℝ → ℝ) (s₀ m₁ m₂ ϑ₁ ϑ₂ : ℝ) : ℝ :=
  gainPrimitiveInv φ₁ s₀
    (gainPrimitive φ₁ s₀ (gainPrimitiveInv φ₂ s₀ (1 / (m₂ * (ϑ₂ - 1)))) + 1 / (m₁ * (1 - ϑ₁)))

/-- Definitional unfolding of `lyapunovSettlingBound`. -/
theorem lyapunovSettlingBound_def (φ₁ φ₂ : ℝ → ℝ) (s₀ m₁ m₂ ϑ₁ ϑ₂ : ℝ) :
    lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂ = gainPrimitiveInv φ₁ s₀
      (gainPrimitive φ₁ s₀ (gainPrimitiveInv φ₂ s₀ (1 / (m₂ * (ϑ₂ - 1)))) +
        1 / (m₁ * (1 - ϑ₁))) := rfl

/-- Strict inequality `s₀ < lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂` under gain positivity and
the improper-integral bound on `φ₁`. -/
theorem lt_lyapunovSettlingBound {φ₁ φ₂ : ℝ → ℝ} {s₀ m₁ m₂ ϑ₁ ϑ₂ : ℝ}
    (hm₁ : 0 < m₁) (hϑ₁ : ϑ₁ < 1)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₁_pos : ∀ s ≥ s₀, 0 < φ₁ s)
    (hint₁ : ENNReal.ofReal
      (gainPrimitive φ₁ s₀ (gainPrimitiveInv φ₂ s₀ (1 / (m₂ * (ϑ₂ - 1)))) +
        1 / (m₁ * (1 - ϑ₁))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₁ x)) :
    s₀ < lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂ :=
  lt_gainPrimitiveInv hφ₁ hφ₁_pos
    (add_pos_of_nonneg_of_pos
      (gainPrimitive_nonneg (fun x hx ↦ (hφ₁_pos x hx).le) (le_gainPrimitiveInv φ₂ s₀ _))
      (one_div_pos.mpr (mul_pos hm₁ (sub_pos.mpr hϑ₁)))) hint₁

private lemma le_of_hasDerivWithinAt_nonpos_Icc {f : ℝ → ℝ} (f' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ s ∈ Set.Ico a b, HasDerivWithinAt f (f' s) (Set.Ici s) s)
    (hle : ∀ s ∈ Set.Ico a b, f' s ≤ 0) : f b ≤ f a := by
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := f') (δ := f a) (K := 0)
    (ε := 0) (a := a) (b := b) hf (fun s hs _ hr ↦ (hfd s hs).liminf_right_slope_le hr) le_rfl
    (fun s hs ↦ by simpa using hle s hs) b ⟨hab, le_rfl⟩
  simpa [gronwallBound_ε0] using h

/-- Antitonicity of a nonnegative continuous curve `V` on `[s₀, +∞)` whose right-hand derivative is
nonpositive at every `s > s₀` where `0 < V s`. -/
theorem antitoneOn_of_pos_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {s₀ : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici s₀)) (hV_nn : ∀ s ≥ s₀, 0 ≤ V s)
    (hVd : ∀ s > s₀, 0 < V s → HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hle : ∀ s > s₀, 0 < V s → V' s ≤ 0) : AntitoneOn V (Set.Ici s₀) := by
  intro a ha b _hb hab
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {t ∈ Set.Icc a b | V t ≤ V a}
  have hV_Icc : ContinuousOn V (Set.Icc a b) := hV_cont.mono fun _ ht ↦ ha.trans ht.1
  have hS_closed : IsClosed S := hV_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, le_rfl⟩ ⟨b, fun _ ht ↦ ht.1.2⟩
  have htstar_lt : tstar < b := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hpos_Ioc : ∀ t ∈ Set.Ioc tstar b, 0 < V t := fun t ht ↦ by
    have hnot_mem : t ∉ S := fun hm ↦ (not_le_of_gt ht.1) (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ hm)
    exact (hV_nn a ha).trans_lt (not_le.mp fun hle_vt ↦
      hnot_mem ⟨⟨hmem.1.1.trans ht.1.le, ht.2⟩, hle_vt⟩)
  have hVb_le_Vc : ∀ c ∈ Set.Ioo tstar b, V b ≤ V c := fun c hc ↦
    le_of_hasDerivWithinAt_nonpos_Icc V' hc.2.le
      (hV_cont.mono fun _ ht ↦ ha.trans (hmem.1.1.trans (hc.1.le.trans ht.1)))
      (fun s hs ↦ hVd s (ha.trans_lt (hmem.1.1.trans_lt (hc.1.trans_le hs.1)))
        (hpos_Ioc s ⟨hc.1.trans_le hs.1, hs.2.le⟩))
      (fun s hs ↦ hle s (ha.trans_lt (hmem.1.1.trans_lt (hc.1.trans_le hs.1)))
        (hpos_Ioc s ⟨hc.1.trans_le hs.1, hs.2.le⟩))
  have hcont_right : ContinuousWithinAt V (Set.Ioo tstar b) tstar :=
    (hV_Icc tstar hmem.1).mono fun _ ht ↦ ⟨hmem.1.1.trans ht.1.le, ht.2.le⟩
  have hne : (𝓝[Set.Ioo tstar b] tstar).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT htstar_lt]; infer_instance
  linarith [hmem.2, ge_of_tendsto hcont_right (eventually_nhdsWithin_of_forall hVb_le_Vc)]

/-- **Scalar bi-exponent time-varying fixed-time Lyapunov comparison**:
if `V : ℝ → ℝ` is continuous and nonnegative on `[s₀, +∞)` satisfying the right-hand differential
inequality `V'(s) ≤ -m₁ * φ₁(s) * (V s) ^ ϑ₁ - m₂ * φ₂(s) * (V s) ^ ϑ₂` when `s > s₀` and `0 < V s`
under the improper-integral reachability conditions, then `V` is antitone on `[s₀, +∞)` and
vanishes for all `s ≥ lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂`. -/
theorem fixedTime_scalar_lyapunov_eq_zero {V V' φ₁ φ₂ : ℝ → ℝ} {s₀ m₁ m₂ ϑ₁ ϑ₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hϑ₁_lt : ϑ₁ < 1) (hϑ₂_gt : 1 < ϑ₂)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hφ₁_pos : ∀ s ≥ s₀, 0 < φ₁ s) (hφ₂_pos : ∀ s ≥ s₀, 0 < φ₂ s)
    (hint₂ : ENNReal.ofReal (1 / (m₂ * (ϑ₂ - 1))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₂ x))
    (hint₁ : ENNReal.ofReal
      (gainPrimitive φ₁ s₀ (gainPrimitiveInv φ₂ s₀ (1 / (m₂ * (ϑ₂ - 1)))) +
        1 / (m₁ * (1 - ϑ₁))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₁ x))
    (hV_cont : ContinuousOn V (Set.Ici s₀)) (hV_nn : ∀ s ≥ s₀, 0 ≤ V s)
    (hVd : ∀ s > s₀, 0 < V s → HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (h_odi : ∀ s > s₀, 0 < V s → V' s ≤ -m₁ * φ₁ s * (V s) ^ ϑ₁ - m₂ * φ₂ s * (V s) ^ ϑ₂) :
    AntitoneOn V (Set.Ici s₀) ∧ ∀ s ≥ lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂, V s = 0 := by
  have hanti : AntitoneOn V (Set.Ici s₀) := antitoneOn_of_pos_hasDerivWithinAt_nonpos
    hV_cont hV_nn hVd fun s hs hVs ↦ by
      linarith [h_odi s hs hVs,
        mul_pos (mul_pos hm₁ (hφ₁_pos s hs.le)) (Real.rpow_pos_of_pos hVs ϑ₁),
        mul_pos (mul_pos hm₂ (hφ₂_pos s hs.le)) (Real.rpow_pos_of_pos hVs ϑ₂)]
  refine ⟨hanti, ?_⟩
  let y₂ : ℝ := 1 / (m₂ * (ϑ₂ - 1))
  have hy₂_pos : 0 < y₂ := one_div_pos.mpr (mul_pos hm₂ (sub_pos.mpr hϑ₂_gt))
  set T₁ : ℝ := gainPrimitiveInv φ₂ s₀ y₂
  have hT₁_gt : s₀ < T₁ := lt_gainPrimitiveInv hφ₂ hφ₂_pos hy₂_pos hint₂
  have hF₂_T₁ := gainPrimitive_gainPrimitiveInv hφ₂ hφ₂_pos hy₂_pos.le hint₂
  have hVT₁_le_one : V T₁ ≤ 1 := by
    by_contra hgt_one; push Not at hgt_one
    have hV_gt_one : ∀ s ∈ Set.Icc s₀ T₁, 1 < V s := fun s hs ↦
      hgt_one.trans_le (hanti hs.1 hT₁_gt.le hs.2)
    let h₁ : ℝ → ℝ := fun s ↦ m₂ * (ϑ₂ - 1) * gainPrimitive φ₂ s₀ s - (V s) ^ (1 - ϑ₂)
    let h₁' : ℝ → ℝ := fun s ↦ m₂ * (ϑ₂ - 1) * φ₂ s - V' s * (1 - ϑ₂) * (V s) ^ (1 - ϑ₂ - 1)
    have hh₁_cont : ContinuousOn h₁ (Set.Icc s₀ T₁) :=
      (continuousOn_const.mul ((continuousOn_gainPrimitive hφ₂).mono Icc_subset_Ici_self)).sub
        ((hV_cont.mono Icc_subset_Ici_self).rpow_const fun s hs ↦
          Or.inl (zero_lt_one.trans (hV_gt_one s hs)).ne')
    have hh₁_le : ∀ c ∈ Set.Ioo s₀ T₁, h₁ T₁ ≤ h₁ c := fun c hc ↦ by
      refine le_of_hasDerivWithinAt_nonpos_Icc h₁' hc.2.le
        (hh₁_cont.mono fun _ hs ↦ ⟨hc.1.le.trans hs.1, hs.2⟩) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hs_gt : s₀ < s := hc.1.trans_le hs.1
        have hVs_pos : 0 < V s := zero_lt_one.trans (hV_gt_one s ⟨hs_gt.le, hs.2.le⟩)
        exact ((hasDerivAt_gainPrimitive hφ₂ hs_gt).hasDerivWithinAt.const_mul
          (m₂ * (ϑ₂ - 1))).sub ((hVd s hs_gt hVs_pos).rpow_const (Or.inl hVs_pos.ne'))
      · have hs_gt : s₀ < s := hc.1.trans_le hs.1
        have hVs_pos : 0 < V s := zero_lt_one.trans (hV_gt_one s ⟨hs_gt.le, hs.2.le⟩)
        have ht1_nn := mul_nonneg (mul_nonneg hm₁.le (hφ₁_pos s hs_gt.le).le)
          (Real.rpow_nonneg hVs_pos.le ϑ₁)
        have hVp_le : V' s ≤ -m₂ * φ₂ s * (V s) ^ ϑ₂ := by linarith [h_odi s hs_gt hVs_pos]
        have hmul_pos := mul_pos (sub_pos.mpr hϑ₂_gt) (Real.rpow_pos_of_pos hVs_pos (1 - ϑ₂ - 1))
        have hrpow_cancel : (V s) ^ ϑ₂ * (V s) ^ (1 - ϑ₂ - 1) = 1 := by
          rw [← Real.rpow_add hVs_pos, show ϑ₂ + (1 - ϑ₂ - 1) = 0 by ring, Real.rpow_zero]
        have hbound := mul_le_mul_of_nonneg_right hVp_le hmul_pos.le
        have heq : (-m₂ * φ₂ s * (V s) ^ ϑ₂) * ((ϑ₂ - 1) * (V s) ^ (1 - ϑ₂ - 1)) =
            -m₂ * (ϑ₂ - 1) * φ₂ s := by linear_combination -m₂ * (ϑ₂ - 1) * φ₂ s * hrpow_cancel
        change m₂ * (ϑ₂ - 1) * φ₂ s - V' s * (1 - ϑ₂) * (V s) ^ (1 - ϑ₂ - 1) ≤ 0; linarith
    have hcont_s₀ : ContinuousWithinAt h₁ (Set.Ioo s₀ T₁) s₀ :=
      (hh₁_cont s₀ ⟨le_rfl, hT₁_gt.le⟩).mono fun _ hs ↦ ⟨hs.1.le, hs.2.le⟩
    have hne_s₀ : (𝓝[Set.Ioo s₀ T₁] s₀).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hT₁_gt]; infer_instance
    have hh₁_T₁_le := ge_of_tendsto hcont_s₀ (eventually_nhdsWithin_of_forall hh₁_le)
    have hh₁_s₀_neg : h₁ s₀ < 0 := by
      simp only [h₁, gainPrimitive_self, mul_zero, zero_sub, neg_lt_zero]
      exact Real.rpow_pos_of_pos (zero_lt_one.trans (hV_gt_one s₀ ⟨le_rfl, hT₁_gt.le⟩)) _
    have hprod : m₂ * (ϑ₂ - 1) * gainPrimitive φ₂ s₀ T₁ = 1 := by
      rw [hF₂_T₁]; dsimp only [y₂]; field_simp [hm₂.ne', (sub_pos.mpr hϑ₂_gt).ne']
    have hrpow_lt_one := Real.rpow_lt_one_of_one_lt_of_neg hgt_one (sub_neg.mpr hϑ₂_gt)
    change _ at hh₁_T₁_le; dsimp only [h₁] at hh₁_T₁_le; linarith
  set T_bound : ℝ := lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂
  have hTb_ge_s₀ : s₀ ≤ T_bound := le_gainPrimitiveInv φ₁ s₀ _
  have hterm₁_pos : 0 < 1 / (m₁ * (1 - ϑ₁)) := one_div_pos.mpr (mul_pos hm₁ (sub_pos.mpr hϑ₁_lt))
  have hy₁_pos := add_pos (gainPrimitive_pos hφ₁ hφ₁_pos hT₁_gt) hterm₁_pos
  have hF₁_Tb : gainPrimitive φ₁ s₀ T_bound = gainPrimitive φ₁ s₀ T₁ + 1 / (m₁ * (1 - ϑ₁)) :=
    gainPrimitive_gainPrimitiveInv hφ₁ hφ₁_pos hy₁_pos.le hint₁
  have hT₁_lt_Tb : T₁ < T_bound :=
    ((strictMonoOn_gainPrimitive hφ₁ hφ₁_pos).lt_iff_lt hT₁_gt.le hTb_ge_s₀).mp
      (by linarith [hF₁_Tb])
  have hVTb_zero : V T_bound = 0 := by
    refine le_antisymm ?_ (hV_nn T_bound hTb_ge_s₀)
    by_contra hVTb_pos; push Not at hVTb_pos
    have hV_pos_Icc : ∀ s ∈ Set.Icc T₁ T_bound, 0 < V s := fun s hs ↦
      hVTb_pos.trans_le (hanti (hT₁_gt.le.trans hs.1) hTb_ge_s₀ hs.2)
    let h₂ : ℝ → ℝ := fun s ↦
      (V s) ^ (1 - ϑ₁) + m₁ * (1 - ϑ₁) * (gainPrimitive φ₁ s₀ s - gainPrimitive φ₁ s₀ T₁)
    let h₂' : ℝ → ℝ := fun s ↦
      V' s * (1 - ϑ₁) * (V s) ^ (1 - ϑ₁ - 1) + m₁ * (1 - ϑ₁) * φ₁ s
    have hsub_Ici : Set.Icc T₁ T_bound ⊆ Set.Ici s₀ := fun _ hs ↦ hT₁_gt.le.trans hs.1
    have hh₂_cont : ContinuousOn h₂ (Set.Icc T₁ T_bound) :=
      ((hV_cont.mono hsub_Ici).rpow_const fun s hs ↦ Or.inl (hV_pos_Icc s hs).ne').add
        (continuousOn_const.mul (((continuousOn_gainPrimitive hφ₁).mono hsub_Ici).sub
          continuousOn_const))
    have hh₂_Tb_le_T₁ : h₂ T_bound ≤ h₂ T₁ := by
      refine le_of_hasDerivWithinAt_nonpos_Icc h₂' hT₁_lt_Tb.le hh₂_cont (fun s hs ↦ ?_)
        (fun s hs ↦ ?_)
      · have hs_gt : s₀ < s := hT₁_gt.trans_le hs.1
        have hVs_pos : 0 < V s := hV_pos_Icc s ⟨hs.1, hs.2.le⟩
        exact ((hVd s hs_gt hVs_pos).rpow_const (Or.inl hVs_pos.ne')).add
          (((hasDerivAt_gainPrimitive hφ₁ hs_gt).hasDerivWithinAt.sub_const _).const_mul
            (m₁ * (1 - ϑ₁)))
      · have hs_gt : s₀ < s := hT₁_gt.trans_le hs.1
        have hVs_pos : 0 < V s := hV_pos_Icc s ⟨hs.1, hs.2.le⟩
        have ht2_nn := mul_nonneg (mul_nonneg hm₂.le (hφ₂_pos s hs_gt.le).le)
          (Real.rpow_nonneg hVs_pos.le ϑ₂)
        have hVp_le : V' s ≤ -m₁ * φ₁ s * (V s) ^ ϑ₁ := by linarith [h_odi s hs_gt hVs_pos]
        have hmul_pos := mul_pos (sub_pos.mpr hϑ₁_lt) (Real.rpow_pos_of_pos hVs_pos (1 - ϑ₁ - 1))
        have hrpow_cancel : (V s) ^ ϑ₁ * (V s) ^ (1 - ϑ₁ - 1) = 1 := by
          rw [← Real.rpow_add hVs_pos, show ϑ₁ + (1 - ϑ₁ - 1) = 0 by ring, Real.rpow_zero]
        have hbound := mul_le_mul_of_nonneg_right hVp_le hmul_pos.le
        have heq : (-m₁ * φ₁ s * (V s) ^ ϑ₁) * ((1 - ϑ₁) * (V s) ^ (1 - ϑ₁ - 1)) =
            -m₁ * (1 - ϑ₁) * φ₁ s := by linear_combination -m₁ * (1 - ϑ₁) * φ₁ s * hrpow_cancel
        change V' s * (1 - ϑ₁) * (V s) ^ (1 - ϑ₁ - 1) + m₁ * (1 - ϑ₁) * φ₁ s ≤ 0; linarith
    have hh₂_T₁_le_one : h₂ T₁ ≤ 1 := by
      have hrpow_le := Real.rpow_le_rpow (hV_nn T₁ hT₁_gt.le) hVT₁_le_one (sub_pos.mpr hϑ₁_lt).le
      rw [Real.one_rpow] at hrpow_le; simpa [h₂] using hrpow_le
    have hprod : m₁ * (1 - ϑ₁) * (gainPrimitive φ₁ s₀ T_bound - gainPrimitive φ₁ s₀ T₁) = 1 := by
      have hdiff : gainPrimitive φ₁ s₀ T_bound - gainPrimitive φ₁ s₀ T₁ =
          1 / (m₁ * (1 - ϑ₁)) := by linarith [hF₁_Tb]
      rw [hdiff]; field_simp [hm₁.ne', (sub_pos.mpr hϑ₁_lt).ne']
    have hrpow_pos : 0 < (V T_bound) ^ (1 - ϑ₁) := Real.rpow_pos_of_pos hVTb_pos _
    dsimp only [h₂] at hh₂_Tb_le_T₁; linarith
  exact fun s hs ↦ le_antisymm ((hanti hTb_ge_s₀ (hTb_ge_s₀.trans hs) hs).trans_eq hVTb_zero)
    (hV_nn s (hTb_ge_s₀.trans hs))

/-- Total derivative `∂L/∂s (s, x) + (∂L/∂x (s, x)) wDot` of `L : ℝ × H → ℝ` at `(s, x)`. -/
noncomputable def lyapunovTotalDeriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : ℝ × H → ℝ) (s : ℝ) (x wDot : H) : ℝ :=
  deriv (fun t ↦ L (t, x)) s + fderiv ℝ (fun y ↦ L (s, y)) x wDot

/-- Definitional unfolding of `lyapunovTotalDeriv`. -/
theorem lyapunovTotalDeriv_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : ℝ × H → ℝ) (s : ℝ) (x wDot : H) : lyapunovTotalDeriv L s x wDot =
      deriv (fun t ↦ L (t, x)) s + fderiv ℝ (fun y ↦ L (s, y)) x wDot := rfl

/-- Chain rule for `t ↦ L (t, w t)` via `lyapunovTotalDeriv`. -/
theorem hasDerivAt_comp_lyapunovTotalDeriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : ℝ × H → ℝ} {w : ℝ → H} {s : ℝ} {wDot : H}
    (hL : DifferentiableAt ℝ L (s, w s)) (hw : HasDerivAt w wDot s) :
    HasDerivAt (fun t ↦ L (t, w t)) (lyapunovTotalDeriv L s (w s) wDot) s := by
  let D := fderiv ℝ L (s, w s)
  have hL_fderiv : HasFDerivAt L D (s, w s) := hL.hasFDerivAt
  have hcomp := hL_fderiv.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hw)
  have h_time : deriv (fun t ↦ L (t, w s)) s = D (1, 0) :=
    (hL_fderiv.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (w s)))).deriv
  have h_space : fderiv ℝ (fun y ↦ L (s, y)) (w s) wDot = D (0, wDot) := by
    have hy : HasFDerivAt (fun y : H ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ H) (w s) :=
      (hasFDerivAt_const s (w s)).prodMk (hasFDerivAt_id (w s))
    have hcy : fderiv ℝ (fun y ↦ L (s, y)) (w s) = D.comp (ContinuousLinearMap.inr ℝ ℝ H) :=
      (hL_fderiv.comp (w s) hy).fderiv
    rw [hcy]; rfl
  refine hcomp.congr_deriv ?_
  rw [lyapunovTotalDeriv_def, h_time, h_space, ← map_add]; congr 1; ext <;> simp

/-- **Bivariate `C¹` fixed-time Lyapunov comparison**:
if `w` is a forward trajectory of `vf` on `[s₀, +∞)` and `L : ℝ × H → ℝ` is `C¹` and nonnegative on
`[s₀, +∞) × H` satisfying the bi-exponent time-varying total-derivative inequality for `s > s₀`,
then there exists `T > s₀` with `T ≤ lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂` such that
`L (s, w s) = 0` for all `s ≥ T`. -/
theorem fixedTime_lyapunov_comparison {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {vf : ℝ → H → H} {L : ℝ × H → ℝ} {φ₁ φ₂ : ℝ → ℝ} {s₀ m₁ m₂ ϑ₁ ϑ₂ : ℝ} {w₀ : H} {w : ℝ → H}
    (hw : IsForwardTrajectory vf s₀ w₀ w) (hL_diff : ContDiffOn ℝ 1 L (Set.Ici s₀ ×ˢ Set.univ))
    (hL_nn : ∀ s ≥ s₀, ∀ x : H, 0 ≤ L (s, x))
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hϑ₁_lt : ϑ₁ < 1) (hϑ₂_gt : 1 < ϑ₂)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hφ₁_pos : ∀ s ≥ s₀, 0 < φ₁ s) (hφ₂_pos : ∀ s ≥ s₀, 0 < φ₂ s)
    (hint₂ : ENNReal.ofReal (1 / (m₂ * (ϑ₂ - 1))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₂ x))
    (hint₁ : ENNReal.ofReal
      (gainPrimitive φ₁ s₀ (gainPrimitiveInv φ₂ s₀ (1 / (m₂ * (ϑ₂ - 1)))) +
        1 / (m₁ * (1 - ϑ₁))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₁ x))
    (h_odi : ∀ s > s₀, lyapunovTotalDeriv L s (w s) (vf s (w s)) ≤
      -m₁ * φ₁ s * (L (s, w s)) ^ ϑ₁ - m₂ * φ₂ s * (L (s, w s)) ^ ϑ₂) :
    ∃ T > s₀, T ≤ lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂ ∧ ∀ s ≥ T, L (s, w s) = 0 := by
  have hTb_gt := lt_lyapunovSettlingBound hm₁ hϑ₁_lt hφ₁ hφ₁_pos hint₁
  have hV_cont : ContinuousOn (fun s ↦ L (s, w s)) (Set.Ici s₀) :=
    hL_diff.continuousOn.comp (continuousOn_id.prodMk hw.continuousOn) fun _ hs ↦ ⟨hs, trivial⟩
  have hVd : ∀ s > s₀, 0 < L (s, w s) → HasDerivWithinAt (fun t ↦ L (t, w t))
      (lyapunovTotalDeriv L s (w s) (vf s (w s))) (Set.Ici s) s := fun s hs _ ↦ by
    have hmem : Set.Ici s₀ ×ˢ (Set.univ : Set H) ∈ 𝓝 (s, w s) :=
      mem_nhds_prod_iff.mpr ⟨_, Ici_mem_nhds hs, _, univ_mem, Subset.rfl⟩
    exact (hasDerivAt_comp_lyapunovTotalDeriv
      ((hL_diff.contDiffAt hmem).differentiableAt one_ne_zero) (hw.hasDerivAt hs)).hasDerivWithinAt
  exact ⟨lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂, hTb_gt, le_rfl,
    (fixedTime_scalar_lyapunov_eq_zero hm₁ hm₂ hϑ₁_lt hϑ₂_gt hφ₁ hφ₂ hφ₁_pos hφ₂_pos
      hint₂ hint₁ hV_cont (fun s hs ↦ hL_nn s hs (w s)) hVd (fun s hs _ ↦ h_odi s hs)).2⟩

/-- Right-hand derivative of `t ↦ ‖w t - wStar‖ ^ 2 / 2` along a forward trajectory. -/
theorem hasDerivWithinAt_half_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {vf : ℝ → H → H} {s₀ s : ℝ} {w₀ wStar : H} {w : ℝ → H}
    (hw : IsForwardTrajectory vf s₀ w₀ w) (hs : s₀ ≤ s) :
    HasDerivWithinAt (fun t ↦ ‖w t - wStar‖ ^ 2 / 2) ⟪w s - wStar, vf s (w s)⟫ (Set.Ici s) s := by
  have hsub := (hw.hasDerivWithinAt_Ici hs).sub_const wStar
  have hsq : HasDerivWithinAt (fun t ↦ ‖w t - wStar‖ ^ 2)
      (⟪w s - wStar, vf s (w s)⟫ + ⟪vf s (w s), w s - wStar⟫) (Set.Ici s) s := by
    simpa only [real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hsub hsub
  exact (hsq.div_const 2).congr_deriv (by rw [real_inner_comm (vf s (w s)) (w s - wStar)]; ring)

/-- **Quadratic Lyapunov criterion for fixed-time stability**:
on a real inner product space `H`, if `wStar` is an equilibrium after `s₀` and along every forward
trajectory `w` the inner-product dissipation inequality holds whenever `s > s₀` and `w s ≠ wStar`,
then `IsFixedTimeStableAt vf s₀ wStar` holds and every forward trajectory reaches `wStar` by
`lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂`. -/
theorem isFixedTimeStableAt_of_half_norm_sq_odi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {vf : ℝ → H → H} {φ₁ φ₂ : ℝ → ℝ} {s₀ m₁ m₂ ϑ₁ ϑ₂ : ℝ} {wStar : H}
    (heq : IsEquilibriumAfter vf s₀ wStar)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hϑ₁_lt : ϑ₁ < 1) (hϑ₂_gt : 1 < ϑ₂)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hφ₁_pos : ∀ s ≥ s₀, 0 < φ₁ s) (hφ₂_pos : ∀ s ≥ s₀, 0 < φ₂ s)
    (hint₂ : ENNReal.ofReal (1 / (m₂ * (ϑ₂ - 1))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₂ x))
    (hint₁ : ENNReal.ofReal
      (gainPrimitive φ₁ s₀ (gainPrimitiveInv φ₂ s₀ (1 / (m₂ * (ϑ₂ - 1)))) +
        1 / (m₁ * (1 - ϑ₁))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₁ x))
    (h_dissip : ∀ (w₀ : H) (w : ℝ → H), IsForwardTrajectory vf s₀ w₀ w →
      ∀ s > s₀, w s ≠ wStar → ⟪w s - wStar, vf s (w s)⟫ ≤
        -m₁ * φ₁ s * (‖w s - wStar‖ ^ 2 / 2) ^ ϑ₁ -
          m₂ * φ₂ s * (‖w s - wStar‖ ^ 2 / 2) ^ ϑ₂) :
    IsFixedTimeStableAt vf s₀ wStar ∧ ∀ (w₀ : H) (w : ℝ → H), IsForwardTrajectory vf s₀ w₀ w →
      ∀ s ≥ lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂, w s = wStar := by
  have h_traj : ∀ (w₀ : H) (w : ℝ → H), IsForwardTrajectory vf s₀ w₀ w →
      (∀ s ≥ s₀, ‖w s - wStar‖ ≤ ‖w₀ - wStar‖) ∧
        (∀ s ≥ lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂, w s = wStar) := by
    intro w₀ w hw
    let V : ℝ → ℝ := fun t ↦ ‖w t - wStar‖ ^ 2 / 2
    have hV_cont : ContinuousOn V (Set.Ici s₀) :=
      (((hw.continuousOn.sub continuousOn_const).norm).pow 2).div_const 2
    have hcomp := fixedTime_scalar_lyapunov_eq_zero hm₁ hm₂ hϑ₁_lt hϑ₂_gt
      hφ₁ hφ₂ hφ₁_pos hφ₂_pos hint₂ hint₁ hV_cont (fun _ _ ↦ by positivity)
      (fun s hs _ ↦ hasDerivWithinAt_half_norm_sub_sq hw hs.le)
      (fun s hs hVs ↦ h_dissip w₀ w hw s hs fun heq_w ↦ by simp [V, heq_w] at hVs)
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hle_V : ‖w s - wStar‖ ^ 2 / 2 ≤ ‖w₀ - wStar‖ ^ 2 / 2 := by
        simpa [V, hw.init_eq] using hcomp.1 self_mem_Ici hs hs
      exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
    · have hVs_zero : ‖w s - wStar‖ ^ 2 / 2 = 0 := hcomp.2 s hs
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  have hTb_gt := lt_lyapunovSettlingBound hm₁ hϑ₁_lt hφ₁ hφ₁_pos hint₁
  exact ⟨isFixedTimeStableAt_of_uniform_settling heq hTb_gt
    (fun w₀ w hw s hs ↦ (h_traj w₀ w hw).1 s hs.le)
    (fun w₀ w _ hw s hs ↦ (h_traj w₀ w hw).2 s hs),
    fun w₀ w hw s hs ↦ (h_traj w₀ w hw).2 s hs⟩

end LyapunovComparison

/-! ### 4. Explicit Gain Families and Closed-Form Settling Bounds -/

section ExplicitGainFamilies

/-- The improper integral of a positive constant gain `c > 0` on `(s₀, +∞)` equals `⊤`. -/
theorem lintegral_const_gain {s₀ c : ℝ} (hc : 0 < c) :
    ∫⁻ _x in Set.Ioi s₀, ENNReal.ofReal c = ⊤ := by
  rw [setLIntegral_const, Real.volume_Ioi]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'

/-- Gain primitive of a constant gain `c` anchored at `s₀`. -/
@[simp]
theorem gainPrimitive_const (c s₀ s : ℝ) : gainPrimitive (fun _ ↦ c) s₀ s = c * (s - s₀) := by
  rw [gainPrimitive_def, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Inverse gain primitive of a positive constant gain `c > 0` for `y ≥ 0`. -/
theorem gainPrimitiveInv_const {c : ℝ} (hc : 0 < c) (s₀ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    gainPrimitiveInv (fun _ ↦ c) s₀ y = s₀ + y / c :=
  gainPrimitiveInv_eq_of_gainPrimitive_eq continuousOn_const (fun _ _ ↦ hc)
    (by linarith [div_nonneg hy hc.le]) (by rw [gainPrimitive_const]; field_simp [hc.ne']; ring)

/-- Closed-form settling bound at `s₀ = 0` for constant gains `φ₁(s) = ϖ₀` and `φ₂(s) = ϱ₀`. -/
theorem lyapunovSettlingBound_const_const {ϖ₀ ϱ₀ m₁ m₂ ϑ₁ ϑ₂ : ℝ}
    (hϖ₀ : 0 < ϖ₀) (hϱ₀ : 0 < ϱ₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hϑ₁ : ϑ₁ < 1) (hϑ₂ : 1 < ϑ₂) :
    lyapunovSettlingBound (fun _ ↦ ϖ₀) (fun _ ↦ ϱ₀) 0 m₁ m₂ ϑ₁ ϑ₂ =
      1 / (ϖ₀ * m₁ * (1 - ϑ₁)) + 1 / (ϱ₀ * m₂ * (ϑ₂ - 1)) := by
  have hy₂_nn : 0 ≤ 1 / (m₂ * (ϑ₂ - 1)) := (one_div_pos.mpr (mul_pos hm₂ (sub_pos.mpr hϑ₂))).le
  have hy₁_nn : 0 ≤ ϖ₀ * (0 + 1 / (m₂ * (ϑ₂ - 1)) / ϱ₀ - 0) + 1 / (m₁ * (1 - ϑ₁)) := by
    have := (one_div_pos.mpr (mul_pos hm₁ (sub_pos.mpr hϑ₁))).le; simp only [zero_add, sub_zero]
    positivity
  rw [lyapunovSettlingBound_def, gainPrimitiveInv_const hϱ₀ 0 hy₂_nn,
    gainPrimitive_const, gainPrimitiveInv_const hϖ₀ 0 hy₁_nn]
  field_simp [hϖ₀.ne', hϱ₀.ne', hm₁.ne', hm₂.ne', (sub_pos.mpr hϑ₁).ne', (sub_pos.mpr hϑ₂).ne']
  ring

/-- Continuity of the harmonic gain `s ↦ c / (s + τ)` on `[0, +∞)` for `τ > 0`. -/
theorem continuousOn_harmonic_gain (c : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun s ↦ c / (s + τ)) (Set.Ici 0) :=
  continuousOn_const.div ((continuous_id.add continuous_const).continuousOn) fun _ hs ↦
    ne_of_gt (by linarith [mem_Ici.mp hs])

/-- Positivity of the harmonic gain `s ↦ c / (s + τ)` on `[0, +∞)` for `c > 0`, `τ > 0`. -/
theorem harmonic_gain_pos {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) {s : ℝ} (hs : 0 ≤ s) :
    0 < c / (s + τ) := div_pos hc (by linarith)

/-- Gain primitive of the harmonic gain `s ↦ c / (s + τ)` anchored at `0` for `s ≥ 0`. -/
theorem gainPrimitive_harmonic (c : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s) :
    gainPrimitive (fun x ↦ c / (x + τ)) 0 s = c * Real.log ((s + τ) / τ) := by
  let G : ℝ → ℝ := fun x ↦ c * Real.log ((x + τ) / τ)
  have hderiv : ∀ x ∈ uIcc 0 s, HasDerivAt G (c / (x + τ)) x := fun x hx ↦ by
    rw [uIcc_of_le hs] at hx; have hxτ : 0 < x + τ := by linarith [hx.1]
    have hd1 : HasDerivAt (fun u ↦ (u + τ) / τ) (1 / τ) x := by
      simpa using ((hasDerivAt_id x).add_const τ).div_const τ
    exact ((hd1.log (div_pos hxτ hτ).ne').const_mul c).congr_deriv (by field_simp [hτ.ne', hxτ.ne'])
  rw [gainPrimitive_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_of_continuousOn_Ici (continuousOn_harmonic_gain c hτ) le_rfl hs)]
  simp [G, hτ.ne']

/-- The improper integral of `s ↦ c / (s + τ)` (`c > 0`, `τ > 0`) on `(0, +∞)` equals `⊤`. -/
theorem lintegral_harmonic_gain {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (c / (x + τ)) = ⊤ := by
  by_contra hne_top
  let I := ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (c / (x + τ))
  let A : ℝ := I.toReal; have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  let s : ℝ := τ * Real.exp ((A + c) / c) - τ
  have hexp : 1 < Real.exp ((A + c) / c) := Real.one_lt_exp_iff.mpr (div_pos (by linarith) hc)
  have hs_pos : 0 < s := by change 0 < τ * Real.exp ((A + c) / c) - τ; nlinarith
  have hFs : A < gainPrimitive (fun x ↦ c / (x + τ)) 0 s := by
    rw [gainPrimitive_harmonic c hτ hs_pos.le,
      show (s + τ) / τ = Real.exp ((A + c) / c) by simp only [s]; field_simp [hτ.ne']; ring,
      Real.log_exp]
    linarith [show c * ((A + c) / c) = A + c by field_simp [hc.ne']]
  have hlt := (ofReal_lt_lintegral_iff_exists_lt_gainPrimitive (continuousOn_harmonic_gain c hτ)
    (fun _ hx ↦ harmonic_gain_pos hc hτ hx) hA_nn).mpr ⟨s, hs_pos, hFs⟩
  rw [ENNReal.ofReal_toReal hne_top] at hlt; exact lt_irrefl _ hlt

/-- Inverse gain primitive of `s ↦ c / (s + τ)` at `s₀ = 0` for `y ≥ 0`. -/
theorem gainPrimitiveInv_harmonic {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) {y : ℝ} (hy : 0 ≤ y) :
    gainPrimitiveInv (fun x ↦ c / (x + τ)) 0 y = τ * Real.exp (y / c) - τ := by
  have hs_nn : 0 ≤ τ * Real.exp (y / c) - τ := by nlinarith [Real.one_le_exp (div_nonneg hy hc.le)]
  refine gainPrimitiveInv_eq_of_gainPrimitive_eq
    (continuousOn_harmonic_gain c hτ) (fun _ hx ↦ harmonic_gain_pos hc hτ hx) hs_nn ?_
  rw [gainPrimitive_harmonic c hτ hs_nn,
    show (τ * Real.exp (y / c) - τ + τ) / τ = Real.exp (y / c) by field_simp [hτ.ne']; ring,
    Real.log_exp]
  field_simp [hc.ne']

/-- Closed-form settling bound at `s₀ = 0` for harmonic gains `φ₁(s) = ϖ₀ / (s + τ)` and
`φ₂(s) = ϱ₀ / (s + τ)`. -/
theorem lyapunovSettlingBound_harmonic_harmonic {ϖ₀ ϱ₀ τ m₁ m₂ ϑ₁ ϑ₂ : ℝ}
    (hϖ₀ : 0 < ϖ₀) (hϱ₀ : 0 < ϱ₀) (hτ : 0 < τ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hϑ₁ : ϑ₁ < 1) (hϑ₂ : 1 < ϑ₂) :
    lyapunovSettlingBound (fun s ↦ ϖ₀ / (s + τ)) (fun s ↦ ϱ₀ / (s + τ)) 0 m₁ m₂ ϑ₁ ϑ₂ =
      τ * Real.exp (1 / (ϖ₀ * m₁ * (1 - ϑ₁)) + 1 / (ϱ₀ * m₂ * (ϑ₂ - 1))) - τ := by
  have hy₂_nn : 0 ≤ 1 / (m₂ * (ϑ₂ - 1)) := (one_div_pos.mpr (mul_pos hm₂ (sub_pos.mpr hϑ₂))).le
  let T₁ := τ * Real.exp (1 / (m₂ * (ϑ₂ - 1)) / ϱ₀) - τ
  have hT₁_nn : 0 ≤ T₁ := by
    change 0 ≤ τ * Real.exp (1 / (m₂ * (ϑ₂ - 1)) / ϱ₀) - τ
    nlinarith [Real.one_le_exp (div_nonneg hy₂_nn hϱ₀.le)]
  have hF₁_T₁ : gainPrimitive (fun s ↦ ϖ₀ / (s + τ)) 0 T₁ = ϖ₀ * (1 / (m₂ * (ϑ₂ - 1)) / ϱ₀) := by
    rw [gainPrimitive_harmonic ϖ₀ hτ hT₁_nn, show (T₁ + τ) / τ =
      Real.exp (1 / (m₂ * (ϑ₂ - 1)) / ϱ₀) by simp only [T₁]; field_simp [hτ.ne']; ring,
      Real.log_exp]
  have hy₁_nn : 0 ≤ ϖ₀ * (1 / (m₂ * (ϑ₂ - 1)) / ϱ₀) + 1 / (m₁ * (1 - ϑ₁)) := by
    have := (one_div_pos.mpr (mul_pos hm₁ (sub_pos.mpr hϑ₁))).le; positivity
  rw [lyapunovSettlingBound_def, gainPrimitiveInv_harmonic hϱ₀ hτ hy₂_nn, hF₁_T₁,
    gainPrimitiveInv_harmonic hϖ₀ hτ hy₁_nn,
    show (ϖ₀ * (1 / (m₂ * (ϑ₂ - 1)) / ϱ₀) + 1 / (m₁ * (1 - ϑ₁))) / ϖ₀ =
      1 / (ϖ₀ * m₁ * (1 - ϑ₁)) + 1 / (ϱ₀ * m₂ * (ϑ₂ - 1)) by
        field_simp [hϖ₀.ne', hϱ₀.ne', hm₁.ne', hm₂.ne', (sub_pos.mpr hϑ₁).ne',
          (sub_pos.mpr hϑ₂).ne']; ring]

/-- Closed-form settling bound at `s₀ = 0` for mixed constant-harmonic gains `φ₁(s) = ϖ₀` and
`φ₂(s) = ϱ₀ / (s + τ)`. -/
theorem lyapunovSettlingBound_const_harmonic {ϖ₀ ϱ₀ τ m₁ m₂ ϑ₁ ϑ₂ : ℝ}
    (hϖ₀ : 0 < ϖ₀) (hϱ₀ : 0 < ϱ₀) (hτ : 0 < τ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hϑ₁ : ϑ₁ < 1) (hϑ₂ : 1 < ϑ₂) :
    lyapunovSettlingBound (fun _ ↦ ϖ₀) (fun s ↦ ϱ₀ / (s + τ)) 0 m₁ m₂ ϑ₁ ϑ₂ =
      τ * Real.exp (1 / (ϱ₀ * m₂ * (ϑ₂ - 1))) + 1 / (ϖ₀ * m₁ * (1 - ϑ₁)) - τ := by
  have hy₂_nn : 0 ≤ 1 / (m₂ * (ϑ₂ - 1)) := (one_div_pos.mpr (mul_pos hm₂ (sub_pos.mpr hϑ₂))).le
  have hy₁_nn : 0 ≤ ϖ₀ * (τ * Real.exp (1 / (m₂ * (ϑ₂ - 1)) / ϱ₀) - τ - 0) +
      1 / (m₁ * (1 - ϑ₁)) := by
    have := (one_div_pos.mpr (mul_pos hm₁ (sub_pos.mpr hϑ₁))).le
    have : 0 ≤ τ * Real.exp (1 / (m₂ * (ϑ₂ - 1)) / ϱ₀) - τ := by
      nlinarith [Real.one_le_exp (div_nonneg hy₂_nn hϱ₀.le)]
    nlinarith [mul_nonneg hϖ₀.le this]
  rw [lyapunovSettlingBound_def, gainPrimitiveInv_harmonic hϱ₀ hτ hy₂_nn,
    gainPrimitive_const, gainPrimitiveInv_const hϖ₀ 0 hy₁_nn,
    show 1 / (m₂ * (ϑ₂ - 1)) / ϱ₀ = 1 / (ϱ₀ * m₂ * (ϑ₂ - 1)) by
      field_simp [hϱ₀.ne', hm₂.ne', (sub_pos.mpr hϑ₂).ne']]
  field_simp [hϖ₀.ne', hm₁.ne', (sub_pos.mpr hϑ₁).ne']; ring

/-- Continuity of the power-law gain `s ↦ c / (s + τ) ^ α` on `[0, +∞)` for `τ > 0`. -/
theorem continuousOn_power_gain (c α : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun s ↦ c / (s + τ) ^ α) (Set.Ici 0) := by
  have hlin : ContinuousOn (fun s : ℝ ↦ s + τ) (Set.Ici 0) :=
    (continuous_id.add continuous_const).continuousOn
  exact continuousOn_const.div (hlin.rpow_const fun s hs ↦
    Or.inl (ne_of_gt (by linarith [mem_Ici.mp hs]))) fun s hs ↦
    (Real.rpow_pos_of_pos (by linarith [mem_Ici.mp hs]) α).ne'

/-- Positivity of the power-law gain `s ↦ c / (s + τ) ^ α` on `[0, +∞)` for `c > 0`, `τ > 0`. -/
theorem power_gain_pos {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 < c / (s + τ) ^ α := div_pos hc (Real.rpow_pos_of_pos (by linarith) α)

/-- Gain primitive of `s ↦ c / (s + τ) ^ α` (`α ≠ 1`, `τ > 0`) anchored at `0` for `s ≥ 0`. -/
theorem gainPrimitive_power (c : ℝ) {τ α s : ℝ} (hτ : 0 < τ) (hα : α ≠ 1) (hs : 0 ≤ s) :
    gainPrimitive (fun x ↦ c / (x + τ) ^ α) 0 s =
      c / (1 - α) * ((s + τ) ^ (1 - α) - τ ^ (1 - α)) := by
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  let G : ℝ → ℝ := fun x ↦ c / (1 - α) * ((x + τ) ^ (1 - α) - τ ^ (1 - α))
  have hderiv : ∀ x ∈ uIcc 0 s, HasDerivAt G (c / (x + τ) ^ α) x := fun x hx ↦ by
    rw [uIcc_of_le hs] at hx; have hxτ : 0 < x + τ := by linarith [hx.1]
    refine ((((hasDerivAt_id' x).add_const τ).rpow_const (p := 1 - α) (Or.inl hxτ.ne')
      |>.sub_const _).const_mul (c / (1 - α))).congr_deriv ?_
    rw [show 1 - α - 1 = -α by ring, Real.rpow_neg hxτ.le]
    field_simp [h1α_ne, (Real.rpow_pos_of_pos hxτ α).ne']
  rw [gainPrimitive_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_of_continuousOn_Ici (continuousOn_power_gain c α hτ) le_rfl hs)]
  simp [G]

private lemma power_inv_cand_spec {c τ α y : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hα : α ≠ 1)
    (hy : 0 ≤ y) (hpos : 0 < (1 - α) / c * y + τ ^ (1 - α)) :
    let t₀ := ((1 - α) / c * y + τ ^ (1 - α)) ^ (1 / (1 - α)) - τ
    0 ≤ t₀ ∧ gainPrimitive (fun x ↦ c / (x + τ) ^ α) 0 t₀ = y := by
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  let B : ℝ := (1 - α) / c * y + τ ^ (1 - α)
  have hs_nn : 0 ≤ B ^ (1 / (1 - α)) - τ := by
    suffices hτ_le : τ ≤ B ^ (1 / (1 - α)) by linarith
    rw [show τ = (τ ^ (1 - α)) ^ (1 / (1 - α)) by
      rw [← Real.rpow_mul hτ.le, mul_one_div_cancel h1α_ne, Real.rpow_one]]
    rcases lt_or_gt_of_ne h1α_ne with hneg | hgt
    · have hle_B : B ≤ τ ^ (1 - α) := by
        have := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hneg.le hc.le) hy
        simp only [B]; linarith
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hpos _)
        (Real.rpow_le_rpow hpos.le hle_B (neg_nonneg.mpr (one_div_neg.mpr hneg).le))
      simpa only [← Real.rpow_neg hpos.le, ← Real.rpow_neg (Real.rpow_nonneg hτ.le _),
        neg_neg] using hinv
    · exact Real.rpow_le_rpow (Real.rpow_nonneg hτ.le _)
        (by have := mul_nonneg (div_nonneg hgt.le hc.le) hy; simp only [B]; linarith)
        (one_div_pos.mpr hgt).le
  refine ⟨hs_nn, ?_⟩
  rw [gainPrimitive_power c hτ hα hs_nn, sub_add_cancel,
    ← Real.rpow_mul hpos.le, one_div_mul_cancel h1α_ne, Real.rpow_one]
  field_simp [hc.ne', h1α_ne]; ring

/-- Inverse gain primitive of `s ↦ c / (s + τ) ^ α` (`c > 0`, `τ > 0`, `α ≠ 1`) at `s₀ = 0`
whenever `y ≥ 0` and `0 < (1 - α) / c * y + τ ^ (1 - α)`. -/
theorem gainPrimitiveInv_power {c τ α y : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hα : α ≠ 1)
    (hy : 0 ≤ y) (hpos : 0 < (1 - α) / c * y + τ ^ (1 - α)) :
    gainPrimitiveInv (fun x ↦ c / (x + τ) ^ α) 0 y =
      ((1 - α) / c * y + τ ^ (1 - α)) ^ (1 / (1 - α)) - τ := by
  have h := power_inv_cand_spec hc hτ hα hy hpos
  exact gainPrimitiveInv_eq_of_gainPrimitive_eq
    (continuousOn_power_gain c α hτ) (fun _ hx ↦ power_gain_pos hc hτ α hx) h.1 h.2

/-- Exact reachability criterion for `s ↦ c / (s + τ) ^ α` (`c > 0`, `τ > 0`, `α ≠ 1`) and `y ≥ 0`:
`ENNReal.ofReal y` lies strictly below the improper integral on `(0, +∞)` iff
`0 < (1 - α) / c * y + τ ^ (1 - α)`. -/
theorem ofReal_lt_lintegral_power_iff {c τ α y : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hα : α ≠ 1)
    (hy : 0 ≤ y) : ENNReal.ofReal y < ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (c / (x + τ) ^ α) ↔
      0 < (1 - α) / c * y + τ ^ (1 - α) := by
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [ofReal_lt_lintegral_iff_exists_lt_gainPrimitive
    (continuousOn_power_gain c α hτ) (fun _ hx ↦ power_gain_pos hc hτ α hx) hy]
  refine ⟨fun ⟨s, hs, hys⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · rw [gainPrimitive_power c hτ hα hs.le] at hys
    rcases lt_or_gt_of_ne h1α_ne with hneg | hgt
    · have hmul := mul_lt_mul_of_neg_left hys (div_neg_of_neg_of_pos hneg hc)
      rw [show (1 - α) / c * (c / (1 - α) * ((s + τ) ^ (1 - α) - τ ^ (1 - α))) =
        (s + τ) ^ (1 - α) - τ ^ (1 - α) by field_simp [hc.ne', h1α_ne]] at hmul
      linarith [Real.rpow_pos_of_pos (by linarith : 0 < s + τ) (1 - α)]
    · linarith [mul_nonneg (div_nonneg hgt.le hc.le) hy, Real.rpow_pos_of_pos hτ (1 - α)]
  · rcases power_inv_cand_spec hc hτ hα hy hpos with ⟨ht₀_nn, hFt₀⟩
    set t₀ := ((1 - α) / c * y + τ ^ (1 - α)) ^ (1 / (1 - α)) - τ
    exact ⟨t₀ + 1, by linarith, hFt₀ ▸ strictMonoOn_gainPrimitive (continuousOn_power_gain c α hτ)
      (fun _ hx ↦ power_gain_pos hc hτ α hx) ht₀_nn (by linarith : (0 : ℝ) ≤ t₀ + 1)
      (lt_add_one t₀)⟩

/-- Complete verification and closed-form settling bound at `s₀ = 0` for power-law gains
`φ₁(s) = ϖ₀ / (s + τ) ^ α₁` and `φ₂(s) = ϱ₀ / (s + τ) ^ α₂` (`α₁ ≠ 1`, `α₂ ≠ 1`). -/
theorem lyapunovSettlingBound_power_power {ϖ₀ ϱ₀ τ α₁ α₂ m₁ m₂ ϑ₁ ϑ₂ : ℝ}
    (hϖ₀ : 0 < ϖ₀) (hϱ₀ : 0 < ϱ₀) (hτ : 0 < τ) (hα₁ : α₁ ≠ 1) (hα₂ : α₂ ≠ 1)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hϑ₁ : ϑ₁ < 1) (hϑ₂ : 1 < ϑ₂)
    (hα_pos : 0 < (1 - α₂) / (ϱ₀ * m₂ * (ϑ₂ - 1)) + τ ^ (1 - α₂))
    (hβ_pos : 0 < ((1 - α₂) / (ϱ₀ * m₂ * (ϑ₂ - 1)) + τ ^ (1 - α₂)) ^ ((1 - α₁) / (1 - α₂)) +
      (1 - α₁) / (ϖ₀ * m₁ * (1 - ϑ₁))) :
    let φ₁ := fun s ↦ ϖ₀ / (s + τ) ^ α₁
    let φ₂ := fun s ↦ ϱ₀ / (s + τ) ^ α₂
    let α := (1 - α₂) / (ϱ₀ * m₂ * (ϑ₂ - 1)) + τ ^ (1 - α₂)
    (ENNReal.ofReal (1 / (m₂ * (ϑ₂ - 1))) < ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (φ₂ x)) ∧
      (ENNReal.ofReal (gainPrimitive φ₁ 0 (gainPrimitiveInv φ₂ 0 (1 / (m₂ * (ϑ₂ - 1)))) +
        1 / (m₁ * (1 - ϑ₁))) < ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (φ₁ x)) ∧
      lyapunovSettlingBound φ₁ φ₂ 0 m₁ m₂ ϑ₁ ϑ₂ =
        (α ^ ((1 - α₁) / (1 - α₂)) + (1 - α₁) / (ϖ₀ * m₁ * (1 - ϑ₁))) ^ (1 / (1 - α₁)) - τ := by
  intro φ₁ φ₂ α
  have h1α₁_ne : 1 - α₁ ≠ 0 := sub_ne_zero.mpr hα₁.symm
  have hy₂_nn : 0 ≤ 1 / (m₂ * (ϑ₂ - 1)) := (one_div_pos.mpr (mul_pos hm₂ (sub_pos.mpr hϑ₂))).le
  have hy₂_eq : (1 - α₂) / ϱ₀ * (1 / (m₂ * (ϑ₂ - 1))) = (1 - α₂) / (ϱ₀ * m₂ * (ϑ₂ - 1)) := by
    field_simp [hϱ₀.ne', hm₂.ne', (sub_pos.mpr hϑ₂).ne']
  have hy₂_cond : 0 < (1 - α₂) / ϱ₀ * (1 / (m₂ * (ϑ₂ - 1))) + τ ^ (1 - α₂) := hy₂_eq ▸ hα_pos
  have hT₁_nn : 0 ≤ gainPrimitiveInv φ₂ 0 (1 / (m₂ * (ϑ₂ - 1))) := le_gainPrimitiveInv φ₂ 0 _
  have hF₁_T₁ : gainPrimitive φ₁ 0 (gainPrimitiveInv φ₂ 0 (1 / (m₂ * (ϑ₂ - 1)))) =
      ϖ₀ / (1 - α₁) * (α ^ ((1 - α₁) / (1 - α₂)) - τ ^ (1 - α₁)) := by
    rw [gainPrimitive_power ϖ₀ hτ hα₁ hT₁_nn,
      gainPrimitiveInv_power hϱ₀ hτ hα₂ hy₂_nn hy₂_cond, hy₂_eq, sub_add_cancel,
      ← Real.rpow_mul hα_pos.le, one_div_mul_eq_div]
  let y₁ := gainPrimitive φ₁ 0 (gainPrimitiveInv φ₂ 0 (1 / (m₂ * (ϑ₂ - 1)))) + 1 / (m₁ * (1 - ϑ₁))
  have hy₁_nn : 0 ≤ y₁ :=
    add_nonneg (gainPrimitive_nonneg (fun _ hx ↦ (power_gain_pos hϖ₀ hτ α₁ hx).le) hT₁_nn)
      (one_div_pos.mpr (mul_pos hm₁ (sub_pos.mpr hϑ₁))).le
  have hy₁_disc : (1 - α₁) / ϖ₀ * y₁ + τ ^ (1 - α₁) =
      α ^ ((1 - α₁) / (1 - α₂)) + (1 - α₁) / (ϖ₀ * m₁ * (1 - ϑ₁)) := by
    simp only [y₁, hF₁_T₁]; field_simp [hϖ₀.ne', h1α₁_ne, hm₁.ne', (sub_pos.mpr hϑ₁).ne']; ring
  have hy₁_cond : 0 < (1 - α₁) / ϖ₀ * y₁ + τ ^ (1 - α₁) := hy₁_disc ▸ hβ_pos
  exact ⟨(ofReal_lt_lintegral_power_iff hϱ₀ hτ hα₂ hy₂_nn).mpr hy₂_cond,
    (ofReal_lt_lintegral_power_iff hϖ₀ hτ hα₁ hy₁_nn).mpr hy₁_cond, by
      rw [lyapunovSettlingBound_def, gainPrimitiveInv_power hϖ₀ hτ hα₁ hy₁_nn hy₁_cond, hy₁_disc]⟩

end ExplicitGainFamilies

end Papers.arxiv_2610_05142
