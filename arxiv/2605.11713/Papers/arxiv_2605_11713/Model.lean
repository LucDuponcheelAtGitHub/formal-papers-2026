module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rommel Tchinda Djeudjo, Gourab Kumar Sar,
   Timoteo Carletti, "The role of asymmetric time delay and its structure in 1D swarmalators",
   arXiv:2605.11713 (v1), https://arxiv.org/abs/2605.11713. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ConstantDelay
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# One-Dimensional Swarmalators with Asymmetric Time Delay: Model, Well-Posedness, and Observables

Formalization of Section II and Section III.A (plus the comparison delay vector fields from
Appendices A and B) of Tchinda Djeudjo, Sar, and Carletti (2026), *"The role of asymmetric time
delay and its structure in 1D swarmalators"* (`arXiv:2605.11713v1`), under standard Lean axioms:

1. **State spaces and torus quotient**: lifted coordinates `SwarmState N`, torus quotient
   `CircleSwarmState N` on `AddCircle (2 * Real.pi)`, projection `toCircleState`, and integer
   $2\pi$-shift invariance.
2. **Governing DDE vector fields**: asymmetric sine-delayed model `sineDelayRHS` (and zero-frequency
   specialization `sineDelayZeroFreqRHS`), cosine-delayed model `cosineDelayRHS`, and symmetric
   delay model `symmDelayRHS`, with $2\pi$-shift invariance and induced torus maps via
   `Quotient.liftOn'`.
3. **Global DDE well-posedness**: global step-Lipschitz regularity (`ODE.IsStepLipschitz`) and
   global existence and uniqueness (`ODE.IsGlobalConstantDelaySol`) from continuous initial
   histories on $[-\tau, 0]$ ($\tau > 0$).
4. **Macroscopic observables and Section III.A states**: mean speed `meanSpeed`, complex mean
   fields `spatialPhaseMeanField`, real order parameters `spatialPhaseOrderParam` ($S_{\pm}$), and
   exact evaluations on linearly correlated states, two-cluster $\pi$ states (`twoClusterState`),
   phase wave states (`phaseWaveState`, $N \ge 3$), and uniform $M \times M$ lattices
   (`uniformGridState`, $M \ge 2$).

## Main declarations

- State carriers: `SwarmState`, `CircleSwarmState`, `toCircleState`, `toCircleState_def`,
  `toCircleState_fst`, `toCircleState_snd`, `toCircleState_add_two_pi_int`.
- Delay vector fields & torus lifts: `sineDelayRHS`, `sineDelayZeroFreqRHS`, `cosineDelayRHS`,
  `symmDelayRHS`, `_def`, `*_fst`, `*_snd`, $2\pi$-shift invariance lemmas, `liftCircleCoords`,
  `liftCircleState`, `liftCircleSwarmMap`, `circleSineDelayRHS`, `circleSineDelayZeroFreqRHS`,
  `circleCosineDelayRHS`, `circleSymmDelayRHS`.
- Well-posedness: `isStepLipschitz_sineDelayRHS`, `isStepLipschitz_sineDelayZeroFreqRHS`,
  `isStepLipschitz_cosineDelayRHS`, `isStepLipschitz_symmDelayRHS`,
  `existsUnique_global_sineDelaySol`, `existsUnique_global_sineDelayZeroFreqSol`,
  `existsUnique_global_cosineDelaySol`, `existsUnique_global_symmDelaySol`.
- Observables & collective states: `nodeSpeed`, `meanSpeed`, `meanSpeed_nonneg`, `meanSpeed_const`,
  `spatialPhaseMeanField`, `spatialPhaseOrderParam`, `spatialPhaseOrderParam_nonneg`,
  `spatialPhaseOrderParam_le_one`, `spatialPhaseOrderParam_add_two_pi_int`,
  `spatialPhaseOrderParam_eq_one_of_linear_corr`, `twoClusterState`,
  `spatialPhaseOrderParam_twoClusterState`, `phaseWaveState`,
  `spatialPhaseOrderParam_phaseWaveState`, `uniformGridState`,
  `spatialPhaseOrderParam_uniformGridState`.

## Source correspondence

- Section II (Eqs. (3)–(6)):
  `SwarmState`, `CircleSwarmState`, `toCircleState`, `sineDelayRHS`, `sineDelayZeroFreqRHS`,
  `isStepLipschitz_sineDelayRHS`, `existsUnique_global_sineDelaySol`, `nodeSpeed`, `meanSpeed`,
  `spatialPhaseMeanField`, `spatialPhaseOrderParam`.
- Section III.A: `twoClusterState`, `spatialPhaseOrderParam_twoClusterState`, `meanSpeed_const`,
  `phaseWaveState`, `spatialPhaseOrderParam_phaseWaveState`, `uniformGridState`,
  `spatialPhaseOrderParam_uniformGridState`.
- Appendix A (Eqs. (A1)–(A2)) and Appendix B (Eqs. (B1)–(B2)): `cosineDelayRHS`, `symmDelayRHS`,
  `isStepLipschitz_cosineDelayRHS`, `isStepLipschitz_symmDelayRHS`,
  `existsUnique_global_cosineDelaySol`, `existsUnique_global_symmDelaySol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_11713

/-! ### 1. State Carriers and Torus Quotient Projection -/

section StateSpaces

/-- Lifted Euclidean state space $\mathbb{R}^N \times \mathbb{R}^N$ for $N$ 1D swarmalators. -/
abbrev SwarmState (N : ℕ) := (Fin N → ℝ) × (Fin N → ℝ)

/-- Torus state space $(\mathbb{S}^1)^N \times (\mathbb{S}^1)^N$ modulo $2\pi\mathbb{Z}$. -/
abbrev CircleSwarmState (N : ℕ) :=
  (Fin N → AddCircle (2 * Real.pi)) × (Fin N → AddCircle (2 * Real.pi))

/-- Canonical quotient projection from `SwarmState N` to `CircleSwarmState N`. -/
@[expose]
noncomputable def toCircleState (N : ℕ) (s : SwarmState N) : CircleSwarmState N :=
  (fun i ↦ (s.1 i : AddCircle (2 * Real.pi)), fun i ↦ (s.2 i : AddCircle (2 * Real.pi)))

/-- Definitional unfolding of `toCircleState`. -/
theorem toCircleState_def (N : ℕ) (s : SwarmState N) : toCircleState N s =
    (fun i ↦ (s.1 i : AddCircle (2 * Real.pi)), fun i ↦ (s.2 i : AddCircle (2 * Real.pi))) := rfl

/-- First (spatial) coordinate of `toCircleState`. -/
@[simp] theorem toCircleState_fst (N : ℕ) (s : SwarmState N) (i : Fin N) :
    (toCircleState N s).1 i = (s.1 i : AddCircle (2 * Real.pi)) := rfl

/-- Second (phase) coordinate of `toCircleState`. -/
@[simp] theorem toCircleState_snd (N : ℕ) (s : SwarmState N) (i : Fin N) :
    (toCircleState N s).2 i = (s.2 i : AddCircle (2 * Real.pi)) := rfl

private lemma coe_add_two_pi_int (x : ℝ) (k : ℤ) :
    ((x + 2 * Real.pi * (k : ℝ) : ℝ) : AddCircle (2 * Real.pi)) =
      (x : AddCircle (2 * Real.pi)) := by
  have hmul : 2 * Real.pi * (k : ℝ) = k • (2 * Real.pi) := by rw [zsmul_eq_mul, mul_comm]
  rw [hmul, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- Shifting coordinates by integer multiples of $2\pi$ leaves `toCircleState` invariant. -/
theorem toCircleState_add_two_pi_int (N : ℕ) (s : SwarmState N) (kx kθ : Fin N → ℤ) :
    toCircleState N
      (fun i ↦ s.1 i + 2 * Real.pi * (kx i : ℝ),
       fun i ↦ s.2 i + 2 * Real.pi * (kθ i : ℝ)) = toCircleState N s := by
  ext i <;> exact coe_add_two_pi_int _ _

end StateSpaces

/-! ### 2. Governing Delay Differential Equation Vector Fields -/

section VectorFields

/-- Asymmetric sine-delayed 1D swarmalator vector field with velocities $v$ and frequencies
$\omega$. -/
@[expose]
noncomputable def sineDelayRHS (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ)
    (cur del : SwarmState N) : SwarmState N :=
  (fun i ↦ v i + (J / (N : ℝ)) *
     ∑ j : Fin N, Real.sin (del.1 j - cur.1 i) * Real.cos (cur.2 j - cur.2 i),
   fun i ↦ ω i + (K / (N : ℝ)) *
     ∑ j : Fin N, Real.sin (del.2 j - cur.2 i) * Real.cos (cur.1 j - cur.1 i))

/-- Definitional unfolding of `sineDelayRHS`. -/
theorem sineDelayRHS_def (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ) (cur del : SwarmState N) :
    sineDelayRHS N v ω J K cur del =
      (fun i ↦ v i + (J / (N : ℝ)) *
         ∑ j : Fin N, Real.sin (del.1 j - cur.1 i) * Real.cos (cur.2 j - cur.2 i),
       fun i ↦ ω i + (K / (N : ℝ)) *
         ∑ j : Fin N, Real.sin (del.2 j - cur.2 i) * Real.cos (cur.1 j - cur.1 i)) := rfl

/-- Spatial velocity component of `sineDelayRHS`. -/
@[simp] theorem sineDelayRHS_fst (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ) (cur del : SwarmState N)
    (i : Fin N) : (sineDelayRHS N v ω J K cur del).1 i =
      v i + (J / (N : ℝ)) *
        ∑ j : Fin N, Real.sin (del.1 j - cur.1 i) * Real.cos (cur.2 j - cur.2 i) := rfl

/-- Phase velocity component of `sineDelayRHS`. -/
@[simp] theorem sineDelayRHS_snd (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ) (cur del : SwarmState N)
    (i : Fin N) : (sineDelayRHS N v ω J K cur del).2 i =
      ω i + (K / (N : ℝ)) *
        ∑ j : Fin N, Real.sin (del.2 j - cur.2 i) * Real.cos (cur.1 j - cur.1 i) := rfl

/-- Zero-frequency specialization of `sineDelayRHS` ($v_i = \omega_i = 0$). -/
@[expose]
noncomputable def sineDelayZeroFreqRHS (N : ℕ) (J K : ℝ) (cur del : SwarmState N) : SwarmState N :=
  sineDelayRHS N 0 0 J K cur del

/-- Definitional unfolding of `sineDelayZeroFreqRHS`. -/
theorem sineDelayZeroFreqRHS_def (N : ℕ) (J K : ℝ) (cur del : SwarmState N) :
    sineDelayZeroFreqRHS N J K cur del = sineDelayRHS N 0 0 J K cur del := rfl

/-- Spatial velocity component of `sineDelayZeroFreqRHS`. -/
@[simp] theorem sineDelayZeroFreqRHS_fst (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (i : Fin N) :
    (sineDelayZeroFreqRHS N J K cur del).1 i =
      (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (del.1 j - cur.1 i) * Real.cos (cur.2 j - cur.2 i) := by
  simp [sineDelayZeroFreqRHS]

/-- Phase velocity component of `sineDelayZeroFreqRHS`. -/
@[simp] theorem sineDelayZeroFreqRHS_snd (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (i : Fin N) :
    (sineDelayZeroFreqRHS N J K cur del).2 i =
      (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (del.2 j - cur.2 i) * Real.cos (cur.1 j - cur.1 i) := by
  simp [sineDelayZeroFreqRHS]

/-- Alternative asymmetric 1D swarmalator vector field with delay in the cosine factors. -/
@[expose]
noncomputable def cosineDelayRHS (N : ℕ) (J K : ℝ) (cur del : SwarmState N) : SwarmState N :=
  (fun i ↦ (J / (N : ℝ)) *
     ∑ j : Fin N, Real.sin (cur.1 j - cur.1 i) * Real.cos (del.2 j - cur.2 i),
   fun i ↦ (K / (N : ℝ)) *
     ∑ j : Fin N, Real.sin (cur.2 j - cur.2 i) * Real.cos (del.1 j - cur.1 i))

/-- Definitional unfolding of `cosineDelayRHS`. -/
theorem cosineDelayRHS_def (N : ℕ) (J K : ℝ) (cur del : SwarmState N) :
    cosineDelayRHS N J K cur del =
      (fun i ↦ (J / (N : ℝ)) *
         ∑ j : Fin N, Real.sin (cur.1 j - cur.1 i) * Real.cos (del.2 j - cur.2 i),
       fun i ↦ (K / (N : ℝ)) *
         ∑ j : Fin N, Real.sin (cur.2 j - cur.2 i) * Real.cos (del.1 j - cur.1 i)) := rfl

/-- Spatial velocity component of `cosineDelayRHS`. -/
@[simp] theorem cosineDelayRHS_fst (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (i : Fin N) :
    (cosineDelayRHS N J K cur del).1 i = (J / (N : ℝ)) *
      ∑ j : Fin N, Real.sin (cur.1 j - cur.1 i) * Real.cos (del.2 j - cur.2 i) := rfl

/-- Phase velocity component of `cosineDelayRHS`. -/
@[simp] theorem cosineDelayRHS_snd (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (i : Fin N) :
    (cosineDelayRHS N J K cur del).2 i = (K / (N : ℝ)) *
      ∑ j : Fin N, Real.sin (cur.2 j - cur.2 i) * Real.cos (del.1 j - cur.1 i) := rfl

/-- Symmetrically delayed 1D swarmalator vector field with delay in both sine and cosine. -/
@[expose]
noncomputable def symmDelayRHS (N : ℕ) (J K : ℝ) (cur del : SwarmState N) : SwarmState N :=
  (fun i ↦ (J / (N : ℝ)) *
     ∑ j : Fin N, Real.sin (del.1 j - cur.1 i) * Real.cos (del.2 j - cur.2 i),
   fun i ↦ (K / (N : ℝ)) *
     ∑ j : Fin N, Real.sin (del.2 j - cur.2 i) * Real.cos (del.1 j - cur.1 i))

/-- Definitional unfolding of `symmDelayRHS`. -/
theorem symmDelayRHS_def (N : ℕ) (J K : ℝ) (cur del : SwarmState N) :
    symmDelayRHS N J K cur del =
      (fun i ↦ (J / (N : ℝ)) *
         ∑ j : Fin N, Real.sin (del.1 j - cur.1 i) * Real.cos (del.2 j - cur.2 i),
       fun i ↦ (K / (N : ℝ)) *
         ∑ j : Fin N, Real.sin (del.2 j - cur.2 i) * Real.cos (del.1 j - cur.1 i)) := rfl

/-- Spatial velocity component of `symmDelayRHS`. -/
@[simp] theorem symmDelayRHS_fst (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (i : Fin N) :
    (symmDelayRHS N J K cur del).1 i = (J / (N : ℝ)) *
      ∑ j : Fin N, Real.sin (del.1 j - cur.1 i) * Real.cos (del.2 j - cur.2 i) := rfl

/-- Phase velocity component of `symmDelayRHS`. -/
@[simp] theorem symmDelayRHS_snd (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (i : Fin N) :
    (symmDelayRHS N J K cur del).2 i = (K / (N : ℝ)) *
      ∑ j : Fin N, Real.sin (del.2 j - cur.2 i) * Real.cos (del.1 j - cur.1 i) := rfl

private lemma sub_add_two_pi_int (a b : ℝ) (ka kb : ℤ) :
    (a + 2 * Real.pi * (ka : ℝ)) - (b + 2 * Real.pi * (kb : ℝ)) =
      (a - b) + ((ka - kb : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring

private lemma sin_diff_add_two_pi (a b : ℝ) (ka kb : ℤ) :
    Real.sin ((a + 2 * Real.pi * (ka : ℝ)) - (b + 2 * Real.pi * (kb : ℝ))) = Real.sin (a - b) := by
  rw [sub_add_two_pi_int, Real.sin_add_int_mul_two_pi]

private lemma cos_diff_add_two_pi (a b : ℝ) (ka kb : ℤ) :
    Real.cos ((a + 2 * Real.pi * (ka : ℝ)) - (b + 2 * Real.pi * (kb : ℝ))) = Real.cos (a - b) := by
  rw [sub_add_two_pi_int, Real.cos_add_int_mul_two_pi]

/-- Joint $2\pi$-shift invariance of `sineDelayRHS` in all four coordinate blocks. -/
theorem sineDelayRHS_shift_two_pi_int (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ)
    (cur del : SwarmState N) (kx kθ mx mθ : Fin N → ℤ) :
    sineDelayRHS N v ω J K
      (fun i ↦ cur.1 i + 2 * Real.pi * (kx i : ℝ), fun i ↦ cur.2 i + 2 * Real.pi * (kθ i : ℝ))
      (fun i ↦ del.1 i + 2 * Real.pi * (mx i : ℝ), fun i ↦ del.2 i + 2 * Real.pi * (mθ i : ℝ)) =
      sineDelayRHS N v ω J K cur del := by
  ext i <;>
    simp only [sineDelayRHS_fst, sineDelayRHS_snd, sin_diff_add_two_pi, cos_diff_add_two_pi]

/-- Invariance of `sineDelayRHS` under integer $2\pi$-shifts in `cur.1`. -/
theorem sineDelayRHS_shift_cur_fst (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ) (cur del : SwarmState N)
    (k : Fin N → ℤ) :
    sineDelayRHS N v ω J K (fun i ↦ cur.1 i + 2 * Real.pi * (k i : ℝ), cur.2) del =
      sineDelayRHS N v ω J K cur del := by
  simpa using sineDelayRHS_shift_two_pi_int N v ω J K cur del k 0 0 0

/-- Invariance of `sineDelayRHS` under integer $2\pi$-shifts in `cur.2`. -/
theorem sineDelayRHS_shift_cur_snd (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ) (cur del : SwarmState N)
    (k : Fin N → ℤ) :
    sineDelayRHS N v ω J K (cur.1, fun i ↦ cur.2 i + 2 * Real.pi * (k i : ℝ)) del =
      sineDelayRHS N v ω J K cur del := by
  simpa using sineDelayRHS_shift_two_pi_int N v ω J K cur del 0 k 0 0

/-- Invariance of `sineDelayRHS` under integer $2\pi$-shifts in `del.1`. -/
theorem sineDelayRHS_shift_del_fst (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ) (cur del : SwarmState N)
    (k : Fin N → ℤ) :
    sineDelayRHS N v ω J K cur (fun i ↦ del.1 i + 2 * Real.pi * (k i : ℝ), del.2) =
      sineDelayRHS N v ω J K cur del := by
  simpa using sineDelayRHS_shift_two_pi_int N v ω J K cur del 0 0 k 0

/-- Invariance of `sineDelayRHS` under integer $2\pi$-shifts in `del.2`. -/
theorem sineDelayRHS_shift_del_snd (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ) (cur del : SwarmState N)
    (k : Fin N → ℤ) :
    sineDelayRHS N v ω J K cur (del.1, fun i ↦ del.2 i + 2 * Real.pi * (k i : ℝ)) =
      sineDelayRHS N v ω J K cur del := by
  simpa using sineDelayRHS_shift_two_pi_int N v ω J K cur del 0 0 0 k

/-- Joint $2\pi$-shift invariance of `cosineDelayRHS` in all four coordinate blocks. -/
theorem cosineDelayRHS_shift_two_pi_int (N : ℕ) (J K : ℝ) (cur del : SwarmState N)
    (kx kθ mx mθ : Fin N → ℤ) :
    cosineDelayRHS N J K
      (fun i ↦ cur.1 i + 2 * Real.pi * (kx i : ℝ), fun i ↦ cur.2 i + 2 * Real.pi * (kθ i : ℝ))
      (fun i ↦ del.1 i + 2 * Real.pi * (mx i : ℝ), fun i ↦ del.2 i + 2 * Real.pi * (mθ i : ℝ)) =
      cosineDelayRHS N J K cur del := by
  ext i <;>
    simp only [cosineDelayRHS_fst, cosineDelayRHS_snd, sin_diff_add_two_pi, cos_diff_add_two_pi]

/-- Invariance of `cosineDelayRHS` under integer $2\pi$-shifts in `cur.1`. -/
theorem cosineDelayRHS_shift_cur_fst (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (k : Fin N → ℤ) :
    cosineDelayRHS N J K (fun i ↦ cur.1 i + 2 * Real.pi * (k i : ℝ), cur.2) del =
      cosineDelayRHS N J K cur del := by
  simpa using cosineDelayRHS_shift_two_pi_int N J K cur del k 0 0 0

/-- Invariance of `cosineDelayRHS` under integer $2\pi$-shifts in `cur.2`. -/
theorem cosineDelayRHS_shift_cur_snd (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (k : Fin N → ℤ) :
    cosineDelayRHS N J K (cur.1, fun i ↦ cur.2 i + 2 * Real.pi * (k i : ℝ)) del =
      cosineDelayRHS N J K cur del := by
  simpa using cosineDelayRHS_shift_two_pi_int N J K cur del 0 k 0 0

/-- Invariance of `cosineDelayRHS` under integer $2\pi$-shifts in `del.1`. -/
theorem cosineDelayRHS_shift_del_fst (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (k : Fin N → ℤ) :
    cosineDelayRHS N J K cur (fun i ↦ del.1 i + 2 * Real.pi * (k i : ℝ), del.2) =
      cosineDelayRHS N J K cur del := by
  simpa using cosineDelayRHS_shift_two_pi_int N J K cur del 0 0 k 0

/-- Invariance of `cosineDelayRHS` under integer $2\pi$-shifts in `del.2`. -/
theorem cosineDelayRHS_shift_del_snd (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (k : Fin N → ℤ) :
    cosineDelayRHS N J K cur (del.1, fun i ↦ del.2 i + 2 * Real.pi * (k i : ℝ)) =
      cosineDelayRHS N J K cur del := by
  simpa using cosineDelayRHS_shift_two_pi_int N J K cur del 0 0 0 k

/-- Joint $2\pi$-shift invariance of `symmDelayRHS` in all four coordinate blocks. -/
theorem symmDelayRHS_shift_two_pi_int (N : ℕ) (J K : ℝ) (cur del : SwarmState N)
    (kx kθ mx mθ : Fin N → ℤ) :
    symmDelayRHS N J K
      (fun i ↦ cur.1 i + 2 * Real.pi * (kx i : ℝ), fun i ↦ cur.2 i + 2 * Real.pi * (kθ i : ℝ))
      (fun i ↦ del.1 i + 2 * Real.pi * (mx i : ℝ), fun i ↦ del.2 i + 2 * Real.pi * (mθ i : ℝ)) =
      symmDelayRHS N J K cur del := by
  ext i <;>
    simp only [symmDelayRHS_fst, symmDelayRHS_snd, sin_diff_add_two_pi, cos_diff_add_two_pi]

/-- Invariance of `symmDelayRHS` under integer $2\pi$-shifts in `cur.1`. -/
theorem symmDelayRHS_shift_cur_fst (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (k : Fin N → ℤ) :
    symmDelayRHS N J K (fun i ↦ cur.1 i + 2 * Real.pi * (k i : ℝ), cur.2) del =
      symmDelayRHS N J K cur del := by
  simpa using symmDelayRHS_shift_two_pi_int N J K cur del k 0 0 0

/-- Invariance of `symmDelayRHS` under integer $2\pi$-shifts in `cur.2`. -/
theorem symmDelayRHS_shift_cur_snd (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (k : Fin N → ℤ) :
    symmDelayRHS N J K (cur.1, fun i ↦ cur.2 i + 2 * Real.pi * (k i : ℝ)) del =
      symmDelayRHS N J K cur del := by
  simpa using symmDelayRHS_shift_two_pi_int N J K cur del 0 k 0 0

/-- Invariance of `symmDelayRHS` under integer $2\pi$-shifts in `del.1`. -/
theorem symmDelayRHS_shift_del_fst (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (k : Fin N → ℤ) :
    symmDelayRHS N J K cur (fun i ↦ del.1 i + 2 * Real.pi * (k i : ℝ), del.2) =
      symmDelayRHS N J K cur del := by
  simpa using symmDelayRHS_shift_two_pi_int N J K cur del 0 0 k 0

/-- Invariance of `symmDelayRHS` under integer $2\pi$-shifts in `del.2`. -/
theorem symmDelayRHS_shift_del_snd (N : ℕ) (J K : ℝ) (cur del : SwarmState N) (k : Fin N → ℤ) :
    symmDelayRHS N J K cur (del.1, fun i ↦ del.2 i + 2 * Real.pi * (k i : ℝ)) =
      symmDelayRHS N J K cur del := by
  simpa using symmDelayRHS_shift_two_pi_int N J K cur del 0 0 0 k

/-- Compatibility of a $2\pi$-periodic map on `Fin N → ℝ` with the product `AddCircle` setoid. -/
theorem shift_two_pi_rel_eq {N : ℕ} {β : Type*} (f : (Fin N → ℝ) → β)
    (hf : ∀ (x : Fin N → ℝ) (k : Fin N → ℤ), f (fun i ↦ x i + 2 * Real.pi * (k i : ℝ)) = f x)
    (x₁ x₂ : Fin N → ℝ)
    (hx : ∀ i : Fin N,
      QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi)) (x₁ i) (x₂ i)) :
    f x₁ = f x₂ := by
  have hex : ∀ i : Fin N, ∃ k : ℤ, x₂ i = x₁ i + 2 * Real.pi * (k : ℝ) := by
    intro i
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp (hx i))
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul] at hk; linarith
  choose k hk using hex
  have hfun : x₂ = fun i ↦ x₁ i + 2 * Real.pi * (k i : ℝ) := funext hk
  rw [hfun]; exact (hf x₁ k).symm

/-- Lift a $2\pi$-periodic map on `Fin N → ℝ` to `Fin N → AddCircle (2 * Real.pi)` via
`Quotient.liftOn'`. -/
@[expose]
noncomputable def liftCircleCoords {N : ℕ} {β : Type*} (f : (Fin N → ℝ) → β)
    (hf : ∀ (x : Fin N → ℝ) (k : Fin N → ℤ), f (fun i ↦ x i + 2 * Real.pi * (k i : ℝ)) = f x)
    (c : Fin N → AddCircle (2 * Real.pi)) : β :=
  Quotient.liftOn'
    (Quotient.choice
      (S := fun _ : Fin N ↦ QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi))) c)
    f (shift_two_pi_rel_eq f hf)

/-- Definitional unfolding of `liftCircleCoords`. -/
theorem liftCircleCoords_def {N : ℕ} {β : Type*} (f : (Fin N → ℝ) → β)
    (hf : ∀ (x : Fin N → ℝ) (k : Fin N → ℤ), f (fun i ↦ x i + 2 * Real.pi * (k i : ℝ)) = f x)
    (c : Fin N → AddCircle (2 * Real.pi)) : liftCircleCoords f hf c =
      Quotient.liftOn'
        (Quotient.choice
          (S := fun _ : Fin N ↦
            QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi))) c)
        f (shift_two_pi_rel_eq f hf) := rfl

/-- Evaluation of `liftCircleCoords` on coerced coordinates. -/
@[simp] theorem liftCircleCoords_coe {N : ℕ} {β : Type*} (f : (Fin N → ℝ) → β)
    (hf : ∀ (x : Fin N → ℝ) (k : Fin N → ℤ), f (fun i ↦ x i + 2 * Real.pi * (k i : ℝ)) = f x)
    (x : Fin N → ℝ) : liftCircleCoords f hf (fun i ↦ (x i : AddCircle (2 * Real.pi))) = f x := by
  simp only [liftCircleCoords, Quotient.choice_eq]; rfl

/-- Pointwise congruence for `liftCircleCoords`. -/
theorem liftCircleCoords_congr {N : ℕ} {β : Type*} {f₁ f₂ : (Fin N → ℝ) → β}
    {hf₁ : ∀ (x : Fin N → ℝ) (k : Fin N → ℤ), f₁ (fun i ↦ x i + 2 * Real.pi * (k i : ℝ)) = f₁ x}
    {hf₂ : ∀ (x : Fin N → ℝ) (k : Fin N → ℤ), f₂ (fun i ↦ x i + 2 * Real.pi * (k i : ℝ)) = f₂ x}
    (h : ∀ x : Fin N → ℝ, f₁ x = f₂ x) (c : Fin N → AddCircle (2 * Real.pi)) :
    liftCircleCoords f₁ hf₁ c = liftCircleCoords f₂ hf₂ c := by
  refine Quotient.induction_on_pi
    (s := fun _ : Fin N ↦ QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi)))
    c fun x ↦ ?_
  simp only [liftCircleCoords_coe, h]

/-- Lift a $2\pi$-periodic function on `SwarmState N` to `CircleSwarmState N`. -/
@[expose]
noncomputable def liftCircleState {N : ℕ} {β : Type*} (f : SwarmState N → β)
    (hf : ∀ (s : SwarmState N) (kx kθ : Fin N → ℤ),
      f (fun i ↦ s.1 i + 2 * Real.pi * (kx i : ℝ),
         fun i ↦ s.2 i + 2 * Real.pi * (kθ i : ℝ)) = f s)
    (c : CircleSwarmState N) : β :=
  liftCircleCoords
    (fun x ↦ liftCircleCoords (fun θ ↦ f (x, θ))
      (fun θ kθ ↦ by simpa using hf (x, θ) 0 kθ) c.2)
    (fun x kx ↦ liftCircleCoords_congr (fun θ ↦ by simpa using hf (x, θ) kx 0) c.2) c.1

/-- Definitional unfolding of `liftCircleState`. -/
theorem liftCircleState_def {N : ℕ} {β : Type*} (f : SwarmState N → β)
    (hf : ∀ (s : SwarmState N) (kx kθ : Fin N → ℤ),
      f (fun i ↦ s.1 i + 2 * Real.pi * (kx i : ℝ),
         fun i ↦ s.2 i + 2 * Real.pi * (kθ i : ℝ)) = f s)
    (c : CircleSwarmState N) : liftCircleState f hf c =
      liftCircleCoords
        (fun x ↦ liftCircleCoords (fun θ ↦ f (x, θ))
          (fun θ kθ ↦ by simpa using hf (x, θ) 0 kθ) c.2)
        (fun x kx ↦ liftCircleCoords_congr (fun θ ↦ by simpa using hf (x, θ) kx 0) c.2) c.1 := rfl

/-- Evaluation of `liftCircleState` on lifted coordinates. -/
@[simp] theorem liftCircleState_coe {N : ℕ} {β : Type*} (f : SwarmState N → β)
    (hf : ∀ (s : SwarmState N) (kx kθ : Fin N → ℤ),
      f (fun i ↦ s.1 i + 2 * Real.pi * (kx i : ℝ),
         fun i ↦ s.2 i + 2 * Real.pi * (kθ i : ℝ)) = f s)
    (s : SwarmState N) : liftCircleState f hf (toCircleState N s) = f s := by
  simp only [liftCircleState, toCircleState_def, liftCircleCoords_coe]

/-- Pointwise congruence for `liftCircleState`. -/
theorem liftCircleState_congr {N : ℕ} {β : Type*} {f₁ f₂ : SwarmState N → β}
    {hf₁ : ∀ (s : SwarmState N) (kx kθ : Fin N → ℤ),
      f₁ (fun i ↦ s.1 i + 2 * Real.pi * (kx i : ℝ),
          fun i ↦ s.2 i + 2 * Real.pi * (kθ i : ℝ)) = f₁ s}
    {hf₂ : ∀ (s : SwarmState N) (kx kθ : Fin N → ℤ),
      f₂ (fun i ↦ s.1 i + 2 * Real.pi * (kx i : ℝ),
          fun i ↦ s.2 i + 2 * Real.pi * (kθ i : ℝ)) = f₂ s}
    (h : ∀ s : SwarmState N, f₁ s = f₂ s) (c : CircleSwarmState N) :
    liftCircleState f₁ hf₁ c = liftCircleState f₂ hf₂ c :=
  liftCircleCoords_congr (fun x ↦ liftCircleCoords_congr (fun θ ↦ h (x, θ)) c.2) c.1

/-- Lift a $2\pi$-periodic vector field on `SwarmState N` to `CircleSwarmState N` via
`Quotient.liftOn'` on each coordinate block. -/
@[expose]
noncomputable def liftCircleSwarmMap (N : ℕ) (F : SwarmState N → SwarmState N → SwarmState N)
    (hF : ∀ (cur del : SwarmState N) (kx kθ mx mθ : Fin N → ℤ),
      F (fun i ↦ cur.1 i + 2 * Real.pi * (kx i : ℝ), fun i ↦ cur.2 i + 2 * Real.pi * (kθ i : ℝ))
        (fun i ↦ del.1 i + 2 * Real.pi * (mx i : ℝ), fun i ↦ del.2 i + 2 * Real.pi * (mθ i : ℝ)) =
        F cur del)
    (cur del : CircleSwarmState N) : SwarmState N :=
  liftCircleState
    (fun c ↦ liftCircleState (fun d ↦ F c d) (fun d mx mθ ↦ by simpa using hF c d 0 0 mx mθ) del)
    (fun c kx kθ ↦ liftCircleState_congr (fun d ↦ by simpa using hF c d kx kθ 0 0) del) cur

/-- Definitional unfolding of `liftCircleSwarmMap`. -/
theorem liftCircleSwarmMap_def (N : ℕ) (F : SwarmState N → SwarmState N → SwarmState N)
    (hF : ∀ (cur del : SwarmState N) (kx kθ mx mθ : Fin N → ℤ),
      F (fun i ↦ cur.1 i + 2 * Real.pi * (kx i : ℝ), fun i ↦ cur.2 i + 2 * Real.pi * (kθ i : ℝ))
        (fun i ↦ del.1 i + 2 * Real.pi * (mx i : ℝ), fun i ↦ del.2 i + 2 * Real.pi * (mθ i : ℝ)) =
        F cur del)
    (cur del : CircleSwarmState N) : liftCircleSwarmMap N F hF cur del =
      liftCircleState
        (fun c ↦ liftCircleState (fun d ↦ F c d)
          (fun d mx mθ ↦ by simpa using hF c d 0 0 mx mθ) del)
        (fun c kx kθ ↦ liftCircleState_congr
          (fun d ↦ by simpa using hF c d kx kθ 0 0) del) cur := rfl

/-- Evaluation of `liftCircleSwarmMap` on lifted coordinates. -/
@[simp] theorem liftCircleSwarmMap_toCircleState (N : ℕ)
    (F : SwarmState N → SwarmState N → SwarmState N)
    (hF : ∀ (cur del : SwarmState N) (kx kθ mx mθ : Fin N → ℤ),
      F (fun i ↦ cur.1 i + 2 * Real.pi * (kx i : ℝ), fun i ↦ cur.2 i + 2 * Real.pi * (kθ i : ℝ))
        (fun i ↦ del.1 i + 2 * Real.pi * (mx i : ℝ), fun i ↦ del.2 i + 2 * Real.pi * (mθ i : ℝ)) =
        F cur del)
    (cur del : SwarmState N) :
    liftCircleSwarmMap N F hF (toCircleState N cur) (toCircleState N del) = F cur del := by
  simp only [liftCircleSwarmMap, liftCircleState_coe]

/-- Induced torus vector field for `sineDelayRHS` on `CircleSwarmState N`. -/
@[expose]
noncomputable def circleSineDelayRHS (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ)
    (cur del : CircleSwarmState N) : SwarmState N :=
  liftCircleSwarmMap N (sineDelayRHS N v ω J K) (sineDelayRHS_shift_two_pi_int N v ω J K) cur del

/-- Definitional unfolding of `circleSineDelayRHS`. -/
theorem circleSineDelayRHS_def (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ)
    (cur del : CircleSwarmState N) : circleSineDelayRHS N v ω J K cur del =
      liftCircleSwarmMap N (sineDelayRHS N v ω J K) (sineDelayRHS_shift_two_pi_int N v ω J K)
        cur del := rfl

/-- Evaluation of `circleSineDelayRHS` on lifted coordinates. -/
@[simp] theorem circleSineDelayRHS_toCircleState (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ)
    (cur del : SwarmState N) :
    circleSineDelayRHS N v ω J K (toCircleState N cur) (toCircleState N del) =
      sineDelayRHS N v ω J K cur del :=
  liftCircleSwarmMap_toCircleState N _ _ cur del

/-- Induced torus vector field for `sineDelayZeroFreqRHS` on `CircleSwarmState N`. -/
@[expose]
noncomputable def circleSineDelayZeroFreqRHS (N : ℕ) (J K : ℝ)
    (cur del : CircleSwarmState N) : SwarmState N :=
  circleSineDelayRHS N 0 0 J K cur del

/-- Definitional unfolding of `circleSineDelayZeroFreqRHS`. -/
theorem circleSineDelayZeroFreqRHS_def (N : ℕ) (J K : ℝ) (cur del : CircleSwarmState N) :
    circleSineDelayZeroFreqRHS N J K cur del = circleSineDelayRHS N 0 0 J K cur del := rfl

/-- Evaluation of `circleSineDelayZeroFreqRHS` on lifted coordinates. -/
@[simp] theorem circleSineDelayZeroFreqRHS_toCircleState (N : ℕ) (J K : ℝ)
    (cur del : SwarmState N) :
    circleSineDelayZeroFreqRHS N J K (toCircleState N cur) (toCircleState N del) =
      sineDelayZeroFreqRHS N J K cur del :=
  circleSineDelayRHS_toCircleState N 0 0 J K cur del

/-- Induced torus vector field for `cosineDelayRHS` on `CircleSwarmState N`. -/
@[expose]
noncomputable def circleCosineDelayRHS (N : ℕ) (J K : ℝ)
    (cur del : CircleSwarmState N) : SwarmState N :=
  liftCircleSwarmMap N (cosineDelayRHS N J K) (cosineDelayRHS_shift_two_pi_int N J K) cur del

/-- Definitional unfolding of `circleCosineDelayRHS`. -/
theorem circleCosineDelayRHS_def (N : ℕ) (J K : ℝ) (cur del : CircleSwarmState N) :
    circleCosineDelayRHS N J K cur del =
      liftCircleSwarmMap N (cosineDelayRHS N J K) (cosineDelayRHS_shift_two_pi_int N J K)
        cur del := rfl

/-- Evaluation of `circleCosineDelayRHS` on lifted coordinates. -/
@[simp] theorem circleCosineDelayRHS_toCircleState (N : ℕ) (J K : ℝ) (cur del : SwarmState N) :
    circleCosineDelayRHS N J K (toCircleState N cur) (toCircleState N del) =
      cosineDelayRHS N J K cur del :=
  liftCircleSwarmMap_toCircleState N _ _ cur del

/-- Induced torus vector field for `symmDelayRHS` on `CircleSwarmState N`. -/
@[expose]
noncomputable def circleSymmDelayRHS (N : ℕ) (J K : ℝ)
    (cur del : CircleSwarmState N) : SwarmState N :=
  liftCircleSwarmMap N (symmDelayRHS N J K) (symmDelayRHS_shift_two_pi_int N J K) cur del

/-- Definitional unfolding of `circleSymmDelayRHS`. -/
theorem circleSymmDelayRHS_def (N : ℕ) (J K : ℝ) (cur del : CircleSwarmState N) :
    circleSymmDelayRHS N J K cur del =
      liftCircleSwarmMap N (symmDelayRHS N J K) (symmDelayRHS_shift_two_pi_int N J K)
        cur del := rfl

/-- Evaluation of `circleSymmDelayRHS` on lifted coordinates. -/
@[simp] theorem circleSymmDelayRHS_toCircleState (N : ℕ) (J K : ℝ) (cur del : SwarmState N) :
    circleSymmDelayRHS N J K (toCircleState N cur) (toCircleState N del) =
      symmDelayRHS N J K cur del :=
  liftCircleSwarmMap_toCircleState N _ _ cur del

end VectorFields

/-! ### 3. Global Delay Differential Equation Well-Posedness -/

section WellPosedness

private lemma abs_sin_mul_cos_sub_le (a₁ b₁ a₂ b₂ : ℝ) :
    |Real.sin a₁ * Real.cos b₁ - Real.sin a₂ * Real.cos b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have h1 : |(Real.sin a₁ - Real.sin a₂) * Real.cos b₁| ≤ |a₁ - a₂| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one b₁) (abs_nonneg _)).trans
      (by simpa using Real.abs_sin_sub_sin_le a₁ a₂)
  have h2 : |Real.sin a₂ * (Real.cos b₁ - Real.cos b₂)| ≤ |b₁ - b₂| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one a₂) (abs_nonneg _)).trans
      (by simpa using Real.abs_cos_sub_cos_le b₁ b₂)
  calc |Real.sin a₁ * Real.cos b₁ - Real.sin a₂ * Real.cos b₂|
      = |(Real.sin a₁ - Real.sin a₂) * Real.cos b₁ +
          Real.sin a₂ * (Real.cos b₁ - Real.cos b₂)| := by ring_nf
    _ ≤ |a₁ - a₂| + |b₁ - b₂| := (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma norm_sum_sin_cos_diff_le {N : ℕ} (C M : ℝ) (hM : 0 ≤ M)
    (a₁ b₁ a₂ b₂ : Fin N → ℝ) (h : ∀ j : Fin N, |a₁ j - a₂ j| + |b₁ j - b₂ j| ≤ 3 * M) :
    ‖(C / (N : ℝ)) * ∑ j : Fin N, Real.sin (a₁ j) * Real.cos (b₁ j) -
      (C / (N : ℝ)) * ∑ j : Fin N, Real.sin (a₂ j) * Real.cos (b₂ j)‖ ≤ 3 * |C| * M := by
  by_cases hN : N = 0
  · subst hN
    simp only [CharP.cast_eq_zero, div_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      sub_self, norm_zero]
    positivity
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_div, Nat.abs_cast, ← Finset.sum_sub_distrib]
    have hsum :
        |∑ j : Fin N, (Real.sin (a₁ j) * Real.cos (b₁ j) - Real.sin (a₂ j) * Real.cos (b₂ j))| ≤
          (N : ℝ) * (3 * M) := by
      calc |∑ j : Fin N, (Real.sin (a₁ j) * Real.cos (b₁ j) - Real.sin (a₂ j) * Real.cos (b₂ j))|
          ≤ ∑ j : Fin N, |Real.sin (a₁ j) * Real.cos (b₁ j) - Real.sin (a₂ j) * Real.cos (b₂ j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (3 * M) :=
            Finset.sum_le_sum fun j _ ↦ (abs_sin_mul_cos_sub_le _ _ _ _).trans (h j)
        _ = (N : ℝ) * (3 * M) := by simp
    calc (|C| / (N : ℝ)) *
          |∑ j : Fin N, (Real.sin (a₁ j) * Real.cos (b₁ j) - Real.sin (a₂ j) * Real.cos (b₂ j))|
        ≤ (|C| / (N : ℝ)) * ((N : ℝ) * (3 * M)) := by gcongr
      _ = 3 * |C| * M := by
        rw [div_mul_eq_mul_div, mul_comm |C|, mul_assoc, mul_div_cancel_left₀ _ hN_pos.ne']; ring

private lemma abs_fst_le_norm {N : ℕ} (x y : SwarmState N) (k : Fin N) :
    |x.1 k - y.1 k| ≤ ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x.1 - y.1) k).trans (norm_fst_le (x - y))

private lemma abs_snd_le_norm {N : ℕ} (x y : SwarmState N) (k : Fin N) :
    |x.2 k - y.2 k| ≤ ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x.2 - y.2) k).trans (norm_snd_le (x - y))

private lemma abs_del_sub_le {N : ℕ} (d : ℝ) {f g : Fin N → ℝ} {M : ℝ}
    (h : ∀ k, |f k - g k| ≤ M) (i : Fin N) : |(d - f i) - (d - g i)| ≤ M := by
  rw [show (d - f i) - (d - g i) = -(f i - g i) by ring, abs_neg]; exact h i

private lemma abs_pair_diff_le {N : ℕ} {f g : Fin N → ℝ} {M : ℝ}
    (h : ∀ k, |f k - g k| ≤ M) (j i : Fin N) : |(f j - f i) - (g j - g i)| ≤ 2 * M := by
  rw [show (f j - f i) - (g j - g i) = (f j - g j) + -(f i - g i) by ring]
  calc |(f j - g j) + -(f i - g i)| ≤ |f j - g j| + |-(f i - g i)| := abs_add_le _ _
    _ = |f j - g j| + |f i - g i| := by rw [abs_neg]
    _ ≤ 2 * M := by linarith [h j, h i]

private lemma isStepLipschitz_swarmRHS (N : ℕ) (J K : ℝ)
    (F : SwarmState N → SwarmState N → SwarmState N)
    (hF_cont : Continuous (fun p : ℝ × SwarmState N × SwarmState N ↦ F p.2.1 p.2.2))
    (hF_fst : ∀ del x y i, ‖(F x del).1 i - (F y del).1 i‖ ≤ 3 * |J| * ‖x - y‖)
    (hF_snd : ∀ del x y i, ‖(F x del).2 i - (F y del).2 i‖ ≤ 3 * |K| * ‖x - y‖) :
    ODE.IsStepLipschitz (fun _ cur del ↦ F cur del) := by
  refine ODE.isStepLipschitzOn_of_lipschitz (K := 3 * max |J| |K|) hF_cont.continuousOn ?_
  intro _ _ del x y
  have hK_nonneg : 0 ≤ 3 * max |J| |K| * ‖x - y‖ := by positivity
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg hK_nonneg).mpr fun i ↦ ?_
    simp only [Prod.fst_sub, Pi.sub_apply]
    have hJ : |J| ≤ max |J| |K| := le_max_left _ _
    have hmul : 3 * |J| * ‖x - y‖ ≤ 3 * max |J| |K| * ‖x - y‖ := by gcongr
    exact (hF_fst del x y i).trans hmul
  · refine (pi_norm_le_iff_of_nonneg hK_nonneg).mpr fun i ↦ ?_
    simp only [Prod.snd_sub, Pi.sub_apply]
    have hK : |K| ≤ max |J| |K| := le_max_right _ _
    have hmul : 3 * |K| * ‖x - y‖ ≤ 3 * max |J| |K| * ‖x - y‖ := by gcongr
    exact (hF_snd del x y i).trans hmul

/-- The asymmetric sine-delayed vector field `sineDelayRHS` is globally step-Lipschitz. -/
theorem isStepLipschitz_sineDelayRHS (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ) :
    ODE.IsStepLipschitz (fun _ cur del ↦ sineDelayRHS N v ω J K cur del) := by
  refine isStepLipschitz_swarmRHS N J K (sineDelayRHS N v ω J K) ?_ ?_ ?_
  · refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;> fun_prop
  · intro del x y i; simp only [sineDelayRHS_fst, add_sub_add_left_eq_sub]
    refine norm_sum_sin_cos_diff_le J ‖x - y‖ (norm_nonneg _) _ _ _ _ fun j ↦ ?_
    linarith [abs_del_sub_le (del.1 j) (abs_fst_le_norm x y) i,
      abs_pair_diff_le (abs_snd_le_norm x y) j i]
  · intro del x y i; simp only [sineDelayRHS_snd, add_sub_add_left_eq_sub]
    refine norm_sum_sin_cos_diff_le K ‖x - y‖ (norm_nonneg _) _ _ _ _ fun j ↦ ?_
    linarith [abs_del_sub_le (del.2 j) (abs_snd_le_norm x y) i,
      abs_pair_diff_le (abs_fst_le_norm x y) j i]

/-- The zero-frequency vector field `sineDelayZeroFreqRHS` is globally step-Lipschitz. -/
theorem isStepLipschitz_sineDelayZeroFreqRHS (N : ℕ) (J K : ℝ) :
    ODE.IsStepLipschitz (fun _ cur del ↦ sineDelayZeroFreqRHS N J K cur del) :=
  isStepLipschitz_sineDelayRHS N 0 0 J K

/-- The cosine-delayed asymmetric vector field `cosineDelayRHS` is globally step-Lipschitz. -/
theorem isStepLipschitz_cosineDelayRHS (N : ℕ) (J K : ℝ) :
    ODE.IsStepLipschitz (fun _ cur del ↦ cosineDelayRHS N J K cur del) := by
  refine isStepLipschitz_swarmRHS N J K (cosineDelayRHS N J K) ?_ ?_ ?_
  · refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;> fun_prop
  · intro del x y i; simp only [cosineDelayRHS_fst]
    refine norm_sum_sin_cos_diff_le J ‖x - y‖ (norm_nonneg _) _ _ _ _ fun j ↦ ?_
    linarith [abs_pair_diff_le (abs_fst_le_norm x y) j i,
      abs_del_sub_le (del.2 j) (abs_snd_le_norm x y) i]
  · intro del x y i; simp only [cosineDelayRHS_snd]
    refine norm_sum_sin_cos_diff_le K ‖x - y‖ (norm_nonneg _) _ _ _ _ fun j ↦ ?_
    linarith [abs_pair_diff_le (abs_snd_le_norm x y) j i,
      abs_del_sub_le (del.1 j) (abs_fst_le_norm x y) i]

/-- The symmetrically delayed vector field `symmDelayRHS` is globally step-Lipschitz. -/
theorem isStepLipschitz_symmDelayRHS (N : ℕ) (J K : ℝ) :
    ODE.IsStepLipschitz (fun _ cur del ↦ symmDelayRHS N J K cur del) := by
  refine isStepLipschitz_swarmRHS N J K (symmDelayRHS N J K) ?_ ?_ ?_
  · refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;> fun_prop
  · intro del x y i; simp only [symmDelayRHS_fst]
    refine norm_sum_sin_cos_diff_le J ‖x - y‖ (norm_nonneg _) _ _ _ _ fun j ↦ ?_
    linarith [abs_del_sub_le (del.1 j) (abs_fst_le_norm x y) i,
      abs_del_sub_le (del.2 j) (abs_snd_le_norm x y) i, norm_nonneg (x - y)]
  · intro del x y i; simp only [symmDelayRHS_snd]
    refine norm_sum_sin_cos_diff_le K ‖x - y‖ (norm_nonneg _) _ _ _ _ fun j ↦ ?_
    linarith [abs_del_sub_le (del.2 j) (abs_snd_le_norm x y) i,
      abs_del_sub_le (del.1 j) (abs_fst_le_norm x y) i, norm_nonneg (x - y)]

/-- Global existence and uniqueness for `sineDelayRHS` on $[-\tau, \infty)$ for $\tau > 0$. -/
theorem existsUnique_global_sineDelaySol (N : ℕ) (v ω : Fin N → ℝ) (J K : ℝ)
    {τ : ℝ} (hτ : 0 < τ) {h : ℝ → SwarmState N} (hh : ContinuousOn h (Set.Icc (-τ) 0)) :
    ∃ u : ℝ → SwarmState N,
      ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ sineDelayRHS N v ω J K cur del) h u ∧
      ∀ u', ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ sineDelayRHS N v ω J K cur del) h u' →
        Set.EqOn u' u (Set.Ici (-τ)) :=
  ODE.existsUnique_isGlobalConstantDelaySol hτ hh (isStepLipschitz_sineDelayRHS N v ω J K)

/-- Global existence and uniqueness for `sineDelayZeroFreqRHS` on $[-\tau, \infty)$. -/
theorem existsUnique_global_sineDelayZeroFreqSol (N : ℕ) (J K : ℝ)
    {τ : ℝ} (hτ : 0 < τ) {h : ℝ → SwarmState N} (hh : ContinuousOn h (Set.Icc (-τ) 0)) :
    ∃ u : ℝ → SwarmState N,
      ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ sineDelayZeroFreqRHS N J K cur del) h u ∧
      ∀ u',
        ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ sineDelayZeroFreqRHS N J K cur del) h u' →
          Set.EqOn u' u (Set.Ici (-τ)) :=
  existsUnique_global_sineDelaySol N 0 0 J K hτ hh

/-- Global existence and uniqueness for `cosineDelayRHS` on $[-\tau, \infty)$. -/
theorem existsUnique_global_cosineDelaySol (N : ℕ) (J K : ℝ)
    {τ : ℝ} (hτ : 0 < τ) {h : ℝ → SwarmState N} (hh : ContinuousOn h (Set.Icc (-τ) 0)) :
    ∃ u : ℝ → SwarmState N,
      ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ cosineDelayRHS N J K cur del) h u ∧
      ∀ u', ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ cosineDelayRHS N J K cur del) h u' →
        Set.EqOn u' u (Set.Ici (-τ)) :=
  ODE.existsUnique_isGlobalConstantDelaySol hτ hh (isStepLipschitz_cosineDelayRHS N J K)

/-- Global existence and uniqueness for `symmDelayRHS` on $[-\tau, \infty)$. -/
theorem existsUnique_global_symmDelaySol (N : ℕ) (J K : ℝ)
    {τ : ℝ} (hτ : 0 < τ) {h : ℝ → SwarmState N} (hh : ContinuousOn h (Set.Icc (-τ) 0)) :
    ∃ u : ℝ → SwarmState N,
      ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ symmDelayRHS N J K cur del) h u ∧
      ∀ u', ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ symmDelayRHS N J K cur del) h u' →
        Set.EqOn u' u (Set.Ici (-τ)) :=
  ODE.existsUnique_isGlobalConstantDelaySol hτ hh (isStepLipschitz_symmDelayRHS N J K)

end WellPosedness

/-! ### 4. Macroscopic Observables and Collective State Evaluations -/

section ObservablesAndStates

/-- Euclidean speed $\sqrt{\dot{x}_i^2 + \dot{\theta}_i^2}$ of a single swarmalator. -/
@[expose]
noncomputable def nodeSpeed (vx vθ : ℝ) : ℝ := Real.sqrt (vx ^ 2 + vθ ^ 2)

/-- Definitional unfolding of `nodeSpeed`. -/
theorem nodeSpeed_def (vx vθ : ℝ) : nodeSpeed vx vθ = Real.sqrt (vx ^ 2 + vθ ^ 2) := rfl

/-- Zero velocity has speed $0$. -/
@[simp] theorem nodeSpeed_zero : nodeSpeed 0 0 = 0 := by simp [nodeSpeed]

/-- Population mean speed $V = N^{-1} \sum_{i=1}^N \sqrt{\dot{x}_i^2 + \dot{\theta}_i^2}$. -/
@[expose]
noncomputable def meanSpeed (N : ℕ) (vel : SwarmState N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, nodeSpeed (vel.1 i) (vel.2 i)

/-- Definitional unfolding of `meanSpeed`. -/
theorem meanSpeed_def (N : ℕ) (vel : SwarmState N) :
    meanSpeed N vel = (N : ℝ)⁻¹ * ∑ i : Fin N, nodeSpeed (vel.1 i) (vel.2 i) := rfl

/-- Mean speed of an empty ensemble ($N = 0$) vanishes. -/
@[simp] theorem meanSpeed_zero (vel : SwarmState 0) : meanSpeed 0 vel = 0 := by simp [meanSpeed]

/-- The population mean speed is always nonnegative. -/
theorem meanSpeed_nonneg (N : ℕ) (vel : SwarmState N) : 0 ≤ meanSpeed N vel :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

/-- For $N > 0$ and uniform velocity $(\omega_1, \omega_2)$, `meanSpeed` equals
$\sqrt{\omega_1^2 + \omega_2^2}$. -/
theorem meanSpeed_const {N : ℕ} (hn : 0 < N) (ω₁ ω₂ : ℝ) :
    meanSpeed N (fun _ ↦ ω₁, fun _ ↦ ω₂) = Real.sqrt (ω₁ ^ 2 + ω₂ ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [meanSpeed_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN, nodeSpeed_def]

/-- Complex spatial-phase mean field $N^{-1} \sum_{j=1}^N e^{\iota(x_j + \sigma \theta_j)}$. -/
@[expose]
noncomputable def spatialPhaseMeanField (N : ℕ) (s : SwarmState N) (sign : ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N (fun j ↦ s.1 j + sign * s.2 j)

/-- Definitional unfolding of `spatialPhaseMeanField`. -/
theorem spatialPhaseMeanField_def (N : ℕ) (s : SwarmState N) (sign : ℝ) :
    spatialPhaseMeanField N s sign =
      Dynamics.kuramotoMeanField N (fun j ↦ s.1 j + sign * s.2 j) := rfl

/-- Spatial-phase mean field vanishes for $N = 0$. -/
@[simp] theorem spatialPhaseMeanField_zero (s : SwarmState 0) (sign : ℝ) :
    spatialPhaseMeanField 0 s sign = 0 := by simp [spatialPhaseMeanField]

/-- Scalar spatial-phase order parameter
$S_{\sigma} = \left|N^{-1} \sum_{j=1}^N e^{\iota(x_j + \sigma \theta_j)}\right|$. -/
@[expose]
noncomputable def spatialPhaseOrderParam (N : ℕ) (s : SwarmState N) (sign : ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N (fun j ↦ s.1 j + sign * s.2 j)

/-- Definitional unfolding of `spatialPhaseOrderParam`. -/
theorem spatialPhaseOrderParam_def (N : ℕ) (s : SwarmState N) (sign : ℝ) :
    spatialPhaseOrderParam N s sign =
      Dynamics.kuramotoOrderParam N (fun j ↦ s.1 j + sign * s.2 j) := rfl

/-- Spatial-phase order parameter vanishes for $N = 0$. -/
@[simp] theorem spatialPhaseOrderParam_zero (s : SwarmState 0) (sign : ℝ) :
    spatialPhaseOrderParam 0 s sign = 0 := by simp [spatialPhaseOrderParam]

/-- The spatial-phase order parameter is always nonnegative. -/
theorem spatialPhaseOrderParam_nonneg (N : ℕ) (s : SwarmState N) (sign : ℝ) :
    0 ≤ spatialPhaseOrderParam N s sign := Dynamics.kuramotoOrderParam_nonneg N _

/-- The spatial-phase order parameter is bounded above by $1$. -/
theorem spatialPhaseOrderParam_le_one (N : ℕ) (s : SwarmState N) (sign : ℝ) :
    spatialPhaseOrderParam N s sign ≤ 1 := Dynamics.kuramotoOrderParam_le_one N _

private lemma complex_exp_I_mul_add_int_two_pi (θ : ℝ) (m : ℤ) :
    Complex.exp (Complex.I * ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  have heq : Complex.I * ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Invariance of `spatialPhaseOrderParam` under integer $2\pi$-shifts when
$\sigma \in \{1, -1\}$. -/
theorem spatialPhaseOrderParam_add_two_pi_int (N : ℕ) (s : SwarmState N) (sign : ℝ)
    (hsign : sign = 1 ∨ sign = -1) (kx kθ : Fin N → ℤ) :
    spatialPhaseOrderParam N
      (fun j ↦ s.1 j + 2 * Real.pi * (kx j : ℝ),
       fun j ↦ s.2 j + 2 * Real.pi * (kθ j : ℝ)) sign = spatialPhaseOrderParam N s sign := by
  simp only [spatialPhaseOrderParam_def, Dynamics.kuramotoOrderParam_def,
    Dynamics.kuramotoMeanField_def]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hsign with rfl | rfl
  · have harg : (s.1 j + 2 * Real.pi * (kx j : ℝ)) + 1 * (s.2 j + 2 * Real.pi * (kθ j : ℝ)) =
        (s.1 j + 1 * s.2 j) + ((kx j + kθ j : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, complex_exp_I_mul_add_int_two_pi]
  · have harg :
        (s.1 j + 2 * Real.pi * (kx j : ℝ)) + (-1) * (s.2 j + 2 * Real.pi * (kθ j : ℝ)) =
          (s.1 j + (-1) * s.2 j) + ((kx j - kθ j : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, complex_exp_I_mul_add_int_two_pi]

/-- Invariance of $S_+$ (`sign = 1`) under integer $2\pi$-shifts. -/
theorem spatialPhaseOrderParam_add_two_pi_int_one (N : ℕ) (s : SwarmState N) (kx kθ : Fin N → ℤ) :
    spatialPhaseOrderParam N
      (fun j ↦ s.1 j + 2 * Real.pi * (kx j : ℝ),
       fun j ↦ s.2 j + 2 * Real.pi * (kθ j : ℝ)) 1 = spatialPhaseOrderParam N s 1 :=
  spatialPhaseOrderParam_add_two_pi_int N s 1 (Or.inl rfl) kx kθ

/-- Invariance of $S_-$ (`sign = -1`) under integer $2\pi$-shifts. -/
theorem spatialPhaseOrderParam_add_two_pi_int_neg_one (N : ℕ) (s : SwarmState N)
    (kx kθ : Fin N → ℤ) :
    spatialPhaseOrderParam N
      (fun j ↦ s.1 j + 2 * Real.pi * (kx j : ℝ),
       fun j ↦ s.2 j + 2 * Real.pi * (kθ j : ℝ)) (-1) = spatialPhaseOrderParam N s (-1) :=
  spatialPhaseOrderParam_add_two_pi_int N s (-1) (Or.inr rfl) kx kθ

/-- Perfect linear correlation ($x_j + \sigma \theta_j = c$ for all $j$, with $\sigma \in \{1, -1\}$
and $N > 0$) yields $S_{\sigma} = 1$. -/
theorem spatialPhaseOrderParam_eq_one_of_linear_corr {N : ℕ} (hn : 0 < N)
    (s : SwarmState N) (sign c : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (hcorr : ∀ j : Fin N, s.1 j + sign * s.2 j = c) :
    spatialPhaseOrderParam N s sign = 1 := by
  rcases hsign with rfl | rfl
  · have hfun : (fun j : Fin N ↦ s.1 j + 1 * s.2 j) = fun _ ↦ c := funext hcorr
    rw [spatialPhaseOrderParam_def, hfun, Dynamics.kuramotoOrderParam_const hn c]
  · have hfun : (fun j : Fin N ↦ s.1 j + (-1) * s.2 j) = fun _ ↦ c := funext hcorr
    rw [spatialPhaseOrderParam_def, hfun, Dynamics.kuramotoOrderParam_const hn c]

/-- Two-cluster $\pi$-state configuration $x_j = x_s + \chi_j$, $\theta_j = \theta_s + \chi_j$. -/
@[expose]
def twoClusterState (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) : SwarmState N :=
  (fun j ↦ xs + χ j, fun j ↦ θs + χ j)

/-- Definitional unfolding of `twoClusterState`. -/
theorem twoClusterState_def (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) :
    twoClusterState N xs θs χ = (fun j ↦ xs + χ j, fun j ↦ θs + χ j) := rfl

/-- Spatial coordinate of `twoClusterState`. -/
@[simp] theorem twoClusterState_fst (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) (j : Fin N) :
    (twoClusterState N xs θs χ).1 j = xs + χ j := rfl

/-- Phase coordinate of `twoClusterState`. -/
@[simp] theorem twoClusterState_snd (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) (j : Fin N) :
    (twoClusterState N xs θs χ).2 j = θs + χ j := rfl

/-- For any nonempty two-cluster $\pi$-state ($\chi_j \in \{0, \pi\}$), $(S_+, S_-) = (1, 1)$. -/
theorem spatialPhaseOrderParam_twoClusterState {N : ℕ} (hn : 0 < N) (xs θs : ℝ)
    (χ : Fin N → ℝ) (hχ : ∀ j : Fin N, χ j = 0 ∨ χ j = Real.pi) :
    spatialPhaseOrderParam N (twoClusterState N xs θs χ) 1 = 1 ∧
      spatialPhaseOrderParam N (twoClusterState N xs θs χ) (-1) = 1 := by
  constructor
  · have hmean :
        Dynamics.kuramotoMeanField N
          (fun j ↦ (twoClusterState N xs θs χ).1 j + 1 * (twoClusterState N xs θs χ).2 j) =
          Dynamics.kuramotoMeanField N (fun _ ↦ xs + θs) := by
      simp only [Dynamics.kuramotoMeanField_def]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hχ j with h0 | hpi
      · simp [twoClusterState_fst, twoClusterState_snd, h0]
      · have harg : (twoClusterState N xs θs χ).1 j + 1 * (twoClusterState N xs θs χ).2 j =
            (xs + θs) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
          simp only [twoClusterState_fst, twoClusterState_snd, hpi, Int.cast_one]; ring
        rw [harg, complex_exp_I_mul_add_int_two_pi]
    rw [spatialPhaseOrderParam_def, Dynamics.kuramotoOrderParam_def, hmean,
      ← Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoOrderParam_const hn (xs + θs)]
  · exact spatialPhaseOrderParam_eq_one_of_linear_corr hn (twoClusterState N xs θs χ) (-1)
      (xs - θs) (Or.inr rfl) fun j ↦ by simp [twoClusterState_fst, twoClusterState_snd]; ring

private lemma sum_fin_exp_two_pi_mul_div_eq_zero {N : ℕ} {k : ℤ} (hk : ¬ (N : ℤ) ∣ k) :
    (∑ j : Fin N,
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) = 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    let z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ))
    have hterm :
        (∑ j : Fin N,
          Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
          ∑ j ∈ Finset.range N, z ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hzN : z ^ N = 1 := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
        push_cast; field_simp [hN_c]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne : z ≠ 1 := by
      intro hz1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have hmul : Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) =
          Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hm]; push_cast; ring
      have hm_real : 2 * Real.pi * (k : ℝ) / (N : ℝ) = (m : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hmul)
      have hm_int : (k : ℝ) = ((N : ℤ) * m : ℤ) := by
        have hdiv := (div_eq_iff hN_pos.ne').mp hm_real
        push_cast; exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
      exact hk ⟨m, Int.cast_inj.mp hm_int⟩
    have hgeom := geom_sum_mul z N
    rw [hzN, sub_self, mul_eq_zero] at hgeom
    rw [hterm]; exact hgeom.resolve_right (sub_ne_zero.mpr hz_ne)

/-- Phase wave state $x_j = \theta_j = 2\pi j / N$. -/
@[expose]
noncomputable def phaseWaveState (N : ℕ) : SwarmState N :=
  (fun j : Fin N ↦ 2 * Real.pi * (j : ℝ) / (N : ℝ),
   fun j : Fin N ↦ 2 * Real.pi * (j : ℝ) / (N : ℝ))

/-- Definitional unfolding of `phaseWaveState`. -/
theorem phaseWaveState_def (N : ℕ) : phaseWaveState N =
    (fun j : Fin N ↦ 2 * Real.pi * (j : ℝ) / (N : ℝ),
     fun j : Fin N ↦ 2 * Real.pi * (j : ℝ) / (N : ℝ)) := rfl

/-- Spatial coordinate of `phaseWaveState`. -/
@[simp] theorem phaseWaveState_fst (N : ℕ) (j : Fin N) :
    (phaseWaveState N).1 j = 2 * Real.pi * (j : ℝ) / (N : ℝ) := rfl

/-- Phase coordinate of `phaseWaveState`. -/
@[simp] theorem phaseWaveState_snd (N : ℕ) (j : Fin N) :
    (phaseWaveState N).2 j = 2 * Real.pi * (j : ℝ) / (N : ℝ) := rfl

/-- For $N \ge 3$, the phase wave state satisfies $(S_+, S_-) = (0, 1)$. -/
theorem spatialPhaseOrderParam_phaseWaveState {N : ℕ} (hN : 3 ≤ N) :
    spatialPhaseOrderParam N (phaseWaveState N) 1 = 0 ∧
      spatialPhaseOrderParam N (phaseWaveState N) (-1) = 1 := by
  constructor
  · have hndvd : ¬ (N : ℤ) ∣ (2 : ℤ) := by
      intro hdvd; have hle : N ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdvd); omega
    have hcongr :
        (∑ j : Fin N, Complex.exp (Complex.I *
          (((phaseWaveState N).1 j + 1 * (phaseWaveState N).2 j : ℝ) : ℂ))) =
          ∑ j : Fin N, Complex.exp (Complex.I *
            ((2 * Real.pi * ((2 : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : (phaseWaveState N).1 j + 1 * (phaseWaveState N).2 j =
          2 * Real.pi * ((2 : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) := by
        simp only [phaseWaveState_fst, phaseWaveState_snd, Int.cast_ofNat]; ring
      rw [harg]
    simp only [spatialPhaseOrderParam_def, Dynamics.kuramotoOrderParam_def,
      Dynamics.kuramotoMeanField_def, hcongr, sum_fin_exp_two_pi_mul_div_eq_zero hndvd,
      mul_zero, norm_zero]
  · exact spatialPhaseOrderParam_eq_one_of_linear_corr (by omega) (phaseWaveState N) (-1) 0
      (Or.inr rfl) fun j ↦ by simp [phaseWaveState_fst, phaseWaveState_snd]

/-- Uniform $M \times M$ lattice state $(2\pi a / M, 2\pi b / M)$ via `finProdFinEquiv.symm`. -/
@[expose]
noncomputable def uniformGridState (M : ℕ) : SwarmState (M * M) :=
  (fun j ↦ 2 * Real.pi * ((finProdFinEquiv.symm j).1 : ℝ) / (M : ℝ),
   fun j ↦ 2 * Real.pi * ((finProdFinEquiv.symm j).2 : ℝ) / (M : ℝ))

/-- Definitional unfolding of `uniformGridState`. -/
theorem uniformGridState_def (M : ℕ) : uniformGridState M =
    (fun j ↦ 2 * Real.pi * ((finProdFinEquiv.symm j).1 : ℝ) / (M : ℝ),
     fun j ↦ 2 * Real.pi * ((finProdFinEquiv.symm j).2 : ℝ) / (M : ℝ)) := rfl

/-- Spatial coordinate of `uniformGridState`. -/
@[simp] theorem uniformGridState_fst (M : ℕ) (j : Fin (M * M)) :
    (uniformGridState M).1 j = 2 * Real.pi * ((finProdFinEquiv.symm j).1 : ℝ) / (M : ℝ) := rfl

/-- Phase coordinate of `uniformGridState`. -/
@[simp] theorem uniformGridState_snd (M : ℕ) (j : Fin (M * M)) :
    (uniformGridState M).2 j = 2 * Real.pi * ((finProdFinEquiv.symm j).2 : ℝ) / (M : ℝ) := rfl

private lemma spatialPhaseOrderParam_uniformGridState_aux {M : ℕ} (hM : 2 ≤ M) (sign : ℝ) :
    spatialPhaseOrderParam (M * M) (uniformGridState M) sign = 0 := by
  have hndvd : ¬ (M : ℤ) ∣ (1 : ℤ) := by
    intro hdvd; have hle : M ≤ 1 := Nat.le_of_dvd zero_lt_one (Int.ofNat_dvd.mp hdvd); omega
  have hprod_sum :
      (∑ j : Fin (M * M), Complex.exp (Complex.I *
        (((uniformGridState M).1 j + sign * (uniformGridState M).2 j : ℝ) : ℂ))) = 0 := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    have hsplit :
        (∑ p : Fin M × Fin M, Complex.exp (Complex.I *
          (((uniformGridState M).1 (finProdFinEquiv p) +
            sign * (uniformGridState M).2 (finProdFinEquiv p) : ℝ) : ℂ))) =
          (∑ a : Fin M, Complex.exp (Complex.I *
            ((2 * Real.pi * ((1 : ℤ) : ℝ) * (a : ℝ) / (M : ℝ) : ℝ) : ℂ))) *
            (∑ b : Fin M, Complex.exp (Complex.I *
              ((sign * (2 * Real.pi * (b : ℝ) / (M : ℝ)) : ℝ) : ℂ))) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [uniformGridState_fst, uniformGridState_snd, Equiv.symm_apply_apply,
        Int.cast_one, mul_one]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit, sum_fin_exp_two_pi_mul_div_eq_zero hndvd, zero_mul]
  simp only [spatialPhaseOrderParam_def, Dynamics.kuramotoOrderParam_def,
    Dynamics.kuramotoMeanField_def, hprod_sum, mul_zero, norm_zero]

/-- For $M \ge 2$, the uniform $M \times M$ lattice state satisfies $(S_+, S_-) = (0, 0)$. -/
theorem spatialPhaseOrderParam_uniformGridState {M : ℕ} (hM : 2 ≤ M) :
    spatialPhaseOrderParam (M * M) (uniformGridState M) 1 = 0 ∧
      spatialPhaseOrderParam (M * M) (uniformGridState M) (-1) = 0 :=
  ⟨spatialPhaseOrderParam_uniformGridState_aux hM 1,
   spatialPhaseOrderParam_uniformGridState_aux hM (-1)⟩

end ObservablesAndStates

end Papers.arxiv_2605_11713
