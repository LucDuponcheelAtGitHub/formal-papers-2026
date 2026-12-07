module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_22058.RegisterMachine

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Monitor ODE Carrier, Cubic Relaxation, and Summable Gain

Foundation for Section 4 (`\label{sec:monitor}`) of Milan Korda, *"Lyapunov stability of
polynomial vector fields is undecidable"* (`arXiv:2609.22058v2`), under standard Lean axioms.

## Main declarations

* **Constants and monitor state carrier**: `monitorK`, `kappa`, `monitorDelta`,
  `monitorCapDelta`, `monBound`, `MonitorState`, `monTheta`, `monU`, `monV`, `monA`, `monB`,
  `mkMonitor`, `forcingNorm`, `monitorForcedField`, `monitorField`, `locallyLipschitz_monitorField`,
  `monitorMu`, `monitorOutput`, `IsMonitorSol`, `IsGlobalMonitorSol`.
* **Cubic relaxation (`\label{lem:cubic}`)**: `exists_cubic_sol`, `cubic_bound_abs_le`,
  `cubic_comparison_unforced`, `cubic_lower_bound`, `cubic_relaxation`.
* **Clock, middle thirds, and summable gain (`\label{lem:summable}`)**: `turnTime`,
  `monTheta_eq_of_isMonitorSol`, `monU_monV_explicit_of_isMonitorSol`, `monU_sq_add_monV_sq_eq`,
  `monU_monV_at_turn`, `exists_turnStart_of_pos`, `intervalDistZero`, `etaTerm`, `etaCompute`,
  `etaCopy`, `turnForcingMass`, `turnError`, `sum_etaTerm_middleThirds_lt`,
  `sum_turnError_le_monitorCapDelta`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Section 4:
  - Equations `\eqref{eq:monitor}`, `\eqref{eq:output}`: `monitorField`, `monitorForcedField`,
    `monitorOutput`, `IsMonitorSol`.
  - `\label{lem:cubic}`: `cubic_relaxation`, `cubic_lower_bound`, `cubic_bound_abs_le`,
    `exists_cubic_sol`.
  - `\eqref{eq:eta}`, `\label{lem:summable}`: `etaTerm`, `sum_etaTerm_middleThirds_lt`,
    `sum_turnError_le_monitorCapDelta`.

-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2609_22058

/-! ### 1. Constants, State Carrier, Monitor Field, Output, and Solution Predicates -/

section MonitorSetup

/-- Gain constant `K = 2 ^ 20`. -/
def monitorK : ℝ := (2 ^ 20 : ℝ)
lemma monitorK_def : monitorK = (2 ^ 20 : ℝ) := rfl
lemma monitorK_pos : 0 < monitorK := by rw [monitorK_def]; positivity

/-- Clock-dependent cubic relaxation gain `κ(θ) = K * (1 + θ ^ 2) ^ 2`. -/
def kappa (θ : ℝ) : ℝ := monitorK * (1 + θ ^ 2) ^ 2
lemma kappa_def (θ : ℝ) : kappa θ = monitorK * (1 + θ ^ 2) ^ 2 := rfl
lemma kappa_pos (θ : ℝ) : 0 < kappa θ := by
  rw [kappa_def]; exact mul_pos monitorK_pos (pow_pos (by positivity) 2)

lemma monitorK_rpow_neg_half : monitorK ^ (-1 / 2 : ℝ) = (2 ^ (-10 : ℤ) : ℝ) := by
  rw [monitorK_def, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, show (2 ^ 20 : ℝ) = (2 ^ 10 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by positivity)]; norm_num

/-- Total forcing tolerance `δ = 2 ^ (-8)`. -/
noncomputable def monitorDelta : ℝ := 2 ^ (-8 : ℤ)
lemma monitorDelta_def : monitorDelta = 2 ^ (-8 : ℤ) := rfl
lemma monitorDelta_pos : 0 < monitorDelta := by rw [monitorDelta_def]; positivity

/-- Accumulated error bound `Δ = 11 * 2 ^ (-10)`. -/
noncomputable def monitorCapDelta : ℝ := 11 * 2 ^ (-10 : ℤ)
lemma monitorCapDelta_def : monitorCapDelta = 11 * 2 ^ (-10 : ℤ) := rfl
lemma monitorCapDelta_pos : 0 < monitorCapDelta := by rw [monitorCapDelta_def]; positivity
lemma monitorCapDelta_eq : monitorCapDelta = 2 * monitorDelta + 3 * monitorK ^ (-1 / 2 : ℝ) := by
  rw [monitorCapDelta_def, monitorDelta_def, monitorK_rpow_neg_half]; norm_num
lemma monitorCapDelta_add_monitorDelta_lt : monitorCapDelta + monitorDelta < 1 / 32 := by
  rw [monitorCapDelta_def, monitorDelta_def]; norm_num

/-- Halting output bound `A_n = 3 * (T + 3)` for a register machine halting in `T` steps. -/
def monBound (T : ℕ) : ℝ := 3 * ((T : ℝ) + 3)
lemma monBound_def (T : ℕ) : monBound T = 3 * ((T : ℝ) + 3) := rfl
lemma monBound_nonneg (T : ℕ) : 0 ≤ monBound T := by rw [monBound_def]; positivity

/-- Monitor state space `ℝ^{3 + 2(k + 3)}` carrying `(θ, u, v, a, b)`. -/
abbrev MonitorState (k : ℕ) : Type := EuclideanSpace ℝ (Fin (3 + 2 * (k + 3)))

/-- Clock angle/counter coordinate `θ` (index `0`). -/
def monTheta {k : ℕ} (x : MonitorState k) : ℝ := x ⟨0, by omega⟩
/-- Oscillator coordinate `u` (index `1`). -/
def monU {k : ℕ} (x : MonitorState k) : ℝ := x ⟨1, by omega⟩
/-- Oscillator coordinate `v` (index `2`). -/
def monV {k : ℕ} (x : MonitorState k) : ℝ := x ⟨2, by omega⟩
/-- First machine-state copy `a : Fin (k + 3) → ℝ`. -/
def monA {k : ℕ} (x : MonitorState k) : Fin (k + 3) → ℝ := fun i ↦ x ⟨3 + i.val, by omega⟩
/-- Second machine-state copy `b : Fin (k + 3) → ℝ`. -/
def monB {k : ℕ} (x : MonitorState k) : Fin (k + 3) → ℝ :=
  fun i ↦ x ⟨3 + (k + 3) + i.val, by omega⟩

lemma monTheta_def {k : ℕ} (x : MonitorState k) : monTheta x = x ⟨0, by omega⟩ := rfl
lemma monU_def {k : ℕ} (x : MonitorState k) : monU x = x ⟨1, by omega⟩ := rfl
lemma monV_def {k : ℕ} (x : MonitorState k) : monV x = x ⟨2, by omega⟩ := rfl
lemma monA_def {k : ℕ} (x : MonitorState k) : monA x = fun i ↦ x ⟨3 + i.val, by omega⟩ := rfl
lemma monB_def {k : ℕ} (x : MonitorState k) :
    monB x = fun i ↦ x ⟨3 + (k + 3) + i.val, by omega⟩ := rfl

@[simp] lemma monTheta_sub {k : ℕ} (x y : MonitorState k) :
    monTheta (x - y) = monTheta x - monTheta y := rfl
@[simp] lemma monU_sub {k : ℕ} (x y : MonitorState k) : monU (x - y) = monU x - monU y := rfl
@[simp] lemma monV_sub {k : ℕ} (x y : MonitorState k) : monV (x - y) = monV x - monV y := rfl
@[simp] lemma monA_sub {k : ℕ} (x y : MonitorState k) : monA (x - y) = monA x - monA y := rfl
@[simp] lemma monB_sub {k : ℕ} (x y : MonitorState k) : monB (x - y) = monB x - monB y := rfl

/-- Pack `(θ, u, v, a, b)` into `MonitorState k`. -/
def mkMonitor {k : ℕ} (θ u v : ℝ) (a b : Fin (k + 3) → ℝ) : MonitorState k :=
  WithLp.toLp 2 fun j : Fin (3 + 2 * (k + 3)) ↦
    if h0 : j.val = 0 then θ else if h1 : j.val = 1 then u else if h2 : j.val = 2 then v
    else if h3 : j.val < 3 + (k + 3) then a ⟨j.val - 3, by omega⟩
    else b ⟨j.val - (3 + (k + 3)), by omega⟩

lemma mkMonitor_def {k : ℕ} (θ u v : ℝ) (a b : Fin (k + 3) → ℝ) :
    mkMonitor θ u v a b = WithLp.toLp 2 fun j : Fin (3 + 2 * (k + 3)) ↦
      if h0 : j.val = 0 then θ else if h1 : j.val = 1 then u else if h2 : j.val = 2 then v
      else if h3 : j.val < 3 + (k + 3) then a ⟨j.val - 3, by omega⟩
      else b ⟨j.val - (3 + (k + 3)), by omega⟩ := rfl

@[simp, grind =] lemma monTheta_mkMonitor {k : ℕ} (θ u v : ℝ) (a b : Fin (k + 3) → ℝ) :
    monTheta (mkMonitor θ u v a b) = θ := rfl
@[simp, grind =] lemma monU_mkMonitor {k : ℕ} (θ u v : ℝ) (a b : Fin (k + 3) → ℝ) :
    monU (mkMonitor θ u v a b) = u := rfl
@[simp, grind =] lemma monV_mkMonitor {k : ℕ} (θ u v : ℝ) (a b : Fin (k + 3) → ℝ) :
    monV (mkMonitor θ u v a b) = v := rfl
@[simp, grind =] lemma monA_mkMonitor {k : ℕ} (θ u v : ℝ) (a b : Fin (k + 3) → ℝ) :
    monA (mkMonitor θ u v a b) = a := by
  ext i; simp only [monA_def, mkMonitor_def]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega)]
  congr 1; ext; simp
@[simp, grind =] lemma monB_mkMonitor {k : ℕ} (θ u v : ℝ) (a b : Fin (k + 3) → ℝ) :
    monB (mkMonitor θ u v a b) = b := by
  ext i; simp only [monB_def, mkMonitor_def]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]
  congr 1; ext; simp

private lemma monitor_forall_idx {k : ℕ} {P : Fin (3 + 2 * (k + 3)) → Prop}
    (hθ : P ⟨0, by omega⟩) (hu : P ⟨1, by omega⟩) (hv : P ⟨2, by omega⟩)
    (ha : ∀ i : Fin (k + 3), P ⟨3 + i.val, by omega⟩)
    (hb : ∀ i : Fin (k + 3), P ⟨3 + (k + 3) + i.val, by omega⟩) :
    ∀ j : Fin (3 + 2 * (k + 3)), P j
  | ⟨0, _⟩ => hθ
  | ⟨1, _⟩ => hu
  | ⟨2, _⟩ => hv
  | ⟨j + 3, hj⟩ => by
    by_cases hlt : j < k + 3
    · exact (Fin.ext (by dsimp; omega) : (⟨j + 3, hj⟩ : Fin (3 + 2 * (k + 3))) =
        ⟨3 + (⟨j, hlt⟩ : Fin (k + 3)).val, by omega⟩) ▸ ha ⟨j, hlt⟩
    · exact (Fin.ext (by dsimp; omega) : (⟨j + 3, hj⟩ : Fin (3 + 2 * (k + 3))) =
        ⟨3 + (k + 3) + (⟨j - (k + 3), by omega⟩ : Fin (k + 3)).val, by omega⟩) ▸
        hb ⟨j - (k + 3), by omega⟩

lemma monitor_ext {k : ℕ} {x y : MonitorState k} (hθ : monTheta x = monTheta y)
    (hu : monU x = monU y) (hv : monV x = monV y) (ha : monA x = monA y) (hb : monB x = monB y) :
    x = y := by
  ext j; revert j; exact monitor_forall_idx hθ hu hv (fun i ↦ congrFun ha i)
    (fun i ↦ congrFun hb i)

@[simp] lemma mkMonitor_self {k : ℕ} (x : MonitorState k) :
    mkMonitor (monTheta x) (monU x) (monV x) (monA x) (monB x) = x :=
  monitor_ext rfl rfl rfl (monA_mkMonitor _ _ _ _ _) (monB_mkMonitor _ _ _ _ _)

lemma abs_monTheta_le {k : ℕ} (x : MonitorState k) : |monTheta x| ≤ ‖x‖ :=
  PiLp.norm_apply_le x _
lemma abs_monU_le {k : ℕ} (x : MonitorState k) : |monU x| ≤ ‖x‖ := PiLp.norm_apply_le x _
lemma abs_monV_le {k : ℕ} (x : MonitorState k) : |monV x| ≤ ‖x‖ := PiLp.norm_apply_le x _
lemma norm_monA_le {k : ℕ} (x : MonitorState k) : ‖monA x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ PiLp.norm_apply_le x ⟨3 + i.val, by omega⟩
lemma norm_monB_le {k : ℕ} (x : MonitorState k) : ‖monB x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦
    PiLp.norm_apply_le x ⟨3 + (k + 3) + i.val, by omega⟩

lemma norm_monitorState_le {k : ℕ} (x : MonitorState k) :
    ‖x‖ ≤ Real.sqrt (3 + 2 * ((k : ℝ) + 3)) *
      max (max |monTheta x| (max |monU x| |monV x|)) (max ‖monA x‖ ‖monB x‖) := by
  set M := max (max |monTheta x| (max |monU x| |monV x|)) (max ‖monA x‖ ‖monB x‖)
  have hM : 0 ≤ M := le_max_of_le_right (le_max_of_le_left (norm_nonneg _))
  have hcoord : ∀ j : Fin (3 + 2 * (k + 3)), ‖x j‖ ≤ M := monitor_forall_idx
    ((le_max_left _ _).trans (le_max_left _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    (fun i ↦ ((norm_le_pi_norm (monA x) i).trans (le_max_left _ _)).trans (le_max_right _ _))
    (fun i ↦ ((norm_le_pi_norm (monB x) i).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (3 + 2 * ((k : ℝ) + 3)) * M) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
    refine (Finset.sum_le_sum fun j _ ↦ sq_le_sq' (by linarith [norm_nonneg (x j)])
      (hcoord j)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simpa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hM)] using
    Real.sqrt_le_sqrt hsq

lemma hasDerivWithinAt_monitorState_iff {k : ℕ} {x : ℝ → MonitorState k}
    {θ' u' v' : ℝ} {a' b' : Fin (k + 3) → ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt x (mkMonitor θ' u' v' a' b') s t ↔
      HasDerivWithinAt (fun τ ↦ monTheta (x τ)) θ' s t ∧
      HasDerivWithinAt (fun τ ↦ monU (x τ)) u' s t ∧
      HasDerivWithinAt (fun τ ↦ monV (x τ)) v' s t ∧
      (∀ i : Fin (k + 3), HasDerivWithinAt (fun τ ↦ monA (x τ) i) (a' i) s t) ∧
      (∀ i : Fin (k + 3), HasDerivWithinAt (fun τ ↦ monB (x τ) i) (b' i) s t) := by
  refine ⟨fun hx ↦ ?_, fun ⟨hθ, hu, hv, ha, hb⟩ ↦ ?_⟩
  · have hc : ∀ j, HasDerivWithinAt (fun τ ↦ x τ j) (mkMonitor θ' u' v' a' b' j) s t := fun j ↦
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x t) j).comp_hasDerivWithinAt t hx
    exact ⟨hc ⟨0, by omega⟩, hc ⟨1, by omega⟩, hc ⟨2, by omega⟩,
      fun i ↦ (hc ⟨3 + i.val, by omega⟩).congr_deriv (congrFun (monA_mkMonitor θ' u' v' a' b') i),
      fun i ↦ (hc ⟨3 + (k + 3) + i.val, by omega⟩).congr_deriv
        (congrFun (monB_mkMonitor θ' u' v' a' b') i)⟩
  · let f : ℝ → ∀ _ : Fin (3 + 2 * (k + 3)), ℝ := fun τ j ↦ x τ j
    have hpi : HasDerivWithinAt f (fun j ↦ mkMonitor θ' u' v' a' b' j) s t := by
      refine hasDerivWithinAt_pi.mpr (monitor_forall_idx hθ hu hv ?_ ?_)
      · intro i
        exact (ha i).congr_deriv (congrFun (monA_mkMonitor θ' u' v' a' b') i).symm
      · intro i
        exact (hb i).congr_deriv (congrFun (monB_mkMonitor θ' u' v' a' b') i).symm
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (f t)).comp_hasDerivWithinAt t hpi

lemma continuousOn_monitorState_iff {k : ℕ} {x : ℝ → MonitorState k} {s : Set ℝ} :
    ContinuousOn x s ↔
      ContinuousOn (fun τ ↦ monTheta (x τ)) s ∧ ContinuousOn (fun τ ↦ monU (x τ)) s ∧
      ContinuousOn (fun τ ↦ monV (x τ)) s ∧
      (∀ i : Fin (k + 3), ContinuousOn (fun τ ↦ monA (x τ) i) s) ∧
      (∀ i : Fin (k + 3), ContinuousOn (fun τ ↦ monB (x τ) i) s) := by
  refine ⟨fun hx ↦ ?_, fun ⟨hθ, hu, hv, ha, hb⟩ ↦
    (PiLp.continuous_toLp (2 : ℝ≥0∞) (fun _ : Fin (3 + 2 * (k + 3)) ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr (monitor_forall_idx hθ hu hv ha hb))⟩
  have hc : ∀ j, ContinuousOn (fun τ ↦ x τ j) s := fun j ↦
    (PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (3 + 2 * (k + 3)) ↦ ℝ) j).comp_continuousOn hx
  exact ⟨hc ⟨0, by omega⟩, hc ⟨1, by omega⟩, hc ⟨2, by omega⟩,
    fun i ↦ hc ⟨3 + i.val, by omega⟩, fun i ↦ hc ⟨3 + (k + 3) + i.val, by omega⟩⟩

/-- Sup norm `‖(φ_a, φ_b)‖_∞ = max ‖φ_a‖_∞ ‖φ_b‖_∞` on forcing pairs. -/
def forcingNorm {k : ℕ} (p : (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) : ℝ := max ‖p.1‖ ‖p.2‖
lemma forcingNorm_def {k : ℕ} (p : (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) :
    forcingNorm p = max ‖p.1‖ ‖p.2‖ := rfl
@[simp] lemma forcingNorm_zero {k : ℕ} :
    forcingNorm (k := k) (0, 0) = 0 := by simp [forcingNorm_def]
lemma forcingNorm_nonneg {k : ℕ} (p : (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) :
    0 ≤ forcingNorm p := le_max_of_le_left (norm_nonneg p.1)
lemma norm_fst_le_forcingNorm {k : ℕ} (p : (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) :
    ‖p.1‖ ≤ forcingNorm p := le_max_left _ _
lemma norm_snd_le_forcingNorm {k : ℕ} (p : (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) :
    ‖p.2‖ ≤ forcingNorm p := le_max_right _ _
lemma continuous_forcingNorm {k : ℕ} : Continuous (forcingNorm (k := k)) := by
  rw [show forcingNorm (k := k) = fun p ↦ max ‖p.1‖ ‖p.2‖ from funext forcingNorm_def]
  exact (continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)

/-- Forced monitor vector field `f(x) + (0, 0, 0, φ_a(t), φ_b(t))`. -/
noncomputable def monitorForcedField {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t : ℝ) (x : MonitorState k) :
    MonitorState k :=
  mkMonitor 1 (-monV x) (monU x)
    (fun i ↦ kappa (monTheta x) * posPart (-monU x) * (monB x i - monA x i) ^ 3 + (φ t).1 i)
    (fun i ↦ kappa (monTheta x) * posPart (monU x) * (realStepH U n (monA x) i - monB x i) ^ 3 +
      (φ t).2 i)

lemma monitorForcedField_def {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t : ℝ) (x : MonitorState k) :
    monitorForcedField U n φ t x = mkMonitor 1 (-monV x) (monU x)
      (fun i ↦ kappa (monTheta x) * posPart (-monU x) * (monB x i - monA x i) ^ 3 + (φ t).1 i)
      (fun i ↦ kappa (monTheta x) * posPart (monU x) *
        (realStepH U n (monA x) i - monB x i) ^ 3 + (φ t).2 i) := rfl

/-- Unforced monitor vector field `f` (`φ = 0`). -/
noncomputable def monitorField {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : MonitorState k) : MonitorState k :=
  monitorForcedField U n (fun _ ↦ (0, 0)) 0 x
lemma monitorField_def {k S : ℕ} (U : RegMachine k S) (n : ℕ) (x : MonitorState k) :
    monitorField U n x = monitorForcedField U n (fun _ ↦ (0, 0)) 0 x := rfl

@[simp] lemma monitorForcedField_zero {k S : ℕ} (U : RegMachine k S) (n : ℕ) (t : ℝ)
    (x : MonitorState k) :
    monitorForcedField U n (fun _ ↦ (0, 0)) t x = monitorField U n x := by
  rw [monitorField_def, monitorForcedField_def, monitorForcedField_def]

@[simp] lemma monTheta_monitorForcedField {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t : ℝ) (x : MonitorState k) :
    monTheta (monitorForcedField U n φ t x) = 1 := rfl
@[simp] lemma monU_monitorForcedField {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t : ℝ) (x : MonitorState k) :
    monU (monitorForcedField U n φ t x) = -monV x := rfl
@[simp] lemma monV_monitorForcedField {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t : ℝ) (x : MonitorState k) :
    monV (monitorForcedField U n φ t x) = monU x := rfl
@[simp] lemma monA_monitorForcedField {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t : ℝ) (x : MonitorState k) :
    monA (monitorForcedField U n φ t x) = fun i ↦
      kappa (monTheta x) * posPart (-monU x) * (monB x i - monA x i) ^ 3 + (φ t).1 i :=
  monA_mkMonitor _ _ _ _ _
@[simp] lemma monB_monitorForcedField {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t : ℝ) (x : MonitorState k) :
    monB (monitorForcedField U n φ t x) = fun i ↦
      kappa (monTheta x) * posPart (monU x) * (realStepH U n (monA x) i - monB x i) ^ 3 +
        (φ t).2 i :=
  monB_mkMonitor _ _ _ _ _

lemma monitorForcedField_sub_eq_monitorField_sub {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t : ℝ) (x y : MonitorState k) :
    monitorForcedField U n φ t x - monitorForcedField U n φ t y =
      monitorField U n x - monitorField U n y := by
  rw [monitorField_def, monitorField_def]
  exact monitor_ext (by simp [monitorForcedField_def]) (by simp [monitorForcedField_def])
    (by simp [monitorForcedField_def])
    (by ext i; simp [monitorForcedField_def]) (by ext i; simp [monitorForcedField_def])

private lemma locallyLipschitz_mul_real_aux {α : Type*} [PseudoMetricSpace α] {f g : α → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) : LocallyLipschitz fun x ↦ f x * g x := by
  intro x; obtain ⟨Kf, tf, htf, hLf⟩ := hf x; obtain ⟨Kg, tg, htg, hLg⟩ := hg x
  obtain ⟨r, hr0, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem htf htg)
  let Mf : ℝ≥0 := ⟨|f x| + (Kf : ℝ) * r, by positivity⟩
  let Mg : ℝ≥0 := ⟨|g x| + (Kg : ℝ) * r, by positivity⟩
  refine ⟨Mf * Kg + Mg * Kf, Metric.ball x r, Metric.ball_mem_nhds x hr0, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro y hy z hz
  have hy' := hr_sub hy; have hz' := hr_sub hz; have hx' := hr_sub (Metric.mem_ball_self hr0)
  have hfy : |f y| ≤ (Mf : ℝ) := by
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hLf) y hy'.1 x hx'.1
    have h2 : (Kf : ℝ) * dist y x ≤ (Kf : ℝ) * r := by gcongr; exact (Metric.mem_ball.mp hy).le
    rw [Real.dist_eq] at h1; have := abs_sub_abs_le_abs_sub (f y) (f x)
    change |f y| ≤ |f x| + (Kf : ℝ) * r; linarith
  have hgz : |g z| ≤ (Mg : ℝ) := by
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hLg) z hz'.2 x hx'.2
    have h2 : (Kg : ℝ) * dist z x ≤ (Kg : ℝ) * r := by gcongr; exact (Metric.mem_ball.mp hz).le
    rw [Real.dist_eq] at h1; have := abs_sub_abs_le_abs_sub (g z) (g x)
    change |g z| ≤ |g x| + (Kg : ℝ) * r; linarith
  have hdf : |f y - f z| ≤ (Kf : ℝ) * dist y z := by
    simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hLf) y hy'.1 z hz'.1
  have hdg : |g y - g z| ≤ (Kg : ℝ) * dist y z := by
    simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hLg) y hy'.2 z hz'.2
  calc dist (f y * g y) (f z * g z)
      = |f y * (g y - g z) + (f y - f z) * g z| := by rw [Real.dist_eq]; ring_nf
    _ ≤ |f y| * |g y - g z| + |f y - f z| * |g z| := by grw [abs_add_le, abs_mul, abs_mul]
    _ ≤ (Mf : ℝ) * ((Kg : ℝ) * dist y z) + ((Kf : ℝ) * dist y z) * (Mg : ℝ) := by gcongr
    _ = ((Mf * Kg + Mg * Kf : ℝ≥0) : ℝ) * dist y z := by push_cast; ring

/-- The unforced monitor vector field `monitorField U n` is locally Lipschitz. -/
theorem locallyLipschitz_monitorField {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    LocallyLipschitz (monitorField U n) := by
  have hcoord_pi : ∀ idx : Fin (3 + 2 * (k + 3)),
      LocallyLipschitz fun x : MonitorState k ↦ x idx := fun idx ↦
    (LipschitzWith.mk_one fun x y ↦ by
      rw [Real.dist_eq]; exact PiLp.norm_apply_le (x - y) idx).locallyLipschitz
  have ha : LocallyLipschitz (monA (k := k)) :=
    (LipschitzWith.mk_one fun x y ↦ by
      rw [dist_pi_le_iff dist_nonneg]; exact fun i ↦ PiLp.norm_apply_le (x - y) _).locallyLipschitz
  have hth : LocallyLipschitz (monTheta (k := k)) := hcoord_pi ⟨0, by omega⟩
  have hkap : LocallyLipschitz fun x : MonitorState k ↦ kappa (monTheta x) := by
    have h1 := (LocallyLipschitz.const (1 : ℝ)).add (locallyLipschitz_mul_real_aux hth hth)
    simpa [kappa_def, pow_two] using locallyLipschitz_mul_real_aux
      (LocallyLipschitz.const monitorK) (locallyLipschitz_mul_real_aux h1 h1)
  have hpow3 : ∀ {f : MonitorState k → ℝ}, LocallyLipschitz f → LocallyLipschitz fun x ↦ f x ^ 3 :=
    fun hf ↦ by
      simpa [pow_three] using locallyLipschitz_mul_real_aux hf (locallyLipschitz_mul_real_aux hf hf)
  have hcoord : ∀ j : Fin (3 + 2 * (k + 3)),
      LocallyLipschitz fun x : MonitorState k ↦ monitorField U n x j := monitor_forall_idx
    (LocallyLipschitz.const 1) (hcoord_pi ⟨2, by omega⟩).neg (hcoord_pi ⟨1, by omega⟩)
    (fun i ↦ by
      have heq : (fun x : MonitorState k ↦ monitorField U n x ⟨3 + i.val, by omega⟩) =
          fun x ↦ kappa (monTheta x) * posPart (-monU x) * (monB x i - monA x i) ^ 3 := by
        ext x; exact (congrFun (monA_monitorForcedField U n (fun _ ↦ (0, 0)) 0 x) i).trans (by simp)
      rw [heq]; exact locallyLipschitz_mul_real_aux
        (locallyLipschitz_mul_real_aux hkap (locallyLipschitz_posPart.comp (hcoord_pi _).neg))
        (hpow3 ((hcoord_pi _).sub (hcoord_pi _))))
    (fun i ↦ by
      have heq : (fun x : MonitorState k ↦ monitorField U n x ⟨3 + (k + 3) + i.val, by omega⟩) =
          fun x ↦ kappa (monTheta x) * posPart (monU x) *
            (realStepH U n (monA x) i - monB x i) ^ 3 := by
        ext x; exact (congrFun (monB_monitorForcedField U n (fun _ ↦ (0, 0)) 0 x) i).trans (by simp)
      rw [heq]
      have hHi : LocallyLipschitz fun x : MonitorState k ↦ realStepH U n (monA x) i :=
        ((LipschitzWith.mk_one fun u v ↦ dist_le_pi_dist u v i).locallyLipschitz).comp
          ((locallyLipschitz_realStepH U n).comp ha)
      exact locallyLipschitz_mul_real_aux
        (locallyLipschitz_mul_real_aux hkap (locallyLipschitz_posPart.comp (hcoord_pi _)))
        (hpow3 (hHi.sub (hcoord_pi _))))
  intro x; choose K t ht hK using fun j ↦ hcoord j x
  let cK : ℝ≥0 := ⟨√(3 + 2 * ((k : ℝ) + 3)), by positivity⟩
  refine ⟨cK * Finset.univ.sup K, ⋂ j, t j, Filter.iInter_mem.mpr ht, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro y hy z hz
  have hd_nn : 0 ≤ dist y z := dist_nonneg
  have hsq : dist (monitorField U n y) (monitorField U n z) ^ 2 ≤
      ((cK * Finset.univ.sup K : ℝ≥0) : ℝ) ^ 2 * dist y z ^ 2 := by
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j, ‖monitorField U n y j - monitorField U n z j‖ ^ 2 ≤
        ((Finset.univ.sup K : ℝ≥0) : ℝ) ^ 2 * dist y z ^ 2 := fun j ↦ by
      have hj := (lipschitzOnWith_iff_dist_le_mul.mp (hK j)) y
        ((Set.mem_iInter.mp hy) j) z ((Set.mem_iInter.mp hz) j)
      rw [Real.dist_eq] at hj
      have hj2 : |monitorField U n y j - monitorField U n z j| ≤
          ((Finset.univ.sup K : ℝ≥0) : ℝ) * dist y z :=
        hj.trans (mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ j))) hd_nn)
      rw [Real.norm_eq_abs, ← mul_pow]
      exact sq_le_sq' (by linarith [abs_nonneg (monitorField U n y j - monitorField U n z j)]) hj2
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    have hcard : (Finset.univ : Finset (Fin (3 + 2 * (k + 3)))).card = 3 + 2 * (k + 3) :=
      Fintype.card_fin _
    rw [Finset.sum_const, hcard, nsmul_eq_mul, NNReal.coe_mul, mul_pow,
      show (cK : ℝ) = √(3 + 2 * ((k : ℝ) + 3)) from rfl, Real.sq_sqrt (by positivity)]
    push_cast; ring
  rw [← Real.sqrt_sq dist_nonneg,
    ← Real.sqrt_sq (mul_nonneg (cK * Finset.univ.sup K).coe_nonneg hd_nn)]
  exact Real.sqrt_le_sqrt (hsq.trans_eq (by ring))

theorem continuous_monitorField {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    Continuous (monitorField U n) := (locallyLipschitz_monitorField U n).continuous

/-- Amplitude window `μ(s) = [1 - 2|s - 1|]_+`. -/
def monitorMu (s : ℝ) : ℝ := posPart (1 - 2 * |s - 1|)
lemma monitorMu_def (s : ℝ) : monitorMu s = posPart (1 - 2 * |s - 1|) := rfl
@[simp] lemma monitorMu_nonneg (s : ℝ) : 0 ≤ monitorMu s := posPart_nonneg _
@[simp] lemma monitorMu_le_one (s : ℝ) : monitorMu s ≤ 1 := by
  rw [monitorMu_def, posPart_eq_max]; exact max_le (by linarith [abs_nonneg (s - 1)]) zero_le_one
@[simp] lemma monitorMu_one : monitorMu 1 = 1 := by simp [monitorMu_def]

lemma monitorMu_pos_iff {s : ℝ} : 0 < monitorMu s ↔ 1 / 2 < s ∧ s < 3 / 2 := by
  rw [monitorMu_def, posPart_eq_max, lt_max_iff]; simp only [lt_irrefl, or_false, sub_pos]
  rw [show 2 * |s - 1| < 1 ↔ |s - 1| < 1 / 2 by constructor <;> intro h <;> linarith, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma monitorMu_eq_zero_of_not_mem_Ioo {s : ℝ} (hs : ¬ (1 / 2 < s ∧ s < 3 / 2)) :
    monitorMu s = 0 :=
  le_antisymm (not_lt.mp fun h ↦ hs (monitorMu_pos_iff.mp h)) (monitorMu_nonneg s)

lemma continuous_monitorMu : Continuous monitorMu :=
  continuous_posPart.comp (continuous_const.sub (continuous_const.mul
    ((continuous_id.sub continuous_const).abs)))

/-- Monitor scalar output `o(x) = μ(u^2 + v^2) * [u]_+ * χ(4 a_q)`. -/
def monitorOutput (k : ℕ) (x : MonitorState k) : ℝ :=
  monitorMu (monU x ^ 2 + monV x ^ 2) * posPart (monU x) * bump (4 * monA x idxQ)
lemma monitorOutput_def (k : ℕ) (x : MonitorState k) :
    monitorOutput k x =
      monitorMu (monU x ^ 2 + monV x ^ 2) * posPart (monU x) * bump (4 * monA x idxQ) := rfl

lemma monitorOutput_nonneg {k : ℕ} (x : MonitorState k) : 0 ≤ monitorOutput k x := by
  rw [monitorOutput_def]; exact mul_nonneg (mul_nonneg (monitorMu_nonneg _) (posPart_nonneg _))
    (bump_nonneg _)

lemma monitorOutput_le_posPart_monU {k : ℕ} (x : MonitorState k) :
    monitorOutput k x ≤ posPart (monU x) := by
  rw [monitorOutput_def]
  calc monitorMu (monU x ^ 2 + monV x ^ 2) * posPart (monU x) * bump (4 * monA x idxQ)
      ≤ 1 * posPart (monU x) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (monitorMu_le_one _) (posPart_nonneg _))
        (bump_le_one _) (bump_nonneg _) (mul_nonneg zero_le_one (posPart_nonneg _))
    _ = posPart (monU x) := by ring

lemma monitorOutput_eq_zero_of_monU_nonpos {k : ℕ} {x : MonitorState k} (hu : monU x ≤ 0) :
    monitorOutput k x = 0 := by rw [monitorOutput_def, posPart_of_nonpos hu]; simp

lemma monitorOutput_eq_zero_of_abs_idxQ_ge {k : ℕ} {x : MonitorState k}
    (hq : 1 / 16 ≤ |monA x idxQ|) : monitorOutput k x = 0 := by
  have h4 : 1 / 4 ≤ |4 * monA x idxQ| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  rw [monitorOutput_def, bump_eq_zero_of_le_abs h4, mul_zero]

lemma monitorOutput_eq_mu_mul_of_abs_idxQ_le {k : ℕ} {x : MonitorState k}
    (hq : |monA x idxQ| ≤ 1 / 32) :
    monitorOutput k x = monitorMu (monU x ^ 2 + monV x ^ 2) * posPart (monU x) := by
  have h4 : |4 * monA x idxQ| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  rw [monitorOutput_def, bump_eq_one_of_abs_le h4, mul_one]

lemma monitorOutput_pos_imp {k : ℕ} {x : MonitorState k} (h : 0 < monitorOutput k x) :
    (1 / 2 < monU x ^ 2 + monV x ^ 2 ∧ monU x ^ 2 + monV x ^ 2 < 3 / 2) ∧
      0 < monU x ∧ |monA x idxQ| < 1 / 16 := by
  rw [monitorOutput_def] at h
  have h1 : 0 < monitorMu (monU x ^ 2 + monV x ^ 2) := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (monitorMu_nonneg _)] at h; simp at h
  have h2 : 0 < posPart (monU x) := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (posPart_nonneg _)] at h; simp at h
  have h3 : 0 < bump (4 * monA x idxQ) := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (bump_nonneg _)] at h; simp at h
  have hu : 0 < monU x := by
    by_contra hle; rw [posPart_of_nonpos (not_lt.mp hle)] at h2; exact lt_irrefl 0 h2
  have hq : |4 * monA x idxQ| < 1 / 4 := bump_pos_iff.mp h3
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hq
  exact ⟨monitorMu_pos_iff.mp h1, hu, by linarith⟩

lemma continuous_monitorOutput (k : ℕ) : Continuous (monitorOutput k) := by
  have hU : Continuous (monU (k := k)) :=
    PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (3 + 2 * (k + 3)) ↦ ℝ) _
  have hV : Continuous (monV (k := k)) :=
    PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (3 + 2 * (k + 3)) ↦ ℝ) _
  have hQ : Continuous (fun x : MonitorState k ↦ monA x idxQ) :=
    PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (3 + 2 * (k + 3)) ↦ ℝ) _
  rw [show monitorOutput k = fun x ↦
      monitorMu (monU x ^ 2 + monV x ^ 2) * posPart (monU x) * bump (4 * monA x idxQ) from
    funext (monitorOutput_def k)]
  exact ((continuous_monitorMu.comp ((hU.pow 2).add (hV.pow 2))).mul
    (continuous_posPart.comp hU)).mul (continuous_bump.comp (continuous_const.mul hQ))

/-- Solution of the forced monitor ODE on `[t₀, t₁]`. -/
def IsMonitorSol {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t₀ t₁ : ℝ)
    (x : ℝ → MonitorState k) : Prop :=
  t₀ ≤ t₁ ∧ ContinuousOn x (Icc t₀ t₁) ∧
    ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (monitorForcedField U n φ t (x t)) (Icc t₀ t₁) t
lemma isMonitorSol_def {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t₀ t₁ : ℝ) (x : ℝ → MonitorState k) :
    IsMonitorSol U n φ t₀ t₁ x = (t₀ ≤ t₁ ∧ ContinuousOn x (Icc t₀ t₁) ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (monitorForcedField U n φ t (x t)) (Icc t₀ t₁) t) := rfl
@[grind =] lemma isMonitorSol_iff {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t₀ t₁ : ℝ) (x : ℝ → MonitorState k) :
    IsMonitorSol U n φ t₀ t₁ x ↔ (t₀ ≤ t₁ ∧ ContinuousOn x (Icc t₀ t₁) ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (monitorForcedField U n φ t (x t)) (Icc t₀ t₁) t) :=
  Iff.rfl

/-- Global solution of the forced monitor ODE on `[t₀, ∞)`. -/
def IsGlobalMonitorSol {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t₀ : ℝ) (x : ℝ → MonitorState k) : Prop :=
  ContinuousOn x (Ici t₀) ∧
    ∀ t ∈ Ici t₀, HasDerivWithinAt x (monitorForcedField U n φ t (x t)) (Ici t₀) t
lemma isGlobalMonitorSol_def {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t₀ : ℝ) (x : ℝ → MonitorState k) :
    IsGlobalMonitorSol U n φ t₀ x = (ContinuousOn x (Ici t₀) ∧
      ∀ t ∈ Ici t₀, HasDerivWithinAt x (monitorForcedField U n φ t (x t)) (Ici t₀) t) := rfl

lemma IsMonitorSol.restrict {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ s₀ s₁ : ℝ}
    {x : ℝ → MonitorState k} (hx : IsMonitorSol U n φ t₀ t₁ x)
    (hs : s₀ ≤ s₁) (h0 : t₀ ≤ s₀) (h1 : s₁ ≤ t₁) : IsMonitorSol U n φ s₀ s₁ x :=
  have hsub : Icc s₀ s₁ ⊆ Icc t₀ t₁ := fun _ h ↦ ⟨h0.trans h.1, h.2.trans h1⟩
  ⟨hs, hx.2.1.mono hsub, fun t ht ↦ (hx.2.2 t (hsub ht)).mono hsub⟩

lemma IsGlobalMonitorSol.restrict_Icc {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ s₀ s₁ : ℝ}
    {x : ℝ → MonitorState k} (hx : IsGlobalMonitorSol U n φ t₀ x)
    (hs : s₀ ≤ s₁) (h0 : t₀ ≤ s₀) : IsMonitorSol U n φ s₀ s₁ x :=
  have hsub : Icc s₀ s₁ ⊆ Ici t₀ := fun _ h ↦ h0.trans h.1
  ⟨hs, hx.1.mono hsub, fun t ht ↦ (hx.2 t (hsub ht)).mono hsub⟩

lemma isLocalForwardODESol_monitorField_iff {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x₀ : MonitorState k) (T : ℝ) (x : ℝ → MonitorState k) :
    ODE.IsLocalForwardODESol (monitorField U n) univ x₀ T x ↔
      x 0 = x₀ ∧ IsMonitorSol U n (fun _ ↦ (0, 0)) 0 T x :=
  ⟨fun h ↦ ⟨h.apply_zero, h.nonneg, h.continuousOn, fun t ht ↦
    (h.hasDerivWithinAt ht).congr_deriv (monitorForcedField_zero U n t (x t)).symm⟩,
   fun ⟨h0, hT, _, hd⟩ ↦ ⟨hT, h0, fun _ _ ↦ mem_univ _, fun t ht ↦
    (hd t ht).congr_deriv (monitorForcedField_zero U n t (x t))⟩⟩

lemma isGlobalForwardODESol_monitorField_iff {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x₀ : MonitorState k) (x : ℝ → MonitorState k) :
    ODE.IsGlobalForwardODESol (monitorField U n) univ x₀ x ↔
      x 0 = x₀ ∧ IsGlobalMonitorSol U n (fun _ ↦ (0, 0)) 0 x :=
  ⟨fun h ↦ ⟨h.apply_zero, h.continuousOn, fun t ht ↦
    (h.hasDerivWithinAt ht).congr_deriv (monitorForcedField_zero U n t (x t)).symm⟩,
   fun ⟨h0, _, hd⟩ ↦ ⟨h0, fun _ _ ↦ mem_univ _, fun t ht ↦
    (hd t ht).congr_deriv (monitorForcedField_zero U n t (x t))⟩⟩

lemma IsMonitorSol.glue {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ t₂ : ℝ}
    {x₁ x₂ : ℝ → MonitorState k} (hx₁ : IsMonitorSol U n φ t₀ t₁ x₁)
    (hx₂ : IsMonitorSol U n φ t₁ t₂ x₂) (hmatch : x₁ t₁ = x₂ t₁) :
    IsMonitorSol U n φ t₀ t₂ (fun t ↦ if t ≤ t₁ then x₁ t else x₂ t) := by
  let g : ℝ → MonitorState k := fun t ↦ if t ≤ t₁ then x₁ t else x₂ t
  have hg₁ : EqOn g x₁ (Icc t₀ t₁) := fun t ht ↦ by
    dsimp [g]; split_ifs with h
    · rfl
    · exact absurd ht.2 h
  have hg₂ : EqOn g x₂ (Icc t₁ t₂) := fun t ht ↦ by
    dsimp [g]; split_ifs with h
    · rw [le_antisymm h ht.1, hmatch]
    · rfl
  have h12 : t₀ ≤ t₂ := hx₁.1.trans hx₂.1
  have hcont : ContinuousOn g (Icc t₀ t₂) := by
    rw [← Icc_union_Icc_eq_Icc hx₁.1 hx₂.1]
    exact (hx₁.2.1.congr hg₁).union_of_isClosed (hx₂.2.1.congr hg₂) isClosed_Icc isClosed_Icc
  refine ⟨h12, hcont, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t t₁ with hlt | rfl | hgt
  · have hm : Icc t₀ t₁ ∈ 𝓝[Icc t₀ t₂] t := mem_of_superset
      (inter_mem_nhdsWithin (Icc t₀ t₂) (Iio_mem_nhds hlt)) fun _ h ↦ ⟨h.1.1, h.2.le⟩
    have heq : x₁ t = g t := (hg₁ ⟨ht.1, hlt.le⟩).symm
    exact ((hx₁.2.2 t ⟨ht.1, hlt.le⟩).congr hg₁ heq.symm |>.congr_deriv
      (by rw [heq])).mono_of_mem_nhdsWithin hm
  · rw [← Icc_union_Icc_eq_Icc hx₁.1 hx₂.1]
    have heq₁ : x₁ t = g t := (hg₁ ⟨hx₁.1, le_rfl⟩).symm
    have heq₂ : x₂ t = g t := (hg₂ ⟨le_rfl, hx₂.1⟩).symm
    exact (((hx₁.2.2 t ⟨hx₁.1, le_rfl⟩).congr hg₁ heq₁.symm).congr_deriv (by rw [heq₁])).union
      (((hx₂.2.2 t ⟨le_rfl, hx₂.1⟩).congr hg₂ heq₂.symm).congr_deriv (by rw [heq₂]))
  · have hm : Icc t₁ t₂ ∈ 𝓝[Icc t₀ t₂] t := mem_of_superset
      (inter_mem_nhdsWithin (Icc t₀ t₂) (Ioi_mem_nhds hgt)) fun _ h ↦ ⟨h.2.le, h.1.2⟩
    have heq : x₂ t = g t := (hg₂ ⟨hgt.le, ht.2⟩).symm
    exact ((hx₂.2.2 t ⟨hgt.le, ht.2⟩).congr hg₂ heq.symm |>.congr_deriv
      (by rw [heq])).mono_of_mem_nhdsWithin hm

lemma IsMonitorSol.eqOn {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ : ℝ}
    {x y : ℝ → MonitorState k} (hx : IsMonitorSol U n φ t₀ t₁ x)
    (hy : IsMonitorSol U n φ t₀ t₁ y) (h0 : x t₀ = y t₀) : EqOn x y (Icc t₀ t₁) := by
  let K : Set (MonitorState k) := (x '' Icc t₀ t₁) ∪ (y '' Icc t₀ t₁)
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hx.2.1).union (isCompact_Icc.image_of_continuousOn hy.2.1)
  obtain ⟨L, hL⟩ := ((locallyLipschitz_monitorField U n).locallyLipschitzOn
    (s := K)).exists_lipschitzOnWith_of_compact hK
  have hIci : ∀ {z : ℝ → MonitorState k}, IsMonitorSol U n φ t₀ t₁ z →
      ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt z (monitorForcedField U n φ t (z t)) (Ici t) t :=
    fun hz t ht ↦ ((hz.2.2 t (Ico_subset_Icc_self ht)).mono
      (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ h ↦ ⟨h.1, h.2.le⟩)
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun t w ↦ monitorForcedField U n φ t w)
    (s := fun _ ↦ K) (K := L)
    (fun t _ ↦ LipschitzOnWith.of_dist_le_mul fun u hu w hw ↦ by
      rw [dist_eq_norm, monitorForcedField_sub_eq_monitorField_sub]
      simpa [dist_eq_norm] using hL.dist_le_mul u hu w hw)
    hx.2.1 (hIci hx) (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hy.2.1 (hIci hy) (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) (by rw [h0, dist_self])
  intro t ht; simpa [dist_le_zero] using hdist t ht

end MonitorSetup

/-! ### 2. Cubic Relaxation (`lem:cubic`) -/

section CubicRelaxation

private lemma eq_of_hasDerivWithinAt_zero_Icc {f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hf : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt f 0 (Icc t₀ t₁) t) {t : ℝ} (hm : t ∈ Icc t₀ t₁) :
    f t = f t₀ := by
  have hnorm := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fun _ ↦ 0)
    (C := 0) (fun s hs ↦ by simpa using (hf s hs).hasFDerivWithinAt) (fun _ _ ↦ by simp)
    ⟨le_rfl, ht⟩ hm
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm; exact hnorm

private lemma hasDerivWithinAt_Ici_of_Icc {f f' : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (hf : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt f (f' s) (Icc t₀ t₁) s) (ht : t ∈ Ico t₀ t₁) :
    HasDerivWithinAt f (f' t) (Ici t) t :=
  ((hf t (Ico_subset_Icc_self ht)).mono (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ h ↦ ⟨h.1, h.2.le⟩)

private lemma hasDerivAt_integral_abs_proj {φ : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hφ : ContinuousOn φ (Icc t₀ t₁)) :
    ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (fun r ↦ ∫ s in t₀..r, |φ s|) (|φ t|) (Icc t₀ t₁) t := by
  let ψ : ℝ → ℝ := fun s ↦ |φ (projIcc t₀ t₁ ht s)|
  have hψ : Continuous ψ := (hφ.abs).comp_continuous (continuous_subtype_val.comp
    (continuous_projIcc (h := ht))) fun s ↦ (projIcc t₀ t₁ ht s).2
  intro t hmem
  have hd : HasDerivAt (fun r ↦ ∫ s in t₀..r, ψ s) (|φ t|) t := by
    simpa [ψ, projIcc_of_mem ht hmem] using (hψ.integral_hasStrictDerivAt t₀ t).hasDerivAt
  refine hd.hasDerivWithinAt.congr (fun r hr ↦ intervalIntegral.integral_congr fun s hs ↦ ?_) ?_
  · dsimp [ψ]; rw [projIcc_of_mem ht (uIcc_subset_Icc ⟨le_rfl, ht⟩ hr hs)]
  · exact intervalIntegral.integral_congr fun s hs ↦ by
      dsimp [ψ]; rw [projIcc_of_mem ht (uIcc_subset_Icc ⟨le_rfl, ht⟩ hmem hs)]

private lemma barrier_le_integral_of_deriv_le {g g' φ : ℝ → ℝ} {t₀ t₁ B : ℝ} (ht : t₀ ≤ t₁)
    (hφ : ContinuousOn φ (Icc t₀ t₁)) (hg_cont : ContinuousOn g (Icc t₀ t₁)) (hg0 : g t₀ ≤ B)
    (hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt g (g' t) (Icc t₀ t₁) t)
    (hsign : ∀ t ∈ Ico t₀ t₁, B < g t → g' t ≤ |φ t|) :
    ∀ t ∈ Icc t₀ t₁, g t ≤ B + ∫ s in t₀..t, |φ s| := fun t hm ↦ by
  have hI_cont : ContinuousOn (fun r ↦ ∫ s in t₀..r, |φ s|) (Icc t₀ t₁) := fun r hr ↦
    (hasDerivAt_integral_abs_proj ht hφ r hr).continuousWithinAt
  have hε : ∀ ε > 0, g t - B - (∫ s in t₀..t, |φ s|) - ε * (t - t₀ + 1) ≤ 0 := fun ε hε ↦ by
    let h : ℝ → ℝ := fun r ↦ g r - B - (∫ s in t₀..r, |φ s|) - ε * (r - t₀ + 1)
    have hh_cont : ContinuousOn h (Icc t₀ t₁) :=
      ((hg_cont.sub continuousOn_const).sub hI_cont).sub
        (continuous_const.mul
          ((continuous_id.sub continuous_const).add continuous_const)).continuousOn
    have hh_deriv : ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt h (g' s - |φ s| - ε) (Ici s) s :=
      fun s hs ↦ (((hasDerivWithinAt_Ici_of_Icc hg_deriv hs).sub_const _).sub
        (hasDerivWithinAt_Ici_of_Icc (hasDerivAt_integral_abs_proj ht hφ) hs)).sub
        ((((hasDerivAt_id s).sub_const t₀).add_const 1).const_mul ε |>.hasDerivWithinAt.congr_deriv
          (by simp))
    have hh_sign : ∀ s ∈ Ico t₀ t₁, 0 < h s → g' s - |φ s| - ε ≤ 0 := fun s hs hhs ↦ by
      have hI : 0 ≤ ∫ r in t₀..s, |φ r| :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
      have hgt : B < g s := by
        dsimp [h] at hhs; linarith [mul_pos hε (by linarith [hs.1] : 0 < s - t₀ + 1)]
      linarith [hsign s hs hgt]
    have hh0 : h t₀ ≤ 0 := by dsimp [h]; rw [intervalIntegral.integral_same]; linarith
    rcases hm.2.lt_or_eq with hlt | rfl
    · exact ODE.nonpos_of_hasDerivWithinAt_nonpos_when_pos (hh_cont.mono Ico_subset_Icc_self) hh0
        hh_deriv hh_sign t ⟨hm.1, hlt⟩
    · rcases hm.1.eq_or_lt with rfl | hlt
      · exact hh0
      · have hne : (𝓝[Ico t₀ t] t).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
        exact le_of_tendsto ((hh_cont t hm).mono_left (nhdsWithin_mono t
            (fun (r : ℝ) (hr : r ∈ Ico t₀ t) ↦ ⟨hr.1, hr.2.le.trans hm.2⟩)))
          (eventually_nhdsWithin_of_forall fun r hr ↦
            ODE.nonpos_of_hasDerivWithinAt_nonpos_when_pos (hh_cont.mono Ico_subset_Icc_self) hh0
              hh_deriv hh_sign r hr)
  by_contra hpos; push Not at hpos
  have hden : 0 < 2 * (t - t₀ + 1) := by linarith [hm.1]
  have hbad := hε ((g t - B - ∫ s in t₀..t, |φ s|) / (2 * (t - t₀ + 1)))
    (div_pos (by linarith : 0 < g t - B - ∫ s in t₀..t, |φ s|) hden)
  have hc : (g t - B - ∫ s in t₀..t, |φ s|) / (2 * (t - t₀ + 1)) * (t - t₀ + 1) =
      (g t - B - ∫ s in t₀..t, |φ s|) / 2 := by
    have hne : t - t₀ + 1 ≠ 0 := by linarith [hm.1]
    field_simp [hne]
  linarith

/-- Global existence on `[t₀, t₁]` for `y' = γ(t)(z(t) - y)^3 + φ(t)`. -/
theorem exists_cubic_sol {γ z φ : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hγ : ContinuousOn γ (Icc t₀ t₁)) (hγ_nn : ∀ t ∈ Icc t₀ t₁, 0 ≤ γ t)
    (hz : ContinuousOn z (Icc t₀ t₁)) (hφ : ContinuousOn φ (Icc t₀ t₁)) (y₀ : ℝ) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc t₀ t₁) ∧ y t₀ = y₀ ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (γ t * (z t - y t) ^ 3 + φ t) (Icc t₀ t₁) t := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  obtain ⟨Cγ, hCγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  let M : ℝ := max M₀ 0; let C : ℝ := max Cγ 0
  have hM : ∀ t ∈ Icc t₀ t₁, |z t| ≤ M := fun t h ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM₀ t h) (le_max_left _ _)
  have hC : ∀ t ∈ Icc t₀ t₁, |γ t| ≤ C := fun t h ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCγ t h) (le_max_left _ _)
  have hφ_int : IntervalIntegrable (fun s ↦ |φ s|) volume t₀ t₁ :=
    (hφ.abs.mono (by rw [uIcc_of_le ht])).intervalIntegrable
  let Φ : ℝ := ∫ s in t₀..t₁, |φ s|
  have hΦ : 0 ≤ Φ := intervalIntegral.integral_nonneg ht fun s _ ↦ abs_nonneg _
  let Mbase : ℝ := max |y₀| M; let R : ℝ := Mbase + Φ + 1
  have hR_pos : 0 < R := by positivity
  let clampR : ℝ → ℝ := fun u ↦ max (-R) (min R u)
  let p : ℝ → Icc t₀ t₁ := projIcc t₀ t₁ ht
  let F : ℝ → ℝ → ℝ := fun s u ↦ γ (p (t₀ + s)) * (z (p (t₀ + s)) - clampR u) ^ 3 + φ (p (t₀ + s))
  have hp_cont : Continuous (fun s ↦ (p (t₀ + s) : ℝ)) := continuous_subtype_val.comp
    ((continuous_projIcc (h := ht)).comp (continuous_const.add continuous_id))
  have hF_cont : ∀ u : ℝ, ContinuousOn (fun s ↦ F s u) (Ici 0) := fun u ↦
    (((hγ.comp_continuous hp_cont fun s ↦ (p (t₀ + s)).2).mul
      (((hz.comp_continuous hp_cont fun s ↦ (p (t₀ + s)).2).sub continuous_const).pow 3)).add
      (hφ.comp_continuous hp_cont fun s ↦ (p (t₀ + s)).2)).continuousOn
  let L : ℝ := C * (3 * (M + R) ^ 2)
  have hF_lip : ∀ s ∈ Ici (0 : ℝ), ∀ u v : ℝ, ‖F s u - F s v‖ ≤ L * ‖u - v‖ := fun s _ u v ↦ by
    have hn1 : ‖F s u - F s v‖ = |F s u - F s v| := Real.norm_eq_abs _
    have hn2 : ‖u - v‖ = |u - v| := Real.norm_eq_abs _
    rw [hn1, hn2]; dsimp [F]
    have hps := (p (t₀ + s)).2
    set a := z (p (t₀ + s)) - clampR u; set b := z (p (t₀ + s)) - clampR v
    have ha : |a| ≤ M + R := (abs_sub _ _).trans (add_le_add (hM _ hps)
      (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩))
    have hb : |b| ≤ M + R := (abs_sub _ _).trans (add_le_add (hM _ hps)
      (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩))
    have hcub : |a ^ 3 - b ^ 3| ≤ 3 * (M + R) ^ 2 * |a - b| := by
      rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |a ^ 2 + a * b + b ^ 2| ≤ |a| ^ 2 + |a| * |b| + |b| ^ 2 := by
            grw [abs_add_le, abs_add_le, abs_pow, abs_mul, abs_pow]
        _ ≤ 3 * (M + R) ^ 2 := by nlinarith [abs_nonneg a, abs_nonneg b]
    have hcl : |clampR u - clampR v| ≤ |u - v| := by
      simpa [Real.dist_eq] using (ODE.lipschitzWith_clamp (-R) R).dist_le_mul u v
    have hab : |a - b| ≤ |u - v| := by simpa [a, b, sub_sub_sub_cancel_left, abs_sub_comm] using hcl
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    have h3 : 0 ≤ 3 * (M + R) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hC0 : 0 ≤ C := le_max_right _ _
    have hrhs : |a ^ 3 - b ^ 3| ≤ 3 * (M + R) ^ 2 * |u - v| :=
      hcub.trans (mul_le_mul_of_nonneg_left hab h3)
    calc |γ (p (t₀ + s))| * |a ^ 3 - b ^ 3| ≤ C * (3 * (M + R) ^ 2 * |u - v|) :=
          mul_le_mul (hC _ hps) hrhs (abs_nonneg _) hC0
      _ = L * |u - v| := by dsimp [L]; ring
  obtain ⟨w, hw⟩ := ODE.exists_isGlobalODESolutionIci continuousOn_const hF_cont hF_lip y₀
  let y : ℝ → ℝ := fun t ↦ w (t - t₀)
  have hmaps : MapsTo (fun t ↦ t - t₀) (Icc t₀ t₁) (Ici 0) := fun _ h ↦ sub_nonneg.mpr h.1
  have hy_cont : ContinuousOn y (Icc t₀ t₁) :=
    hw.continuousOn.comp (continuous_id.sub continuous_const).continuousOn hmaps
  have hy_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt y (γ t * (z t - clampR (y t)) ^ 3 + φ t) (Icc t₀ t₁) t := fun t hm ↦ by
    have hd := (hw.hasDerivWithinAt (hmaps hm)).scomp t
      ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt hmaps
    have hpeq : (p t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem ht hm)
    exact hd.congr_deriv (by simp [y, F, hpeq])
  have hy_upper := barrier_le_integral_of_deriv_le (B := Mbase) ht hφ hy_cont
    (by dsimp [y]; rw [sub_self, hw.apply_zero]; exact (le_abs_self _).trans (le_max_left _ _))
    hy_deriv
    (fun s hs hgt ↦ by
      have hzM : z s ≤ Mbase := ((le_abs_self _).trans (hM s (Ico_subset_Icc_self hs))).trans
        (le_max_right _ _)
      have hzc : z s ≤ clampR (y s) :=
        hzM.trans ((le_min (by linarith) hgt.le).trans (le_max_right _ _))
      linarith [mul_nonpos_of_nonneg_of_nonpos (hγ_nn s (Ico_subset_Icc_self hs))
        (Odd.pow_nonpos (by decide : Odd 3) (sub_nonpos.mpr hzc)), le_abs_self (φ s)])
  have hy_lower := barrier_le_integral_of_deriv_le (g := (-y ·)) (B := Mbase) ht hφ hy_cont.neg
    (by dsimp [y]; rw [sub_self, hw.apply_zero]; exact (neg_le_abs _).trans (le_max_left _ _))
    (fun s hs ↦ (hy_deriv s hs).neg) (fun s hs hgt ↦ by
      have hzM : -Mbase ≤ z s := by
        linarith [(neg_le_abs (z s)).trans (hM s (Ico_subset_Icc_self hs)), le_max_right |y₀| M]
      have hcz : clampR (y s) ≤ z s :=
        (max_le (by linarith) ((min_le_right R (y s)).trans (by linarith))).trans hzM
      linarith [mul_nonneg (hγ_nn s (Ico_subset_Icc_self hs)) (pow_nonneg (sub_nonneg.mpr hcz) 3),
        neg_le_abs (φ s)])
  refine ⟨y, hy_cont, by simp [y, hw.apply_zero], fun t hm ↦ ?_⟩
  have hmono : ∫ s in t₀..t, |φ s| ≤ Φ := intervalIntegral.integral_mono_interval (le_refl t₀) hm.1
    hm.2 (ae_of_all _ fun _ ↦ abs_nonneg _) hφ_int
  have hcl_eq : clampR (y t) = y t := by
    dsimp [clampR]
    rw [min_eq_right ((hy_upper t hm).trans (by linarith)),
      max_eq_right (by linarith [hy_lower t hm])]
  simpa [hcl_eq] using hy_deriv t hm

/-- Part (iii) of `lem:cubic`: `|y(t)| ≤ max |y(t₀)| M + ∫ |φ|` on `[t₀, t₁]`. -/
theorem cubic_bound_abs_le {γ z φ y : ℝ → ℝ} {t₀ t₁ M : ℝ} (ht : t₀ ≤ t₁)
    (hγ_nn : ∀ t ∈ Icc t₀ t₁, 0 ≤ γ t) (hz : ∀ t ∈ Icc t₀ t₁, |z t| ≤ M)
    (hφ : ContinuousOn φ (Icc t₀ t₁)) (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hy_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt y (γ t * (z t - y t) ^ 3 + φ t) (Icc t₀ t₁) t) :
    ∀ t ∈ Icc t₀ t₁, |y t| ≤ max |y t₀| M + ∫ s in t₀..t₁, |φ s| := by
  have hφ_int : IntervalIntegrable (fun s ↦ |φ s|) volume t₀ t₁ :=
    (hφ.abs.mono (by rw [uIcc_of_le ht])).intervalIntegrable
  let Mbase : ℝ := max |y t₀| M
  have hup := barrier_le_integral_of_deriv_le (B := Mbase) ht hφ hy_cont
    ((le_abs_self _).trans (le_max_left _ _)) hy_deriv fun s hs hgt ↦ by
      have hzs : z s ≤ Mbase := ((le_abs_self _).trans (hz s (Ico_subset_Icc_self hs))).trans
        (le_max_right _ _)
      have hsub : z s - y s ≤ 0 := by dsimp [Mbase] at hgt; linarith
      linarith [mul_nonpos_of_nonneg_of_nonpos (hγ_nn s (Ico_subset_Icc_self hs))
        (Odd.pow_nonpos (by decide : Odd 3) hsub), le_abs_self (φ s)]
  have hlo := barrier_le_integral_of_deriv_le (g := (-y ·)) (B := Mbase) ht hφ hy_cont.neg
    ((neg_le_abs _).trans (le_max_left _ _)) (fun s hs ↦ (hy_deriv s hs).neg) fun s hs hgt ↦ by
      have hzs : -Mbase ≤ z s := by
        linarith [(neg_le_abs _).trans (hz s (Ico_subset_Icc_self hs)), le_max_right |y t₀| M]
      have hsub : 0 ≤ z s - y s := by dsimp [Mbase] at hgt; linarith
      linarith [mul_nonneg (hγ_nn s (Ico_subset_Icc_self hs)) (pow_nonneg hsub 3), neg_le_abs (φ s)]
  intro t hm
  have hmono : ∫ s in t₀..t, |φ s| ≤ ∫ s in t₀..t₁, |φ s| := intervalIntegral.integral_mono_interval
    (le_refl t₀) hm.1 hm.2 (ae_of_all _ fun _ ↦ abs_nonneg _) hφ_int
  exact abs_le.mpr ⟨by linarith [hlo t hm], (hup t hm).trans (by linarith)⟩

/-- Comparison between forced and unforced cubic relaxation solutions. -/
theorem cubic_comparison_unforced {γ z φ y y_tilde : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hγ_nn : ∀ t ∈ Icc t₀ t₁, 0 ≤ γ t) (hφ : ContinuousOn φ (Icc t₀ t₁))
    (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hy_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt y (γ t * (z t - y t) ^ 3 + φ t) (Icc t₀ t₁) t)
    (hyt_cont : ContinuousOn y_tilde (Icc t₀ t₁))
    (hyt_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt y_tilde (γ t * (z t - y_tilde t) ^ 3) (Icc t₀ t₁) t)
    (h0 : y t₀ = y_tilde t₀) :
    ∀ t ∈ Icc t₀ t₁, |y t - y_tilde t| ≤ ∫ s in t₀..t, |φ s| := by
  have hup := barrier_le_integral_of_deriv_le (g := fun r ↦ y r - y_tilde r) (B := 0) ht hφ
    (hy_cont.sub hyt_cont) (by linarith) (fun s hs ↦ (hy_deriv s hs).sub (hyt_deriv s hs))
    fun s hs hgt ↦ by
      have hm : (z s - y s) ^ 3 ≤ (z s - y_tilde s) ^ 3 :=
        (Odd.strictMono_pow (by decide : Odd 3)).monotone (by linarith)
      have hsub := mul_nonpos_of_nonneg_of_nonpos (hγ_nn s (Ico_subset_Icc_self hs))
        (sub_nonpos.mpr hm)
      linarith [hsub, le_abs_self (φ s)]
  have hlo := barrier_le_integral_of_deriv_le (g := fun r ↦ y_tilde r - y r) (B := 0) ht hφ
    (hyt_cont.sub hy_cont) (by linarith) (fun s hs ↦ (hyt_deriv s hs).sub (hy_deriv s hs))
    fun s hs hgt ↦ by
      have hm : (z s - y_tilde s) ^ 3 ≤ (z s - y s) ^ 3 :=
        (Odd.strictMono_pow (by decide : Odd 3)).monotone (by linarith)
      have hsub := mul_nonpos_of_nonneg_of_nonpos (hγ_nn s (Ico_subset_Icc_self hs))
        (sub_nonpos.mpr hm)
      linarith [hsub, neg_le_abs (φ s)]
  intro t hm; exact abs_le.mpr ⟨by linarith [hlo t hm], by linarith [hup t hm]⟩

private lemma cubic_lower_bound_unforced {γ z y : ℝ → ℝ} {t₀ t₁ z_star : ℝ} (ht : t₀ ≤ t₁)
    (hγ : ContinuousOn γ (Icc t₀ t₁)) (hγ_nn : ∀ t ∈ Icc t₀ t₁, 0 ≤ γ t)
    (hz : ContinuousOn z (Icc t₀ t₁)) (hz_ge : ∀ t ∈ Icc t₀ t₁, z_star ≤ z t)
    (hΓ : 0 < ∫ t in t₀..t₁, γ t) (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hy_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (γ t * (z t - y t) ^ 3) (Icc t₀ t₁) t) :
    z_star - (2 * ∫ t in t₀..t₁, γ t) ^ (-1 / 2 : ℝ) ≤ y t₁ := by
  by_contra hlt; push Not at hlt
  have hΓ_pos : 0 < 2 * ∫ t in t₀..t₁, γ t := by linarith
  have hw_t₁ : y t₁ < z_star := lt_trans hlt (sub_lt_self _ (Real.rpow_pos_of_pos hΓ_pos _))
  have hy_lt : ∀ t ∈ Icc t₀ t₁, y t < z_star := fun t hm ↦ by
    by_contra hge; push Not at hge
    have hsub : Icc t t₁ ⊆ Icc t₀ t₁ := fun s hs ↦ ⟨hm.1.trans hs.1, hs.2⟩
    have hnn := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc (g := fun s ↦ y s - z_star)
      (g' := fun s ↦ γ s * (z s - y s) ^ 3) ((hy_cont.mono hsub).sub continuousOn_const)
      (sub_nonneg.mpr hge)
      (fun s hs ↦ ((hy_deriv s (hsub (Ico_subset_Icc_self hs))).mono hsub).sub_const _ |>.mono
        (Icc_subset_Icc_left hs.1) |>.mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
          fun _ h ↦ ⟨h.1, h.2.le⟩))
      (fun s hs hneg ↦ mul_nonneg (hγ_nn s (hsub (Ico_subset_Icc_self hs)))
        (pow_nonneg (by linarith [hz_ge s (hsub (Ico_subset_Icc_self hs))]) 3))
      t₁ ⟨hm.2, le_rfl⟩
    linarith
  let w : ℝ → ℝ := fun t ↦ z_star - y t
  have hw_pos : ∀ t ∈ Icc t₀ t₁, 0 < w t := fun t hm ↦ sub_pos.mpr (hy_lt t hm)
  let F : ℝ → ℝ := fun t ↦ (w t ^ 2)⁻¹
  let F' : ℝ → ℝ := fun t ↦ 2 * (w t)⁻¹ ^ 3 * (γ t * (z t - y t) ^ 3)
  have hF_cont : ContinuousOn F (Icc t₀ t₁) :=
    ((continuousOn_const.sub hy_cont).pow 2).inv₀ fun t hm ↦ pow_ne_zero 2 (hw_pos t hm).ne'
  have hF_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt F (F' t) t := fun t hm ↦ by
    have hmem := Ioo_subset_Icc_self hm
    have hwd : HasDerivAt w (-(γ t * (z t - y t) ^ 3)) t :=
      ((hy_deriv t hmem).hasDerivAt (Icc_mem_nhds hm.1 hm.2)).const_sub z_star
    have h2 : HasDerivAt (fun s ↦ w s ^ 2) (2 * w t * -(γ t * (z t - y t) ^ 3)) t :=
      (hwd.pow 2).congr_deriv (by ring)
    have hne : w t ≠ 0 := (hw_pos t hmem).ne'
    refine (h2.inv (pow_ne_zero 2 hne)).congr_deriv ?_
    change -(2 * w t * -(γ t * (z t - y t) ^ 3)) / (w t ^ 2) ^ 2 =
      2 * (w t)⁻¹ ^ 3 * (γ t * (z t - y t) ^ 3)
    field_simp [hne]
  have hF_int : IntervalIntegrable F' volume t₀ t₁ :=
    ((((continuousOn_const.mul (((continuousOn_const.sub hy_cont).inv₀
      fun t hm ↦ (hw_pos t hm).ne').pow 3)).mul
      (hγ.mul ((hz.sub hy_cont).pow 3)))).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv hF_int
  have h2Γ : 2 * ∫ t in t₀..t₁, γ t ≤ F t₁ - F t₀ := by
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht
      ((hγ.const_mul 2).mono (by rw [uIcc_of_le ht])).intervalIntegrable hF_int fun t hm ↦ ?_
    have hcub : w t ^ 3 ≤ (z t - y t) ^ 3 :=
      pow_le_pow_left₀ (hw_pos t hm).le (by dsimp [w]; linarith [hz_ge t hm]) 3
    have hne : w t ≠ 0 := (hw_pos t hm).ne'
    calc 2 * γ t = 2 * (w t)⁻¹ ^ 3 * (γ t * w t ^ 3) := by field_simp [hne]
      _ ≤ F' t := by
        dsimp [F']
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcub (hγ_nn t hm))
          (mul_nonneg zero_le_two (pow_nonneg (inv_nonneg.mpr (hw_pos t hm).le) 3))
  have hFt₀ : 0 < F t₀ := inv_pos.mpr (sq_pos_of_pos (hw_pos t₀ ⟨le_rfl, ht⟩))
  have hw_sq : w t₁ ^ 2 < (2 * ∫ t in t₀..t₁, γ t)⁻¹ :=
    (lt_inv_comm₀ hΓ_pos (sq_pos_of_pos (hw_pos t₁ ⟨ht, le_rfl⟩))).mp
      (by dsimp [F] at h2Γ ⊢; linarith)
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hw_sq
  rw [Real.sqrt_sq (hw_pos t₁ ⟨ht, le_rfl⟩).le, Real.sqrt_eq_rpow, Real.inv_rpow hΓ_pos.le,
    ← Real.rpow_neg hΓ_pos.le, show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by norm_num] at hsqrt
  dsimp [w] at hsqrt; linarith

/-- Part (ii) of `lem:cubic`: lower bound under `z ≥ z_*`. -/
theorem cubic_lower_bound {γ z φ y : ℝ → ℝ} {t₀ t₁ z_star : ℝ} (ht : t₀ ≤ t₁)
    (hγ : ContinuousOn γ (Icc t₀ t₁)) (hγ_nn : ∀ t ∈ Icc t₀ t₁, 0 ≤ γ t)
    (hz : ContinuousOn z (Icc t₀ t₁)) (hz_ge : ∀ t ∈ Icc t₀ t₁, z_star ≤ z t)
    (hφ : ContinuousOn φ (Icc t₀ t₁)) (hΓ : 0 < ∫ t in t₀..t₁, γ t)
    (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hy_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt y (γ t * (z t - y t) ^ 3 + φ t) (Icc t₀ t₁) t) :
    z_star - (2 * ∫ t in t₀..t₁, γ t) ^ (-1 / 2 : ℝ) - ∫ t in t₀..t₁, |φ t| ≤ y t₁ := by
  obtain ⟨y_tilde, hyt_cont, hyt0, hyt_deriv⟩ :=
    exists_cubic_sol ht hγ hγ_nn hz (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _) (y t₀)
  have hyt_deriv' : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt y_tilde (γ t * (z t - y_tilde t) ^ 3) (Icc t₀ t₁) t :=
    fun t hm ↦ (hyt_deriv t hm).congr_deriv (by simp)
  have hcomp := cubic_comparison_unforced ht hγ_nn hφ hy_cont hy_deriv hyt_cont hyt_deriv' hyt0.symm
    t₁ ⟨ht, le_rfl⟩
  have hlow := cubic_lower_bound_unforced ht hγ hγ_nn hz hz_ge hΓ hyt_cont hyt_deriv'
  linarith [(abs_le.mp hcomp).1]

/-- Part (i) of `lem:cubic`: symmetric bound under `|z - z_*| ≤ ϱ`. -/
theorem cubic_relaxation {γ z φ y : ℝ → ℝ} {t₀ t₁ z_star ϱ : ℝ} (ht : t₀ ≤ t₁)
    (hγ : ContinuousOn γ (Icc t₀ t₁)) (hγ_nn : ∀ t ∈ Icc t₀ t₁, 0 ≤ γ t)
    (hz : ContinuousOn z (Icc t₀ t₁)) (hz_bd : ∀ t ∈ Icc t₀ t₁, |z t - z_star| ≤ ϱ)
    (hφ : ContinuousOn φ (Icc t₀ t₁)) (hΓ : 0 < ∫ t in t₀..t₁, γ t)
    (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hy_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt y (γ t * (z t - y t) ^ 3 + φ t) (Icc t₀ t₁) t) :
    |y t₁ - z_star| ≤ ϱ + (2 * ∫ t in t₀..t₁, γ t) ^ (-1 / 2 : ℝ) + ∫ t in t₀..t₁, |φ t| := by
  have hlow := cubic_lower_bound (z_star := z_star - ϱ) ht hγ hγ_nn hz
    (fun t hm ↦ by linarith [(abs_le.mp (hz_bd t hm)).1]) hφ hΓ hy_cont hy_deriv
  have hupp := cubic_lower_bound (y := (-y ·)) (z := (-z ·)) (φ := (-φ ·)) (z_star := -(z_star + ϱ))
    ht hγ hγ_nn hz.neg (fun t hm ↦ by linarith [(abs_le.mp (hz_bd t hm)).2]) hφ.neg hΓ
    hy_cont.neg (fun t hm ↦ (hy_deriv t hm).neg.congr_deriv (by ring))
  simp only [abs_neg] at hupp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CubicRelaxation

/-! ### 3. Clock Dynamics, Middle Thirds, and Summable Gain (`lem:summable`) -/

section ClockAndSummable

/-- Turn start time `t_start + 2π * j`. -/
noncomputable def turnTime (t_start : ℝ) (j : ℕ) : ℝ := t_start + 2 * Real.pi * j
lemma turnTime_def (t_start : ℝ) (j : ℕ) : turnTime t_start j = t_start + 2 * Real.pi * j := rfl
@[simp] lemma turnTime_zero (t_start : ℝ) : turnTime t_start 0 = t_start := by simp [turnTime_def]
lemma turnTime_succ (t_start : ℝ) (j : ℕ) :
    turnTime t_start (j + 1) = turnTime t_start j + 2 * Real.pi := by
  rw [turnTime_def, turnTime_def]; push_cast; ring
lemma turnTime_le_turnTime {t_start : ℝ} {i j : ℕ} (hij : i ≤ j) :
    turnTime t_start i ≤ turnTime t_start j := by rw [turnTime_def, turnTime_def]; gcongr
lemma turnTime_half_le_succ (t_start : ℝ) (j : ℕ) :
    turnTime t_start j + Real.pi ≤ turnTime t_start (j + 1) := by
  rw [turnTime_succ]; linarith [Real.pi_pos]
lemma turnTime_ge_self (t_start : ℝ) (j : ℕ) : t_start ≤ turnTime t_start j := by
  simpa using turnTime_le_turnTime (t_start := t_start) (Nat.zero_le j)

lemma monTheta_eq_of_isMonitorSol {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t₀ t₁ x) :
    ∀ t ∈ Icc t₀ t₁, monTheta (x t) = monTheta (x t₀) + (t - t₀) := fun t hm ↦ by
  have hd : ∀ s ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun r ↦ monTheta (x r) - (monTheta (x t₀) + (r - t₀)))
        0 (Icc t₀ t₁) s := fun s hs ↦ by
    have hθ : HasDerivWithinAt (fun r ↦ monTheta (x r)) 1 (Icc t₀ t₁) s :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x s) ⟨0, by omega⟩).comp_hasDerivWithinAt s (hx.2.2 s hs)
    exact (hθ.sub (((hasDerivAt_id s).sub_const t₀).const_add _).hasDerivWithinAt).congr_deriv
      (by simp)
  linarith [eq_of_hasDerivWithinAt_zero_Icc hx.1 hd hm]

lemma monU_monV_explicit_of_isMonitorSol {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t₀ t₁ x) :
    ∀ t ∈ Icc t₀ t₁,
      monU (x t) = monU (x t₀) * Real.cos (t - t₀) - monV (x t₀) * Real.sin (t - t₀) ∧
      monV (x t) = monU (x t₀) * Real.sin (t - t₀) + monV (x t₀) * Real.cos (t - t₀) := by
  let u₀ := monU (x t₀); let v₀ := monV (x t₀)
  let ue : ℝ → ℝ := fun t ↦ u₀ * Real.cos (t - t₀) - v₀ * Real.sin (t - t₀)
  let ve : ℝ → ℝ := fun t ↦ u₀ * Real.sin (t - t₀) + v₀ * Real.cos (t - t₀)
  have hw_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun r ↦ (monU (x r) - ue r) ^ 2 + (monV (x r) - ve r) ^ 2)
        0 (Icc t₀ t₁) t := fun t hm ↦ by
    have hu : HasDerivWithinAt (fun r ↦ monU (x r)) (-monV (x t)) (Icc t₀ t₁) t :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x t) ⟨1, by omega⟩).comp_hasDerivWithinAt t (hx.2.2 t hm)
    have hv : HasDerivWithinAt (fun r ↦ monV (x r)) (monU (x t)) (Icc t₀ t₁) t :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x t) ⟨2, by omega⟩).comp_hasDerivWithinAt t (hx.2.2 t hm)
    have hcos : HasDerivWithinAt (fun r ↦ Real.cos (r - t₀)) (-Real.sin (t - t₀))
        (Icc t₀ t₁) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cos (t - t₀)).comp t ((hasDerivAt_id t).sub_const t₀)).hasDerivWithinAt
    have hsin : HasDerivWithinAt (fun r ↦ Real.sin (r - t₀)) (Real.cos (t - t₀)) (Icc t₀ t₁) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sin (t - t₀)).comp t ((hasDerivAt_id t).sub_const t₀)).hasDerivWithinAt
    have hue : HasDerivWithinAt ue (-ve t) (Icc t₀ t₁) t :=
      ((hcos.const_mul u₀).sub (hsin.const_mul v₀)).congr_deriv (by dsimp [ve]; ring)
    have hve : HasDerivWithinAt ve (ue t) (Icc t₀ t₁) t :=
      ((hsin.const_mul u₀).add (hcos.const_mul v₀)).congr_deriv (by dsimp [ue]; ring)
    have hu_sub : ((fun r ↦ monU (x r)) - ue) t = monU (x t) - ue t := rfl
    have hv_sub : ((fun r ↦ monV (x r)) - ve) t = monV (x t) - ve t := rfl
    exact (((hu.sub hue).pow 2).add ((hv.sub hve).pow 2)).congr_deriv
      (by rw [hu_sub, hv_sub]; dsimp [ue, ve]; ring)
  intro t hm
  have hw0 : (monU (x t) - ue t) ^ 2 + (monV (x t) - ve t) ^ 2 = 0 :=
    (eq_of_hasDerivWithinAt_zero_Icc hx.1 hw_deriv hm).trans (by simp [ue, ve, u₀, v₀])
  have h1 : (monU (x t) - ue t) ^ 2 ≤ 0 := by linarith [sq_nonneg (monV (x t) - ve t), hw0]
  have h2 : (monV (x t) - ve t) ^ 2 ≤ 0 := by linarith [sq_nonneg (monU (x t) - ue t), hw0]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))⟩

lemma monU_sq_add_monV_sq_eq {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t₀ t₁ x) :
    ∀ t ∈ Icc t₀ t₁, monU (x t) ^ 2 + monV (x t) ^ 2 = monU (x t₀) ^ 2 + monV (x t₀) ^ 2 := by
  intro t hm; obtain ⟨hu, hv⟩ := monU_monV_explicit_of_isMonitorSol hx t hm
  rw [hu, hv]; linear_combination (monU (x t₀) ^ 2 + monV (x t₀) ^ 2) *
    Real.sin_sq_add_cos_sq (t - t₀)

lemma monU_monV_at_turn {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t_j t₁ ρ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t_j t₁ x) (hu : monU (x t_j) = 0) (hv : monV (x t_j) = -ρ) :
    ∀ t ∈ Icc t_j t₁,
      monU (x t) = ρ * Real.sin (t - t_j) ∧ monV (x t) = -ρ * Real.cos (t - t_j) := by
  intro t hm; obtain ⟨h1, h2⟩ := monU_monV_explicit_of_isMonitorSol hx t hm
  rw [hu, hv] at h1 h2; exact ⟨by linarith, by linarith⟩

lemma exists_turnStart_of_pos {u₀ v₀ : ℝ} (hρ : 0 < u₀ ^ 2 + v₀ ^ 2) :
    ∃ s ∈ Ico 0 (2 * Real.pi),
      u₀ * Real.cos s - v₀ * Real.sin s = 0 ∧
      u₀ * Real.sin s + v₀ * Real.cos s = -Real.sqrt (u₀ ^ 2 + v₀ ^ 2) := by
  let z : ℂ := ⟨u₀, v₀⟩
  have hz : z ≠ 0 := by
    intro h; have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
    simp [z] at h1 h2; nlinarith
  have hnorm : ‖z‖ = Real.sqrt (u₀ ^ 2 + v₀ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
  have hcos : u₀ = ‖z‖ * Real.cos (Complex.arg z) := by
    rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  have hsin : v₀ = ‖z‖ * Real.sin (Complex.arg z) := by
    rw [Complex.sin_arg z, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  have hrot : ∀ s : ℝ,
      (u₀ * Real.cos s - v₀ * Real.sin s = ‖z‖ * Real.cos (Complex.arg z + s)) ∧
      (u₀ * Real.sin s + v₀ * Real.cos s = ‖z‖ * Real.sin (Complex.arg z + s)) := fun s ↦ by
    refine ⟨?_, ?_⟩
    · calc u₀ * Real.cos s - v₀ * Real.sin s
          = ‖z‖ * (Real.cos (Complex.arg z) * Real.cos s -
              Real.sin (Complex.arg z) * Real.sin s) := by rw [hcos, hsin]; ring
        _ = ‖z‖ * Real.cos (Complex.arg z + s) := by rw [Real.cos_add]
    · calc u₀ * Real.sin s + v₀ * Real.cos s
          = ‖z‖ * (Real.sin (Complex.arg z) * Real.cos s +
              Real.cos (Complex.arg z) * Real.sin s) := by rw [hcos, hsin]; ring
        _ = ‖z‖ * Real.sin (Complex.arg z + s) := by rw [Real.sin_add]
  have harg := Complex.arg_mem_Ioc z
  by_cases hle : Complex.arg z ≤ -Real.pi / 2
  · refine ⟨-Real.pi / 2 - Complex.arg z, ⟨by linarith, by linarith [harg.1, Real.pi_pos]⟩, ?_, ?_⟩
    · rw [(hrot _).1, add_sub_cancel, show -Real.pi / 2 = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two, mul_zero]
    · rw [(hrot _).2, add_sub_cancel, show -Real.pi / 2 = -(Real.pi / 2) by ring,
        Real.sin_neg, Real.sin_pi_div_two, hnorm]; ring
  · have hgt : -Real.pi / 2 < Complex.arg z := not_le.mp hle
    refine ⟨3 * Real.pi / 2 - Complex.arg z, ⟨by linarith [harg.2], by linarith⟩, ?_, ?_⟩
    · rw [(hrot _).1, add_sub_cancel, show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring,
        Real.cos_add, Real.cos_pi_div_two, Real.sin_pi]; ring
    · rw [(hrot _).2, add_sub_cancel, show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring,
        Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_two, hnorm]; ring

lemma sin_ge_half_of_mem_Icc {τ : ℝ} (h1 : Real.pi / 6 ≤ τ) (h2 : τ ≤ 5 * Real.pi / 6) :
    1 / 2 ≤ Real.sin τ := by
  rcases le_total τ (Real.pi / 2) with hle | hge
  · simpa [Real.sin_pi_div_six] using Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], hle⟩ h1
  · simpa [Real.sin_pi_div_six, Real.sin_pi_sub] using Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith⟩
      (by linarith : Real.pi / 6 ≤ Real.pi - τ)

/-- Distance from `0` to the closed interval `[a, b]` (when `a ≤ b`). -/
noncomputable def intervalDistZero (a b : ℝ) : ℝ := if a ≤ 0 ∧ 0 ≤ b then 0 else min |a| |b|
lemma intervalDistZero_def (a b : ℝ) :
    intervalDistZero a b = if a ≤ 0 ∧ 0 ≤ b then 0 else min |a| |b| := rfl
lemma intervalDistZero_nonneg (a b : ℝ) : 0 ≤ intervalDistZero a b := by
  rw [intervalDistZero_def]; split_ifs
  · exact le_rfl
  · exact le_min (abs_nonneg _) (abs_nonneg _)

lemma intervalDistZero_neg_neg (a b : ℝ) :
    intervalDistZero (-b) (-a) = intervalDistZero a b := by
  rw [intervalDistZero_def, intervalDistZero_def]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · exfalso; exact h1 ⟨by linarith [h3.2], by linarith [h3.1]⟩
  · rw [abs_neg, abs_neg, min_comm]

lemma intervalDistZero_le_abs {a b s : ℝ} (hs : s ∈ Icc a b) :
    intervalDistZero a b ≤ |s| := by
  rw [intervalDistZero_def]; split_ifs with h
  · exact abs_nonneg _
  · rcases not_and_or.mp h with ha | hb
    · have ha0 : 0 < a := not_le.mp ha
      exact (min_le_left _ _).trans
        (by rw [abs_of_pos ha0, abs_of_pos (ha0.trans_le hs.1)]; exact hs.1)
    · have hb0 : b < 0 := not_le.mp hb
      exact (min_le_right _ _).trans
        (by rw [abs_of_neg hb0, abs_of_neg (hs.2.trans_lt hb0)]; linarith [hs.2])

lemma sub_le_intervalDistZero_center {c w : ℝ} (hw : 0 ≤ w) :
    |c| - w ≤ intervalDistZero (c - w) (c + w) := by
  rw [intervalDistZero_def]; split_ifs with h
  · have : |c| ≤ w := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩; linarith
  · rcases not_and_or.mp h with ha | hb
    · have hc0 : 0 < c - w := not_le.mp ha
      have hcw : 0 ≤ c := by linarith
      rw [min_eq_left (by rw [abs_of_pos hc0, abs_of_pos (by linarith)]; linarith),
        abs_of_pos hc0, abs_of_nonneg hcw]
    · have hc0 : c + w < 0 := not_le.mp hb
      have hcw : c ≤ 0 := by linarith
      rw [min_eq_right (by rw [abs_of_neg hc0, abs_of_neg (by linarith)]; linarith),
        abs_of_neg hc0, abs_of_nonpos hcw]; linarith

/-- Middle-third cubic relaxation error bound `η(I) = K ^ (-1/2) / (1 + dist(0, θ(I))^2)`. -/
noncomputable def etaTerm (θ_lo θ_hi : ℝ) : ℝ :=
  monitorK ^ (-1 / 2 : ℝ) * (1 + intervalDistZero θ_lo θ_hi ^ 2)⁻¹
lemma etaTerm_def (θ_lo θ_hi : ℝ) :
    etaTerm θ_lo θ_hi = monitorK ^ (-1 / 2 : ℝ) * (1 + intervalDistZero θ_lo θ_hi ^ 2)⁻¹ := rfl
lemma etaTerm_nonneg (θ_lo θ_hi : ℝ) : 0 ≤ etaTerm θ_lo θ_hi := by
  rw [etaTerm_def]; exact mul_nonneg (Real.rpow_nonneg monitorK_pos.le _) (by positivity)
lemma etaTerm_neg_neg (a b : ℝ) : etaTerm (-b) (-a) = etaTerm a b := by
  rw [etaTerm_def, etaTerm_def, intervalDistZero_neg_neg]

/-- Compute half-turn relaxation error `η(I_j^c)`. -/
noncomputable def etaCompute (θ_j : ℝ) : ℝ := etaTerm (θ_j + Real.pi / 6) (θ_j + 5 * Real.pi / 6)
lemma etaCompute_def (θ_j : ℝ) :
    etaCompute θ_j = etaTerm (θ_j + Real.pi / 6) (θ_j + 5 * Real.pi / 6) := rfl

/-- Copy half-turn relaxation error `η(I_j^p)`. -/
noncomputable def etaCopy (θ_j : ℝ) : ℝ := etaTerm (θ_j + 7 * Real.pi / 6) (θ_j + 11 * Real.pi / 6)
lemma etaCopy_def (θ_j : ℝ) :
    etaCopy θ_j = etaTerm (θ_j + 7 * Real.pi / 6) (θ_j + 11 * Real.pi / 6) := rfl

/-- Forcing mass `E_j` over turn `[t_j, t_j + 2π]`. -/
noncomputable def turnForcingMass {k : ℕ}
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t_j : ℝ) : ℝ :=
  ∫ t in t_j..(t_j + 2 * Real.pi), forcingNorm (φ t)
lemma turnForcingMass_def {k : ℕ}
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t_j : ℝ) :
    turnForcingMass φ t_j = ∫ t in t_j..(t_j + 2 * Real.pi), forcingNorm (φ t) := rfl

/-- Turn error budget `ε_j = 2 E_j + η(I_j^c) + η(I_j^p)`. -/
noncomputable def turnError {k : ℕ}
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (θ_j t_j : ℝ) : ℝ :=
  2 * turnForcingMass φ t_j + etaCompute θ_j + etaCopy θ_j
lemma turnError_def {k : ℕ}
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (θ_j t_j : ℝ) :
    turnError φ θ_j t_j = 2 * turnForcingMass φ t_j + etaCompute θ_j + etaCopy θ_j := rfl

lemma turnForcingMass_nonneg {k : ℕ} (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (t_j : ℝ) :
    0 ≤ turnForcingMass φ t_j :=
  intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ forcingNorm_nonneg _
lemma turnError_nonneg {k : ℕ} (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (θ_j t_j : ℝ) :
    0 ≤ turnError φ θ_j t_j := by
  rw [turnError_def, etaCompute_def, etaCopy_def]
  linarith [turnForcingMass_nonneg φ t_j,
    etaTerm_nonneg (θ_j + Real.pi / 6) (θ_j + 5 * Real.pi / 6),
    etaTerm_nonneg (θ_j + 7 * Real.pi / 6) (θ_j + 11 * Real.pi / 6)]

lemma inv_sqrt_two_gamma_middleThird_le {θ₀ a b ρ : ℝ} (hρ_lo : 1 / 2 < ρ ^ 2)
    (hρ_pos : 0 < ρ) (hab : b - a = 2 * Real.pi / 3) (γ : ℝ → ℝ)
    (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_ge : ∀ t ∈ Icc a b, kappa (θ₀ + t) * (ρ / 2) ≤ γ t) :
    0 < ∫ t in a..b, γ t ∧
      (2 * ∫ t in a..b, γ t) ^ (-1 / 2 : ℝ) ≤ etaTerm (θ₀ + a) (θ₀ + b) := by
  have hab_le : a ≤ b := by linarith [Real.pi_pos]
  have hK : 0 ≤ monitorK := monitorK_pos.le
  let d := intervalDistZero (θ₀ + a) (θ₀ + b)
  have hd_nn : 0 ≤ d := intervalDistZero_nonneg _ _
  have hρ_gt : 1 / 3 < ρ / 2 := by
    have hlt : 2 / 3 < ρ := by
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / 3), Real.sqrt_sq hρ_pos.le] using
        Real.sqrt_lt_sqrt (by positivity) (by linarith : (2 / 3 : ℝ) ^ 2 < ρ ^ 2)
    linarith
  have hlow_pt : ∀ t ∈ Icc a b, monitorK * (1 + d ^ 2) ^ 2 * (1 / 3) ≤ γ t := fun t ht ↦ by
    have hd_sq : d ^ 2 ≤ (θ₀ + t) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (θ₀ + t)])
        (intervalDistZero_le_abs ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hkap : monitorK * (1 + d ^ 2) ^ 2 ≤ kappa (θ₀ + t) := by rw [kappa_def]; gcongr
    exact (mul_le_mul_of_nonneg_left hρ_gt.le (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hkap (by linarith)).trans (hγ_ge t ht))
  have hI_ge : monitorK * (1 + d ^ 2) ^ 2 * (2 * Real.pi / 9) ≤ ∫ t in a..b, γ t := by
    have hci : IntervalIntegrable (fun _ ↦ monitorK * (1 + d ^ 2) ^ 2 * (1 / 3)) volume a b :=
      ((continuousOn_const :
        ContinuousOn (fun _ ↦ monitorK * (1 + d ^ 2) ^ 2 * (1 / 3)) (uIcc a b))).intervalIntegrable
    have hconst := intervalIntegral.integral_mono_on hab_le hci
      (hγ_cont.mono (by rw [uIcc_of_le hab_le])).intervalIntegrable hlow_pt
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hconst
    linarith [show (b - a) * (monitorK * (1 + d ^ 2) ^ 2 * (1 / 3)) =
      monitorK * (1 + d ^ 2) ^ 2 * (2 * Real.pi / 9) by rw [hab]; ring]
  have h2_ge : monitorK * (1 + d ^ 2) ^ 2 ≤ 2 * ∫ t in a..b, γ t := by
    have hpi : 1 ≤ 4 * Real.pi / 9 := by linarith [Real.pi_gt_three]
    calc monitorK * (1 + d ^ 2) ^ 2 = monitorK * (1 + d ^ 2) ^ 2 * 1 := (mul_one _).symm
      _ ≤ monitorK * (1 + d ^ 2) ^ 2 * (4 * Real.pi / 9) :=
        mul_le_mul_of_nonneg_left hpi (by positivity)
      _ = 2 * (monitorK * (1 + d ^ 2) ^ 2 * (2 * Real.pi / 9)) := by ring
      _ ≤ 2 * ∫ t in a..b, γ t := by gcongr
  have hΓ_pos : 0 < ∫ t in a..b, γ t := by
    have hm_pos : 0 < monitorK * (1 + d ^ 2) ^ 2 := mul_pos monitorK_pos (pow_pos (by positivity) 2)
    linarith
  refine ⟨hΓ_pos, ?_⟩
  have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos monitorK_pos (pow_pos (by positivity) 2)) h2_ge
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  refine hrpow.trans_eq ?_; dsimp only [d]
  rw [Real.mul_rpow hK (pow_nonneg (by positivity) 2), show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (pow_nonneg (by positivity) 2), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity),
    etaTerm_def]; norm_num

private lemma sum_etaTerm_nonneg_range (a : ℝ) (M : ℕ) (ha : 0 ≤ a) :
    ∑ k ∈ Finset.range M, etaTerm (a + k * Real.pi - Real.pi / 3) (a + k * Real.pi + Real.pi / 3) ≤
      monitorK ^ (-1 / 2 : ℝ) * (1 + Real.pi ^ 2 / 24) := by
  have hKnn : 0 ≤ monitorK ^ (-1 / 2 : ℝ) := Real.rpow_nonneg monitorK_pos.le _
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg hKnn (by linarith [Real.pi_pos, sq_nonneg Real.pi])
  · rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hM]
    have h0 : etaTerm (a + ((0 : ℕ) : ℝ) * Real.pi - Real.pi / 3)
        (a + ((0 : ℕ) : ℝ) * Real.pi + Real.pi / 3) ≤ monitorK ^ (-1 / 2 : ℝ) := by
      rw [etaTerm_def]; exact mul_le_of_le_one_right hKnn
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (intervalDistZero
          (a + ((0 : ℕ) : ℝ) * Real.pi - Real.pi / 3)
          (a + ((0 : ℕ) : ℝ) * Real.pi + Real.pi / 3))]))
    have hrest : ∑ k ∈ Finset.Ico 1 M,
          etaTerm (a + k * Real.pi - Real.pi / 3) (a + k * Real.pi + Real.pi / 3) ≤
        monitorK ^ (-1 / 2 : ℝ) * (Real.pi ^ 2 / 24) := by
      calc ∑ k ∈ Finset.Ico 1 M,
            etaTerm (a + k * Real.pi - Real.pi / 3) (a + k * Real.pi + Real.pi / 3)
          ≤ ∑ k ∈ Finset.Ico 1 M, monitorK ^ (-1 / 2 : ℝ) * ((1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_ge : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            rw [etaTerm_def]; refine mul_le_mul_of_nonneg_left ?_ hKnn
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge
            have h2k : 2 * (k : ℝ) ≤ (k : ℝ) * Real.pi - Real.pi / 3 := by
              have := Real.pi_gt_three; nlinarith
            have hpi3 : 0 ≤ Real.pi / 3 := by linarith [Real.pi_pos]
            have hsub_d := sub_le_intervalDistZero_center (c := a + k * Real.pi) hpi3
            have hd_ge : 2 * (k : ℝ) ≤ intervalDistZero (a + k * Real.pi - Real.pi / 3)
                (a + k * Real.pi + Real.pi / 3) := by
              have hcm : (k : ℝ) * Real.pi ≤ |a + k * Real.pi| :=
                (by linarith : (k : ℝ) * Real.pi ≤ a + k * Real.pi).trans (le_abs_self _)
              linarith
            have hsq : 4 * (k : ℝ) ^ 2 ≤ intervalDistZero (a + k * Real.pi - Real.pi / 3)
                (a + k * Real.pi + Real.pi / 3) ^ 2 := by
              calc 4 * (k : ℝ) ^ 2 = (2 * (k : ℝ)) ^ 2 := by ring
                _ ≤ _ := sq_le_sq' (by linarith) hd_ge
            have hkpos : 0 < 4 * (k : ℝ) ^ 2 := by positivity
            refine (inv_anti₀ hkpos (by linarith)).trans_eq ?_; ring
        _ = monitorK ^ (-1 / 2 : ℝ) * ((1 / 4 : ℝ) * ∑ k ∈ Finset.Ico 1 M, (1 / (k : ℝ) ^ 2)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ monitorK ^ (-1 / 2 : ℝ) * ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6)) := by
            have hsum_le : ∑ k ∈ Finset.Ico 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
              rw [← hasSum_zeta_two.tsum_eq]
              exact hasSum_zeta_two.summable.sum_le_tsum (Finset.Ico 1 M) fun n _ ↦ by positivity
            gcongr
        _ = monitorK ^ (-1 / 2 : ℝ) * (Real.pi ^ 2 / 24) := by ring
    linarith

/-- Lemma `lem:summable`: sum of `η(I)` over middle thirds is `< 3 K^{-1/2}`. -/
theorem sum_etaTerm_middleThirds_lt (c₀ : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N,
      etaTerm (c₀ + m * Real.pi - Real.pi / 3) (c₀ + m * Real.pi + Real.pi / 3) <
      3 * monitorK ^ (-1 / 2 : ℝ) := by
  classical
  let S := (Finset.range N).filter (fun m : ℕ ↦ 0 ≤ c₀ + (m : ℝ) * Real.pi)
  let m₀ : ℕ := if h : S.Nonempty then S.min' h else N
  have hm₀_le : m₀ ≤ N := by
    dsimp [m₀]; split_ifs with h
    · exact (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S h)).1).le
    · exact le_rfl
  have hneg : ∀ m < m₀, c₀ + (m : ℝ) * Real.pi < 0 := fun m hm ↦ by
    by_contra hnn; push Not at hnn
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hm.trans_le hm₀_le), hnn⟩
    dsimp [m₀] at hm; split_ifs at hm with h
    · exact (not_le_of_gt hm) (Finset.min'_le S m hmS)
    · exact h ⟨m, hmS⟩
  have hnonneg : m₀ < N → 0 ≤ c₀ + (m₀ : ℝ) * Real.pi := fun hm ↦ by
    dsimp [m₀] at hm ⊢; split_ifs at hm ⊢ with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem S h)).2
    · exact False.elim (lt_irrefl N hm)
  rw [← Finset.sum_range_add_sum_Ico _ hm₀_le]
  have hKnn : 0 ≤ monitorK ^ (-1 / 2 : ℝ) := Real.rpow_nonneg monitorK_pos.le _
  have hleft : ∑ m ∈ Finset.range m₀,
      etaTerm (c₀ + m * Real.pi - Real.pi / 3) (c₀ + m * Real.pi + Real.pi / 3) ≤
      monitorK ^ (-1 / 2 : ℝ) * (1 + Real.pi ^ 2 / 24) := by
    rcases Nat.eq_zero_or_pos m₀ with hm0 | hmpos
    · rw [hm0]; simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg hKnn (by linarith [Real.pi_pos, sq_nonneg Real.pi])
    · let a : ℝ := -(c₀ + ((m₀ - 1 : ℕ) : ℝ) * Real.pi)
      have ha : 0 ≤ a := by linarith [hneg (m₀ - 1) (Nat.sub_lt hmpos zero_lt_one)]
      have hrew : ∑ m ∈ Finset.range m₀,
            etaTerm (c₀ + m * Real.pi - Real.pi / 3) (c₀ + m * Real.pi + Real.pi / 3) =
          ∑ k ∈ Finset.range m₀,
            etaTerm (a + k * Real.pi - Real.pi / 3) (a + k * Real.pi + Real.pi / 3) := by
        rw [← Finset.sum_range_reflect (fun m ↦
          etaTerm (c₀ + m * Real.pi - Real.pi / 3) (c₀ + m * Real.pi + Real.pi / 3)) m₀]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < m₀ := Finset.mem_range.mp hk
        have hcast' : ((m₀ - 1 - k : ℕ) : ℝ) = ((m₀ - 1 : ℕ) : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [← etaTerm_neg_neg (a + k * Real.pi - Real.pi / 3) (a + k * Real.pi + Real.pi / 3),
          show -(a + (k : ℝ) * Real.pi + Real.pi / 3) =
            c₀ + ((m₀ - 1 - k : ℕ) : ℝ) * Real.pi - Real.pi / 3 by
            dsimp [a]; rw [hcast']; ring,
          show -(a + (k : ℝ) * Real.pi - Real.pi / 3) =
            c₀ + ((m₀ - 1 - k : ℕ) : ℝ) * Real.pi + Real.pi / 3 by
            dsimp [a]; rw [hcast']; ring]
      rw [hrew]; exact sum_etaTerm_nonneg_range a m₀ ha
  have hright : ∑ m ∈ Finset.Ico m₀ N,
      etaTerm (c₀ + m * Real.pi - Real.pi / 3) (c₀ + m * Real.pi + Real.pi / 3) ≤
      monitorK ^ (-1 / 2 : ℝ) * (1 + Real.pi ^ 2 / 24) := by
    by_cases hlt : m₀ < N
    · have hshift : ∑ m ∈ Finset.Ico m₀ N,
          etaTerm (c₀ + m * Real.pi - Real.pi / 3) (c₀ + m * Real.pi + Real.pi / 3) =
          ∑ k ∈ Finset.range (N - m₀),
            etaTerm ((c₀ + m₀ * Real.pi) + k * Real.pi - Real.pi / 3)
              ((c₀ + m₀ * Real.pi) + k * Real.pi + Real.pi / 3) := by
        rw [Finset.sum_Ico_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring_nf
      rw [hshift]; exact sum_etaTerm_nonneg_range (c₀ + m₀ * Real.pi) (N - m₀) (hnonneg hlt)
    · have heq : m₀ = N := le_antisymm hm₀_le (not_lt.mp hlt)
      rw [heq, Finset.Ico_self, Finset.sum_empty]
      exact mul_nonneg hKnn (by linarith [Real.pi_pos, sq_nonneg Real.pi])
  have hpi_lt : 2 * (1 + Real.pi ^ 2 / 24) < 3 := by
    have hsq : Real.pi ^ 2 < 3.15 ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 2 ≠ 0)
    linarith
  have hK_pos : 0 < monitorK ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos monitorK_pos _
  calc _ ≤ 2 * (monitorK ^ (-1 / 2 : ℝ) * (1 + Real.pi ^ 2 / 24)) := by linarith
    _ = monitorK ^ (-1 / 2 : ℝ) * (2 * (1 + Real.pi ^ 2 / 24)) := by ring
    _ < monitorK ^ (-1 / 2 : ℝ) * 3 := mul_lt_mul_of_pos_left hpi_lt hK_pos
    _ = 3 * monitorK ^ (-1 / 2 : ℝ) := by ring

/-- Equation `\eqref{eq:budget}`: sum of turn errors under forcing mass `≤ δ` is `≤ Δ`. -/
theorem sum_turnError_le_monitorCapDelta {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ t_s : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t₀ t₁ x) (hφ : ContinuousOn φ (Icc t₀ t₁))
    (hφ_mass : ∫ t in t₀..t₁, forcingNorm (φ t) ≤ monitorDelta)
    {j₀ j₁ : ℕ} (hj : j₀ ≤ j₁) (ht₀ : t₀ ≤ turnTime t_s j₀) (ht₁ : turnTime t_s j₁ ≤ t₁) :
    ∑ j ∈ Finset.Ico j₀ j₁,
      turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤ monitorCapDelta := by
  have hfn_cont : ContinuousOn (fun t ↦ forcingNorm (φ t)) (Icc t₀ t₁) :=
    continuous_forcingNorm.comp_continuousOn hφ
  have hfn_int : IntervalIntegrable (fun t ↦ forcingNorm (φ t)) volume t₀ t₁ :=
    (hfn_cont.mono (by rw [uIcc_of_le hx.1])).intervalIntegrable
  have hsum_E : ∑ j ∈ Finset.Ico j₀ j₁, turnForcingMass φ (turnTime t_s j) ≤ monitorDelta := by
    have hsplit : ∀ m : ℕ, j₀ + m ≤ j₁ →
        ∑ j ∈ Finset.Ico j₀ (j₀ + m), turnForcingMass φ (turnTime t_s j) =
          ∫ t in (turnTime t_s j₀)..(turnTime t_s (j₀ + m)), forcingNorm (φ t) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : j₀ + m ≤ j₁ := Nat.le_of_succ_le hm
        have hj0m : turnTime t_s j₀ ≤ turnTime t_s (j₀ + m) :=
          turnTime_le_turnTime (Nat.le_add_right j₀ m)
        have hsucc : turnTime t_s (j₀ + m) ≤ turnTime t_s (j₀ + m + 1) :=
          turnTime_le_turnTime (Nat.le_succ (j₀ + m))
        have hm1_le : turnTime t_s (j₀ + m + 1) ≤ t₁ :=
          (turnTime_le_turnTime (show j₀ + m + 1 ≤ j₁ by omega)).trans ht₁
        have hm_le : turnTime t_s (j₀ + m) ≤ t₁ := hsucc.trans hm1_le
        rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right j₀ m), ih hm',
          turnForcingMass_def, ← turnTime_succ]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hfn_int.mono_set (by rw [uIcc_of_le hj0m, uIcc_of_le hx.1]
                                exact Icc_subset_Icc ht₀ hm_le))
          (hfn_int.mono_set (by rw [uIcc_of_le hsucc, uIcc_of_le hx.1]
                                exact Icc_subset_Icc (ht₀.trans hj0m) hm1_le))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [hsplit m le_rfl]
    exact (intervalIntegral.integral_mono_interval ht₀
      (turnTime_le_turnTime (Nat.le_add_right _ _))
      ht₁ (ae_of_all _ fun _ ↦ forcingNorm_nonneg _) hfn_int).trans hφ_mass
  have hθ_turn : ∀ j ∈ Finset.Ico j₀ j₁,
      monTheta (x (turnTime t_s j)) =
        monTheta (x (turnTime t_s j₀)) + 2 * Real.pi * ((j - j₀ : ℕ) : ℝ) := fun j hj_mem ↦ by
    have h1 := (Finset.mem_Ico.mp hj_mem).1; have h2 := (Finset.mem_Ico.mp hj_mem).2
    have hmem0 : turnTime t_s j₀ ∈ Icc t₀ t₁ :=
      ⟨ht₀, (turnTime_le_turnTime (h1.trans h2.le)).trans ht₁⟩
    have hmemj : turnTime t_s j ∈ Icc t₀ t₁ :=
      ⟨ht₀.trans (turnTime_le_turnTime h1), (turnTime_le_turnTime h2.le).trans ht₁⟩
    rw [monTheta_eq_of_isMonitorSol hx _ hmemj, monTheta_eq_of_isMonitorSol hx _ hmem0,
      turnTime_def, turnTime_def, Nat.cast_sub h1]; ring
  let c₀ : ℝ := monTheta (x (turnTime t_s j₀)) + Real.pi / 2
  have hpair_even_odd : ∀ m : ℕ, ∑ d ∈ Finset.range m,
        (etaTerm (c₀ + ((2 * d : ℕ) : ℝ) * Real.pi - Real.pi / 3)
          (c₀ + ((2 * d : ℕ) : ℝ) * Real.pi + Real.pi / 3) +
         etaTerm (c₀ + ((2 * d + 1 : ℕ) : ℝ) * Real.pi - Real.pi / 3)
          (c₀ + ((2 * d + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 3)) =
      ∑ r ∈ Finset.range (2 * m),
        etaTerm (c₀ + r * Real.pi - Real.pi / 3) (c₀ + r * Real.pi + Real.pi / 3) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ]; ring
  have hsum_η : ∑ j ∈ Finset.Ico j₀ j₁,
        (etaCompute (monTheta (x (turnTime t_s j))) + etaCopy (monTheta (x (turnTime t_s j)))) =
      ∑ m ∈ Finset.range (2 * (j₁ - j₀)),
        etaTerm (c₀ + m * Real.pi - Real.pi / 3) (c₀ + m * Real.pi + Real.pi / 3) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left]
    have hpair : ∑ j ∈ Finset.Ico j₀ (j₀ + m),
          (etaCompute (monTheta (x (turnTime t_s j))) + etaCopy (monTheta (x (turnTime t_s j)))) =
        ∑ d ∈ Finset.range m,
          (etaTerm (c₀ + ((2 * d : ℕ) : ℝ) * Real.pi - Real.pi / 3)
            (c₀ + ((2 * d : ℕ) : ℝ) * Real.pi + Real.pi / 3) +
           etaTerm (c₀ + ((2 * d + 1 : ℕ) : ℝ) * Real.pi - Real.pi / 3)
            (c₀ + ((2 * d + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 3)) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd' : d < m := Finset.mem_range.mp hd
      have hθd := hθ_turn (j₀ + d) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
      rw [Nat.add_sub_cancel_left] at hθd
      rw [hθd, etaCompute_def, etaCopy_def]; dsimp only [c₀]; push_cast; ring_nf
    exact hpair.trans (hpair_even_odd m)
  have hlt := sum_etaTerm_middleThirds_lt c₀ (2 * (j₁ - j₀))
  have hsplit_sum : ∑ j ∈ Finset.Ico j₀ j₁,
        turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) =
      2 * (∑ j ∈ Finset.Ico j₀ j₁, turnForcingMass φ (turnTime t_s j)) +
      ∑ j ∈ Finset.Ico j₀ j₁,
        (etaCompute (monTheta (x (turnTime t_s j))) + etaCopy (monTheta (x (turnTime t_s j)))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [turnError_def]; ring
  rw [hsplit_sum, hsum_η, monitorCapDelta_eq]; linarith

end ClockAndSummable

end Papers.arxiv_2609_22058
