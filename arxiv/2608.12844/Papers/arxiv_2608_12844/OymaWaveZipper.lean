module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.OymaWaveCut

import PaperLib.MeasureTheory.Geometric.CurveArcLength
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Circle.Metric

/-!
# Zipper Invariants and Single-Element Lifting for Mushroom Wave Sweeps

This module supplies the zipper cursor types, scale-budget wrapper `WaveScale`, inductive sweep
invariants (`TailInv`, `CutInv`, `SweepInvariant`), list lifting maps (`liftTailList`,
`liftProcList`), single-element zipper lift lemmas (`sweep_tail_lift_one`, `sweep_cut_lift_one`),
and curve disjointness estimates (`cutInv_set_disjoint_of_lt`, `cutInv_set_disjoint_S_old`) for
`Papers.«arxiv-2608.12844».OymaWaveSweep`.

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

/-! ### Section 1: Sweep scale record and budget bounds -/

/-- Dyadic scale and harmonic-sum budgets governing a single subdivided wave sweep. -/
structure WaveScale where
  /-- Boundary collar width separating the sweep intervals from `0` and `2π`. -/
  η₀ : ℝ
  /-- Outer epsilon budget for a single wave sweep. -/
  ε_step : ℝ
  /-- Scaled step tolerance `ε_step / 16`. -/
  ε₁ : ℝ
  /-- Opening angle `min (π / 8) (ε₁ * π / 2)` of each mushroom slit. -/
  θ : ℝ
  /-- Constant `ε₁ * θ ^ 2 / 2 ^ 22` scaling mushroom step radii. -/
  c₀ : ℝ
  /-- Cut threshold constant `ε₁ ^ 2 / 512`. -/
  c_cut : ℝ
  /-- Lower endpoint of the initial angular sweep interval. -/
  lo₀ : ℝ
  /-- Upper endpoint of the initial angular sweep interval. -/
  hi₀ : ℝ
  /-- Total allowed endpoint drift over the sweep. -/
  δ_drift : ℝ
  /-- Radius of the invariant inner disc containing `S_old`. -/
  R_old : ℝ
  /-- Compact interior arc family accumulated from prior waves. -/
  S_old : Set ℂ
  /-- Interior length distortion tolerance for this wave. -/
  ε_wave : ℝ
  /-- Initial neighborhood collar radius around the sweep arc. -/
  ρ₀ : ℝ
  /-- Minimum separation scale between active subintervals. -/
  d_min : ℝ
  /-- Dyadic subdivision exponent (`s = 2 ^ (-K)`). -/
  K : ℕ
  /-- Initial subinterval width `2 ^ (-K)`. -/
  s : ℝ
  /-- Total number of subdivided subintervals `2 ^ (K + 5)`. -/
  M_max : ℕ
  hη₀ : η₀ ∈ Ioo 0 (π / 8)
  hε : ε_step ∈ Ioo 0 1
  hε₁ : ε₁ = ε_step / 16
  hθ_def : θ = min (π / 8) (ε₁ * π / 2)
  hc₀_def : c₀ = ε₁ * θ ^ 2 / 2 ^ 22
  hc_cut_def : c_cut = ε₁ ^ 2 / 512
  hlo_gt : η₀ + δ_drift ≤ lo₀
  hhi_lt : hi₀ + δ_drift ≤ 2 * π - η₀
  hδ_drift : 0 < δ_drift
  hR_old : R_old ∈ Ico 0 1
  hε_wave : ε_wave ∈ Ioo 0 (1 / 4)
  hρ₀ : 0 < ρ₀
  hd_min : 0 < d_min
  hK : 4 ≤ K
  hs_def : s = (1 / 2 : ℝ) ^ K
  hM_max_def : M_max = 2 ^ (K + 5)
  hs_half : s ≤ 1 / 2
  hs_eta : s ≤ η₀ / 8
  hs_rho : (θ / 16384) * s ≤ ρ₀ / 2
  hs_R : 8 * c₀ * s ≤ (1 - R_old) / 4
  hs_dmin : s ≤ d_min
  hMs : (M_max : ℝ) * s = 32
  hH_drift_bd : 3 * (∑ n ∈ Finset.Icc 1 M_max, oymaStepDrift c₀ η₀ s n) ≤ δ_drift
  hH_len_bd : 2 * (∑ n ∈ Finset.Icc 1 M_max, oymaStepLen c₀ η₀ s n) ≤ c₀ / 16
  hH_curve_bd : (∑ n ∈ Finset.Icc 1 M_max, oymaStepCurve c₀ η₀ s n) ≤ ε₁ / 8
  hH_psi_bd : (∑ n ∈ Finset.Icc 1 M_max, oymaStepEtaPsi θ c₀ η₀ s n) ≤ 1 / 4
  hH_S_bd : (M_max : ℝ) * (8 * (2 * c₀ * s) ^ 2 / (1 - R_old) +
    16 * (2 * c₀ * s) ^ 2 / (1 - R_old) ^ 2) ≤ min ε_wave (1 / 4)

/-- Maximum mushroom parameter `2 * c₀ * s` for a wave scale. -/
def WaveScale.a_max (wp : WaveScale) : ℝ := 2 * wp.c₀ * wp.s

theorem WaveScale.a_max_def (wp : WaveScale) : wp.a_max = 2 * wp.c₀ * wp.s := by rfl

/-- Step `n` drift budget at `wp`. -/
def WaveScale.δ_drift_step (wp : WaveScale) (n : ℕ) : ℝ :=
  oymaStepDrift wp.c₀ wp.η₀ wp.s n

theorem WaveScale.δ_drift_step_def (wp : WaveScale) (n : ℕ) :
    wp.δ_drift_step n = oymaStepDrift wp.c₀ wp.η₀ wp.s n := by rfl

/-- Step `n` arc-length distortion budget at `wp`. -/
def WaveScale.δ_len (wp : WaveScale) (n : ℕ) : ℝ :=
  oymaStepLen wp.c₀ wp.η₀ wp.s n

theorem WaveScale.δ_len_def (wp : WaveScale) (n : ℕ) :
    wp.δ_len n = oymaStepLen wp.c₀ wp.η₀ wp.s n := by rfl

/-- Step `n` curve-ball distortion budget at `wp`. -/
def WaveScale.δ_curve (wp : WaveScale) (n : ℕ) : ℝ :=
  oymaStepCurve wp.c₀ wp.η₀ wp.s n

theorem WaveScale.δ_curve_def (wp : WaveScale) (n : ℕ) :
    wp.δ_curve n = oymaStepCurve wp.c₀ wp.η₀ wp.s n := by rfl

/-- Step `n` neighborhood-ball contraction budget at `wp`. -/
def WaveScale.η_psi (wp : WaveScale) (n : ℕ) : ℝ :=
  oymaStepEtaPsi wp.θ wp.c₀ wp.η₀ wp.s n

theorem WaveScale.η_psi_def (wp : WaveScale) (n : ℕ) :
    wp.η_psi n = oymaStepEtaPsi wp.θ wp.c₀ wp.η₀ wp.s n := by rfl

/-- Per-step interior distortion budget on `ball 0 R_old`. -/
def WaveScale.ε_S (wp : WaveScale) : ℝ :=
  8 * wp.a_max ^ 2 / (1 - wp.R_old) + 16 * wp.a_max ^ 2 / (1 - wp.R_old) ^ 2

theorem WaveScale.ε_S_def (wp : WaveScale) :
    wp.ε_S = 8 * wp.a_max ^ 2 / (1 - wp.R_old) + 16 * wp.a_max ^ 2 / (1 - wp.R_old) ^ 2 := by rfl

/-- Total sweep drift budget over `1 .. M_max`. -/
def WaveScale.H_drift (wp : WaveScale) : ℝ :=
  ∑ n ∈ Finset.Icc 1 wp.M_max, wp.δ_drift_step n

theorem WaveScale.H_drift_def (wp : WaveScale) :
    wp.H_drift = ∑ n ∈ Finset.Icc 1 wp.M_max, wp.δ_drift_step n := by rfl

/-- Total sweep arc-length distortion budget over `1 .. M_max`. -/
def WaveScale.H_len (wp : WaveScale) : ℝ :=
  ∑ n ∈ Finset.Icc 1 wp.M_max, wp.δ_len n

theorem WaveScale.H_len_def (wp : WaveScale) :
    wp.H_len = ∑ n ∈ Finset.Icc 1 wp.M_max, wp.δ_len n := by rfl

/-- Total sweep curve-distortion budget over `1 .. M_max`. -/
def WaveScale.H_curve (wp : WaveScale) : ℝ :=
  ∑ n ∈ Finset.Icc 1 wp.M_max, wp.δ_curve n

theorem WaveScale.H_curve_def (wp : WaveScale) :
    wp.H_curve = ∑ n ∈ Finset.Icc 1 wp.M_max, wp.δ_curve n := by rfl

/-- Total sweep neighborhood contraction budget over `1 .. M_max`. -/
def WaveScale.H_psi (wp : WaveScale) : ℝ :=
  ∑ n ∈ Finset.Icc 1 wp.M_max, wp.η_psi n

theorem WaveScale.H_psi_def (wp : WaveScale) :
    wp.H_psi = ∑ n ∈ Finset.Icc 1 wp.M_max, wp.η_psi n := by rfl

/-- Basic positivity and upper bounds derived from `wp : WaveScale`. -/
theorem waveScale_basic_bounds (wp : WaveScale) :
    0 < wp.ε₁ ∧ wp.ε₁ < 1 / 16 ∧ 0 < wp.θ ∧ wp.θ ≤ π / 8 ∧ wp.θ < π / 4 ∧
      0 < wp.c₀ ∧ wp.c₀ < 1 / 2 ^ 28 ∧ 0 < wp.s ∧ (wp.M_max : ℝ) * wp.s = 32 ∧
      0 ≤ wp.ε_S ∧ (wp.M_max : ℝ) * wp.ε_S ≤ min wp.ε_wave (1 / 4) := by
  have hε₁_pos : 0 < wp.ε₁ := by rw [wp.hε₁]; linarith [wp.hε.1]
  have hε₁_lt : wp.ε₁ < 1 / 16 := by rw [wp.hε₁]; linarith [wp.hε.2]
  have hθ_pos : 0 < wp.θ := by rw [wp.hθ_def]; exact lt_min (by positivity) (by positivity)
  have hθ_le : wp.θ ≤ π / 8 := wp.hθ_def ▸ min_le_left _ _
  have hθ_4 : wp.θ < π / 4 := lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos])
  have hθ_half : wp.θ < 1 / 2 := hθ_le.trans_lt (by linarith [Real.pi_lt_four])
  have hc₀_pos : 0 < wp.c₀ := by rw [wp.hc₀_def]; positivity
  have hc₀_lt : wp.c₀ < 1 / 2 ^ 28 := by
    rw [wp.hc₀_def]; have hsq : wp.θ ^ 2 < 1 / 4 := by nlinarith
    nlinarith
  have hs_pos : 0 < wp.s := by rw [wp.hs_def]; positivity
  have hεS_nn : 0 ≤ wp.ε_S := by
    dsimp [WaveScale.ε_S, WaveScale.a_max]
    have hR : 0 < 1 - wp.R_old := sub_pos.mpr wp.hR_old.2
    positivity
  exact ⟨hε₁_pos, hε₁_lt, hθ_pos, hθ_le, hθ_4, hc₀_pos, hc₀_lt, hs_pos, wp.hMs, hεS_nn, wp.hH_S_bd⟩

/-- Nonnegativity of step budgets and global sum bounds for `wp : WaveScale`. -/
theorem waveScale_step_sum_bounds (wp : WaveScale) :
    (∀ n : ℕ, 0 ≤ wp.δ_drift_step n) ∧
    (∀ n : ℕ, 0 ≤ wp.δ_len n) ∧
    (∀ n : ℕ, 0 ≤ wp.δ_curve n) ∧
    (∀ n : ℕ, 0 ≤ wp.η_psi n) ∧
    3 * wp.H_drift ≤ wp.δ_drift ∧
    2 * wp.H_len ≤ wp.c₀ / 16 ∧
    wp.H_curve ≤ wp.ε₁ / 8 ∧
    wp.H_psi ≤ 1 / 4 := by
  obtain ⟨_, _, hθ_pos, _, _, hc₀_pos, _, hs_pos, _, _, _⟩ := waveScale_basic_bounds wp
  have hη_pos : 0 < wp.η₀ := wp.hη₀.1
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, wp.hH_drift_bd, wp.hH_len_bd,
    wp.hH_curve_bd, wp.hH_psi_bd⟩
  · rw [WaveScale.δ_drift_step, oymaStepDrift_def]; positivity
  · rw [WaveScale.δ_len, oymaStepLen_def]; positivity
  · rw [WaveScale.δ_curve, oymaStepCurve_def]; positivity
  · rw [WaveScale.η_psi, oymaStepEtaPsi_def]; positivity

/-- Constructs a `WaveScale` satisfying all sweep budgets for given sweep inputs. -/
theorem chooseWaveScale
    {η₀ ε_step lo₀ hi₀ δ_drift R_old ε_wave ρ₀ d_min : ℝ} (S_old : Set ℂ)
    (hη₀ : η₀ ∈ Ioo 0 (π / 8)) (hε : ε_step ∈ Ioo 0 1)
    (hlo_gt : η₀ + δ_drift ≤ lo₀) (hhi_lt : hi₀ + δ_drift ≤ 2 * π - η₀)
    (hδ_drift : 0 < δ_drift) (hR_old : R_old ∈ Ico 0 1) (hε_wave : ε_wave ∈ Ioo 0 (1 / 4))
    (hρ₀ : 0 < ρ₀) (hd_min : 0 < d_min) :
    ∃ wp : WaveScale,
      wp.η₀ = η₀ ∧ wp.ε_step = ε_step ∧ wp.lo₀ = lo₀ ∧ wp.hi₀ = hi₀ ∧
      wp.δ_drift = δ_drift ∧ wp.R_old = R_old ∧ wp.S_old = S_old ∧
      wp.ε_wave = ε_wave ∧ wp.ρ₀ = ρ₀ ∧ wp.d_min = d_min := by
  obtain ⟨K, hK4, hs_half, hs_eta, hs_rho, hs_R, hs_dmin, hMs, hD, hL, hC, hP, hS⟩ :=
    oymaWave_choose_scale hη₀ hε hδ_drift hR_old hε_wave hρ₀ hd_min
  exact ⟨⟨η₀, ε_step, ε_step / 16, min (π / 8) ((ε_step / 16) * π / 2),
    (ε_step / 16) * (min (π / 8) ((ε_step / 16) * π / 2)) ^ 2 / 2 ^ 22,
    (ε_step / 16) ^ 2 / 512, lo₀, hi₀, δ_drift, R_old, S_old, ε_wave, ρ₀, d_min,
    K, (1 / 2 : ℝ) ^ K, 2 ^ (K + 5), hη₀, hε, rfl, rfl, rfl, rfl, hlo_gt, hhi_lt,
    hδ_drift, hR_old, hε_wave, hρ₀, hd_min, hK4, rfl, rfl, hs_half, hs_eta, hs_rho, hs_R,
    hs_dmin, hMs, hD, hL, hC, hP, hS⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Section 2: Zipper cursor types, invariants, and list helpers -/

/-- Remaining uncut boundary subinterval during a subdivided sweep. -/
structure TailArc where
  /-- Lower endpoint of the remaining angular interval. -/
  lo : ℝ
  /-- Upper endpoint of the remaining angular interval. -/
  hi : ℝ
  /-- Initial subinterval width before lifting. -/
  initLen : ℝ
  /-- Radius of the holomorphic extension collar around the subinterval. -/
  rad : ℝ

/-- Processed cut-arc record together with its captured compact interior curve. -/
structure CutCurve where
  /-- Lower endpoint of the left surviving boundary interval. -/
  l_lo : ℝ
  /-- Upper endpoint of the left surviving boundary interval. -/
  l_hi : ℝ
  /-- Angular center of the cut mushroom base point. -/
  pt_ang : ℝ
  /-- Lower endpoint of the right surviving boundary interval. -/
  r_lo : ℝ
  /-- Upper endpoint of the right surviving boundary interval. -/
  r_hi : ℝ
  /-- Initial subinterval width before the mushroom cut. -/
  initLen : ℝ
  /-- Accumulated endpoint drift prior to and including the cut step. -/
  driftPast : ℝ
  /-- Target lower bound for the captured interior arc length at cut time. -/
  baseTarget : ℝ
  /-- Current lower bound for the captured interior arc length after lifts. -/
  curTarget : ℝ
  /-- Enclosing ball radius around `Circle.exp pt_ang` containing `C_set`. -/
  C_rad : ℝ
  /-- Captured compact interior arc subset mapped into `Circle`. -/
  C_set : Set ℂ

/-- Zipper cursor tracking processed cut curves and remaining tail arcs during one sweep. -/
structure SweepCursor where
  /-- Processed cut curves accumulated so far (in reverse angular order). -/
  processed : List CutCurve
  /-- Remaining uncut boundary intervals in increasing angular order. -/
  remaining : List TailArc
  /-- Cumulative conformal map from the current domain onto `ball 0 1`. -/
  Ψ : ℂ → ℂ
  /-- Open neighborhood of `closedBall 0 1` on which `Ψ` is univalent. -/
  N : Set ℂ
  /-- Lifted image of the previously accumulated interior curves. -/
  S_old : Set ℂ
  /-- Total initial angular span partitioned by the sweep. -/
  L_init : ℝ
  /-- Total initial number of subintervals in the partition. -/
  M_init : ℕ

/-- Invariant satisfied by a remaining tail arc after `k` steps and `i` preceding tail arcs. -/
structure TailInv (wp : WaveScale) (N : Set ℂ) (Ψ : ℂ → ℂ) (k i : ℕ)
    (I : TailArc) : Prop where
  lo_lt : I.lo < I.hi
  lo_bd : wp.lo₀ - ∑ n ∈ Finset.Icc (i + 1) (i + k), wp.δ_drift_step n ≤ I.lo
  hi_bd : I.hi ≤ wp.hi₀ + ∑ n ∈ Finset.Icc (i + 1) (i + k), wp.δ_drift_step n
  wid : wp.s / 2 < I.hi - I.lo
  init_pos : 0 < I.initLen
  init_le : I.initLen ≤ wp.s
  len_bd : I.hi - I.lo ≤
    Real.exp (∑ n ∈ Finset.Icc (i + 1) (i + k), wp.δ_len n) * I.initLen
  rad_pos : 0 < I.rad
  rad_le : I.rad ≤ (wp.θ / 16384) * wp.s
  rad_prod : (wp.θ / 16384) * wp.s ≤
    I.rad * Real.exp (∑ n ∈ Finset.Icc (i + 1) (i + k), wp.η_psi n)
  closed_sub : ∀ t ∈ Icc I.lo I.hi, closedBall (Circle.exp t : ℂ) I.rad ⊆ N
  circle_ok : ∀ t ∈ Icc I.lo I.hi, (Circle.exp t : ℂ) ∈ N ∧ ‖Ψ (Circle.exp t : ℂ)‖ = 1

/-- Invariant satisfied by a processed cut-curve record after `p` subsequent steps. -/
structure CutInv (wp : WaveScale) (N : Set ℂ) (Ψ : ℂ → ℂ) (p : ℕ)
    (C : CutCurve) : Prop where
  l_lt : C.l_lo < C.l_hi
  l_pt : C.l_hi < C.pt_ang
  pt_r : C.pt_ang < C.r_lo
  r_lt : C.r_lo < C.r_hi
  drift_nn : 0 ≤ C.driftPast
  drift_le : C.driftPast ≤ 2 * wp.H_drift
  l_bd : wp.lo₀ - (C.driftPast + ∑ n ∈ Finset.Icc 1 p, wp.δ_drift_step n) ≤ C.l_lo
  r_bd : C.r_hi ≤ wp.hi₀ + (C.driftPast + ∑ n ∈ Finset.Icc 1 p, wp.δ_drift_step n)
  l_wid : wp.s / 8 ≤ C.l_hi - C.l_lo
  r_wid : wp.s / 8 ≤ C.r_hi - C.r_lo
  init_pos : 0 < C.initLen
  init_le : C.initLen ≤ wp.s
  len_bd : (C.l_hi - C.l_lo) + (C.r_hi - C.r_lo) ≤
    (1 - (5 / 3) * wp.c₀) * Real.exp (wp.H_len + ∑ n ∈ Finset.Icc 1 p, wp.δ_len n) * C.initLen
  comp : IsCompact C.C_set
  ball_sub : C.C_set ⊆ ball (0 : ℂ) 1
  rad_pos : 0 < C.C_rad
  rad_bd : C.C_rad ≤ (4 * wp.c₀ * wp.s) * Real.exp (∑ n ∈ Finset.Icc 1 p, wp.δ_curve n)
  cb_sub : C.C_set ⊆ closedBall (Circle.exp C.pt_ang : ℂ) C.C_rad
  base_nn : 0 ≤ C.baseTarget
  cur_nn : 0 ≤ C.curTarget
  cur_ge : C.baseTarget * (1 - ∑ n ∈ Finset.Icc 1 p, wp.δ_curve n) ≤ C.curTarget
  meas_ge : ENNReal.ofReal C.curTarget ≤ μH[1] C.C_set
  l_circle : ∀ t ∈ Icc C.l_lo C.l_hi, (Circle.exp t : ℂ) ∈ N ∧ ‖Ψ (Circle.exp t : ℂ)‖ = 1
  r_circle : ∀ t ∈ Icc C.r_lo C.r_hi, (Circle.exp t : ℂ) ∈ N ∧ ‖Ψ (Circle.exp t : ℂ)‖ = 1
  psi_sub : Ψ '' C.C_set ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π)))

/-- Global zipper invariant maintained across all subintervals of a sweep. -/
structure SweepInvariant (wp : WaveScale) (sd : SweepCursor) : Prop where
  count_eq : sd.processed.length + sd.remaining.length = sd.M_init
  count_le : sd.M_init ≤ wp.M_max
  tail_bd : ∀ i (_hi : i < sd.remaining.length),
    TailInv wp sd.N sd.Ψ sd.processed.length i sd.remaining[i]
  proc_bd : ∀ p (_hp : p < sd.processed.length), CutInv wp sd.N sd.Ψ p sd.processed[p]
  rem_pair : sd.remaining.Pairwise (fun a b ↦ a.hi ≤ b.lo)
  proc_pair : sd.processed.Pairwise (fun a b ↦ b.r_hi ≤ a.l_lo)
  proc_lt_rem : ∀ C ∈ sd.processed, ∀ I ∈ sd.remaining, C.r_hi ≤ I.lo
  sum_init : (sd.processed.map CutCurve.initLen).sum + (sd.remaining.map TailArc.initLen).sum =
    sd.L_init
  sum_base_ge : (1 - 5 * wp.ε₁) * (π / 2) *
      (sd.L_init - ((sd.processed.map (fun C ↦ (C.l_hi - C.l_lo) + (C.r_hi - C.r_lo))).sum +
        (sd.remaining.map (fun I ↦ I.hi - I.lo)).sum)) ≤
      (sd.processed.map CutCurve.baseTarget).sum
  N_open : IsOpen sd.N
  ball_sub : ball (0 : ℂ) 1 ⊆ sd.N
  Ψ_diff : DifferentiableOn ℂ sd.Ψ sd.N
  Ψ_inj : InjOn sd.Ψ sd.N
  Ψ_ne1 : ∀ w ∈ sd.N, sd.Ψ w ≠ 1
  S_comp : IsCompact sd.S_old
  S_sub : sd.S_old ⊆ ball (0 : ℂ) wp.R_old
  Ψ_S_sub : sd.Ψ '' sd.S_old ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π)))
  S_meas_ge : ENNReal.ofReal (1 - (sd.processed.length : ℝ) * wp.ε_S) * μH[1] wp.S_old ≤
    μH[1] sd.S_old

theorem waveScale_a_max_le_tan (wp : WaveScale) :
    wp.a_max ≤ Real.tan (wp.θ / 2) / 2 ∧ wp.a_max ≤ 1 / 2 := by
  obtain ⟨_, hε₁_lt, hθ_pos, hθ_le, _, _, _, _, _, _, _⟩ := waveScale_basic_bounds wp
  have hθ_half : wp.θ < 1 / 2 := hθ_le.trans_lt (by linarith [Real.pi_lt_four])
  have ha_le_theta : wp.a_max ≤ wp.θ / 1024 := by
    dsimp [WaveScale.a_max]; rw [wp.hc₀_def]
    have hθsq : wp.θ ^ 2 ≤ wp.θ := by nlinarith only [hθ_pos, hθ_half]
    have hε1 : wp.ε₁ * wp.θ ^ 2 ≤ wp.θ := by nlinarith only [hε₁_lt, hθ_pos, hθsq]
    have hprod : wp.ε₁ * wp.θ ^ 2 * wp.s ≤ wp.θ * (1 / 2) :=
      mul_le_mul hε1 wp.hs_half (by positivity) hθ_pos.le
    linarith only [hprod, hθ_pos]
  have htan := tan_half_ge_quarter hθ_pos hθ_le
  exact ⟨ha_le_theta.trans (by linarith only [htan, hθ_pos]),
    by linarith only [ha_le_theta, hθ_half]⟩

theorem oymaSum_Icc_drift_le (wp : WaveScale) {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ wp.M_max) :
    ∑ n ∈ Finset.Icc a b, wp.δ_drift_step n ≤ wp.H_drift :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc ha hb)
    fun n _ _ ↦ (waveScale_step_sum_bounds wp).1 n

theorem oymaSum_Icc_len_le (wp : WaveScale) {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ wp.M_max) :
    ∑ n ∈ Finset.Icc a b, wp.δ_len n ≤ wp.H_len :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc ha hb)
    fun n _ _ ↦ (waveScale_step_sum_bounds wp).2.1 n

theorem oymaSum_Icc_curve_le (wp : WaveScale) {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ wp.M_max) :
    ∑ n ∈ Finset.Icc a b, wp.δ_curve n ≤ wp.H_curve :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc ha hb)
    fun n _ _ ↦ (waveScale_step_sum_bounds wp).2.2.1 n

theorem oymaSum_Icc_psi_le (wp : WaveScale) {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ wp.M_max) :
    ∑ n ∈ Finset.Icc a b, wp.η_psi n ≤ wp.H_psi :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc ha hb)
    fun n _ _ ↦ (waveScale_step_sum_bounds wp).2.2.2.1 n

theorem circle_mem_exp_Ioo_of_norm_one_ne_one {w : ℂ} (h1 : ‖w‖ = 1) (hne : w ≠ 1) :
    w ∈ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π))) := by
  let ξ : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr h1⟩
  have hξ : ξ ≠ 1 := fun hc ↦ hne (by simpa [ξ] using congrArg ((↑) : Circle → ℂ) hc)
  obtain ⟨hm, he⟩ := circleLift_properties.2.1 ξ hξ
  exact ⟨ξ, ⟨circleLift ξ, hm, he⟩, rfl⟩

theorem list_sum_map_sub_ge {α : Type*} (lo hi : α → ℝ) {w : ℝ} :
    ∀ {l : List α}, (∀ x ∈ l, w ≤ hi x - lo x) →
      (l.length : ℝ) * w ≤ (l.map fun x ↦ hi x - lo x).sum
  | [], _ => by simp
  | x :: t, hx => by
    have ih := list_sum_map_sub_ge lo hi (l := t) fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
    have hxw := hx x (by simp)
    simp only [List.length_cons, Nat.cast_succ, List.map_cons, List.sum_cons]
    linarith only [ih, hxw]

theorem list_sum_pair_diff_le {a b : ℝ} (hab : a ≤ b) :
    ∀ {l : List (ℝ × ℝ)}, l.Pairwise (fun p q ↦ p.2 ≤ q.1) →
      (∀ p ∈ l, a ≤ p.1 ∧ p.2 ≤ b) → (l.map fun p ↦ p.2 - p.1).sum ≤ b - a
  | [], _, _ => by simp; linarith only [hab]
  | x :: t, hpair, hbd => by
    have hx := hbd x (by simp)
    have hpair_t := (List.pairwise_cons.mp hpair).2
    have hxa := (List.pairwise_cons.mp hpair).1
    have ih := list_sum_pair_diff_le hx.2 hpair_t fun p hp ↦ ⟨hxa p hp, (hbd p (by simp [hp])).2⟩
    simp only [List.map_cons, List.sum_cons]
    linarith only [ih, hx.1]

theorem list_map_sum_le_of_getElem {α β : Type*} (f : α → ℝ) (g : β → ℝ) :
    ∀ (l₁ : List α) (l₂ : List β), (hlen : l₁.length = l₂.length) →
      (∀ (i : ℕ) (h₁ : i < l₁.length), f l₁[i] ≤ g (l₂[i]'(hlen ▸ h₁))) →
      (l₁.map f).sum ≤ (l₂.map g).sum
  | [], [], _, _ => by simp
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: r₁, b :: r₂, hlen, hle => by
      have h0 := hle 0 (by simp)
      have hr := list_map_sum_le_of_getElem f g r₁ r₂ (by simpa using hlen)
        fun i hi ↦ by simpa using hle (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add h0 hr

theorem isCompact_biUnion_list_Icc (l : List (ℝ × ℝ)) :
    IsCompact (⋃ p ∈ l, Icc p.1 p.2) := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    have heq : (⋃ q ∈ p :: rest, Icc q.1 q.2) = Icc p.1 p.2 ∪ ⋃ q ∈ rest, Icc q.1 q.2 := by
      ext x; simp
    rw [heq]; exact isCompact_Icc.union ih

/-- Lifts one remaining `TailArc` under `oymaLiftRotG t₀ wp.θ a`. -/
def liftTailArc (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (I : TailArc) : TailArc :=
  { lo := oymaLiftRotG t₀ wp.θ a I.lo
    hi := oymaLiftRotG t₀ wp.θ a I.hi
    initLen := I.initLen
    rad := I.rad * Real.exp (-wp.η_psi n) }

theorem liftTailArc_lo (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (I : TailArc) :
    (liftTailArc wp t₀ a n I).lo = oymaLiftRotG t₀ wp.θ a I.lo := by rfl

theorem liftTailArc_hi (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (I : TailArc) :
    (liftTailArc wp t₀ a n I).hi = oymaLiftRotG t₀ wp.θ a I.hi := by rfl

theorem liftTailArc_initLen (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (I : TailArc) :
    (liftTailArc wp t₀ a n I).initLen = I.initLen := by rfl

/-- Lifts a list of remaining tail arcs indexed starting from `start`. -/
def liftTailList (wp : WaveScale) (t₀ a : ℝ) (start : ℕ) : List TailArc → List TailArc
  | [] => []
  | I :: rest => liftTailArc wp t₀ a start I :: liftTailList wp t₀ a (start + 1) rest

theorem liftTailList_length (wp : WaveScale) (t₀ a : ℝ) (start : ℕ) (l : List TailArc) :
    (liftTailList wp t₀ a start l).length = l.length := by
  induction l generalizing start with
  | nil => simp [liftTailList]
  | cons _ _ ih => simp [liftTailList, ih]

theorem liftTailList_getElem (wp : WaveScale) (t₀ a : ℝ) :
    ∀ (start : ℕ) (l : List TailArc) (i : ℕ) (hi : i < l.length),
      (liftTailList wp t₀ a start l)[i]'(by rw [liftTailList_length]; exact hi) =
        liftTailArc wp t₀ a (start + i) l[i]
  | _, [], _, hi => absurd hi (by simp)
  | start, _ :: _, 0, _ => by simp [liftTailList]
  | start, _ :: rest, i + 1, hi => by
    have := liftTailList_getElem wp t₀ a (start + 1) rest i (Nat.succ_lt_succ_iff.mp hi)
    simpa [liftTailList, Nat.add_assoc, Nat.add_comm 1 i] using this

theorem liftTailList_mem_iff (wp : WaveScale) (t₀ a : ℝ) (start : ℕ) (l : List TailArc)
    (I' : TailArc) :
    I' ∈ liftTailList wp t₀ a start l ↔
      ∃ (i : ℕ) (hi : i < l.length), I' = liftTailArc wp t₀ a (start + i) l[i] := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < l.length := by rwa [liftTailList_length] at hi
    exact ⟨i, hi', liftTailList_getElem wp t₀ a start l i hi'⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [liftTailList_length]; exact hi,
      liftTailList_getElem wp t₀ a start l i hi⟩

/-- Lifts one processed `CutCurve` under `oymaRotG (Circle.exp t₀) wp.θ a`. -/
def liftCutCurve (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (C : CutCurve) : CutCurve :=
  let g := oymaRotG (Circle.exp t₀) wp.θ a
  let ε := wp.δ_curve n
  { l_lo := oymaLiftRotG t₀ wp.θ a C.l_lo
    l_hi := oymaLiftRotG t₀ wp.θ a C.l_hi
    pt_ang := oymaLiftRotG t₀ wp.θ a C.pt_ang
    r_lo := oymaLiftRotG t₀ wp.θ a C.r_lo
    r_hi := oymaLiftRotG t₀ wp.θ a C.r_hi
    initLen := C.initLen
    driftPast := C.driftPast
    baseTarget := C.baseTarget
    curTarget := C.curTarget * (1 - ε)
    C_rad := C.C_rad * Real.exp ε
    C_set := g '' C.C_set }

theorem liftCutCurve_l_lo (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (C : CutCurve) :
    (liftCutCurve wp t₀ a n C).l_lo = oymaLiftRotG t₀ wp.θ a C.l_lo := by rfl

theorem liftCutCurve_l_hi (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (C : CutCurve) :
    (liftCutCurve wp t₀ a n C).l_hi = oymaLiftRotG t₀ wp.θ a C.l_hi := by rfl

theorem liftCutCurve_pt_ang (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (C : CutCurve) :
    (liftCutCurve wp t₀ a n C).pt_ang = oymaLiftRotG t₀ wp.θ a C.pt_ang := by rfl

theorem liftCutCurve_r_lo (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (C : CutCurve) :
    (liftCutCurve wp t₀ a n C).r_lo = oymaLiftRotG t₀ wp.θ a C.r_lo := by rfl

theorem liftCutCurve_r_hi (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (C : CutCurve) :
    (liftCutCurve wp t₀ a n C).r_hi = oymaLiftRotG t₀ wp.θ a C.r_hi := by rfl

theorem liftCutCurve_initLen (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (C : CutCurve) :
    (liftCutCurve wp t₀ a n C).initLen = C.initLen := by rfl

theorem liftCutCurve_baseTarget (wp : WaveScale) (t₀ a : ℝ) (n : ℕ) (C : CutCurve) :
    (liftCutCurve wp t₀ a n C).baseTarget = C.baseTarget := by rfl

/-- Lifts a list of processed cut curves indexed starting from `start`. -/
def liftProcList (wp : WaveScale) (t₀ a : ℝ) (start : ℕ) : List CutCurve → List CutCurve
  | [] => []
  | C :: rest => liftCutCurve wp t₀ a start C :: liftProcList wp t₀ a (start + 1) rest

theorem liftProcList_length (wp : WaveScale) (t₀ a : ℝ) (start : ℕ) (l : List CutCurve) :
    (liftProcList wp t₀ a start l).length = l.length := by
  induction l generalizing start with
  | nil => simp [liftProcList]
  | cons _ _ ih => simp [liftProcList, ih]

theorem liftProcList_getElem (wp : WaveScale) (t₀ a : ℝ) :
    ∀ (start : ℕ) (l : List CutCurve) (p : ℕ) (hp : p < l.length),
      (liftProcList wp t₀ a start l)[p]'(by rw [liftProcList_length]; exact hp) =
        liftCutCurve wp t₀ a (start + p) l[p]
  | _, [], _, hp => absurd hp (by simp)
  | start, _ :: _, 0, _ => by simp [liftProcList]
  | start, _ :: rest, p + 1, hp => by
    have := liftProcList_getElem wp t₀ a (start + 1) rest p (Nat.succ_lt_succ_iff.mp hp)
    simpa [liftProcList, Nat.add_assoc, Nat.add_comm 1 p] using this

theorem liftProcList_mem_iff (wp : WaveScale) (t₀ a : ℝ) (start : ℕ) (l : List CutCurve)
    (C' : CutCurve) :
    C' ∈ liftProcList wp t₀ a start l ↔
      ∃ (p : ℕ) (hp : p < l.length), C' = liftCutCurve wp t₀ a (start + p) l[p] := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p < l.length := by rwa [liftProcList_length] at hp
    exact ⟨p, hp', liftProcList_getElem wp t₀ a start l p hp'⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, by rw [liftProcList_length]; exact hp,
      liftProcList_getElem wp t₀ a start l p hp⟩

/-! ### Section 3: Monotonicity, single-item lifting, and curve disjointness -/

theorem oymaLiftRotG_le_of_separated (wp : WaveScale) {t₀ a u v x y : ℝ}
    (ha_pos : 0 < a) (ha_le : a ≤ wp.a_max) (ht₀_mem : t₀ ∈ Icc wp.η₀ (2 * π - wp.η₀))
    (huv : u < v) (hu_eta : wp.η₀ ≤ u) (hv_eta : v ≤ 2 * π - wp.η₀)
    (hsep : ∀ t ∈ Icc u v, wp.s / 8 ≤ |t - t₀|) (hwid : wp.s / 8 ≤ v - u)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hxy : x ≤ y) :
    oymaLiftRotG t₀ wp.θ a x ≤ oymaLiftRotG t₀ wp.θ a y := by
  obtain ⟨hε₁_pos, hε₁_lt, _, _, _, _, _, hs_pos, _, _, _⟩ := waveScale_basic_bounds wp
  have hmono := (oymaLiftRotG_interval_separated wp.hη₀ ⟨hε₁_pos, hε₁_lt⟩ wp.hθ_def wp.hc₀_def
    hs_pos wp.hs_half wp.hs_eta ha_pos ha_le ht₀_mem huv ⟨hu_eta, hv_eta⟩ (le_refl 1)
    (fun t ht ↦ by simpa using hsep t ht) hwid).2.2.2.2.2.2
  exact hmono.monotoneOn hx hy hxy

theorem tailInv_lo_hi_eta (wp : WaveScale) {N : Set ℂ} {Ψ : ℂ → ℂ} {k i : ℕ}
    {I : TailArc} (hT : TailInv wp N Ψ k i I) (hik : i + k ≤ wp.M_max) :
    wp.η₀ ≤ I.lo ∧ I.hi ≤ 2 * π - wp.η₀ := by
  have hS := oymaSum_Icc_drift_le wp (a := i + 1) (b := i + k) (by omega) hik
  have hH_nn : 0 ≤ wp.H_drift :=
    Finset.sum_nonneg fun n _ ↦ (waveScale_step_sum_bounds wp).1 n
  have h3H := (waveScale_step_sum_bounds wp).2.2.2.2.1
  exact ⟨by linarith only [wp.hlo_gt, hT.lo_bd, hS, hH_nn, h3H],
    by linarith only [wp.hhi_lt, hT.hi_bd, hS, hH_nn, h3H]⟩

theorem cutInv_lo_hi_eta (wp : WaveScale) {N : Set ℂ} {Ψ : ℂ → ℂ} {p : ℕ}
    {C : CutCurve} (hC : CutInv wp N Ψ p C) (hp : p ≤ wp.M_max) :
    wp.η₀ ≤ C.l_lo ∧ C.r_hi ≤ 2 * π - wp.η₀ := by
  have hS := oymaSum_Icc_drift_le wp (a := 1) (b := p) (by omega) hp
  have hH_nn : 0 ≤ wp.H_drift :=
    Finset.sum_nonneg fun n _ ↦ (waveScale_step_sum_bounds wp).1 n
  have h3H := (waveScale_step_sum_bounds wp).2.2.2.2.1
  exact ⟨by linarith only [wp.hlo_gt, hC.l_bd, hC.drift_le, hS, hH_nn, h3H],
    by linarith only [wp.hhi_lt, hC.r_bd, hC.drift_le, hS, hH_nn, h3H]⟩

theorem oymaStepDrift_one_ge_32pi (wp : WaveScale) {a : ℝ} (ha_nn : 0 ≤ a)
    (ha_le : a ≤ wp.a_max) :
    32 * π * a ^ 2 / wp.s ≤ wp.δ_drift_step 1 := by
  obtain ⟨_, _, _, _, _, _, _, hs_pos, _, _, _⟩ := waveScale_basic_bounds wp
  have hη_pos : 0 < wp.η₀ := wp.hη₀.1
  rw [WaveScale.δ_drift_step, oymaStepDrift_def]
  have h1 : 32 * π * a ^ 2 / wp.s ≤ 32 * π * wp.a_max ^ 2 / wp.s := by gcongr
  have h2 : 32 * π * wp.a_max ^ 2 / wp.s = 4 * π * wp.a_max ^ 2 * (8 / wp.s) := by
    field_simp [hs_pos.ne']; ring
  have h3 : 8 / wp.s ≤ 16 / (((1 : ℕ) : ℝ) * wp.s) + 1 / wp.η₀ := by
    push_cast; rw [one_mul]
    have h4 : 8 / wp.s ≤ 16 / wp.s := div_le_div_of_nonneg_right (by norm_num) hs_pos.le
    linarith only [h4, show (0 : ℝ) ≤ 1 / wp.η₀ by positivity]
  have h4 : 4 * π * wp.a_max ^ 2 * (8 / wp.s) ≤
      4 * π * (2 * wp.c₀ * wp.s) ^ 2 * (16 / (((1 : ℕ) : ℝ) * wp.s) + 1 / wp.η₀) := by
    dsimp [WaveScale.a_max]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith only [h1, h2, h4]

/-- Propagates `TailInv` and arc-length non-contraction for one remaining tail arc. -/
theorem sweep_tail_lift_one (wp : WaveScale) (sd : SweepCursor)
    (hinv : SweepInvariant wp sd) {I : TailArc} {rest : List TailArc}
    (hrem : sd.remaining = I :: rest) {a : ℝ} {Ω₁ N' : Set ℂ}
    (ha_pos : 0 < a) (ha_ub : a ≤ wp.a_max)
    (hN' : N' = Ω₁ ∩ oymaRotPsi (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a ⁻¹' sd.N)
    (hΩ_sub : ∀ {d : ℝ} {ξ : Circle}, 0 < d → d ≤ 2 → a ≤ (wp.θ / 1024) * d →
      d ≤ ‖(Circle.exp ((I.lo + I.hi) / 2) : ℂ) - (ξ : ℂ)‖ →
      closedBall (ξ : ℂ) ((wp.θ / 1024) * d) ⊆ Ω₁ ∧
      ∀ w ∈ closedBall (ξ : ℂ) ((wp.θ / 1024) * d),
        ‖oymaRotPsi (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a w - w‖ ≤ 64 * a ^ 2 / d ∧
          ‖deriv (oymaRotPsi (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a) w - 1‖ ≤
            64 * a ^ 2 / ((wp.θ / 1024) * d ^ 2))
    (hpsi_diff : DifferentiableOn ℂ (oymaRotPsi (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a) Ω₁)
    (hΩ₁_open : IsOpen Ω₁)
    (hpsi_left : LeftInvOn (oymaRotPsi (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a)
      (oymaRotG (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a)
      (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc (Circle.exp ((I.lo + I.hi) / 2)) a)))
    (i : ℕ) (hi : i < rest.length) :
    let t₀ := (I.lo + I.hi) / 2
    TailInv wp N' (sd.Ψ ∘ oymaRotPsi (Circle.exp t₀) wp.θ a)
      (sd.processed.length + 1) i (liftTailArc wp t₀ a (1 + i) rest[i]) ∧
      rest[i].hi - rest[i].lo ≤
        (liftTailArc wp t₀ a (1 + i) rest[i]).hi - (liftTailArc wp t₀ a (1 + i) rest[i]).lo := by
  intro t₀
  obtain ⟨hε₁_pos, hε₁_lt, _, _, _, _, _, hs_pos, _, _, _⟩ := waveScale_basic_bounds wp
  obtain ⟨_, _, _, _, h3H_drift, _, _, _⟩ := waveScale_step_sum_bounds wp
  have hrem_len : sd.remaining.length = rest.length + 1 := by rw [hrem]; rfl
  have hp_lt_M : sd.processed.length < wp.M_max := by
    have := hinv.count_eq; have := hinv.count_le; omega
  have hI_tail : TailInv wp sd.N sd.Ψ sd.processed.length 0 I := by
    have h0 := hinv.tail_bd 0 (by rw [hrem]; simp); simpa [hrem] using h0
  have hI_eta := tailInv_lo_hi_eta wp hI_tail (by omega)
  have ht₀_mem : t₀ ∈ Icc wp.η₀ (2 * π - wp.η₀) :=
    ⟨by dsimp [t₀]; linarith only [hI_eta.1, hI_tail.lo_lt],
     by dsimp [t₀]; linarith only [hI_eta.2, hI_tail.lo_lt]⟩
  have hJ : TailInv wp sd.N sd.Ψ sd.processed.length (i + 1) rest[i] := by
    have h := hinv.tail_bd (i + 1) (by rw [hrem_len]; omega); simpa [hrem] using h
  have hik : i + 1 + sd.processed.length ≤ wp.M_max := by
    have := hinv.count_eq; have := hinv.count_le; rw [hrem_len] at *; omega
  have hS_drift := oymaSum_Icc_drift_le wp (a := i + 2) (b := i + 1 + sd.processed.length)
    (by omega) hik
  have hδ1 : wp.δ_drift_step (i + 1) ≤ wp.H_drift := by
    simpa using oymaSum_Icc_drift_le wp (a := i + 1) (b := i + 1) (by omega) (by omega)
  have hI_rem_bd : ∀ J ∈ I :: rest, wp.s / 2 < J.hi - J.lo := fun J hJ' ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hJ'
    rw [← hrem] at hj; simpa [hrem] using (hinv.tail_bd j hj).wid
  have hsep : ∀ t ∈ Icc rest[i].lo rest[i].hi,
      (((i + 1 : ℕ) : ℝ) * (wp.s / 4) ≤ t - t₀) ∧
        (((i + 1 : ℕ) : ℝ) * (wp.s / 8) ≤ |t - t₀|) := fun t ht ↦ by
    have hpair_rem : (I :: rest).Pairwise (fun x y ↦ x.hi ≤ y.lo) := hrem ▸ hinv.rem_pair
    have hsep0 := list_pairwise_sep_left TailArc.lo TailArc.hi hpair_rem
      (fun x hx ↦ (hI_rem_bd x hx).le) (i + 1) (by omega) (Nat.succ_lt_succ hi) I rfl
    have hget : (I :: rest)[i + 1]'(Nat.succ_lt_succ hi) = rest[i] := List.getElem_cons_succ ..
    rw [hget] at hsep0
    have hI_half : wp.s / 4 < I.hi - t₀ := by dsimp [t₀]; linarith only [hI_tail.wid]
    have hcast : ((i + 1 : ℕ) : ℝ) = ((i + 1 - 1 : ℕ) : ℝ) + 1 := by
      have : i + 1 - 1 = i := by omega
      rw [this]; push_cast; ring
    have hmul_le : ((i + 1 - 1 : ℕ) : ℝ) * (wp.s / 4) ≤ ((i + 1 - 1 : ℕ) : ℝ) * (wp.s / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs_pos]) (by positivity)
    have hdiff1 : (((i + 1 : ℕ) : ℝ) * (wp.s / 4)) ≤ t - t₀ := by
      rw [hcast]; linarith only [hsep0, ht.1, hI_half, hmul_le]
    exact ⟨hdiff1, (mul_le_mul_of_nonneg_left (by linarith only [hs_pos])
      (by positivity)).trans (hdiff1.trans (le_abs_self _))⟩
  have hlo_gt3 : wp.η₀ + 3 * wp.H_drift ≤ wp.lo₀ := wp.hlo_gt.trans' (by linarith only [h3H_drift])
  have hhi_lt3 : wp.hi₀ + 3 * wp.H_drift ≤ 2 * π - wp.η₀ :=
    (by linarith only [h3H_drift] : wp.hi₀ + 3 * wp.H_drift ≤ wp.hi₀ + wp.δ_drift).trans wp.hhi_lt
  have hJ_lo := hJ.lo_bd
  have hJ_hi := hJ.hi_bd
  have hJ_len := hJ.len_bd
  have hJ_rad := hJ.rad_prod
  have hIcc_eq : Finset.Icc (i + 1 + 1) (i + 1 + sd.processed.length) =
      Finset.Icc (i + 2) (i + 1 + sd.processed.length) := by rfl
  rw [hIcc_eq] at hJ_lo hJ_hi hJ_len hJ_rad
  simp only [WaveScale.δ_drift_step_def, WaveScale.δ_len_def, WaveScale.η_psi_def]
    at hS_drift hδ1 hJ_lo hJ_hi hJ_len hJ_rad
  have hstep := oymaTailArc_lift_step wp.hη₀ ⟨hε₁_pos, hε₁_lt⟩ wp.hθ_def wp.hc₀_def
    hs_pos wp.hs_half wp.hs_eta hlo_gt3 hhi_lt3 hS_drift hδ1 ha_pos ha_ub ht₀_mem hsep
    hJ.lo_lt hJ_lo hJ_hi hJ.wid hJ_len hJ.rad_pos hJ.rad_le hJ_rad
    hJ.closed_sub hJ.circle_ok hN' hΩ_sub hpsi_diff hΩ₁_open hpsi_left
  refine ⟨?_, hstep.1⟩
  dsimp [liftTailArc]; rw [show 1 + i = i + 1 by omega]
  exact ⟨hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hJ.init_pos, hJ.init_le,
    hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.1,
    hstep.2.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2⟩

/-- Propagates `CutInv` and arc-length non-contraction for one already-processed cut curve. -/
theorem sweep_cut_lift_one (wp : WaveScale) (sd : SweepCursor)
    (hinv : SweepInvariant wp sd) {I : TailArc} {rest : List TailArc}
    (hrem : sd.remaining = I :: rest) {a : ℝ} {Ω₁ N' : Set ℂ}
    (ha_pos : 0 < a) (ha_ub : a ≤ wp.a_max)
    (hN' : N' = Ω₁ ∩ oymaRotPsi (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a ⁻¹' sd.N)
    (hpsi_left : LeftInvOn (oymaRotPsi (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a)
      (oymaRotG (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a)
      (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc (Circle.exp ((I.lo + I.hi) / 2)) a)))
    (himg_arc : oymaRotG (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a ''
        (((↑) : Circle → ℂ) '' oymaRotArc (Circle.exp ((I.lo + I.hi) / 2)) a) =
      (((↑) : Circle → ℂ) '' oymaRotNewArc (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a))
    (hsub_arc : ball (0 : ℂ) 1 ∪
      (((↑) : Circle → ℂ) '' oymaRotNewArc (Circle.exp ((I.lo + I.hi) / 2)) wp.θ a) ⊆ Ω₁)
    (p : ℕ) (hp : p < sd.processed.length) :
    let t₀ := (I.lo + I.hi) / 2
    let C := sd.processed[p]
    let C' := liftCutCurve wp t₀ a (1 + p) C
    CutInv wp N' (sd.Ψ ∘ oymaRotPsi (Circle.exp t₀) wp.θ a) (p + 1) C' ∧
      C.l_hi - C.l_lo ≤ C'.l_hi - C'.l_lo ∧ C.r_hi - C.r_lo ≤ C'.r_hi - C'.r_lo := by
  intro t₀ C C'
  obtain ⟨hε₁_pos, hε₁_lt, _, _, _, _, _, hs_pos, _, _, _⟩ := waveScale_basic_bounds wp
  obtain ⟨_, _, hδ_curve_nn, _, h3H_drift, _, hH_curve_le, _⟩ := waveScale_step_sum_bounds wp
  have hrem_len : sd.remaining.length = rest.length + 1 := by rw [hrem]; rfl
  have hp_lt_M : sd.processed.length < wp.M_max := by
    have := hinv.count_eq; have := hinv.count_le; omega
  have hI_tail : TailInv wp sd.N sd.Ψ sd.processed.length 0 I := by
    have h0 := hinv.tail_bd 0 (by rw [hrem]; simp); simpa [hrem] using h0
  have hI_eta := tailInv_lo_hi_eta wp hI_tail (by omega)
  have ht₀_mem : t₀ ∈ Icc wp.η₀ (2 * π - wp.η₀) :=
    ⟨by dsimp [t₀]; linarith only [hI_eta.1, hI_tail.lo_lt],
     by dsimp [t₀]; linarith only [hI_eta.2, hI_tail.lo_lt]⟩
  have hC := hinv.proc_bd p hp
  have hp_M : p + 1 ≤ wp.M_max := by omega
  have hS_drift := oymaSum_Icc_drift_le wp (a := 1) (b := p) (by omega) (by omega)
  have hS_curve := oymaSum_Icc_curve_le wp (a := 1) (b := p) (by omega) (by omega)
  have hδ_curve : wp.δ_curve (p + 1) ≤ wp.H_curve := by
    simpa using oymaSum_Icc_curve_le wp (a := p + 1) (b := p + 1) (by omega) hp_M
  have hS_curve_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 p, wp.δ_curve n :=
    Finset.sum_nonneg fun n _ ↦ hδ_curve_nn n
  have hH_curve_nn : 0 ≤ wp.H_curve := Finset.sum_nonneg fun n _ ↦ hδ_curve_nn n
  have hsep_C : ∀ t ∈ Icc C.l_lo C.r_hi, ((p + 1 : ℕ) : ℝ) * (wp.s / 8) ≤ |t - t₀| := by
    intro t ht
    have hsep0 := list_pairwise_sep_right (w := wp.s / 4) CutCurve.l_lo CutCurve.r_hi
      hinv.proc_pair
      (fun D hD ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hD
        have hCq := hinv.proc_bd q hq
        linarith only [hCq.l_wid, hCq.l_pt, hCq.pt_r, hCq.r_wid])
      p hp I.lo (fun D hD ↦ hinv.proc_lt_rem D hD I (by rw [hrem]; simp))
    have hI_half : wp.s / 4 < t₀ - I.lo := by dsimp [t₀]; linarith only [hI_tail.wid]
    have hmul : (p : ℝ) * (wp.s / 8) ≤ (p : ℝ) * (wp.s / 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs_pos]) (by positivity)
    have hdiff : ((p + 1 : ℕ) : ℝ) * (wp.s / 8) ≤ t₀ - t := by
      push_cast; linarith only [hsep0, ht.2, hI_half, hmul, hs_pos]
    exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hlo_gt3 : wp.η₀ + 3 * wp.H_drift ≤ wp.lo₀ := wp.hlo_gt.trans' (by linarith only [h3H_drift])
  have hhi_lt3 : wp.hi₀ + 3 * wp.H_drift ≤ 2 * π - wp.η₀ :=
    (by linarith only [h3H_drift] : wp.hi₀ + 3 * wp.H_drift ≤ wp.hi₀ + wp.δ_drift).trans wp.hhi_lt
  have hC_l_bd := hC.l_bd
  have hC_r_bd := hC.r_bd
  have hC_len_bd := hC.len_bd
  have hC_rad_bd := hC.rad_bd
  have hC_cur_ge := hC.cur_ge
  simp only [WaveScale.δ_drift_step_def, WaveScale.δ_len_def, WaveScale.δ_curve_def]
    at hS_drift hS_curve hδ_curve hS_curve_nn hC_l_bd hC_r_bd hC_len_bd hC_rad_bd hC_cur_ge
  have hstep := oymaCutCurve_lift_step wp.hη₀ ⟨hε₁_pos, hε₁_lt⟩ wp.hθ_def wp.hc₀_def
    hs_pos wp.hs_half wp.hs_eta hlo_gt3 hhi_lt3 hH_curve_le hS_drift hS_curve hδ_curve
    hS_curve_nn hH_curve_nn ha_pos ha_ub ht₀_mem hsep_C hC.l_lt hC.l_pt hC.pt_r hC.r_lt
    hC.drift_le hC_l_bd hC_r_bd hC.l_wid hC.r_wid hC_len_bd hC.comp hC.ball_sub hC.rad_pos
    hC_rad_bd hC.cb_sub hC.base_nn hC.cur_nn hC_cur_ge hC.meas_ge hC.l_circle hC.r_circle
    hC.psi_sub hN' hpsi_left himg_arc hsub_arc
  refine ⟨?_, hstep.1, hstep.2.1⟩
  dsimp [C', liftCutCurve]; rw [show 1 + p = p + 1 by omega]
  exact ⟨hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1, hC.drift_nn, hC.drift_le,
    hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.1, hC.l_wid.trans hstep.1, hC.r_wid.trans hstep.2.1,
    hC.init_pos, hC.init_le, hstep.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.1,
    hstep.2.2.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2.2.1,
    hstep.2.2.2.2.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.base_nn,
    hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Pairwise disjointness of distinct processed interior curve sets `l[p].C_set`. -/
theorem cutInv_set_disjoint_of_lt (wp : WaveScale) {N : Set ℂ} {Ψ : ℂ → ℂ}
    {l : List CutCurve} (hp_le : l.length ≤ wp.M_max)
    (hproc : ∀ p (_hp : p < l.length), CutInv wp N Ψ p l[p])
    (hpair : l.Pairwise (fun a b ↦ b.r_hi ≤ a.l_lo))
    {p q : ℕ} (hp : p < l.length) (hq : q < l.length) (hpq : p < q) :
    Disjoint l[p].C_set l[q].C_set := by
  obtain ⟨_, _, _, _, _, hc₀_pos, hc₀_lt, hs_pos, _, _, _⟩ := waveScale_basic_bounds wp
  obtain ⟨_, _, hδ_curve_nn, _, _, _, hH_curve_le, _⟩ := waveScale_step_sum_bounds wp
  have hCp := hproc p hp; have hCq := hproc q hq
  have hηp := cutInv_lo_hi_eta wp hCp (hp.le.trans hp_le)
  have hηq := cutInv_lo_hi_eta wp hCq (hq.le.trans hp_le)
  have hqp_le : l[q].r_hi ≤ l[p].l_lo := (List.pairwise_iff_getElem.mp hpair) p q hp hq hpq
  have hsep_pt : wp.s / 4 ≤ |l[p].pt_ang - l[q].pt_ang| :=
    (by linarith only [hCp.l_wid, hCp.l_pt, hCq.r_wid, hCq.pt_r, hqp_le] :
      wp.s / 4 ≤ l[p].pt_ang - l[q].pt_ang).trans (le_abs_self _)
  have hp_pt : l[p].pt_ang ∈ Icc wp.η₀ (2 * π - wp.η₀) :=
    ⟨hηp.1.trans (hCp.l_lt.trans hCp.l_pt).le, (hCp.pt_r.trans hCp.r_lt).le.trans hηp.2⟩
  have hq_pt : l[q].pt_ang ∈ Icc wp.η₀ (2 * π - wp.η₀) :=
    ⟨hηq.1.trans (hCq.l_lt.trans hCq.l_pt).le, (hCq.pt_r.trans hCq.r_lt).le.trans hηq.2⟩
  have hdist_pt : wp.s / 8 ≤
      dist (Circle.exp l[p].pt_ang : ℂ) (Circle.exp l[q].pt_ang : ℂ) := by
    rw [Complex.dist_eq]
    obtain ⟨hle, hgt⟩ := circleExp_dist_ge_of_mem_Icc wp.hη₀.1.le hp_pt hq_pt
    rcases le_or_gt |l[p].pt_ang - l[q].pt_ang| π with hpi | hpi
    · have h1 : (2 / π) * (wp.s / 4) ≤ (2 / π) * |l[p].pt_ang - l[q].pt_ang| :=
        mul_le_mul_of_nonneg_left hsep_pt (by positivity)
      have h2 : (1 / 2 : ℝ) ≤ 2 / π := by
        rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith only [Real.pi_lt_four]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ wp.s / 4)
      exact (by linarith only [h3] : wp.s / 8 ≤ (2 / π) * (wp.s / 4)).trans (h1.trans (hle hpi))
    · have h1 : wp.η₀ ≤ (4 / π) * wp.η₀ := by
        have : 1 ≤ 4 / π := by rw [one_le_div Real.pi_pos]; linarith only [Real.pi_lt_four]
        exact le_mul_of_one_le_left wp.hη₀.1.le this
      exact (by linarith only [wp.hs_eta, hs_pos] : wp.s / 8 ≤ wp.η₀).trans (h1.trans (hgt hpi))
  have hH_curve_nn : 0 ≤ wp.H_curve := Finset.sum_nonneg fun n _ ↦ hδ_curve_nn n
  have hrad_bd : ∀ k (hk : k < l.length), l[k].C_rad ≤ 8 * wp.c₀ * wp.s := fun k hk ↦ by
    have hCk := hproc k hk
    have hSk := oymaSum_Icc_curve_le wp (a := 1) (b := k) (by omega) (hk.le.trans hp_le)
    have hH_le : wp.H_curve ≤ 1 / 2 :=
      hH_curve_le.trans (by linarith only [(waveScale_basic_bounds wp).2.1])
    have hexp2 : Real.exp wp.H_curve ≤ 2 :=
      (exp_le_one_add_two_mul hH_curve_nn hH_le).trans (by linarith only [hH_le])
    calc l[k].C_rad
        ≤ (4 * wp.c₀ * wp.s) * Real.exp (∑ n ∈ Finset.Icc 1 k, wp.δ_curve n) := hCk.rad_bd
      _ ≤ (4 * wp.c₀ * wp.s) * Real.exp wp.H_curve :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hSk) (by positivity)
      _ ≤ (4 * wp.c₀ * wp.s) * 2 := mul_le_mul_of_nonneg_left hexp2 (by positivity)
      _ = 8 * wp.c₀ * wp.s := by ring
  have hrad_sum : l[p].C_rad + l[q].C_rad <
      dist (Circle.exp l[p].pt_ang : ℂ) (Circle.exp l[q].pt_ang : ℂ) := by
    have hc16 : 16 * wp.c₀ * wp.s < wp.s / 8 := by nlinarith only [hc₀_pos, hc₀_lt, hs_pos]
    linarith only [hrad_bd p hp, hrad_bd q hq, hc16, hdist_pt]
  exact (Metric.closedBall_disjoint_closedBall hrad_sum).mono hCp.cb_sub hCq.cb_sub

/-- Disjointness of a processed curve set `C.C_set` from `S_old ⊆ ball 0 wp.R_old`. -/
theorem cutInv_set_disjoint_S_old (wp : WaveScale) {N : Set ℂ} {Ψ : ℂ → ℂ}
    {S_old : Set ℂ} (hS_sub : S_old ⊆ ball (0 : ℂ) wp.R_old)
    {p : ℕ} (hp_le : p ≤ wp.M_max) {C : CutCurve} (hC : CutInv wp N Ψ p C) :
    Disjoint S_old C.C_set := by
  obtain ⟨_, hε₁_lt, _, _, _, _, _, _, _, _, _⟩ := waveScale_basic_bounds wp
  obtain ⟨_, _, hδ_curve_nn, _, _, _, hH_curve_le, _⟩ := waveScale_step_sum_bounds wp
  have hSk := oymaSum_Icc_curve_le wp (a := 1) (b := p) (by omega) hp_le
  have hH_le : wp.H_curve ≤ 1 / 2 := hH_curve_le.trans (by linarith only [hε₁_lt])
  have hH_curve_nn : 0 ≤ wp.H_curve := Finset.sum_nonneg fun n _ ↦ hδ_curve_nn n
  have hexp2 : Real.exp wp.H_curve ≤ 2 :=
    (exp_le_one_add_two_mul hH_curve_nn hH_le).trans (by linarith only [hH_le])
  have hrad8 : C.C_rad ≤ 8 * wp.c₀ * wp.s := calc
    C.C_rad ≤ (4 * wp.c₀ * wp.s) * Real.exp (∑ n ∈ Finset.Icc 1 p, wp.δ_curve n) := hC.rad_bd
    _ ≤ (4 * wp.c₀ * wp.s) * Real.exp wp.H_curve :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hSk) (by positivity)
    _ ≤ (4 * wp.c₀ * wp.s) * 2 := mul_le_mul_of_nonneg_left hexp2 (by positivity)
    _ = 8 * wp.c₀ * wp.s := by ring
  refine Set.disjoint_left.mpr fun w hwS hwC ↦ ?_
  have hwR : ‖w‖ < wp.R_old := mem_ball_zero_iff.mp (hS_sub hwS)
  have hw_cb : ‖w - (Circle.exp C.pt_ang : ℂ)‖ ≤ C.C_rad := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hC.cb_sub hwC
  have htri := norm_sub_norm_le (Circle.exp C.pt_ang : ℂ) w
  rw [norm_sub_rev, Circle.norm_coe] at htri
  linarith only [htri, hw_cb, hrad8, hwR, wp.hs_R, wp.hR_old.2]

theorem cutList_flatMap_pairwise :
    ∀ l : List CutCurve, l.Pairwise (fun a b ↦ a.r_hi ≤ b.l_lo) →
      (∀ C ∈ l, C.l_lo < C.l_hi ∧ C.l_hi < C.r_lo ∧ C.r_lo < C.r_hi) →
      (l.flatMap fun C ↦ [(C.l_lo, C.l_hi), (C.r_lo, C.r_hi)]).Pairwise (fun p q ↦ p.2 ≤ q.1)
  | [], _, _ => by simp
  | C :: rest, hpair, hC => by
      have hC_self := hC C (by simp)
      have hrest_pair := (List.pairwise_cons.mp hpair).2
      have hC_rest := (List.pairwise_cons.mp hpair).1
      have ih := cutList_flatMap_pairwise rest hrest_pair fun D hD ↦ hC D (by simp [hD])
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨by simp [List.pairwise_cons, hC_self.2.1.le], ih, fun p hp q hq ↦ ?_⟩
      rcases (by simpa using hp : p = (C.l_lo, C.l_hi) ∨ p = (C.r_lo, C.r_hi)) with rfl | rfl <;>
        rcases List.mem_flatMap.mp hq with ⟨D, hD, hqD⟩ <;>
        have hCD := hC_rest D hD <;> have hD_self := hC D (by simp [hD]) <;>
        rcases (by simpa using hqD : q = (D.l_lo, D.l_hi) ∨ q = (D.r_lo, D.r_hi)) with rfl | rfl
      · linarith only [hC_self.2.1, hC_self.2.2, hCD]
      · linarith only [hC_self.2.1, hC_self.2.2, hCD, hD_self.1, hD_self.2.1]
      · exact hCD
      · linarith only [hCD, hD_self.1, hD_self.2.1]

theorem cutList_flatMap_sum_sub (l : List CutCurve) :
    ((l.reverse.flatMap fun C ↦ [(C.l_lo, C.l_hi), (C.r_lo, C.r_hi)]).map
      fun p ↦ p.2 - p.1).sum =
      (l.map fun C ↦ (C.l_hi - C.l_lo) + (C.r_hi - C.r_lo)).sum := by
  have hsum : ∀ m : List CutCurve,
      ((m.flatMap fun C ↦ [(C.l_lo, C.l_hi), (C.r_lo, C.r_hi)]).map
        fun p ↦ p.2 - p.1).sum =
        (m.map fun C ↦ (C.l_hi - C.l_lo) + (C.r_hi - C.r_lo)).sum := by
    intro m; induction m with
    | nil => simp
    | cons C r ih => simp [List.flatMap_cons, ih, add_assoc]
  rw [hsum l.reverse, List.map_reverse, List.sum_reverse]

theorem fin_sum_getElem_map {α : Type*} (f : α → ℝ) :
    ∀ l : List α, (∑ i : Fin l.length, f l[i]) = (l.map f).sum
  | [] => by simp
  | a :: rest => by
      simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
      congr 1; exact fin_sum_getElem_map f rest

theorem list_map_cutCurve_const_mul_initLen (c : ℝ) :
    ∀ l : List CutCurve, (l.map fun C ↦ c * C.initLen).sum = c * (l.map CutCurve.initLen).sum
  | [] => by simp
  | C :: r => by
      simp only [List.map_cons, List.sum_cons, mul_add]
      congr 1; exact list_map_cutCurve_const_mul_initLen c r

end Papers.arxiv_2608_12844
