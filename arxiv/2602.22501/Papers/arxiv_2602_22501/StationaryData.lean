module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar E. Ortiz, Javier Peraza, "Periodic
   Analogs of Multiple Black Holes Solutions", arXiv:2602.22501 (v2),
   https://arxiv.org/abs/2602.22501v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22501.WlpMetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Periodic Stationary and Axisymmetric Black Hole Configurations and Parity Symmetries

Formalizes the periodic multi-horizon geometry on $\mathbb{R}_{\ge 0} \times S^1_z$,
`Definition 1` (periodic stationary and axisymmetric black hole data), `Definition 2`
($z$-reflection even, odd, and shifted-odd parities around an arbitrary center $z_0$, together
with an erratum witness for the literal shift-only phrasing), derivative parity laws,
even-$N$ parameter constraints, and the vanishing angular-momentum and equidistant-center
consequences (`double_periodic_Kerr.tex:189-304, 405-415`).

## Main declarations

* `Papers.arxiv_2602_22501.PeriodicHorizons`: admissible periodic multi-horizon domain
  decomposition with poles `southPole`, `northPole`, intervals `horizonInterval`, axis
  components `axisInterval`, `axisMidpoint`, and cyclic lifts `cyclicCenter`, `cyclicMass`.
* `Papers.arxiv_2602_22501.IsPeriodicStationaryAxisymmetric`: faithful formalization of
  `Definition 1` with repaired conformal relation `wlpGamma` and
  repaired horizon boundary condition $\rho\,\partial_\rho \sigma \to -2$.
* `Papers.arxiv_2602_22501.IsZEvenAt`, `IsZOddAt`, `IsZShiftedOddAt`: repaired `Definition 2`
  parities around $z_0$ and partial-derivative parity transfer lemmas.
* `Papers.arxiv_2602_22501.literal_def2_ignores_center`: counterexample witnessing that the
  literal formula $f(z - z_0) = \pm f(-z + z_0)$ tests parity at $0$ rather than $z_0$.
* `Papers.arxiv_2602_22501.angularMomentum_eq_zero_of_omega_even_at_center`,
  `even_horizon_reflection_params`, `equidistant_centers_of_center_reflections`,
  `alternating_spins_of_midpoint_even`, `equal_spins_of_center_shifted_odd`: algebraic and
  geometric consequences of reflection parities (`:294-315`).
* `Papers.arxiv_2602_22501.periodicHorizonsTwoWitness`,
  `periodicHorizons_two_witness_poles`: concrete non-degenerate $N = 2$ configuration
  (inhabited by the periodic double-Schwarzschild solution in `PeriodicTwoHorizon.lean`).

## Source correspondence

* `double_periodic_Kerr.tex:189-221`: horizons $H_i$, axis components $\mathcal{A}_i$, poles
  $S_i, N_i$, period $L$, and angular momenta $J_i = \frac{1}{8}(c_i - c_{i-1})$.
* `double_periodic_Kerr.tex:225-251`: periodic stationary and
  axisymmetric black hole data and horizon areas.
* `double_periodic_Kerr.tex:283-303`: reflection symmetries, even-$N$ parameter constraints, and
  $J_i = 0$ for $\omega$-even data centered at $z_i$.

## Formalization Notes

* Line 245 (`definition_stat_data`): $\gamma = q + \ln\rho + \frac{1}{2}\sigma$ should be
  $\gamma = q + \ln\rho + \sigma$ (`wlpGamma`, `WlpMetric.lean`).
* Line 232: $\rho\,\partial_\rho \sigma \to 2$ should be $-2$.
* Lines 286 and 290 (`Definition 2`): $\omega(z - z_0) = \pm\omega(-z + z_0)$ characterizes parity
  at $0$ instead of $z_0$ (`literal_def2_ignores_center`); repaired to
  $\omega(z_0 + \delta) = \pm\omega(z_0 - \delta)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Topology

/-! ### 1. Periodic Multi-Horizon Geometry on ℝ≥0 × S¹_z -/

section PeriodicGeometry

/-- Admissible periodic multi-horizon domain decomposition on $\mathbb{R}_{\ge 0} \times S^1_z$
with $N > 0$ disconnected horizons $H_i = \{\rho = 0,\, z_i - m_i \le z \le z_i + m_i\}$
ordered inside a fundamental period of length $L > 0$ (`:204-221`). -/
structure PeriodicHorizons (N : ℕ) where
  /-- Number of horizons is strictly positive (`N > 0`). -/
  hn : 0 < N
  /-- Fundamental period length `L > 0` along the `z`-axis. -/
  L : ℝ
  /-- Positivity of the fundamental period `L`. -/
  hL : 0 < L
  /-- Mass half-lengths `m i > 0` of the `N` horizons in the fundamental cell. -/
  m : Fin N → ℝ
  /-- Strict positivity of each horizon half-length `m i`. -/
  hm : ∀ i, 0 < m i
  /-- Ordered horizon center coordinates `zᵢ` in the fundamental period. -/
  zc : Fin N → ℝ
  /-- Strict separation `zᵢ + mᵢ < zⱼ - mⱼ` between consecutive horizons (`i < j`). -/
  hordered : ∀ i j : Fin N, i < j → zc i + m i < zc j - m j
  /-- Period-wrap separation `z_{N-1} + m_{N-1} < z_0 + L - m_0`. -/
  hwrap : zc ⟨N - 1, Nat.sub_lt hn zero_lt_one⟩ + m ⟨N - 1, Nat.sub_lt hn zero_lt_one⟩ <
    zc ⟨0, hn⟩ + L - m ⟨0, hn⟩

/-- South pole $S_i = z_i - m_i$ of horizon $H_i$ (`:216`). -/
def southPole {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) : ℝ :=
  ph.zc i - ph.m i

theorem southPole_def {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    southPole ph i = ph.zc i - ph.m i := by rfl

/-- North pole $N_i = z_i + m_i$ of horizon $H_i$ (`:216`). -/
def northPole {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) : ℝ :=
  ph.zc i + ph.m i

theorem northPole_def {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    northPole ph i = ph.zc i + ph.m i := by rfl

theorem southPole_lt_northPole {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    southPole ph i < northPole ph i := by
  rw [southPole_def, northPole_def]
  linarith [ph.hm i]

/-- Closed $z$-interval $[z_i - m_i, z_i + m_i]$ of horizon $H_i$ (`:206`). -/
def horizonInterval {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) : Set ℝ :=
  Icc (southPole ph i) (northPole ph i)

theorem horizonInterval_def {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    horizonInterval ph i = Icc (southPole ph i) (northPole ph i) := by rfl

@[simp, grind =]
theorem mem_horizonInterval_iff {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) (z : ℝ) :
    z ∈ horizonInterval ph i ↔ southPole ph i ≤ z ∧ z ≤ northPole ph i := by
  rw [horizonInterval_def, mem_Icc]

theorem horizonInterval_disjoint {N : ℕ} (ph : PeriodicHorizons N) {i j : Fin N} (hij : i ≠ j) :
    Disjoint (horizonInterval ph i) (horizonInterval ph j) := by
  rw [Set.disjoint_left]
  intro z hzi hzj
  rw [mem_horizonInterval_iff] at hzi hzj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have := ph.hordered i j hlt
    rw [northPole_def] at hzi
    rw [southPole_def] at hzj
    linarith
  · have := ph.hordered j i hlt
    rw [southPole_def] at hzi
    rw [northPole_def] at hzj
    linarith

/-- Left endpoint $z_i + m_i$ of axis component $\mathcal{A}_i$ (`:214`). -/
def axisLeft {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) : ℝ :=
  northPole ph i

theorem axisLeft_def {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    axisLeft ph i = northPole ph i := by rfl

/-- Right endpoint of axis component $\mathcal{A}_i$ (`:214`): $z_{i+1} - m_{i+1}$ for $i + 1 < N$
and $z_0 + L - m_0$ for $i = N - 1$. -/
def axisRight {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) : ℝ :=
  if h : i.1 + 1 < N then southPole ph ⟨i.1 + 1, h⟩
  else southPole ph ⟨0, ph.hn⟩ + ph.L

theorem axisRight_lt {N : ℕ} (ph : PeriodicHorizons N) {i : Fin N} (h : i.1 + 1 < N) :
    axisRight ph i = southPole ph ⟨i.1 + 1, h⟩ := by
  simp [axisRight, h]

theorem axisRight_last {N : ℕ} (ph : PeriodicHorizons N) {i : Fin N} (h : ¬ i.1 + 1 < N) :
    axisRight ph i = southPole ph ⟨0, ph.hn⟩ + ph.L := by
  simp [axisRight, h]

theorem axisLeft_lt_axisRight {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    axisLeft ph i < axisRight ph i := by
  rw [axisLeft_def, northPole_def]
  by_cases h : i.1 + 1 < N
  · rw [axisRight_lt ph h, southPole_def]
    exact ph.hordered i ⟨i.1 + 1, h⟩ (Nat.lt_succ_self i.1)
  · rw [axisRight_last ph h, southPole_def]
    have hi : i = ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ := by
      have hn : 0 < N := ph.hn
      have hilt : i.1 < N := i.isLt
      ext; dsimp; omega
    rw [hi]
    linarith [ph.hwrap]

/-- Closed $z$-interval of axis component $\mathcal{A}_i$ (`:214`). -/
def axisInterval {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) : Set ℝ :=
  Icc (axisLeft ph i) (axisRight ph i)

theorem axisInterval_def {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    axisInterval ph i = Icc (axisLeft ph i) (axisRight ph i) := by rfl

/-- Coordinate length of axis gap $\mathcal{A}_i$. -/
def axisGap {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) : ℝ :=
  axisRight ph i - axisLeft ph i

theorem axisGap_def {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    axisGap ph i = axisRight ph i - axisLeft ph i := by rfl

theorem axisGap_pos {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) : 0 < axisGap ph i := by
  rw [axisGap]; linarith [axisLeft_lt_axisRight ph i]

/-- Midpoint of axis component $\mathcal{A}_i$. -/
def axisMidpoint {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) : ℝ :=
  (axisLeft ph i + axisRight ph i) / 2

theorem axisMidpoint_def {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    axisMidpoint ph i = (axisLeft ph i + axisRight ph i) / 2 := by rfl

theorem axisMidpoint_mem_Ioo {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    axisMidpoint ph i ∈ Ioo (axisLeft ph i) (axisRight ph i) := by
  have hlt := axisLeft_lt_axisRight ph i
  rw [axisMidpoint, mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- Cyclic index modulo $N$ as a `Fin N` for any integer index $k \in \mathbb{Z}$. -/
def cyclicMod {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) : Fin N :=
  ⟨Int.toNat (k % (N : ℤ)), by
    have hN : (0 : ℤ) < N := Int.natCast_pos.mpr ph.hn
    have h0 := Int.emod_nonneg k hN.ne'
    have hlt := Int.emod_lt_of_pos k hN
    omega⟩

theorem cyclicMod_val {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) :
    (cyclicMod ph k).1 = Int.toNat (k % (N : ℤ)) := by rfl

theorem cyclicMod_natCast {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    cyclicMod ph (i : ℤ) = i := by
  ext
  have hi : (i.1 : ℤ) % (N : ℤ) = i.1 :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt)
  simp [cyclicMod, hi]

theorem cyclicMod_add_period {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) :
    cyclicMod ph (k + N) = cyclicMod ph k := by
  ext; simp [cyclicMod]

/-- Periodic lift of horizon center $z_k$ for $k \in \mathbb{Z}$, satisfying
`cyclicCenter ph (k + N) = cyclicCenter ph k + ph.L`. -/
def cyclicCenter {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) : ℝ :=
  ph.zc (cyclicMod ph k) + ((k / (N : ℤ) : ℤ) : ℝ) * ph.L

theorem cyclicCenter_def {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) :
    cyclicCenter ph k = ph.zc (cyclicMod ph k) + ((k / (N : ℤ) : ℤ) : ℝ) * ph.L := by rfl

/-- Periodic lift of horizon half-length $m_k$ for $k \in \mathbb{Z}$. -/
def cyclicMass {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) : ℝ :=
  ph.m (cyclicMod ph k)

theorem cyclicMass_def {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) :
    cyclicMass ph k = ph.m (cyclicMod ph k) := by rfl

theorem cyclicCenter_natCast {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    cyclicCenter ph (i : ℤ) = ph.zc i := by
  have hdiv : ((i.1 : ℤ) / (N : ℤ)) = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt)
  rw [cyclicCenter, cyclicMod_natCast, hdiv]
  simp

theorem cyclicMass_natCast {N : ℕ} (ph : PeriodicHorizons N) (i : Fin N) :
    cyclicMass ph (i : ℤ) = ph.m i := by
  rw [cyclicMass, cyclicMod_natCast ph]

theorem cyclicCenter_add_period {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) :
    cyclicCenter ph (k + N) = cyclicCenter ph k + ph.L := by
  have hN : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ph.hn.ne'
  rw [cyclicCenter, cyclicCenter, cyclicMod_add_period,
    show k + (N : ℤ) = k + 1 * (N : ℤ) by ring, Int.add_mul_ediv_right k 1 hN]
  push_cast
  ring

theorem cyclicMass_add_period {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) :
    cyclicMass ph (k + N) = cyclicMass ph k := by
  rw [cyclicMass, cyclicMass, cyclicMod_add_period ph]

theorem cyclicCenter_strictMono {N : ℕ} (ph : PeriodicHorizons N) :
    StrictMono (fun k : ℤ ↦ cyclicCenter ph k) := by
  have hstep : ∀ k : ℤ,
      cyclicCenter ph k + cyclicMass ph k < cyclicCenter ph (k + 1) - cyclicMass ph (k + 1) := by
    intro k
    have hN : (0 : ℤ) < N := Int.natCast_pos.mpr ph.hn
    set r : ℤ := k % (N : ℤ)
    set q : ℤ := k / (N : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k hN.ne'
    have hrN : r < N := Int.emod_lt_of_pos k hN
    have hk : k = r + q * N := by
      have := Int.ediv_mul_add_emod k (N : ℤ)
      linarith
    have hq_eq : (k + 1) / (N : ℤ) = (r + 1) / (N : ℤ) + q := by
      rw [show k + 1 = (r + 1) + q * N by linarith, Int.add_mul_ediv_right _ _ hN.ne']
    have hr_mod : (k + 1) % (N : ℤ) = (r + 1) % (N : ℤ) := by
      rw [show k + 1 = (r + 1) + q * N by linarith, Int.add_mul_emod_self_right]
    by_cases hlast : r + 1 < N
    · have h1div : (r + 1) / (N : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by linarith) hlast
      have h1mod : (r + 1) % (N : ℤ) = r + 1 := Int.emod_eq_of_lt (by linarith) hlast
      have hm1 : cyclicMod ph k = ⟨r.toNat, by omega⟩ := rfl
      have hm2 : cyclicMod ph (k + 1) = ⟨(r + 1).toNat, by omega⟩ := by
        ext; simp [cyclicMod, hr_mod, h1mod]
      have hord := ph.hordered ⟨r.toNat, by omega⟩ ⟨(r + 1).toNat, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega))
      rw [cyclicCenter, cyclicCenter, cyclicMass, cyclicMass, hm1, hm2, hq_eq, h1div, zero_add]
      linarith
    · have hr_eq : r = (N : ℤ) - 1 := by omega
      have h1mod : (r + 1) % (N : ℤ) = 0 := by rw [hr_eq]; simp
      have h1div : (r + 1) / (N : ℤ) = 1 := by rw [hr_eq]; simp [Int.ediv_self hN.ne']
      have hm1 : cyclicMod ph k = ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ := by
        ext; simp [cyclicMod, r, hr_eq]
      have hm2 : cyclicMod ph (k + 1) = ⟨0, ph.hn⟩ := by
        ext; simp [cyclicMod, hr_mod, h1mod]
      rw [cyclicCenter, cyclicCenter, cyclicMass, cyclicMass, hm1, hm2, hq_eq, h1div]
      push_cast
      linarith [ph.hwrap]
  refine strictMono_int_of_lt_succ fun k ↦ ?_
  have h := hstep k
  have hm1 : 0 < cyclicMass ph k := ph.hm _
  have hm2 : 0 < cyclicMass ph (k + 1) := ph.hm _
  linarith

theorem cyclicNorth_lt_cyclicSouth_succ {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) :
    cyclicCenter ph k + cyclicMass ph k < cyclicCenter ph (k + 1) - cyclicMass ph (k + 1) := by
  have hN : (0 : ℤ) < N := Int.natCast_pos.mpr ph.hn
  set r : ℤ := k % (N : ℤ)
  set q : ℤ := k / (N : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg k hN.ne'
  have hrN : r < N := Int.emod_lt_of_pos k hN
  have hk : k = r + q * N := by linarith [Int.ediv_mul_add_emod k (N : ℤ)]
  have hq_eq : (k + 1) / (N : ℤ) = (r + 1) / (N : ℤ) + q := by
    rw [show k + 1 = (r + 1) + q * N by linarith, Int.add_mul_ediv_right _ _ hN.ne']
  have hr_mod : (k + 1) % (N : ℤ) = (r + 1) % (N : ℤ) := by
    rw [show k + 1 = (r + 1) + q * N by linarith, Int.add_mul_emod_self_right]
  by_cases hlast : r + 1 < N
  · have h1div : (r + 1) / (N : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by linarith) hlast
    have h1mod : (r + 1) % (N : ℤ) = r + 1 := Int.emod_eq_of_lt (by linarith) hlast
    have hm1 : cyclicMod ph k = ⟨r.toNat, by omega⟩ := rfl
    have hm2 : cyclicMod ph (k + 1) = ⟨(r + 1).toNat, by omega⟩ := by
      ext; simp [cyclicMod, hr_mod, h1mod]
    have hord := ph.hordered ⟨r.toNat, by omega⟩ ⟨(r + 1).toNat, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega))
    rw [cyclicCenter, cyclicCenter, cyclicMass, cyclicMass, hm1, hm2, hq_eq, h1div, zero_add]
    linarith
  · have hr_eq : r = (N : ℤ) - 1 := by omega
    have h1mod : (r + 1) % (N : ℤ) = 0 := by rw [hr_eq]; simp
    have h1div : (r + 1) / (N : ℤ) = 1 := by rw [hr_eq]; simp [Int.ediv_self hN.ne']
    have hm1 : cyclicMod ph k = ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ := by
      ext; simp [cyclicMod, r, hr_eq]
    have hm2 : cyclicMod ph (k + 1) = ⟨0, ph.hn⟩ := by
      ext; simp [cyclicMod, hr_mod, h1mod]
    rw [cyclicCenter, cyclicCenter, cyclicMass, cyclicMass, hm1, hm2, hq_eq, h1div]
    push_cast
    linarith [ph.hwrap]

/-- Total angular momentum $J_T = \sum_{k=0}^{N-1} J_k$ (`:407`). -/
def totalAngularMomentum {N : ℕ} (J : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, J k

theorem totalAngularMomentum_def {N : ℕ} (J : Fin N → ℝ) :
    totalAngularMomentum J = ∑ k : Fin N, J k := by rfl

@[simp]
theorem totalAngularMomentum_zero (N : ℕ) :
    totalAngularMomentum (N := N) (fun _ ↦ 0) = 0 := by
  simp [totalAngularMomentum]

/-- Partial angular momentum sum $J_{\uparrow i} = \sum_{k=0}^i J_k$ (`:407`). -/
def partialAngularMomentum {N : ℕ} (J : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ k : Fin N, if k.1 ≤ i.1 then J k else 0

theorem partialAngularMomentum_def {N : ℕ} (J : Fin N → ℝ) (i : Fin N) :
    partialAngularMomentum J i = ∑ k : Fin N, if k.1 ≤ i.1 then J k else 0 := by rfl

theorem partialAngularMomentum_last {N : ℕ} (hn : 0 < N) (J : Fin N → ℝ) :
    partialAngularMomentum J ⟨N - 1, Nat.sub_lt hn zero_lt_one⟩ = totalAngularMomentum J := by
  rw [partialAngularMomentum, totalAngularMomentum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hle : k.1 ≤ N - 1 := Nat.le_sub_one_of_lt k.isLt
  simp [hle]

end PeriodicGeometry

/-! ### 2. Definition 1: Periodic Stationary and Axisymmetric Data -/

section Definition1

/-- Horizon area integral $\mathrm{Area}(H_i) = 2\pi \int_a^b e^{\gamma_H(z)}\,dz$ (`:248`, `:393`).
Takes the boundary value $\gamma_H(z) = \lim_{\rho \to 0^+} \gamma(\rho, z)$ on the horizon
interior to avoid totalized $\log 0 = 0$ evaluation at $\rho = 0$. -/
def horizonArea (γH : ℝ → ℝ) (a b : ℝ) : ℝ :=
  2 * Real.pi * ∫ z in a..b, Real.exp (γH z)

theorem horizonArea_def (γH : ℝ → ℝ) (a b : ℝ) :
    horizonArea γH a b = 2 * Real.pi * ∫ z in a..b, Real.exp (γH z) := by rfl

/-- **Definition 1** (`:225-251`, with repaired conformal factor
`wlpGamma` and repaired horizon boundary condition $\rho\,\partial_\rho\sigma \to -2$):
periodic stationary and axisymmetric black hole data on $\mathbb{R}_{\ge 0} \times S^1_z$.
Here `c : ℤ → ℝ` records the axis twist-potential constants on each axis component $\mathcal{A}_k$,
shifting by $8 J_T$ per period (`:201`, `:239`, `:423`), and `γH i` gives the horizon boundary
limit of `wlpGamma q σ` on $H_i$, with `exp ∘ γH i` interval-integrable on
`[southPole ph i, northPole ph i]` for the horizon area integral (`:248`). -/
def IsPeriodicStationaryAxisymmetric {N : ℕ} (ph : PeriodicHorizons N)
    (A J : Fin N → ℝ) (c : ℤ → ℝ) (γH : Fin N → ℝ → ℝ) (σ ω q : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 σ meridionalHalfPlane ∧
  ContDiffOn ℝ 2 ω meridionalHalfPlane ∧
  ContDiffOn ℝ 1 q meridionalHalfPlane ∧
  (∀ ρ z, 0 < ρ → σ (ρ, z + ph.L) = σ (ρ, z)) ∧
  (∀ ρ z, 0 < ρ → ω (ρ, z + ph.L) = ω (ρ, z) + 8 * totalAngularMomentum J) ∧
  (∀ k : ℤ, c (k + N) = c k + 8 * totalAngularMomentum J) ∧
  (∀ i : Fin N, J i = (c (i : ℤ) - c ((i : ℤ) - 1)) / 8) ∧
  (∀ i : Fin N, ∀ z ∈ Ioo (southPole ph i) (northPole ph i),
    Tendsto (fun ρ ↦ ρ * partialRho σ (ρ, z)) (𝓝[>] 0) (𝓝 (-2)) ∧
    Tendsto (fun ρ ↦ partialRho ω (ρ, z)) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ k : ℤ, ∀ z ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)),
    Tendsto (fun ρ ↦ partialRho σ (ρ, z)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ρ ↦ ω (ρ, z)) (𝓝[>] 0) (𝓝 (c k))) ∧
  IsQQuadratureOn σ ω q meridionalHalfPlane ∧
  (∀ z ∈ Ioo (axisLeft ph ⟨0, ph.hn⟩) (axisRight ph ⟨0, ph.hn⟩),
    Tendsto (fun ρ ↦ q (ρ, z)) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ i : Fin N, ∀ z ∈ Ioo (southPole ph i) (northPole ph i),
    Tendsto (fun ρ ↦ wlpGamma q σ (ρ, z)) (𝓝[>] 0) (𝓝 (γH i z))) ∧
  (∀ i : Fin N,
    IntervalIntegrable (fun z ↦ Real.exp (γH i z)) volume (southPole ph i) (northPole ph i) ∧
    horizonArea (γH i) (southPole ph i) (northPole ph i) = A i)

theorem isPeriodicStationaryAxisymmetric_def {N : ℕ} (ph : PeriodicHorizons N)
    (A J : Fin N → ℝ) (c : ℤ → ℝ) (γH : Fin N → ℝ → ℝ) (σ ω q : ℝ × ℝ → ℝ) :
    IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q ↔
      ContDiffOn ℝ 2 σ meridionalHalfPlane ∧
      ContDiffOn ℝ 2 ω meridionalHalfPlane ∧
      ContDiffOn ℝ 1 q meridionalHalfPlane ∧
      (∀ ρ z, 0 < ρ → σ (ρ, z + ph.L) = σ (ρ, z)) ∧
      (∀ ρ z, 0 < ρ → ω (ρ, z + ph.L) = ω (ρ, z) + 8 * totalAngularMomentum J) ∧
      (∀ k : ℤ, c (k + N) = c k + 8 * totalAngularMomentum J) ∧
      (∀ i : Fin N, J i = (c (i : ℤ) - c ((i : ℤ) - 1)) / 8) ∧
      (∀ i : Fin N, ∀ z ∈ Ioo (southPole ph i) (northPole ph i),
        Tendsto (fun ρ ↦ ρ * partialRho σ (ρ, z)) (𝓝[>] 0) (𝓝 (-2)) ∧
        Tendsto (fun ρ ↦ partialRho ω (ρ, z)) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ k : ℤ, ∀ z ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
          (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)),
        Tendsto (fun ρ ↦ partialRho σ (ρ, z)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ρ ↦ ω (ρ, z)) (𝓝[>] 0) (𝓝 (c k))) ∧
      IsQQuadratureOn σ ω q meridionalHalfPlane ∧
      (∀ z ∈ Ioo (axisLeft ph ⟨0, ph.hn⟩) (axisRight ph ⟨0, ph.hn⟩),
        Tendsto (fun ρ ↦ q (ρ, z)) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ i : Fin N, ∀ z ∈ Ioo (southPole ph i) (northPole ph i),
        Tendsto (fun ρ ↦ wlpGamma q σ (ρ, z)) (𝓝[>] 0) (𝓝 (γH i z))) ∧
      (∀ i : Fin N,
        IntervalIntegrable (fun z ↦ Real.exp (γH i z)) volume (southPole ph i) (northPole ph i) ∧
        horizonArea (γH i) (southPole ph i) (northPole ph i) = A i) := by
  have _ := ph.L
  exact Iff.rfl

end Definition1

/-! ### 3. Definition 2: Z-Reflection Parities, Derivative Transfer & Erratum Witness -/

section Definition2

/-- Repaired **Definition 2** (`:286`): $f$ is $z$-even with respect to $z_0$ iff
$f(\rho, z_0 + \delta) = f(\rho, z_0 - \delta)$ for all $\rho, \delta \in \mathbb{R}$. -/
def IsZEvenAt (f : ℝ × ℝ → ℝ) (z₀ : ℝ) : Prop :=
  ∀ ρ δ : ℝ, f (ρ, z₀ + δ) = f (ρ, z₀ - δ)

theorem isZEvenAt_def (f : ℝ × ℝ → ℝ) (z₀ : ℝ) :
    IsZEvenAt f z₀ ↔ ∀ ρ δ : ℝ, f (ρ, z₀ + δ) = f (ρ, z₀ - δ) := Iff.rfl

/-- Repaired **Definition 2** (`:290`): $f$ is $z$-odd with respect to $z_0$ iff
$f(\rho, z_0 + \delta) = -f(\rho, z_0 - \delta)$ for all $\rho, \delta \in \mathbb{R}$. -/
def IsZOddAt (f : ℝ × ℝ → ℝ) (z₀ : ℝ) : Prop :=
  ∀ ρ δ : ℝ, f (ρ, z₀ + δ) = -f (ρ, z₀ - δ)

theorem isZOddAt_def (f : ℝ × ℝ → ℝ) (z₀ : ℝ) :
    IsZOddAt f z₀ ↔ ∀ ρ δ : ℝ, f (ρ, z₀ + δ) = -f (ρ, z₀ - δ) := Iff.rfl

/-- Shifted $z$-oddness around $z_0$ with shift value $C$:
$f(\rho, z_0 + \delta) + f(\rho, z_0 - \delta) = 2C$. -/
def IsZShiftedOddAt (f : ℝ × ℝ → ℝ) (z₀ C : ℝ) : Prop :=
  ∀ ρ δ : ℝ, f (ρ, z₀ + δ) + f (ρ, z₀ - δ) = 2 * C

theorem isZShiftedOddAt_def (f : ℝ × ℝ → ℝ) (z₀ C : ℝ) :
    IsZShiftedOddAt f z₀ C ↔ ∀ ρ δ : ℝ, f (ρ, z₀ + δ) + f (ρ, z₀ - δ) = 2 * C := Iff.rfl

theorem isZEvenAt_iff_reflect (f : ℝ × ℝ → ℝ) (z₀ : ℝ) :
    IsZEvenAt f z₀ ↔ ∀ ρ z : ℝ, f (ρ, 2 * z₀ - z) = f (ρ, z) := by
  constructor <;> intro h ρ x
  · have := h ρ (z₀ - x)
    rwa [show z₀ + (z₀ - x) = 2 * z₀ - x by ring, show z₀ - (z₀ - x) = x by ring] at this
  · have := h ρ (z₀ - x)
    rwa [show 2 * z₀ - (z₀ - x) = z₀ + x by ring] at this

theorem isZOddAt_iff_reflect (f : ℝ × ℝ → ℝ) (z₀ : ℝ) :
    IsZOddAt f z₀ ↔ ∀ ρ z : ℝ, f (ρ, 2 * z₀ - z) = -f (ρ, z) := by
  constructor <;> intro h ρ x
  · have := h ρ (z₀ - x)
    rw [show z₀ + (z₀ - x) = 2 * z₀ - x by ring, show z₀ - (z₀ - x) = x by ring] at this
    exact this
  · have := h ρ (z₀ - x)
    rw [show 2 * z₀ - (z₀ - x) = z₀ + x by ring] at this
    linarith

theorem isZShiftedOddAt_iff_reflect (f : ℝ × ℝ → ℝ) (z₀ C : ℝ) :
    IsZShiftedOddAt f z₀ C ↔ ∀ ρ z : ℝ, f (ρ, 2 * z₀ - z) + f (ρ, z) = 2 * C := by
  constructor <;> intro h ρ x
  · have := h ρ (z₀ - x)
    rwa [show z₀ + (z₀ - x) = 2 * z₀ - x by ring, show z₀ - (z₀ - x) = x by ring] at this
  · have := h ρ (z₀ - x)
    rwa [show 2 * z₀ - (z₀ - x) = z₀ + x by ring] at this

theorem isZOddAt_iff_isZShiftedOddAt_zero (f : ℝ × ℝ → ℝ) (z₀ : ℝ) :
    IsZOddAt f z₀ ↔ IsZShiftedOddAt f z₀ 0 := by
  constructor <;> intro h ρ δ
  · rw [h ρ δ]; ring
  · have := h ρ δ; linarith

theorem IsZEvenAt.partialRho {f : ℝ × ℝ → ℝ} {z₀ : ℝ} (hf : IsZEvenAt f z₀) :
    IsZEvenAt (partialRho f) z₀ := by
  intro ρ δ
  have hfun : (fun r ↦ f (r, z₀ + δ)) = fun r ↦ f (r, z₀ - δ) := funext fun r ↦ hf r δ
  rw [partialRho_def, partialRho_def, hfun]

theorem IsZEvenAt.partialZ {f : ℝ × ℝ → ℝ} {z₀ : ℝ} (hf : IsZEvenAt f z₀) :
    IsZOddAt (partialZ f) z₀ := by
  intro ρ δ
  have href : (fun z ↦ f (ρ, z₀ + δ + z)) = fun z ↦ f (ρ, z₀ - δ - z) := by
    ext z
    have := hf ρ (δ + z)
    rwa [show z₀ + (δ + z) = z₀ + δ + z by ring,
      show z₀ - (δ + z) = z₀ - δ - z by ring] at this
  have h1 : deriv (fun z ↦ f (ρ, z)) (z₀ + δ) = deriv (fun z ↦ f (ρ, z₀ + δ + z)) 0 := by
    have heq : (fun z ↦ f (ρ, z₀ + δ + z)) = fun z ↦ f (ρ, z + (z₀ + δ)) := by
      ext z; ring_nf
    rw [heq, deriv_comp_add_const (fun u ↦ f (ρ, u)) (z₀ + δ) 0, zero_add]
  have h2 : deriv (fun z ↦ f (ρ, z)) (z₀ - δ) = -deriv (fun z ↦ f (ρ, z₀ - δ - z)) 0 := by
    have hd : deriv (fun z ↦ f (ρ, z₀ - δ - z)) 0 = -deriv (fun z ↦ f (ρ, z)) (z₀ - δ) := by
      have hcomp := deriv_comp_const_sub (fun z ↦ f (ρ, z)) (z₀ - δ) 0
      simpa using hcomp
    linarith
  rw [partialZ_def, partialZ_def]
  dsimp only
  rw [h1, h2, href]
  ring

theorem IsZShiftedOddAt.partialRho {f : ℝ × ℝ → ℝ} {z₀ C : ℝ} (hf : IsZShiftedOddAt f z₀ C) :
    IsZOddAt (partialRho f) z₀ := by
  intro ρ δ
  have hfun : (fun r ↦ f (r, z₀ + δ)) = fun r ↦ 2 * C - f (r, z₀ - δ) :=
    funext fun r ↦ eq_sub_of_add_eq (hf r δ)
  rw [partialRho_def, partialRho_def]
  dsimp only
  rw [hfun]
  exact deriv_const_sub (2 * C)

theorem IsZShiftedOddAt.partialZ {f : ℝ × ℝ → ℝ} {z₀ C : ℝ} (hf : IsZShiftedOddAt f z₀ C) :
    IsZEvenAt (partialZ f) z₀ := by
  intro ρ δ
  have href : (fun z ↦ f (ρ, z₀ + δ + z)) = fun z ↦ 2 * C - f (ρ, z₀ - δ - z) := by
    ext z
    have := hf ρ (δ + z)
    rw [show z₀ + (δ + z) = z₀ + δ + z by ring,
      show z₀ - (δ + z) = z₀ - δ - z by ring] at this
    linarith
  have h1 : deriv (fun z ↦ f (ρ, z)) (z₀ + δ) = deriv (fun z ↦ f (ρ, z₀ + δ + z)) 0 := by
    have heq : (fun z ↦ f (ρ, z₀ + δ + z)) = fun z ↦ f (ρ, z + (z₀ + δ)) := by
      ext z; ring_nf
    rw [heq, deriv_comp_add_const (fun u ↦ f (ρ, u)) (z₀ + δ) 0, zero_add]
  have h2 : deriv (fun z ↦ f (ρ, z)) (z₀ - δ) = -deriv (fun z ↦ f (ρ, z₀ - δ - z)) 0 := by
    have hd : deriv (fun z ↦ f (ρ, z₀ - δ - z)) 0 = -deriv (fun z ↦ f (ρ, z)) (z₀ - δ) := by
      simpa using deriv_comp_const_sub (fun z ↦ f (ρ, z)) (z₀ - δ) 0
    linarith
  rw [partialZ_def, partialZ_def]
  dsimp only
  rw [h1, h2, href, deriv_const_sub]

/-- **Erratum witness for `Definition 2` (`:286`, `:290`)**: the literal equations
`f(z - z₀) = f(-z + z₀)` (respectively `-f(-z + z₀)`) test parity around `0` independently of
`z₀`. In particular, `cos(z)` satisfies the literal `z₀ = π / 4` equation while failing evenness
around `π / 4` (`cos(π / 2) = 0 ≠ 1 = cos 0`). -/
theorem literal_def2_ignores_center :
    (∀ (f : ℝ → ℝ) (z₀ : ℝ), (∀ z : ℝ, f (z - z₀) = f (-z + z₀)) ↔ (∀ u : ℝ, f u = f (-u))) ∧
      (∀ (f : ℝ → ℝ) (z₀ : ℝ),
        (∀ z : ℝ, f (z - z₀) = -f (-z + z₀)) ↔ (∀ u : ℝ, f u = -f (-u))) ∧
      let ω_ex : ℝ × ℝ → ℝ := fun p ↦ Real.cos p.2
      (∀ z : ℝ, ω_ex (1, z - Real.pi / 4) = ω_ex (1, -z + Real.pi / 4)) ∧
        ¬ IsZEvenAt ω_ex (Real.pi / 4) := by
  refine ⟨fun f z₀ ↦ ?_, fun f z₀ ↦ ?_, ?_, ?_⟩
  · constructor <;> intro h x
    · have := h (x + z₀)
      rwa [show x + z₀ - z₀ = x by ring, show -(x + z₀) + z₀ = -x by ring] at this
    · have := h (x - z₀)
      rwa [show -(x - z₀) = -x + z₀ by ring] at this
  · constructor <;> intro h x
    · have := h (x + z₀)
      rwa [show x + z₀ - z₀ = x by ring, show -(x + z₀) + z₀ = -x by ring] at this
    · have := h (x - z₀)
      rwa [show -(x - z₀) = -x + z₀ by ring] at this
  · intro z
    dsimp only
    rw [show -z + Real.pi / 4 = -(z - Real.pi / 4) by ring, Real.cos_neg]
  · intro h
    have heq := h 1 (Real.pi / 4)
    dsimp only at heq
    rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, sub_self,
      Real.cos_pi_div_two, Real.cos_zero] at heq
    norm_num at heq

end Definition2

/-! ### 4. Parameter Constraints and Angular Momentum Consequences -/

section ParityConstraints

/-- **Line `:303`**: if $\omega$ is $z$-even with respect to horizon center $z_i$ and approaches
axis constants $c_{i-1}$ and $c_i$ symmetrically across $z_i$, then $c_i = c_{i-1}$ and hence
$J_i = \frac{1}{8}(c_i - c_{i-1}) = 0$. -/
theorem angularMomentum_eq_zero_of_omega_even_at_center
    {N : ℕ} (ph : PeriodicHorizons N) {c : ℤ → ℝ} {J : Fin N → ℝ} {ω : ℝ × ℝ → ℝ}
    (i : Fin N) (hJ : J i = (c (i : ℤ) - c ((i : ℤ) - 1)) / 8)
    (heven : IsZEvenAt ω (ph.zc i))
    (hlim : ∃ δ > 0,
      Tendsto (fun ρ ↦ ω (ρ, ph.zc i + δ)) (𝓝[>] 0) (𝓝 (c (i : ℤ))) ∧
      Tendsto (fun ρ ↦ ω (ρ, ph.zc i - δ)) (𝓝[>] 0) (𝓝 (c ((i : ℤ) - 1)))) :
    J i = 0 := by
  obtain ⟨δ, _, hplus, hminus⟩ := hlim
  have heq_fun : (fun ρ ↦ ω (ρ, ph.zc i + δ)) = fun ρ ↦ ω (ρ, ph.zc i - δ) :=
    funext fun ρ ↦ heven ρ δ
  rw [heq_fun] at hplus
  have hc : c ((i : ℤ) - 1) = c (i : ℤ) := tendsto_nhds_unique hminus hplus
  rw [hJ, hc, sub_self, zero_div]

/-- **Even-$N$ parity constraints around $z_0 = 0$ (`:294-301`)**: given periodic stationary
and axisymmetric black hole data (`Definition 1`) with all horizon intervals in $(0, L)$ and
$\sigma$ even with respect to $z_0 = 0$ (`IsZEvenAt σ 0`), periodicity forces
$m_i = m_{N-1-i}$ and $z_i = L - z_{N-1-i}$. Moreover, if $\omega$ is $z$-even at $0$ then
$J_T = 0$, $q(\rho, L - z) = q(\rho, z)$, $c_{N-2-k} = c_k$, $A_i = A_{N-1-i}$, and
$J_i = -J_{N-1-i}$; while if $\omega$ is $z$-odd at $0$ then $q(\rho, L - z) = q(\rho, z)$,
$c_{N-2-k} = -c_k + 8 J_T$, $A_i = A_{N-1-i}$, and $J_i = J_{N-1-i}$. -/
theorem even_horizon_reflection_params
    {N : ℕ} (ph : PeriodicHorizons N) {A J : Fin N → ℝ} {c : ℤ → ℝ}
    {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (h0 : 0 < southPole ph ⟨0, ph.hn⟩)
    (hL : northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ < ph.L)
    (hσ_even : IsZEvenAt σ 0) :
    (∀ i : Fin N, ph.m i = ph.m ⟨N - 1 - i.1, by omega⟩) ∧
      (∀ i : Fin N, ph.zc i = ph.L - ph.zc ⟨N - 1 - i.1, by omega⟩) ∧
      (IsZEvenAt ω 0 →
        totalAngularMomentum J = 0 ∧
        (∀ p ∈ meridionalHalfPlane, q (p.1, ph.L - p.2) = q p) ∧
        (∀ k : ℤ, c ((N : ℤ) - 2 - k) = c k) ∧
        (∀ i : Fin N, A i = A ⟨N - 1 - i.1, by omega⟩) ∧
        (∀ i : Fin N, J i = -J ⟨N - 1 - i.1, by omega⟩)) ∧
      (IsZOddAt ω 0 →
        (∀ p ∈ meridionalHalfPlane, q (p.1, ph.L - p.2) = q p) ∧
        (∀ k : ℤ, c ((N : ℤ) - 2 - k) = -c k + 8 * totalAngularMomentum J) ∧
        (∀ i : Fin N, A i = A ⟨N - 1 - i.1, by omega⟩) ∧
        (∀ i : Fin N, J i = J ⟨N - 1 - i.1, by omega⟩)) := by
  rcases hstat with ⟨hσ_cd, hω_cd, hq_cd, hσ_per, hω_per, hc_per, hJ_eq, hH_bc, hAx_bc,
    hq_quad, _, hγ_lim, harea_eq⟩
  have hσ_ref : ∀ ρ z : ℝ, 0 < ρ → σ (ρ, ph.L - z) = σ (ρ, z) := fun ρ z hρ ↦ by
    rw [show ph.L - z = -z + ph.L by ring, hσ_per ρ (-z) hρ]
    simpa [zero_add, zero_sub] using hσ_even ρ (-z)
  have hσρ_ref : ∀ ρ z : ℝ, 0 < ρ → partialRho σ (ρ, ph.L - z) = partialRho σ (ρ, z) :=
    fun ρ z hρ ↦ by
      rw [partialRho_def, partialRho_def]
      dsimp only
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [eventually_gt_nhds hρ] with r hr
      exact hσ_ref r z hr
  have hσz_ref : ∀ ρ z : ℝ, 0 < ρ → partialZ σ (ρ, ph.L - z) = -partialZ σ (ρ, z) :=
    fun ρ z hρ ↦ by
      rw [partialZ_def, partialZ_def]
      dsimp only
      have h1 : deriv (fun t ↦ σ (ρ, ph.L - t)) z = -deriv (fun t ↦ σ (ρ, t)) (ph.L - z) := by
        simpa using deriv_comp_const_sub (fun t ↦ σ (ρ, t)) ph.L z
      have hfun : (fun t ↦ σ (ρ, ph.L - t)) = fun t ↦ σ (ρ, t) :=
        funext fun t ↦ hσ_ref ρ t hρ
      rw [hfun] at h1
      linarith
  have hS_lt_N : ∀ i : Fin N, southPole ph i < northPole ph i :=
    fun i ↦ southPole_lt_northPole ph i
  have hN_lt_S : ∀ i j : Fin N, i < j → northPole ph i < southPole ph j := fun i j hij ↦ by
    rw [northPole_def, southPole_def]
    exact ph.hordered i j hij
  have hS_mono : ∀ i j : Fin N, i ≤ j → southPole ph i ≤ southPole ph j := fun i j hij ↦ by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hS_lt_N i).le.trans (hN_lt_S i j hlt).le
  have hN_mono : ∀ i j : Fin N, i ≤ j → northPole ph i ≤ northPole ph j := fun i j hij ↦ by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hN_lt_S i j hlt).le.trans (hS_lt_N j).le
  have hS_pos : ∀ i : Fin N, 0 < southPole ph i := fun i ↦
    h0.trans_le (hS_mono ⟨0, ph.hn⟩ i (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
  have hN_lt_L : ∀ i : Fin N, northPole ph i < ph.L := fun i ↦
    (hN_mono i ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ (Fin.mk_le_mk.mpr (by omega))).trans_lt hL
  have hcyc_neg1 : cyclicCenter ph (-1) + cyclicMass ph (-1) =
      northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ - ph.L := by
    have hcm := cyclicCenter_add_period ph (-1)
    have hmm := cyclicMass_add_period ph (-1)
    have hN1 : ((-1 : ℤ) + N) = ((⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ : Fin N) : ℤ) := by
      change (-1 : ℤ) + (N : ℤ) = ((N - 1 : ℕ) : ℤ)
      rw [Nat.cast_sub ph.hn, Nat.cast_one]
      ring
    rw [hN1, cyclicCenter_natCast] at hcm
    rw [hN1, cyclicMass_natCast] at hmm
    rw [northPole_def]
    linarith
  have hcyc_N : cyclicCenter ph (N : ℤ) - cyclicMass ph (N : ℤ) =
      southPole ph ⟨0, ph.hn⟩ + ph.L := by
    have hcm := cyclicCenter_add_period ph 0
    have hmm := cyclicMass_add_period ph 0
    rw [show (N : ℤ) = (0 : ℤ) + N by ring, hcm, hmm]
    have h0' : (0 : ℤ) = ((⟨0, ph.hn⟩ : Fin N) : ℤ) := rfl
    rw [h0', cyclicCenter_natCast, cyclicMass_natCast, southPole_def]
    ring
  have hax_lim : ∀ z : ℝ,
      (z ∈ Ioo 0 (southPole ph ⟨0, ph.hn⟩) ∨
        z ∈ Ioo (northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩) ph.L ∨
        ∃ j : Fin N, ∃ hj : j.1 + 1 < N,
          z ∈ Ioo (northPole ph j) (southPole ph ⟨j.1 + 1, hj⟩)) →
      Tendsto (fun ρ ↦ ρ * partialRho σ (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
    intro z hz
    have hlim0 : Tendsto (fun ρ ↦ partialRho σ (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
      rcases hz with hz | hz | ⟨j, hj, hz⟩
      · refine (hAx_bc (-1) z ?_).1
        rw [hcyc_neg1, show (-1 : ℤ) + 1 = ((⟨0, ph.hn⟩ : Fin N) : ℤ) by simp,
          cyclicCenter_natCast, cyclicMass_natCast, ← southPole_def]
        exact ⟨by linarith [hz.1, hL], hz.2⟩
      · refine (hAx_bc ((N : ℤ) - 1) z ?_).1
        have hN1 : ((N : ℤ) - 1) = ((⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ : Fin N) : ℤ) := by
          change (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ)
          rw [Nat.cast_sub ph.hn, Nat.cast_one]
        rw [show ((N : ℤ) - 1) + 1 = (N : ℤ) by ring, hcyc_N, hN1, cyclicCenter_natCast,
          cyclicMass_natCast, ← northPole_def]
        exact ⟨hz.1, by linarith [hz.2, h0]⟩
      · refine (hAx_bc (j : ℤ) z ?_).1
        have hj1 : (j : ℤ) + 1 = ((⟨j.1 + 1, hj⟩ : Fin N) : ℤ) := by
          change (j.1 : ℤ) + 1 = ((j.1 + 1 : ℕ) : ℤ)
          push_cast; rfl
        rw [hj1, cyclicCenter_natCast, cyclicMass_natCast, cyclicCenter_natCast,
          cyclicMass_natCast, ← northPole_def, ← southPole_def]
        exact hz
    have hid : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
    simpa using hid.mul hlim0
  have hnot_ax : ∀ i : Fin N, ∀ w ∈ Ioo (ph.L - northPole ph i) (ph.L - southPole ph i),
      ¬ (w ∈ Ioo 0 (southPole ph ⟨0, ph.hn⟩) ∨
        w ∈ Ioo (northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩) ph.L ∨
        ∃ j : Fin N, ∃ hj : j.1 + 1 < N,
          w ∈ Ioo (northPole ph j) (southPole ph ⟨j.1 + 1, hj⟩)) := by
    intro i w hw hax
    have hLz : ph.L - w ∈ Ioo (southPole ph i) (northPole ph i) :=
      ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have hhor := (hH_bc i (ph.L - w) hLz).1
    have heq : (fun ρ ↦ ρ * partialRho σ (ρ, w)) =ᶠ[𝓝[>] 0]
        fun ρ ↦ ρ * partialRho σ (ρ, ph.L - w) := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [mem_Ioi] at hρ
      rw [hσρ_ref ρ w hρ]
    have hw_lim := hax_lim w hax
    have h2 : (-2 : ℝ) = 0 := tendsto_nhds_unique (hhor.congr' heq.symm) hw_lim
    norm_num at h2
  have hmap : ∀ i : Fin N, ∃ k : Fin N,
      southPole ph k ≤ ph.L - northPole ph i ∧ ph.L - southPole ph i ≤ northPole ph k := by
    intro i
    let w₀ : ℝ := ((ph.L - northPole ph i) + (ph.L - southPole ph i)) / 2
    have hw₀ : w₀ ∈ Ioo (ph.L - northPole ph i) (ph.L - southPole ph i) := by
      have hlt : southPole ph i < northPole ph i := hS_lt_N i
      dsimp [w₀]
      exact ⟨by linarith, by linarith⟩
    have hw₀_0L : w₀ ∈ Ioo 0 ph.L :=
      ⟨by linarith [hw₀.1, hN_lt_L i], by linarith [hw₀.2, hS_pos i]⟩
    have hw₀_le_last : w₀ ≤ northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ := by
      by_contra! hgt
      exact hnot_ax i w₀ hw₀ (Or.inr (Or.inl ⟨hgt, hw₀_0L.2⟩))
    have hex_k : ∃ k : ℕ, ∃ hk : k < N, w₀ ≤ northPole ph ⟨k, hk⟩ :=
      ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one, hw₀_le_last⟩
    classical
    let k₀ : ℕ := Nat.find hex_k
    have hk₀_spec := Nat.find_spec hex_k
    have hk₀_lt : k₀ < N := hk₀_spec.1
    let k : Fin N := ⟨k₀, hk₀_lt⟩
    have hwk_hi : w₀ ≤ northPole ph k := hk₀_spec.2
    have hwk_lo : southPole ph k ≤ w₀ := by
      rcases Nat.eq_zero_or_pos k₀ with hkz | hkpos
      · by_contra! hlt
        have hk0 : k = ⟨0, ph.hn⟩ := by ext; exact hkz
        rw [hk0] at hlt
        exact hnot_ax i w₀ hw₀ (Or.inl ⟨hw₀_0L.1, hlt⟩)
      · have hprev_lt : k₀ - 1 < k₀ := Nat.sub_lt hkpos zero_lt_one
        have hnot_prev : ¬ ∃ hk : k₀ - 1 < N, w₀ ≤ northPole ph ⟨k₀ - 1, hk⟩ :=
          Nat.find_min hex_k hprev_lt
        have hjN : k₀ - 1 < N := lt_trans hprev_lt hk₀_lt
        have hgt_prev : northPole ph ⟨k₀ - 1, hjN⟩ < w₀ := by
          by_contra! hle
          exact hnot_prev ⟨hjN, hle⟩
        by_contra! hlt
        have hj_succ_lt : (⟨k₀ - 1, hjN⟩ : Fin N).1 + 1 < N := by
          change (k₀ - 1) + 1 < N; have := hk₀_lt; omega
        have hsucc : (⟨(⟨k₀ - 1, hjN⟩ : Fin N).1 + 1, hj_succ_lt⟩ : Fin N) = k := by
          ext; change (k₀ - 1) + 1 = k₀; omega
        exact hnot_ax i w₀ hw₀ (Or.inr (Or.inr
          ⟨⟨k₀ - 1, hjN⟩, hj_succ_lt, hgt_prev, by rwa [hsucc]⟩))
    refine ⟨k, ?_, ?_⟩
    · by_contra! hbad
      rcases Nat.eq_zero_or_pos k₀ with hkz | hkpos
      · let w : ℝ := (ph.L - northPole ph i + southPole ph ⟨0, ph.hn⟩) / 2
        have hk0 : k = ⟨0, ph.hn⟩ := by ext; exact hkz
        rw [hk0] at hbad hwk_lo
        have hw : w ∈ Ioo (ph.L - northPole ph i) (ph.L - southPole ph i) := by
          dsimp [w]
          exact ⟨by linarith, by linarith [hwk_lo, hw₀.2]⟩
        have hw_ax : w ∈ Ioo 0 (southPole ph ⟨0, ph.hn⟩) := by
          dsimp [w]
          exact ⟨by linarith [hN_lt_L i, hbad], by linarith⟩
        exact hnot_ax i w hw (Or.inl hw_ax)
      · have hjN : k₀ - 1 < N := by omega
        let j : Fin N := ⟨k₀ - 1, hjN⟩
        have hj_succ_lt : j.1 + 1 < N := by change (k₀ - 1) + 1 < N; have := hk₀_lt; omega
        let a : ℝ := max (ph.L - northPole ph i) (northPole ph j)
        have hNj_lt : northPole ph j < southPole ph k := by
          have hk_eq : k = ⟨j.1 + 1, hj_succ_lt⟩ := by
            ext; change k₀ = (k₀ - 1) + 1; omega
          rw [hk_eq]
          exact hN_lt_S j ⟨j.1 + 1, hj_succ_lt⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
        have ha_lt : a < southPole ph k := max_lt hbad hNj_lt
        let w : ℝ := (a + southPole ph k) / 2
        have hw : w ∈ Ioo (ph.L - northPole ph i) (ph.L - southPole ph i) := by
          dsimp [w]
          exact ⟨by linarith [le_max_left (ph.L - northPole ph i) (northPole ph j)],
            by linarith [hwk_lo, hw₀.2]⟩
        have hw_ax : w ∈ Ioo (northPole ph j) (southPole ph ⟨j.1 + 1, hj_succ_lt⟩) := by
          have hk_eq : (⟨j.1 + 1, hj_succ_lt⟩ : Fin N) = k := by
            ext; change (k₀ - 1) + 1 = k₀; omega
          rw [hk_eq]
          dsimp [w]
          exact ⟨by linarith [le_max_right (ph.L - northPole ph i) (northPole ph j)],
            by linarith⟩
        exact hnot_ax i w hw (Or.inr (Or.inr ⟨j, hj_succ_lt, hw_ax⟩))
    · by_contra! hbad
      by_cases hlast : k₀ + 1 < N
      · let m : Fin N := ⟨k₀ + 1, hlast⟩
        let b : ℝ := min (ph.L - southPole ph i) (southPole ph m)
        have hNk_lt : northPole ph k < southPole ph m :=
          hN_lt_S k m (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k₀))
        have hNk_lt_b : northPole ph k < b := lt_min hbad hNk_lt
        let w : ℝ := (northPole ph k + b) / 2
        have hw : w ∈ Ioo (ph.L - northPole ph i) (ph.L - southPole ph i) := by
          dsimp [w]
          exact ⟨by linarith [hw₀.1, hwk_hi],
            by linarith [min_le_left (ph.L - southPole ph i) (southPole ph m)]⟩
        have hw_ax : w ∈ Ioo (northPole ph k) (southPole ph ⟨k.1 + 1, hlast⟩) := by
          dsimp [w]
          exact ⟨by linarith, by linarith [min_le_right (ph.L - southPole ph i) (southPole ph m)]⟩
        exact hnot_ax i w hw (Or.inr (Or.inr ⟨k, hlast, hw_ax⟩))
      · have hkl : k = ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ := by
          ext; change k₀ = N - 1; have := hk₀_lt; omega
        let w : ℝ := (northPole ph k + (ph.L - southPole ph i)) / 2
        have hw : w ∈ Ioo (ph.L - northPole ph i) (ph.L - southPole ph i) := by
          dsimp [w]
          exact ⟨by linarith [hw₀.1, hwk_hi], by linarith⟩
        have hw_ax : w ∈ Ioo (northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩) ph.L := by
          rw [hkl] at hwk_hi hbad
          dsimp [w]
          rw [hkl]
          exact ⟨by linarith, by linarith [hS_pos i]⟩
        exact hnot_ax i w hw (Or.inr (Or.inl hw_ax))
  choose f hf_lo hf_hi using hmap
  have hf_anti : StrictAnti f := by
    intro i₁ i₂ hi
    have hord : northPole ph i₁ < southPole ph i₂ := hN_lt_S i₁ i₂ hi
    have h1 : southPole ph (f i₂) ≤ ph.L - northPole ph i₂ := hf_lo i₂
    have h2 : ph.L - northPole ph i₂ < northPole ph (f i₁) := by
      have := hS_lt_N i₂
      have := hS_lt_N i₁
      linarith [hf_hi i₁]
    have hlt_SN : southPole ph (f i₂) < northPole ph (f i₁) := h1.trans_lt h2
    have hne : f i₂ ≠ f i₁ := by
      intro heq
      have hi1_lt : i₁.1 + 1 < N := by omega
      let j₁ : Fin N := ⟨i₁.1 + 1, hi1_lt⟩
      let z_ax : ℝ := (northPole ph i₁ + southPole ph j₁) / 2
      have hz_ax : z_ax ∈ Ioo (northPole ph i₁) (southPole ph j₁) := by
        have hgap := hN_lt_S i₁ j₁ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i₁.1))
        dsimp [z_ax]
        exact ⟨by linarith, by linarith⟩
      have hj1_le : j₁ ≤ i₂ := Fin.mk_le_mk.mpr (by omega)
      have hz_le_Si2 : z_ax < southPole ph i₂ := hz_ax.2.trans_le (hS_mono j₁ i₂ hj1_le)
      have hLw : ph.L - z_ax ∈ Ioo (southPole ph (f i₁)) (northPole ph (f i₁)) := by
        have h1 : southPole ph (f i₁) ≤ ph.L - northPole ph i₂ := by
          rw [← heq]; exact hf_lo i₂
        have h2 : southPole ph i₂ < northPole ph i₂ := hS_lt_N i₂
        have h3 : southPole ph i₁ < northPole ph i₁ := hS_lt_N i₁
        exact ⟨by linarith, by linarith [hf_hi i₁, hz_ax.1]⟩
      have hhor := (hH_bc (f i₁) (ph.L - z_ax) hLw).1
      have hax := hax_lim z_ax (Or.inr (Or.inr ⟨i₁, hi1_lt, hz_ax⟩))
      have heq_fn : (fun ρ ↦ ρ * partialRho σ (ρ, ph.L - z_ax)) =ᶠ[𝓝[>] 0]
          fun ρ ↦ ρ * partialRho σ (ρ, z_ax) := by
        filter_upwards [self_mem_nhdsWithin] with ρ hρ
        rw [mem_Ioi] at hρ
        rw [hσρ_ref ρ z_ax hρ]
      have h2 : (-2 : ℝ) = 0 := tendsto_nhds_unique (hhor.congr' heq_fn) hax
      norm_num at h2
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exfalso
      have := hN_lt_S (f i₁) (f i₂) h
      linarith
  have hf_le_up : ∀ k : ℕ, ∀ hk : k < N, (f ⟨k, hk⟩).1 ≤ N - 1 - k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have hk' : k < N := by omega
      have hlt : f ⟨k + 1, hk⟩ < f ⟨k, hk'⟩ := hf_anti (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have := ih hk'
      exact Nat.le_sub_of_add_le (by omega)
  have hf_le_dn : ∀ d : ℕ, ∀ hd : d < N, d ≤ (f ⟨N - 1 - d, by omega⟩).1 := by
    intro d hd
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      have hd' : d < N := by omega
      have hlt_idx : (⟨N - 1 - (d + 1), by omega⟩ : Fin N) < ⟨N - 1 - d, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hlt : f ⟨N - 1 - d, by omega⟩ < f ⟨N - 1 - (d + 1), by omega⟩ := hf_anti hlt_idx
      have := ih hd'
      omega
  have hf_eq : ∀ i : Fin N, f i = ⟨N - 1 - i.1, by omega⟩ := fun i ↦ by
    ext
    have hi_lt : i.1 < N := i.isLt
    have hn_pos : 0 < N := ph.hn
    have h1 := hf_le_up i.1 hi_lt
    have h2 := hf_le_dn (N - 1 - i.1) (by omega)
    have hidx : (⟨N - 1 - (N - 1 - i.1), by omega⟩ : Fin N) = i := by ext; dsimp; omega
    rw [hidx] at h2
    have hfi_eta : (⟨i.1, hi_lt⟩ : Fin N) = i := rfl
    rw [hfi_eta] at h1
    dsimp
    omega
  have hS_ref : ∀ i : Fin N, southPole ph ⟨N - 1 - i.1, by omega⟩ = ph.L - northPole ph i := by
    intro i
    let j : Fin N := ⟨N - 1 - i.1, by omega⟩
    have hij : (⟨N - 1 - j.1, by omega⟩ : Fin N) = i := by ext; simp [j]; omega
    have hfi : f i = j := hf_eq i
    have hfj : f j = i := by rw [hf_eq j]; exact hij
    have hlo1 := hf_lo i; rw [hfi] at hlo1
    have hhi2 := hf_hi j; rw [hfj] at hhi2
    linarith
  have hN_ref : ∀ i : Fin N, northPole ph ⟨N - 1 - i.1, by omega⟩ = ph.L - southPole ph i := by
    intro i
    let j : Fin N := ⟨N - 1 - i.1, by omega⟩
    have hij : (⟨N - 1 - j.1, by omega⟩ : Fin N) = i := by ext; simp [j]; omega
    have heq := hS_ref j
    rw [hij] at heq
    linarith
  have hm_sym : ∀ i : Fin N, ph.m i = ph.m ⟨N - 1 - i.1, by omega⟩ := fun i ↦ by
    have h1 := hS_ref i
    have h2 := hN_ref i
    rw [southPole_def, northPole_def] at h1 h2
    linarith
  have hz_sym : ∀ i : Fin N, ph.zc i = ph.L - ph.zc ⟨N - 1 - i.1, by omega⟩ := fun i ↦ by
    have h1 := hS_ref i
    have h2 := hN_ref i
    rw [southPole_def, northPole_def] at h1 h2
    linarith
  have hq_ref_of : (∀ ρ z : ℝ, 0 < ρ →
      partialZ ω (ρ, ph.L - z) * partialRho ω (ρ, ph.L - z) =
        -(partialZ ω (ρ, z) * partialRho ω (ρ, z))) →
      ∀ p ∈ meridionalHalfPlane, q (p.1, ph.L - p.2) = q p := by
    intro hω_prod p hp
    have hp0 : 0 < p.1 := hp
    have hp0_ne : p.1 ≠ 0 := hp0.ne'
    let g : ℝ → ℝ := fun t ↦ q (p.1, ph.L - t) - q (p.1, t)
    have hdiff_line : ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ q (p.1, u)) t := fun t ↦
      hq_cd.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl
        (show (p.1, t) ∈ meridionalHalfPlane from hp0)
    have hderiv0 : ∀ t : ℝ, deriv g t = 0 := fun t ↦ by
      have hd1 : HasDerivAt (fun u ↦ q (p.1, ph.L - u)) (-partialZ q (p.1, ph.L - t)) t := by
        have hc : HasDerivAt (fun u : ℝ ↦ ph.L - u) (-1 : ℝ) t :=
          ((hasDerivAt_const t ph.L).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
        have hcomp := (hdiff_line (ph.L - t)).hasDerivAt.comp t hc
        change HasDerivAt (fun u ↦ q (p.1, ph.L - u)) _ t at hcomp
        refine hcomp.congr_deriv ?_
        rw [partialZ_def]
        ring
      have hd2 : HasDerivAt (fun u ↦ q (p.1, u)) (partialZ q (p.1, t)) t := by
        rw [partialZ_def]
        exact (hdiff_line t).hasDerivAt
      dsimp [g]
      rw [(hd1.fun_sub hd2).deriv]
      rw [isQQuadratureOn_def] at hq_quad
      have hq1 := (hq_quad (p.1, ph.L - t) hp0).2
      have hq2 := (hq_quad (p.1, t) hp0).2
      rw [hq1, hq2, qOneFormZ_def, qOneFormZ_def]
      have hη : wlpEta σ (p.1, ph.L - t) = wlpEta σ (p.1, t) := by
        rw [wlpEta_apply, wlpEta_apply, hσ_ref p.1 t hp0]
      rw [hη, hσz_ref p.1 t hp0, hσρ_ref p.1 t hp0, hω_prod p.1 t hp0]
      dsimp only
      ring
    have hg_diff : Differentiable ℝ g := fun t ↦
      ((hdiff_line (ph.L - t)).comp t
        ((differentiableAt_const ph.L).sub differentiableAt_id)).sub (hdiff_line t)
    have hconst := is_const_of_deriv_eq_zero hg_diff hderiv0 p.2 (ph.L / 2)
    have hmid : g (ph.L / 2) = 0 := by
      dsimp [g]
      rw [show ph.L - ph.L / 2 = ph.L / 2 by ring, sub_self]
    have hgp : g p.2 = 0 := hconst.trans hmid
    exact sub_eq_zero.mp hgp
  have hA_of : (∀ p ∈ meridionalHalfPlane, q (p.1, ph.L - p.2) = q p) →
      ∀ i : Fin N, A i = A ⟨N - 1 - i.1, by omega⟩ := by
    intro hq_ref i
    let j : Fin N := ⟨N - 1 - i.1, by omega⟩
    have hγ_eq : ∀ z ∈ Ioo (southPole ph i) (northPole ph i),
        γH i z = γH j (ph.L - z) := by
      intro z hz
      have hLz : ph.L - z ∈ Ioo (southPole ph j) (northPole ph j) := by
        rw [hS_ref i, hN_ref i]
        exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have hlim1 := hγ_lim i z hz
      have hlim2 := hγ_lim j (ph.L - z) hLz
      have hev : (fun ρ ↦ wlpGamma q σ (ρ, z)) =ᶠ[𝓝[>] 0]
          fun ρ ↦ wlpGamma q σ (ρ, ph.L - z) := by
        filter_upwards [self_mem_nhdsWithin] with ρ hρ
        rw [mem_Ioi] at hρ
        rw [wlpGamma_def, wlpGamma_def, hq_ref (ρ, z) hρ, hσ_ref ρ z hρ]
      exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
    rw [← (harea_eq i).2, ← (harea_eq j).2, horizonArea_def, horizonArea_def]
    have hcongr_ae : ∀ᵐ z ∂volume, z ∈ uIoc (southPole ph i) (northPole ph i) →
        Real.exp (γH i z) = Real.exp (γH j (ph.L - z)) := by
      have hle := (hS_lt_N i).le
      have hne_pt : ∀ᵐ z ∂volume, z ≠ northPole ph i := by
        rw [ae_iff]; simp
      filter_upwards [hne_pt] with z hz_ne hz_mem
      rw [uIoc_of_le hle, mem_Ioc] at hz_mem
      rw [hγ_eq z ⟨hz_mem.1, lt_of_le_of_ne hz_mem.2 hz_ne⟩]
    rw [intervalIntegral.integral_congr_ae hcongr_ae,
      intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (γH j u)) ph.L,
      hS_ref i, hN_ref i]
  have hcyc_ref : ∀ k : ℤ,
      cyclicCenter ph ((N : ℤ) - 1 - k) = ph.L - cyclicCenter ph k ∧
      cyclicMass ph ((N : ℤ) - 1 - k) = cyclicMass ph k := by
    intro k
    have hNpos : (0 : ℤ) < N := Int.natCast_pos.mpr ph.hn
    set r : ℤ := k % (N : ℤ)
    set qk : ℤ := k / (N : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k hNpos.ne'
    have hrN : r < N := Int.emod_lt_of_pos k hNpos
    have hk_eq : k = r + qk * N := by linarith [Int.ediv_mul_add_emod k (N : ℤ)]
    have hk_ref : (N : ℤ) - 1 - k = ((N : ℤ) - 1 - r) + (-qk) * N := by linarith
    have hr_ref0 : 0 ≤ (N : ℤ) - 1 - r := by omega
    have hr_refN : (N : ℤ) - 1 - r < N := by omega
    have hmod_ref : ((N : ℤ) - 1 - k) % (N : ℤ) = (N : ℤ) - 1 - r := by
      rw [hk_ref, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt hr_ref0 hr_refN
    have hdiv_ref : ((N : ℤ) - 1 - k) / (N : ℤ) = -qk := by
      rw [hk_ref, Int.add_mul_ediv_right _ _ hNpos.ne',
        Int.ediv_eq_zero_of_lt hr_ref0 hr_refN, zero_add]
    have hmod_val : cyclicMod ph ((N : ℤ) - 1 - k) =
        ⟨N - 1 - (cyclicMod ph k).1, by omega⟩ := by
      ext
      simp only [cyclicMod, hmod_ref]
      change (((N : ℤ) - 1 - r).toNat) = N - 1 - r.toNat
      omega
    refine ⟨?_, ?_⟩
    · rw [cyclicCenter, cyclicCenter, hmod_val, hdiv_ref]
      have hzc := hz_sym (cyclicMod ph k)
      push_cast
      linarith
    · rw [cyclicMass, cyclicMass, hmod_val, ← hm_sym (cyclicMod ph k)]
  have hc_sym_of : ∀ (s : ℝ) (hlim_eq : ∀ k : ℤ, ∀ z ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)),
      Tendsto (fun ρ ↦ ω (ρ, ph.L - z)) (𝓝[>] 0) (𝓝 (s * c k + 8 * totalAngularMomentum J)))
      (hc_sgn : True),
      ∀ k : ℤ, c ((N : ℤ) - 2 - k) = s * c k + 8 * totalAngularMomentum J := by
    intro s hlim_eq _ k
    have hgap := cyclicNorth_lt_cyclicSouth_succ ph k
    let z : ℝ := ((cyclicCenter ph k + cyclicMass ph k) +
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1))) / 2
    have hz : z ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
        (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)) := by
      dsimp [z]; exact ⟨by linarith, by linarith⟩
    have hLz : ph.L - z ∈ Ioo (cyclicCenter ph ((N : ℤ) - 2 - k) +
        cyclicMass ph ((N : ℤ) - 2 - k))
        (cyclicCenter ph (((N : ℤ) - 2 - k) + 1) -
        cyclicMass ph (((N : ℤ) - 2 - k) + 1)) := by
      have hr1 := hcyc_ref (k + 1)
      have hr0 := hcyc_ref k
      rw [show (N : ℤ) - 1 - (k + 1) = (N : ℤ) - 2 - k by ring] at hr1
      rw [show ((N : ℤ) - 2 - k) + 1 = (N : ℤ) - 1 - k by ring]
      rw [hr1.1, hr1.2, hr0.1, hr0.2]
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    exact tendsto_nhds_unique (hAx_bc ((N : ℤ) - 2 - k) (ph.L - z) hLz).2 (hlim_eq k z hz)
  refine ⟨hm_sym, hz_sym, fun hω_even ↦ ?_, fun hω_odd ↦ ?_⟩
  · have hJT0 : totalAngularMomentum J = 0 := by
      have hper := hω_per 1 (-ph.L / 2) one_pos
      have hev : ω (1, -ph.L / 2 + ph.L) = ω (1, -ph.L / 2) := by
        rw [show -ph.L / 2 + ph.L = 0 + ph.L / 2 by ring,
          show -ph.L / 2 = 0 - ph.L / 2 by ring]
        exact hω_even 1 (ph.L / 2)
      linarith
    have hω_ref : ∀ ρ z : ℝ, 0 < ρ → ω (ρ, ph.L - z) = ω (ρ, z) := fun ρ z hρ ↦ by
      rw [show ph.L - z = -z + ph.L by ring, hω_per ρ (-z) hρ, hJT0, mul_zero, add_zero]
      simpa [zero_add, zero_sub] using hω_even ρ (-z)
    have hωρ_ref : ∀ ρ z : ℝ, 0 < ρ → partialRho ω (ρ, ph.L - z) = partialRho ω (ρ, z) :=
      fun ρ z hρ ↦ by
        rw [partialRho_def, partialRho_def]; dsimp only
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [eventually_gt_nhds hρ] with r hr
        exact hω_ref r z hr
    have hωz_ref : ∀ ρ z : ℝ, 0 < ρ → partialZ ω (ρ, ph.L - z) = -partialZ ω (ρ, z) :=
      fun ρ z hρ ↦ by
        rw [partialZ_def, partialZ_def]; dsimp only
        have h1 : deriv (fun t ↦ ω (ρ, ph.L - t)) z = -deriv (fun t ↦ ω (ρ, t)) (ph.L - z) := by
          simpa using deriv_comp_const_sub (fun t ↦ ω (ρ, t)) ph.L z
        have hfun : (fun t ↦ ω (ρ, ph.L - t)) = fun t ↦ ω (ρ, t) :=
          funext fun t ↦ hω_ref ρ t hρ
        rw [hfun] at h1
        linarith
    have hq_ref := hq_ref_of fun ρ z hρ ↦ by rw [hωz_ref ρ z hρ, hωρ_ref ρ z hρ]; ring
    have hc_sym : ∀ k : ℤ, c ((N : ℤ) - 2 - k) = c k := fun k ↦ by
      have hc := hc_sym_of 1 (fun k z hz ↦ by
        have hev : (fun ρ ↦ ω (ρ, ph.L - z)) =ᶠ[𝓝[>] 0] fun ρ ↦ ω (ρ, z) := by
          filter_upwards [self_mem_nhdsWithin] with ρ hρ
          rw [mem_Ioi] at hρ
          exact hω_ref ρ z hρ
        simpa [hJT0] using (hAx_bc k z hz).2.congr' hev.symm) trivial k
      simpa [hJT0] using hc
    refine ⟨hJT0, hq_ref, hc_sym, hA_of hq_ref, fun i ↦ ?_⟩
    let j : Fin N := ⟨N - 1 - i.1, by omega⟩
    have hjz : (j : ℤ) = (N : ℤ) - 1 - (i : ℤ) := by
      have h_le : i.1 ≤ N - 1 := by have := i.isLt; omega
      change ((N - 1 - i.1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub h_le, Nat.cast_sub ph.hn, Nat.cast_one]
    have h1 : c (j : ℤ) = c ((i : ℤ) - 1) := by
      have := hc_sym ((i : ℤ) - 1)
      have hidx : (N : ℤ) - 2 - ((i : ℤ) - 1) = (j : ℤ) := by rw [hjz]; ring
      rwa [hidx] at this
    have h2 : c ((j : ℤ) - 1) = c (i : ℤ) := by
      have := hc_sym (i : ℤ)
      have hidx : (N : ℤ) - 2 - (i : ℤ) = (j : ℤ) - 1 := by rw [hjz]; ring
      rwa [hidx] at this
    rw [hJ_eq i, hJ_eq j, h1, h2]
    ring
  · have hω_ref : ∀ ρ z : ℝ, 0 < ρ →
        ω (ρ, ph.L - z) = -ω (ρ, z) + 8 * totalAngularMomentum J := fun ρ z hρ ↦ by
      rw [show ph.L - z = -z + ph.L by ring, hω_per ρ (-z) hρ]
      have hod := hω_odd ρ z
      rw [zero_add, zero_sub] at hod
      linarith
    have hωρ_ref : ∀ ρ z : ℝ, 0 < ρ → partialRho ω (ρ, ph.L - z) = -partialRho ω (ρ, z) :=
      fun ρ z hρ ↦ by
        rw [partialRho_def, partialRho_def]; dsimp only
        have hfun : (fun r ↦ ω (r, ph.L - z)) =ᶠ[𝓝 ρ]
            fun r ↦ -ω (r, z) + 8 * totalAngularMomentum J := by
          filter_upwards [eventually_gt_nhds hρ] with r hr
          exact hω_ref r z hr
        rw [hfun.deriv_eq]
        have hd : DifferentiableAt ℝ (fun r ↦ ω (r, z)) ρ :=
          hω_cd.differentiableAt_fst isOpen_meridionalHalfPlane (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
            (show (ρ, z) ∈ meridionalHalfPlane from hρ)
        simp [hd]
    have hωz_ref : ∀ ρ z : ℝ, 0 < ρ → partialZ ω (ρ, ph.L - z) = partialZ ω (ρ, z) :=
      fun ρ z hρ ↦ by
        rw [partialZ_def, partialZ_def]; dsimp only
        have h1 : deriv (fun t ↦ ω (ρ, ph.L - t)) z = -deriv (fun t ↦ ω (ρ, t)) (ph.L - z) := by
          simpa using deriv_comp_const_sub (fun t ↦ ω (ρ, t)) ph.L z
        have hfun : (fun t ↦ ω (ρ, ph.L - t)) =
            fun t ↦ -ω (ρ, t) + 8 * totalAngularMomentum J :=
          funext fun t ↦ hω_ref ρ t hρ
        rw [hfun] at h1
        have hd : DifferentiableAt ℝ (fun t ↦ ω (ρ, t)) z :=
          hω_cd.differentiableAt_snd isOpen_meridionalHalfPlane (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
            (show (ρ, z) ∈ meridionalHalfPlane from hρ)
        have hder : deriv (fun t ↦ -ω (ρ, t) + 8 * totalAngularMomentum J) z =
            -deriv (fun t ↦ ω (ρ, t)) z :=
          ((hd.hasDerivAt.neg.add_const (8 * totalAngularMomentum J)).deriv).trans (by ring)
        linarith
    have hq_ref := hq_ref_of fun ρ z hρ ↦ by rw [hωz_ref ρ z hρ, hωρ_ref ρ z hρ]; ring
    have hc_sym : ∀ k : ℤ, c ((N : ℤ) - 2 - k) = -c k + 8 * totalAngularMomentum J := fun k ↦ by
      have hc := hc_sym_of (-1) (fun k z hz ↦ by
        have hev : (fun ρ ↦ ω (ρ, ph.L - z)) =ᶠ[𝓝[>] 0]
            fun ρ ↦ -ω (ρ, z) + 8 * totalAngularMomentum J := by
          filter_upwards [self_mem_nhdsWithin] with ρ hρ
          rw [mem_Ioi] at hρ
          exact hω_ref ρ z hρ
        simpa [neg_one_mul] using
          (((hAx_bc k z hz).2.neg).add_const (8 * totalAngularMomentum J)).congr' hev.symm)
        trivial k
      simpa [neg_one_mul] using hc
    refine ⟨hq_ref, hc_sym, hA_of hq_ref, fun i ↦ ?_⟩
    let j : Fin N := ⟨N - 1 - i.1, by omega⟩
    have hjz : (j : ℤ) = (N : ℤ) - 1 - (i : ℤ) := by
      have h_le : i.1 ≤ N - 1 := by have := i.isLt; omega
      change ((N - 1 - i.1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub h_le, Nat.cast_sub ph.hn, Nat.cast_one]
    have h1 : c (j : ℤ) = -c ((i : ℤ) - 1) + 8 * totalAngularMomentum J := by
      have := hc_sym ((i : ℤ) - 1)
      have hidx : (N : ℤ) - 2 - ((i : ℤ) - 1) = (j : ℤ) := by rw [hjz]; ring
      rwa [hidx] at this
    have h2 : c ((j : ℤ) - 1) = -c (i : ℤ) + 8 * totalAngularMomentum J := by
      have := hc_sym (i : ℤ)
      have hidx : (N : ℤ) - 2 - (i : ℤ) = (j : ℤ) - 1 := by rw [hjz]; ring
      rwa [hidx] at this
    rw [hJ_eq i, hJ_eq j, h1, h2]
    ring

/-- **Equidistant horizon centers (`:315`)**: if reflections across all centers preserve the
periodic horizon chain (`m_{k+1} = m_{k-1}` and `gap_{k} = gap_{k-1}`), then all consecutive
center spacings are equal: `cyclicCenter ph (k + 1) - cyclicCenter ph k = L / N` for all `k`. -/
theorem equidistant_centers_of_center_reflections {N : ℕ} (ph : PeriodicHorizons N)
    (hgap : ∀ k : ℤ,
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)) -
        (cyclicCenter ph k + cyclicMass ph k) =
      (cyclicCenter ph k - cyclicMass ph k) -
        (cyclicCenter ph (k - 1) + cyclicMass ph (k - 1)))
    (hm : ∀ k : ℤ, cyclicMass ph (k + 1) = cyclicMass ph (k - 1)) :
    ∀ k : ℤ, cyclicCenter ph (k + 1) - cyclicCenter ph k = ph.L / N := by
  have hd_step : ∀ k : ℤ,
      cyclicCenter ph (k + 1) - cyclicCenter ph k =
        cyclicCenter ph k - cyclicCenter ph (k - 1) := fun k ↦ by
    have hg := hgap k
    have hmm := hm k
    linarith
  have hd_const : ∀ k : ℤ,
      cyclicCenter ph (k + 1) - cyclicCenter ph k =
        cyclicCenter ph 1 - cyclicCenter ph 0 := by
    have hnat : ∀ n : ℕ,
        cyclicCenter ph (n + 1) - cyclicCenter ph n =
          cyclicCenter ph 1 - cyclicCenter ph 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := hd_step ((n : ℤ) + 1)
        have heq1 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 1 + 1 := by push_cast; ring
        have heq2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
        have heq3 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
        rw [heq1, heq2]
        rw [heq3] at hstep
        linarith
    have hneg : ∀ n : ℕ,
        cyclicCenter ph (-(n : ℤ) + 1) - cyclicCenter ph (-(n : ℤ)) =
          cyclicCenter ph 1 - cyclicCenter ph 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := hd_step (-(n : ℤ))
        have heq : (-(↑(n + 1) : ℤ) + 1) = -(n : ℤ) := by push_cast; ring
        have heq2 : (-(↑(n + 1) : ℤ)) = -(n : ℤ) - 1 := by push_cast; ring
        rw [heq, heq2]
        linarith
    intro k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hnat n
    · exact hneg n
  have hsum : ∑ i : Fin N, (cyclicCenter ph ((i : ℤ) + 1) - cyclicCenter ph (i : ℤ)) = ph.L := by
    have htel : ∑ i : Fin N, (cyclicCenter ph ((i : ℤ) + 1) - cyclicCenter ph (i : ℤ)) =
        cyclicCenter ph (N : ℤ) - cyclicCenter ph 0 := by
      have hfn : ∑ i : Fin N, (cyclicCenter ph ((i : ℤ) + 1) - cyclicCenter ph (i : ℤ)) =
          ∑ i ∈ Finset.range N,
            (cyclicCenter ph ((i + 1 : ℕ) : ℤ) - cyclicCenter ph (i : ℤ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ cyclicCenter ph ((i : ℤ) + 1) -
          cyclicCenter ph (i : ℤ)) N]
        exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
      rw [hfn, Finset.sum_range_sub (fun i : ℕ ↦ cyclicCenter ph (i : ℤ))]
      simp
    rw [htel, show (N : ℤ) = (0 : ℤ) + N by ring, cyclicCenter_add_period]
    ring
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ph.hn.ne'
  have hmul : (N : ℝ) * (cyclicCenter ph 1 - cyclicCenter ph 0) = ph.L := by
    calc (N : ℝ) * (cyclicCenter ph 1 - cyclicCenter ph 0)
        = ∑ _i : Fin N, (cyclicCenter ph 1 - cyclicCenter ph 0) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ∑ i : Fin N, (cyclicCenter ph ((i : ℤ) + 1) - cyclicCenter ph (i : ℤ)) :=
          Finset.sum_congr rfl fun i _ ↦ (hd_const i).symm
      _ = ph.L := hsum
  intro k
  rw [hd_const k]
  exact (eq_div_iff hN0).mpr (by linarith)

/-- Equal co-rotating spins (`:315`): if `ω` is shifted-odd around every center $z_k$
with constant jump $c_{k+1} - c_k = c_k - c_{k-1}$, then all horizon angular momenta $J_i$ are
equal. -/
theorem equal_spins_of_center_shifted_odd {N : ℕ} (ph : PeriodicHorizons N)
    {c : ℤ → ℝ} {J : Fin N → ℝ}
    (hJ : ∀ i : Fin N, J i = (c (i : ℤ) - c ((i : ℤ) - 1)) / 8)
    (hstep : ∀ k : ℤ, c (k + 1) - c k = c k - c (k - 1)) :
    ∀ i : Fin N, J i = J ⟨0, ph.hn⟩ := by
  have hnat : ∀ n : ℕ, c (n : ℤ) - c ((n : ℤ) - 1) = c 0 - c (-1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hstep (n : ℤ)
      have heq1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      rw [heq1, add_sub_cancel_right]
      linarith
  intro i
  rw [hJ i, hJ ⟨0, ph.hn⟩]
  simp [hnat i.1]

/-- Alternating spins (`:315`): if $\omega$ is even with respect to every axis midpoint
$\mathcal{A}_k$ (so reflection across $\mathcal{A}_k$ swaps $c_{k-1}$ and $c_{k+1}$), then
$J_{i+1} = -J_i$, and for odd $N$ periodicity forces $J_i = 0$ for all $i$. -/
theorem alternating_spins_of_midpoint_even {N : ℕ} (ph : PeriodicHorizons N)
    {c : ℤ → ℝ} {J : Fin N → ℝ}
    (hJ : ∀ i : Fin N, J i = (c (i : ℤ) - c ((i : ℤ) - 1)) / 8)
    (hc_per : ∀ k : ℤ, c (k + N) = c k + 8 * totalAngularMomentum J)
    (heven : ∀ k : ℤ, c (k + 1) = c (k - 1)) :
    (∀ k : ℤ, (c (k + 1) - c k) = -(c k - c (k - 1))) ∧
      (Odd N → totalAngularMomentum J = 0 ∧ ∀ i : Fin N, J i = 0) := by
  have halt : ∀ k : ℤ, c (k + 1) - c k = -(c k - c (k - 1)) := fun k ↦ by
    have := heven k
    linarith
  refine ⟨halt, fun hodd ↦ ?_⟩
  have h2 : ∀ k : ℤ, c (k + 2) = c k := fun k ↦ by
    have := heven (k + 1)
    rwa [show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by ring] at this
  have h2m : ∀ (m : ℕ) (k : ℤ), c (k + (2 * m : ℕ)) = c k := fun m k ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show k + ((2 * (m + 1) : ℕ) : ℤ) = (k + ((2 * m : ℕ) : ℤ)) + 2 by push_cast; ring,
        h2, ih]
  obtain ⟨m, rfl⟩ := hodd
  have hper0 := hc_per 0
  have hper1 := hc_per 1
  have hm0 := h2m m 1
  have hm1 : c (1 + ((2 * m + 1 : ℕ) : ℤ)) = c (2 * m + 2) := by push_cast; ring_nf
  have hJT : totalAngularMomentum J = 0 := by
    have h0 : c (0 + ((2 * m + 1 : ℕ) : ℤ)) = c 1 := by
      have := h2m m 1
      rwa [show 1 + ((2 * m : ℕ) : ℤ) = 0 + ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring] at this
    have h1 : c (1 + ((2 * m + 1 : ℕ) : ℤ)) = c 0 := by
      have := h2m (m + 1) 0
      rwa [show 0 + ((2 * (m + 1) : ℕ) : ℤ) = 1 + ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring] at this
    push_cast at hper0 hper1 h0 h1
    linarith
  have hc_eq : c 1 = c 0 := by
    have h0 : c (0 + ((2 * m + 1 : ℕ) : ℤ)) = c 1 := by
      have := h2m m 1
      rwa [show 1 + ((2 * m : ℕ) : ℤ) = 0 + ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring] at this
    push_cast at hper0 h0
    linarith [hper0, hJT]
  have hdiff0 : ∀ k : ℤ, c k - c (k - 1) = 0 := by
    have h2' : ∀ k : ℤ, c (k + 1) - c k = 0 := by
      have hpos : ∀ n : ℕ, c ((n : ℤ) + 1) - c (n : ℤ) = 0 := fun n ↦ by
        induction n with
        | zero => simp [hc_eq]
        | succ n ih =>
          have hs := halt ((n : ℤ) + 1)
          have heq1 : ((n + 1 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 1 := by push_cast; ring
          have heq2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
          rw [add_sub_cancel_right] at hs
          rw [heq1, heq2]
          linarith
      intro k
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · exact hpos n
      · have hneg : ∀ t : ℕ, c (-(t : ℤ) + 1) - c (-(t : ℤ)) = 0 := fun t ↦ by
          induction t with
          | zero => simp [hc_eq]
          | succ t iht =>
            have := halt (-(t : ℤ))
            have heq1 : (-(↑(t + 1) : ℤ) + 1) = -(t : ℤ) := by push_cast; ring
            have heq2 : (-(↑(t + 1) : ℤ)) = -(t : ℤ) - 1 := by push_cast; ring
            rw [heq1, heq2]
            linarith
        exact hneg n
    intro k
    simpa [sub_add_cancel] using h2' (k - 1)
  refine ⟨hJT, fun i ↦ ?_⟩
  rw [hJ i, hdiff0 (i : ℤ), zero_div]

end ParityConstraints

/-! ### 5. Intended-Domain Non-Vacuity Witnesses (N = 2) -/

section NonVacuity

/-- Concrete non-degenerate $N = 2$ symmetric horizon configuration with period $L = 8$,
centers $z_0 = -2, z_1 = 2$, and half-lengths $m_0 = m_1 = 1$. -/
def periodicHorizonsTwoWitness : PeriodicHorizons 2 where
  hn := by norm_num
  L := 8
  hL := by norm_num
  m := ![1, 1]
  hm := fun i ↦ by fin_cases i <;> norm_num
  zc := ![-2, 2]
  hordered := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  hwrap := by norm_num

theorem periodicHorizons_two_witness_poles :
    southPole periodicHorizonsTwoWitness 0 = -3 ∧
    northPole periodicHorizonsTwoWitness 0 = -1 ∧
    southPole periodicHorizonsTwoWitness 1 = 1 ∧
    northPole periodicHorizonsTwoWitness 1 = 3 ∧
    axisLeft periodicHorizonsTwoWitness 0 = -1 ∧
    axisRight periodicHorizonsTwoWitness 0 = 1 := by
  have h0 : axisRight periodicHorizonsTwoWitness 0 =
      southPole periodicHorizonsTwoWitness ⟨1, by decide⟩ :=
    axisRight_lt periodicHorizonsTwoWitness (by decide)
  rw [h0]
  simp [periodicHorizonsTwoWitness, southPole_def, northPole_def, axisLeft_def]
  norm_num

@[simp]
theorem periodicHorizons_two_witness_L : periodicHorizonsTwoWitness.L = 8 := by rfl

@[simp]
theorem periodicHorizons_two_witness_m (i : Fin 2) :
    periodicHorizonsTwoWitness.m i = 1 := by
  fin_cases i <;> rfl

@[simp]
theorem periodicHorizons_two_witness_zc_zero :
    periodicHorizonsTwoWitness.zc 0 = -2 := by rfl

@[simp]
theorem periodicHorizons_two_witness_zc_one :
    periodicHorizonsTwoWitness.zc 1 = 2 := by rfl

theorem cyclicMod_periodicHorizons_two_witness_even {k : ℤ} (hk : k % 2 = 0) :
    cyclicMod periodicHorizonsTwoWitness k = 0 := by
  ext; simp [cyclicMod, hk]

theorem cyclicMod_periodicHorizons_two_witness_odd {k : ℤ} (hk : k % 2 = 1) :
    cyclicMod periodicHorizonsTwoWitness k = 1 := by
  ext; simp [cyclicMod, hk]

theorem cyclicMass_periodicHorizons_two_witness (k : ℤ) :
    cyclicMass periodicHorizonsTwoWitness k = 1 := by
  rw [cyclicMass_def, periodicHorizons_two_witness_m]

theorem cyclicCenter_periodicHorizons_two_witness_even {k : ℤ} (hk : k % 2 = 0) :
    cyclicCenter periodicHorizonsTwoWitness k = -2 + ((k / 2 : ℤ) : ℝ) * 8 := by
  rw [cyclicCenter_def, cyclicMod_periodicHorizons_two_witness_even hk]
  simp

theorem cyclicCenter_periodicHorizons_two_witness_odd {k : ℤ} (hk : k % 2 = 1) :
    cyclicCenter periodicHorizonsTwoWitness k = 2 + ((k / 2 : ℤ) : ℝ) * 8 := by
  rw [cyclicCenter_def, cyclicMod_periodicHorizons_two_witness_odd hk]
  simp

end NonVacuity

end Papers.arxiv_2602_22501

end
