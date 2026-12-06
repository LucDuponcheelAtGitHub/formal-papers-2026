module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar, "Sustainable and Optimal
   Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch Model
   with Bang-Bang and Singular Control", arXiv:2601.20563, https://arxiv.org/abs/2601.20563.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Nonautonomous.Compartmental.Saturation
public import Papers.arxiv_2601_20563.Model

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Beverton–Holt Inter-Seasonal Recruitment, Persistence Threshold, and Bifurcation Limits

This module formalizes the discrete-time inter-seasonal Beverton–Holt population dynamics,
equilibrium and asymptotic persistence analysis (`F * r > 1`), and extreme-parameter bifurcation
limits of Dinesh Kumar, *Sustainable and Optimal Harvesting in a Seasonally Harvested Fishery
with a Marine Protected Area: A Two-Patch Model with Bang-Bang and Singular Control*
(`arXiv:2601.20563`, Sections 2–3).

## Main declarations

- `bevertonHoltRecurrence`, `seasonalPopulation`: the inter-seasonal Beverton–Holt map
  `x ↦ (α * x) / (1 + β * x)` (expressed via `Dynamics.Compartmental.bevertonHolt`) and its
  discrete-time trajectory `x(k)`.
- `seasonalPopulation_eq_geomSum`, `seasonalPopulation_eq_closedForm`,
  `seasonalPopulation_eq_one`: explicit closed-form `k`-step formulas for `α ≠ 1` and `α = 1`.
- `bevertonHoltRecurrence_fixedPoint_iff`, `tendsto_seasonalPopulation_zero_of_lt_one`,
  `tendsto_seasonalPopulation_zero_of_eq_one`, `tendsto_seasonalPopulation_equilibrium_of_gt_one`,
  `persistence_iff_survivalFactor_mul_gt_one`: extinction (`0 < F * r ≤ 1`) versus convergence
  to the positive equilibrium `E₂^h = (F * r - 1) / β` (`F * r > 1`).
- `tendsto_survivalFactor_reserve_zero`, `tendsto_survivalFactor_reserve_one`,
  `tendsto_survivalFactor_effort_zero`, `tendsto_survivalFactor_effort_atTop`,
  `reserve_zero_persistence_iff_effort`, `reserve_zero_persistence_iff_season`,
  `large_effort_persistence_iff_season`, `large_effort_persistence_of_reserve_gt_threshold`:
  rigorous proofs of all four extreme-parameter limits in Table 1 and the asymptotic reserve
  threshold of Section 3.1.

## Source correspondence

- `\label{mpaSolution}`, `\label{mpaCondition}` (Section 2, lines 184–205):
  `bevertonHoltRecurrence`, `seasonalPopulation`, `seasonalPopulation_eq_closedForm`,
  `bevertonHoltRecurrence_fixedPoint_iff`, `tendsto_seasonalPopulation_zero_of_lt_one`,
  `tendsto_seasonalPopulation_equilibrium_of_gt_one`,
  `persistence_iff_survivalFactor_mul_gt_one`.
- `\label{tab:extreme_cases}` (Section 2, Table 1, lines 210–228) & Section 3.1 (lines 280–295):
  `tendsto_survivalFactor_reserve_zero`, `tendsto_survivalFactor_reserve_one`,
  `tendsto_survivalFactor_effort_zero`, `tendsto_survivalFactor_effort_atTop`,
  `reserve_zero_persistence_iff_effort`, `reserve_zero_persistence_iff_season`,
  `large_effort_persistence_iff_season`, `large_effort_persistence_of_reserve_gt_threshold`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2601_20563

/-! ### Discrete Beverton–Holt recurrence and closed-form solution -/

/-- The discrete-time Beverton–Holt recurrence map `x ↦ x * bevertonHolt α β 1 x = α x / (1 + β x)`.
-/
noncomputable def bevertonHoltRecurrence (α β x : ℝ) : ℝ :=
  x * PaperLib.Dynamics.Compartmental.bevertonHolt α β 1 x

/-- Algebraic identity `bevertonHoltRecurrence α β x = (α * x) / (1 + β * x)`. -/
theorem bevertonHoltRecurrence_eq_div (α β x : ℝ) :
    bevertonHoltRecurrence α β x = (α * x) / (1 + β * x) := by
  simp only [bevertonHoltRecurrence, PaperLib.Dynamics.Compartmental.bevertonHolt_def, div_one]
  ring

/-- `bevertonHoltRecurrence` vanishes at `x = 0`. -/
@[simp, grind =]
theorem bevertonHoltRecurrence_zero (α β : ℝ) :
    bevertonHoltRecurrence α β 0 = 0 := by
  simp [bevertonHoltRecurrence]

/-- Positivity of `bevertonHoltRecurrence` for `α > 0`, `β ≥ 0`, `x > 0`. -/
theorem bevertonHoltRecurrence_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hx : 0 < x) :
    0 < bevertonHoltRecurrence α β x :=
  mul_pos hx (PaperLib.Dynamics.Compartmental.bevertonHolt_pos hα hβ zero_lt_one hx.le)

/-- Nonnegativity of `bevertonHoltRecurrence` for `α ≥ 0`, `β ≥ 0`, `x ≥ 0`. -/
theorem bevertonHoltRecurrence_nonneg {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    0 ≤ bevertonHoltRecurrence α β x :=
  mul_nonneg hx (PaperLib.Dynamics.Compartmental.bevertonHolt_nonneg hα hβ zero_lt_one hx)

/-- Discrete-time seasonal population sequence `x(k)` generated by iterating
`bevertonHoltRecurrence α β` from initial stock `x₀`. -/
noncomputable def seasonalPopulation (α β x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => bevertonHoltRecurrence α β (seasonalPopulation α β x₀ k)

/-- Initial population `seasonalPopulation α β x₀ 0 = x₀`. -/
@[simp, grind =]
theorem seasonalPopulation_zero (α β x₀ : ℝ) :
    seasonalPopulation α β x₀ 0 = x₀ := rfl

/-- Step relation `seasonalPopulation α β x₀ (k + 1) = bevertonHoltRecurrence α β (x k)`. -/
@[simp, grind =]
theorem seasonalPopulation_succ (α β x₀ : ℝ) (k : ℕ) :
    seasonalPopulation α β x₀ (k + 1) =
      bevertonHoltRecurrence α β (seasonalPopulation α β x₀ k) := rfl

/-- `seasonalPopulation` remains nonnegative for all `k` when `α ≥ 0`, `β ≥ 0`, `x₀ ≥ 0`. -/
theorem seasonalPopulation_nonneg {α β x₀ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx₀ : 0 ≤ x₀) :
    ∀ k : ℕ, 0 ≤ seasonalPopulation α β x₀ k
  | 0 => hx₀
  | k + 1 => bevertonHoltRecurrence_nonneg hα hβ (seasonalPopulation_nonneg hα hβ hx₀ k)

/-- `seasonalPopulation` remains strictly positive for all `k` when `α > 0`, `β ≥ 0`, `x₀ > 0`. -/
theorem seasonalPopulation_pos {α β x₀ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hx₀ : 0 < x₀) :
    ∀ k : ℕ, 0 < seasonalPopulation α β x₀ k
  | 0 => hx₀
  | k + 1 => bevertonHoltRecurrence_pos hα hβ (seasonalPopulation_pos hα hβ hx₀ k)

/-- Geometric-sum closed form (`line 193`):
`x(k) = (α^k * x₀) / (1 + β * (∑ j ∈ Finset.range k, α^j) * x₀)`. -/
theorem seasonalPopulation_eq_geomSum {α β x₀ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx₀ : 0 ≤ x₀) :
    ∀ k : ℕ, seasonalPopulation α β x₀ k =
      (α ^ k * x₀) / (1 + β * (∑ j ∈ Finset.range k, α ^ j) * x₀)
  | 0 => by simp
  | k + 1 => by
      rw [seasonalPopulation_succ, bevertonHoltRecurrence_eq_div,
        seasonalPopulation_eq_geomSum hα hβ hx₀ k, Finset.sum_range_succ]
      have hs : 0 ≤ ∑ j ∈ Finset.range k, α ^ j :=
        Finset.sum_nonneg fun j _ ↦ pow_nonneg hα j
      have hd1 : 1 + β * (∑ j ∈ Finset.range k, α ^ j) * x₀ ≠ 0 := by positivity
      have hd2 : 1 + β * ((∑ j ∈ Finset.range k, α ^ j) + α ^ k) * x₀ ≠ 0 := by positivity
      field

/-- Closed-form `k`-th iterate for `α ≠ 1` (`\label{mpaSolution}`, line 193):
`x(k) = (α^k * x₀) / (1 + β * ((1 - α^k) / (1 - α)) * x₀)`. -/
theorem seasonalPopulation_eq_closedForm {α β x₀ : ℝ} (hα : 0 ≤ α) (hα1 : α ≠ 1)
    (hβ : 0 ≤ β) (hx₀ : 0 ≤ x₀) (k : ℕ) :
    seasonalPopulation α β x₀ k =
      (α ^ k * x₀) / (1 + β * ((1 - α ^ k) / (1 - α)) * x₀) := by
  rw [seasonalPopulation_eq_geomSum hα hβ hx₀ k, geom_sum_eq hα1 k]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hneg : (α ^ k - 1) / (α - 1) = (1 - α ^ k) / (1 - α) := by
    field
  rw [hneg]

/-- Closed-form `k`-th iterate at the critical threshold `α = 1`:
`x(k) = x₀ / (1 + k * β * x₀)`. -/
theorem seasonalPopulation_eq_one {β x₀ : ℝ} (hβ : 0 ≤ β) (hx₀ : 0 ≤ x₀) (k : ℕ) :
    seasonalPopulation 1 β x₀ k = x₀ / (1 + (k : ℝ) * β * x₀) := by
  rw [seasonalPopulation_eq_geomSum zero_le_one hβ hx₀ k]
  simp [mul_comm]

/-! ### Equilibria and asymptotic persistence criterion (`F * r > 1`) -/

/-- Classification of nonnegative equilibria (`line 191` and `line 268`): for `β > 0` and `x ≥ 0`,
`bevertonHoltRecurrence α β x = x` holds if and only if `x = 0` or (`α > 1` and `x = (α - 1) / β`).
-/
theorem bevertonHoltRecurrence_fixedPoint_iff {α β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    bevertonHoltRecurrence α β x = x ↔ x = 0 ∨ (1 < α ∧ x = (α - 1) / β) := by
  rw [bevertonHoltRecurrence_eq_div]
  have hden : 1 + β * x ≠ 0 := by positivity
  rw [div_eq_iff hden]
  constructor
  · intro h
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hα_eq : α = 1 + β * x := by
        apply mul_right_cancel₀ hx0
        linarith
      refine ⟨by linarith [mul_pos hβ hx_pos], ?_⟩
      rw [hα_eq]
      field
  · rintro (rfl | ⟨_, rfl⟩)
    · ring
    · field

/-- Subcritical extinction (`0 ≤ α < 1`, line 195): `x(k) → 0` as `k → ∞`. -/
theorem tendsto_seasonalPopulation_zero_of_lt_one {α β x₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 0 ≤ β) (hx₀ : 0 ≤ x₀) :
    Tendsto (seasonalPopulation α β x₀) atTop (nhds 0) := by
  have hbound : ∀ k : ℕ, 0 ≤ seasonalPopulation α β x₀ k ∧
      seasonalPopulation α β x₀ k ≤ α ^ k * x₀ := by
    intro k
    refine ⟨seasonalPopulation_nonneg hα0 hβ hx₀ k, ?_⟩
    rw [seasonalPopulation_eq_geomSum hα0 hβ hx₀ k]
    have hs : 0 ≤ ∑ j ∈ Finset.range k, α ^ j := Finset.sum_nonneg fun j _ ↦ pow_nonneg hα0 j
    exact div_le_self (mul_nonneg (pow_nonneg hα0 k) hx₀)
      (by linarith [mul_nonneg hβ (mul_nonneg hs hx₀)])
  have hlim : Tendsto (fun k : ℕ ↦ α ^ k * x₀) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const x₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ (hbound k).1) (fun k ↦ (hbound k).2)

/-- Critical threshold extinction (`α = 1`, `β > 0`): `x(k) = x₀ / (1 + k β x₀) → 0` as `k → ∞`.
-/
theorem tendsto_seasonalPopulation_zero_of_eq_one {β x₀ : ℝ} (hβ : 0 < β) (hx₀ : 0 ≤ x₀) :
    Tendsto (seasonalPopulation 1 β x₀) atTop (nhds 0) := by
  by_cases hx0 : x₀ = 0
  · subst hx0
    have hzero : seasonalPopulation 1 β 0 = fun _ ↦ 0 := by
      ext k
      simp [seasonalPopulation_eq_one hβ.le le_rfl]
    rw [hzero]
    exact tendsto_const_nhds
  · have hx_pos : 0 < x₀ := lt_of_le_of_ne hx₀ (Ne.symm hx0)
    have hrew : seasonalPopulation 1 β x₀ = fun k : ℕ ↦ x₀ / (1 + (k : ℝ) * (β * x₀)) := by
      ext k
      rw [seasonalPopulation_eq_one hβ.le hx₀]
      ring
    rw [hrew]
    have hden : Tendsto (fun k : ℕ ↦ 1 + (k : ℝ) * (β * x₀)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos hβ hx_pos))
    simpa using tendsto_const_nhds.div_atTop hden

/-- Supercritical persistence (`α > 1`, line 196): for `β > 0` and `x₀ > 0`, `x(k)` converges to
the positive equilibrium `E₂^h = (α - 1) / β`. -/
theorem tendsto_seasonalPopulation_equilibrium_of_gt_one {α β x₀ : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hx₀ : 0 < x₀) :
    Tendsto (seasonalPopulation α β x₀) atTop (nhds ((α - 1) / β)) := by
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α ≠ 1 := ne_of_gt hα
  have hα_inv_nonneg : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0
  have hα_inv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hrew : seasonalPopulation α β x₀ =
      fun k : ℕ ↦ x₀ / ((α⁻¹) ^ k + β * ((1 - (α⁻¹) ^ k) / (α - 1)) * x₀) := by
    ext k
    rw [seasonalPopulation_eq_closedForm hα0 hα1 hβ.le hx₀.le k]
    have hαk : α ^ k ≠ 0 := pow_ne_zero k (by linarith)
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    have hsum_nonneg : 0 ≤ (1 - α ^ k) / (1 - α) := by
      have heq_quot : (1 - α ^ k) / (1 - α) = (α ^ k - 1) / (α - 1) := by
        field
      rw [heq_quot, ← geom_sum_eq hα1 k]
      exact Finset.sum_nonneg fun j _ ↦ pow_nonneg hα0 j
    have hsum_inv_nonneg : 0 ≤ (1 - (α⁻¹) ^ k) / (α - 1) := by
      have h1 : 1 ≤ α ^ k := one_le_pow₀ hα.le
      have h2 : (α⁻¹) ^ k ≤ 1 := pow_le_one₀ hα_inv_nonneg hα_inv_lt.le
      exact div_nonneg (by linarith) (by linarith)
    have hd1 : 1 + β * ((1 - α ^ k) / (1 - α)) * x₀ ≠ 0 := by positivity
    have hd2 : (α⁻¹) ^ k + β * ((1 - (α⁻¹) ^ k) / (α - 1)) * x₀ ≠ 0 := by
      have : 0 < (α⁻¹) ^ k := pow_pos (inv_pos.mpr (by linarith)) k
      positivity
    rw [div_eq_div_iff hd1 hd2, inv_pow]
    field
  rw [hrew]
  have hpow : Tendsto (fun k : ℕ ↦ (α⁻¹) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα_inv_nonneg hα_inv_lt
  have hden_lim : Tendsto (fun k : ℕ ↦ (α⁻¹) ^ k + β * ((1 - (α⁻¹) ^ k) / (α - 1)) * x₀)
      atTop (nhds (0 + β * ((1 - 0) / (α - 1)) * x₀)) :=
    hpow.add (((tendsto_const_nhds.sub hpow).div_const (α - 1)).const_mul β |>.mul_const x₀)
  have hden_pos : 0 < 0 + β * ((1 - 0) / (α - 1)) * x₀ := by
    have : 0 < α - 1 := by linarith
    positivity
  have hdiv := (tendsto_const_nhds (x := x₀)).div hden_lim hden_pos.ne'
  convert hdiv using 1
  congr 1
  have : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  field

/-- Necessary and sufficient condition for long-term population persistence (`\label{mpaCondition}`,
line 198): for `F > 0`, `r > 0`, `β > 0`, `x₀ > 0`, the seasonal population converges to a
strictly positive limit if and only if `F * r > 1`. -/
theorem persistence_iff_survivalFactor_mul_gt_one {F r β x₀ : ℝ}
    (hF : 0 < F) (hr : 0 < r) (hβ : 0 < β) (hx₀ : 0 < x₀) :
    (∃ L > 0, Tendsto (seasonalPopulation (F * r) β x₀) atTop (nhds L)) ↔ 1 < F * r := by
  constructor
  · rintro ⟨L, hL_pos, hL⟩
    by_contra hle
    push Not at hle
    have hFr0 : 0 ≤ F * r := mul_nonneg hF.le hr.le
    have hzero : Tendsto (seasonalPopulation (F * r) β x₀) atTop (nhds 0) := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact tendsto_seasonalPopulation_zero_of_lt_one hFr0 hlt hβ.le hx₀.le
      · rw [heq]
        exact tendsto_seasonalPopulation_zero_of_eq_one hβ hx₀.le
    have : L = 0 := tendsto_nhds_unique hL hzero
    linarith
  · intro hgt
    refine ⟨(F * r - 1) / β, div_pos (by linarith) hβ, ?_⟩
    exact tendsto_seasonalPopulation_equilibrium_of_gt_one hgt hβ hx₀

/-! ### Extreme parameter limits (Table 1) and bifurcation bounds -/

private lemma tendsto_survivalFactor_of_limits {α : Type*} {l : Filter α}
    {c q E m R T : α → ℝ} {L1 L2 D N : ℝ} (hD : D ≠ 0)
    (h1 : Tendsto (fun a ↦ eigenvalue1 (c a) (q a) (E a) (m a) (R a) (T a)) l (nhds L1))
    (h2 : Tendsto (fun a ↦ eigenvalue2 (c a) (q a) (E a) (m a) (R a) (T a)) l (nhds L2))
    (hden : Tendsto (fun a ↦ 4 * m a * discriminant (q a) (E a) (m a) (R a)) l (nhds D))
    (hnum : Tendsto (fun a ↦
      (m a + discriminant (q a) (E a) (m a) (R a)) ^ 2 - (q a) ^ 2 * (E a) ^ 2) l (nhds N)) :
    Tendsto (fun a ↦ survivalFactor (c a) (q a) (E a) (m a) (R a) (T a)) l
      (nhds (Real.exp L1 + (1 / D) * (Real.exp L2 - Real.exp L1) * N)) := by
  have he1 := (Real.continuous_exp.tendsto _).comp h1
  have he2 := (Real.continuous_exp.tendsto _).comp h2
  have hquot := ((tendsto_const_nhds (x := (1 : ℝ))).div hden hD).mul (he2.sub he1) |>.mul hnum
  convert he1.add hquot using 1
  ext a; simp [survivalFactor_def]

/-- Table 1 Row 1 (`R → 0⁺`): as the reserve fraction `R → 0⁺`, the survival factor
`F(c, q, E, m, R, T)` converges to `exp(-(c + q * E) * T)` regardless of whether `m > q * E`,
`m < q * E`, or `m = q * E`. -/
theorem tendsto_survivalFactor_reserve_zero {c q E m T : ℝ} (hm : 0 < m) :
    Tendsto (fun R ↦ survivalFactor c q E m R T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-(c + q * E) * T))) := by
  have hδ_lim : Tendsto (fun R ↦ discriminant q E m R) (nhdsWithin 0 (Set.Ioi 0))
      (nhds |m - q * E|) := by
    have harg : Tendsto (fun R ↦ (m - q * E) ^ 2 + 4 * m * q * E * R)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((m - q * E) ^ 2)) := by
      have hc : Continuous (fun R : ℝ ↦ (m - q * E) ^ 2 + 4 * m * q * E * R) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsqrt := (Real.continuous_sqrt.tendsto ((m - q * E) ^ 2)).comp harg
    rw [Real.sqrt_sq_eq_abs] at hsqrt
    exact hsqrt
  rcases lt_trichotomy m (q * E) with hlt | heq | hgt
  · have habs : |m - q * E| = q * E - m := by
      rw [abs_of_neg (sub_neg.mpr hlt)]
      ring
    have hδ0 : 0 < q * E - m := sub_pos.mpr hlt
    have h1 : Tendsto (fun R ↦ eigenvalue1 c q E m R T) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(c + q * E) * T)) := by
      have hlim := ((tendsto_const_nhds (x := 2 * c + m + q * E)).add hδ_lim).const_mul (-(T / 2))
      convert hlim using 1
      · ext R; simp [eigenvalue1_def]
      · rw [habs]; ring
    have h2 : Tendsto (fun R ↦ eigenvalue2 c q E m R T) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(c + m) * T)) := by
      have hlim := ((tendsto_const_nhds (x := 2 * c + m + q * E)).sub hδ_lim).const_mul (-(T / 2))
      convert hlim using 1
      · ext R; simp [eigenvalue2_def]
      · rw [habs]; ring
    have hden : Tendsto (fun R ↦ 4 * m * discriminant q E m R) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (4 * m * (q * E - m))) := by
      simpa [habs] using hδ_lim.const_mul (4 * m)
    have hnum : Tendsto (fun R ↦ (m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hlim := ((tendsto_const_nhds (x := m)).add hδ_lim).pow 2 |>.sub_const (q ^ 2 * E ^ 2)
      convert hlim using 1
      rw [habs]; ring
    convert tendsto_survivalFactor_of_limits (by positivity) h1 h2 hden hnum using 2
    ring
  · have hδ_eq : ∀ R ∈ Set.Ioi (0 : ℝ), discriminant q E m R = 2 * m * Real.sqrt R := by
      intro R hR
      rw [discriminant_def]
      have harg : (m - q * E) ^ 2 + 4 * m * q * E * R = (2 * m) ^ 2 * R := by
        linear_combination (m - q * E - 4 * m * R) * heq
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsqrt_lim : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun R ↦ eigenvalue1 c q E m R T) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(c + q * E) * T)) := by
      have hlim := ((tendsto_const_nhds (x := 2 * c + m + q * E)).add hδ_lim).const_mul (-(T / 2))
      convert hlim using 1
      · ext R; simp [eigenvalue1_def]
      · rw [← heq]; simp; ring
    have h2 : Tendsto (fun R ↦ eigenvalue2 c q E m R T) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(c + q * E) * T)) := by
      have hlim := ((tendsto_const_nhds (x := 2 * c + m + q * E)).sub hδ_lim).const_mul (-(T / 2))
      convert hlim using 1
      · ext R; simp [eigenvalue2_def]
      · rw [← heq]; simp; ring
    have he1 := (Real.continuous_exp.tendsto _).comp h1
    have he2 := (Real.continuous_exp.tendsto _).comp h2
    have hcoeff_ev : (fun R ↦ (1 / (4 * m * discriminant q E m R)) *
        ((m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun R ↦ (1 + Real.sqrt R) / 2) := by
      filter_upwards [self_mem_nhdsWithin] with R hR
      have hR_pos : 0 < R := hR
      have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
      rw [hδ_eq R hR]
      have hnum_eq : (m + 2 * m * Real.sqrt R) ^ 2 - q ^ 2 * E ^ 2 =
          4 * m ^ 2 * (Real.sqrt R + R) := by
        have hsq_r : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
        linear_combination (q * E + m) * heq + 4 * m ^ 2 * hsq_r
      rw [hnum_eq]
      field_simp [hm.ne', hsqrt_pos.ne']
      have hsq_r : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
      linear_combination -hsq_r
    have hcoeff_lim : Tendsto (fun R ↦ (1 / (4 * m * discriminant q E m R)) *
        ((m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (1 / 2)) := by
      refine Tendsto.congr' hcoeff_ev.symm ?_
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt_lim).div_const 2
    have htot := he1.add (hcoeff_lim.mul (he2.sub he1))
    convert htot using 1
    · ext R
      rw [survivalFactor_def]
      dsimp only [Function.comp_apply]
      ring
    · ring
  · have habs : |m - q * E| = m - q * E := abs_of_pos (sub_pos.mpr hgt)
    have hδ0 : 0 < m - q * E := sub_pos.mpr hgt
    have h1 : Tendsto (fun R ↦ eigenvalue1 c q E m R T) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(c + m) * T)) := by
      have hlim := ((tendsto_const_nhds (x := 2 * c + m + q * E)).add hδ_lim).const_mul (-(T / 2))
      convert hlim using 1
      · ext R; simp [eigenvalue1_def]
      · rw [habs]; ring
    have h2 : Tendsto (fun R ↦ eigenvalue2 c q E m R T) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(c + q * E) * T)) := by
      have hlim := ((tendsto_const_nhds (x := 2 * c + m + q * E)).sub hδ_lim).const_mul (-(T / 2))
      convert hlim using 1
      · ext R; simp [eigenvalue2_def]
      · rw [habs]; ring
    have hden : Tendsto (fun R ↦ 4 * m * discriminant q E m R) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (4 * m * (m - q * E))) := by
      simpa [habs] using hδ_lim.const_mul (4 * m)
    have hnum : Tendsto (fun R ↦ (m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * m * (m - q * E))) := by
      have hlim := ((tendsto_const_nhds (x := m)).add hδ_lim).pow 2 |>.sub_const (q ^ 2 * E ^ 2)
      convert hlim using 1
      rw [habs]; ring
    convert tendsto_survivalFactor_of_limits (by positivity) h1 h2 hden hnum using 2
    have : 4 * m * (m - q * E) ≠ 0 := by positivity
    field

/-- Table 1 Row 1 effort threshold (`R → 0⁺`, line 216): for `r > 0`, `q > 0`, `T > 0`,
`r * exp(-(c + q * E) * T) > 1` holds if and only if `E < (ln r / T - c) / q`. -/
theorem reserve_zero_persistence_iff_effort {r c q E T : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hT : 0 < T) :
    1 < r * Real.exp (-(c + q * E) * T) ↔ E < (Real.log r / T - c) / q := by
  have h1 : 1 < r * Real.exp (-(c + q * E) * T) ↔ Real.exp ((c + q * E) * T) < r := by
    rw [← div_lt_iff₀ (Real.exp_pos _), one_div, neg_mul, Real.exp_neg, inv_inv]
  rw [h1, ← Real.lt_log_iff_exp_lt hr, ← lt_div_iff₀ hT, lt_div_iff₀ hq]
  constructor <;> intro h <;> linarith

/-- Table 1 Row 1 season-length threshold (`R → 0⁺`, line 217): for `r > 0` and `c + q * E > 0`,
`r * exp(-(c + q * E) * T) > 1` holds if and only if `T < ln r / (c + q * E)`. -/
theorem reserve_zero_persistence_iff_season {r c q E T : ℝ}
    (hr : 0 < r) (hcqE : 0 < c + q * E) :
    1 < r * Real.exp (-(c + q * E) * T) ↔ T < Real.log r / (c + q * E) := by
  have h1 : 1 < r * Real.exp (-(c + q * E) * T) ↔ Real.exp ((c + q * E) * T) < r := by
    rw [← div_lt_iff₀ (Real.exp_pos _), one_div, neg_mul, Real.exp_neg, inv_inv]
  rw [h1, ← Real.lt_log_iff_exp_lt hr, mul_comm, ← lt_div_iff₀ hcqE]

/-- Table 1 Row 2 (`R → 1⁻`): as the reserve fraction `R → 1⁻`, `F(c, q, E, m, R, T)` converges
to the non-harvested survival factor `exp(-c * T)`. -/
theorem tendsto_survivalFactor_reserve_one {c q E m T : ℝ}
    (hm : 0 < m) (hq : 0 ≤ q) (hE : 0 ≤ E) :
    Tendsto (fun R ↦ survivalFactor c q E m R T) (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.exp (-c * T))) := by
  have hδ_lim : Tendsto (fun R ↦ discriminant q E m R) (nhdsWithin 1 (Set.Iio 1))
      (nhds (m + q * E)) := by
    have harg : Tendsto (fun R ↦ (m - q * E) ^ 2 + 4 * m * q * E * R)
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((m + q * E) ^ 2)) := by
      have hc : Continuous (fun R : ℝ ↦ (m - q * E) ^ 2 + 4 * m * q * E * R) := by fun_prop
      convert (hc.tendsto 1).mono_left nhdsWithin_le_nhds using 2
      ring
    have hsqrt := (Real.continuous_sqrt.tendsto ((m + q * E) ^ 2)).comp harg
    rw [Real.sqrt_sq (by positivity : 0 ≤ m + q * E)] at hsqrt
    exact hsqrt
  have h1 : Tendsto (fun R ↦ eigenvalue1 c q E m R T) (nhdsWithin 1 (Set.Iio 1))
      (nhds (-(c + m + q * E) * T)) := by
    have hlim := ((tendsto_const_nhds (x := 2 * c + m + q * E)).add hδ_lim).const_mul (-(T / 2))
    convert hlim using 1
    · ext R; simp [eigenvalue1_def]
    · ring
  have h2 : Tendsto (fun R ↦ eigenvalue2 c q E m R T) (nhdsWithin 1 (Set.Iio 1))
      (nhds (-c * T)) := by
    have hlim := ((tendsto_const_nhds (x := 2 * c + m + q * E)).sub hδ_lim).const_mul (-(T / 2))
    convert hlim using 1
    · ext R; simp [eigenvalue2_def]
    · ring
  have hden : Tendsto (fun R ↦ 4 * m * discriminant q E m R) (nhdsWithin 1 (Set.Iio 1))
      (nhds (4 * m * (m + q * E))) := hδ_lim.const_mul (4 * m)
  have hnum : Tendsto (fun R ↦ (m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (4 * m * (m + q * E))) := by
    have hlim := ((tendsto_const_nhds (x := m)).add hδ_lim).pow 2 |>.sub_const (q ^ 2 * E ^ 2)
    convert hlim using 1
    ring
  convert tendsto_survivalFactor_of_limits (by positivity) h1 h2 hden hnum using 2
  have : 4 * m * (m + q * E) ≠ 0 := by positivity
  field

/-- Table 1 Row 3 (`E → 0⁺`): as harvesting effort `E → 0⁺`, `F(c, q, E, m, R, T)` converges to
`exp(-c * T)`. -/
theorem tendsto_survivalFactor_effort_zero {c q m R T : ℝ} (hm : 0 < m) :
    Tendsto (fun E ↦ survivalFactor c q E m R T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-c * T))) := by
  have hδ_lim : Tendsto (fun E ↦ discriminant q E m R) (nhdsWithin 0 (Set.Ioi 0)) (nhds m) := by
    have harg : Tendsto (fun E ↦ (m - q * E) ^ 2 + 4 * m * q * E * R)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (m ^ 2)) := by
      have hc : Continuous (fun E : ℝ ↦ (m - q * E) ^ 2 + 4 * m * q * E * R) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsqrt := (Real.continuous_sqrt.tendsto (m ^ 2)).comp harg
    rw [Real.sqrt_sq hm.le] at hsqrt
    exact hsqrt
  have h1 : Tendsto (fun E ↦ eigenvalue1 c q E m R T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(c + m) * T)) := by
    have hlim := ((tendsto_const_nhds (x := 2 * c + m)).add
      ((tendsto_const_nhds (x := q)).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
        |>.add hδ_lim)).const_mul (-(T / 2))
    convert hlim using 1
    · ext E; rw [eigenvalue1_def]; dsimp only [id_eq]; ring
    · ring
  have h2 : Tendsto (fun E ↦ eigenvalue2 c q E m R T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-c * T)) := by
    have hlim := ((tendsto_const_nhds (x := 2 * c + m)).add
      ((tendsto_const_nhds (x := q)).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
        |>.sub hδ_lim)).const_mul (-(T / 2))
    convert hlim using 1
    · ext E; rw [eigenvalue2_def]; dsimp only [id_eq]; ring
    · ring
  have hden : Tendsto (fun E ↦ 4 * m * discriminant q E m R) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * m ^ 2)) := by
    convert hδ_lim.const_mul (4 * m) using 1
    ring
  have hnum : Tendsto (fun E ↦ (m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * m ^ 2)) := by
    have hqE : Tendsto (fun E : ℝ ↦ q ^ 2 * E ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun E : ℝ ↦ q ^ 2 * E ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim := ((tendsto_const_nhds (x := m)).add hδ_lim).pow 2 |>.sub hqE
    convert hlim using 1
    ring
  convert tendsto_survivalFactor_of_limits (by positivity) h1 h2 hden hnum using 2
  have : 4 * m ^ 2 ≠ 0 := by positivity
  field

/-- Table 1 Row 4 (`E → +∞`): for `m > 0`, `q > 0`, `0 < R`, `T > 0`, as harvesting effort
`E → +∞`, `F(c, q, E, m, R, T)` converges to `R * exp(-(c + m * (1 - R)) * T)`. -/
theorem tendsto_survivalFactor_effort_atTop {c q m R T : ℝ}
    (hm : 0 < m) (hq : 0 < q) (hR0 : 0 < R) (hT : 0 < T) :
    Tendsto (fun E ↦ survivalFactor c q E m R T) atTop
      (nhds (R * Real.exp (-(c + m * (1 - R)) * T))) := by
  have hδ_atTop : Tendsto (fun E ↦ discriminant q E m R) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    have hrew : (fun E : ℝ ↦ (m - q * E) ^ 2 + 4 * m * q * E * R) =
        fun E : ℝ ↦ E * (q ^ 2 * E + (-2 * m * q + 4 * m * q * R)) + m ^ 2 := by
      ext E; ring
    rw [hrew]
    refine tendsto_atTop_add_const_right atTop (m ^ 2) ?_
    refine Tendsto.atTop_mul_atTop₀ tendsto_id ?_
    exact tendsto_atTop_add_const_right atTop _ (tendsto_id.const_mul_atTop (sq_pos_of_pos hq))
  have hδ_div_E : Tendsto (fun E ↦ discriminant q E m R / E) atTop (nhds q) := by
    have hsq : Tendsto (fun E ↦ (discriminant q E m R / E) ^ 2) atTop (nhds (q ^ 2)) := by
      have hev : (fun E ↦ (discriminant q E m R / E) ^ 2) =ᶠ[atTop]
          (fun E ↦ q ^ 2 + (4 * m * q * R - 2 * m * q) * E⁻¹ + m ^ 2 * (E ^ 2)⁻¹) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
        rw [div_pow, discriminant_sq hq.le hE.le hm.le hR0.le]
        field
      refine Tendsto.congr' hev.symm ?_
      have h1 := tendsto_inv_atTop_zero.const_mul (4 * m * q * R - 2 * m * q)
      have h2 :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (m ^ 2)
      simpa using (tendsto_const_nhds.add h1).add h2
    have hnonneg : ∀ᶠ E in atTop, 0 ≤ discriminant q E m R / E := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
      exact div_nonneg (discriminant_nonneg q E m R) hE.le
    have hlim := ((Real.continuous_sqrt.tendsto _).comp hsq)
    rw [Real.sqrt_sq hq.le] at hlim
    refine hlim.congr' ?_
    filter_upwards [hnonneg] with E hE
    exact Real.sqrt_sq hE
  have hdiff : Tendsto (fun E ↦ discriminant q E m R - q * E) atTop (nhds (-m * (1 - 2 * R))) := by
    have hev : (fun E ↦ discriminant q E m R - q * E) =ᶠ[atTop]
        (fun E ↦ (m ^ 2 / E - 2 * m * q * (1 - 2 * R)) / (discriminant q E m R / E + q)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
      have hδ_pos : 0 < discriminant q E m R :=
        discriminant_pos hm hq.le hE.le hR0.le (Or.inl ⟨hR0, mul_pos hq hE⟩)
      have hden1 : discriminant q E m R + q * E ≠ 0 := by positivity
      have hden2 : discriminant q E m R / E + q ≠ 0 := by positivity
      have hsq := discriminant_sq hq.le hE.le hm.le hR0.le
      have hdiff_sq : discriminant q E m R ^ 2 - (q * E) ^ 2 =
          m ^ 2 - 2 * m * q * (1 - 2 * R) * E := by linarith
      have h1 : discriminant q E m R - q * E =
          (discriminant q E m R ^ 2 - (q * E) ^ 2) / (discriminant q E m R + q * E) := by
        field
      rw [h1, hdiff_sq]
      field_simp [hE.ne', hden1, hden2]
    refine Tendsto.congr' hev.symm ?_
    have hnum : Tendsto (fun E ↦ m ^ 2 / E - 2 * m * q * (1 - 2 * R)) atTop
        (nhds (0 - 2 * m * q * (1 - 2 * R))) :=
      (tendsto_const_nhds.div_atTop tendsto_id).sub_const _
    have hden : Tendsto (fun E ↦ discriminant q E m R / E + q) atTop (nhds (q + q)) :=
      hδ_div_E.add_const q
    convert hnum.div hden (by positivity) using 1
    congr 1
    field
  have hlam1_atTop : Tendsto (fun E ↦ eigenvalue1 c q E m R T) atTop atBot := by
    have hrew : (fun E ↦ eigenvalue1 c q E m R T) =
        fun E ↦ (-(T / 2)) * (2 * c + m + (q * E + discriminant q E m R)) := by
      ext E; rw [eigenvalue1_def]; ring
    rw [hrew]
    refine Tendsto.const_mul_atTop_of_neg (by linarith : -(T / 2) < 0) ?_
    refine tendsto_atTop_add_const_left atTop (2 * c + m)
      (f := fun E ↦ q * E + discriminant q E m R) ?_
    exact Filter.tendsto_atTop_mono
      (fun E ↦ le_add_of_nonneg_right (discriminant_nonneg q E m R))
      ((tendsto_id (α := ℝ)).const_mul_atTop hq)
  have hlam2_lim : Tendsto (fun E ↦ eigenvalue2 c q E m R T) atTop
      (nhds (-(c + m * (1 - R)) * T)) := by
    have hrew : (fun E ↦ eigenvalue2 c q E m R T) =
        fun E ↦ (-(T / 2)) * (2 * c + m - (discriminant q E m R - q * E)) := by
      ext E; rw [eigenvalue2_def]; ring
    rw [hrew]
    convert (tendsto_const_nhds.sub hdiff).const_mul (-(T / 2)) using 1
    ring
  have he1_zero : Tendsto (fun E ↦ Real.exp (eigenvalue1 c q E m R T)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlam1_atTop
  have he2_lim : Tendsto (fun E ↦ Real.exp (eigenvalue2 c q E m R T)) atTop
      (nhds (Real.exp (-(c + m * (1 - R)) * T))) :=
    (Real.continuous_exp.tendsto _).comp hlam2_lim
  have hweight_lim : Tendsto (fun E ↦ ((m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2) /
      (4 * m * discriminant q E m R)) atTop (nhds R) := by
    have hev : (fun E ↦ ((m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2) /
        (4 * m * discriminant q E m R)) =ᶠ[atTop]
        (fun E ↦ (2 * m ^ 2 / E + 2 * m * (discriminant q E m R / E) - 2 * m * q + 4 * m * q * R) /
          (4 * m * (discriminant q E m R / E))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
      have hδ_pos : 0 < discriminant q E m R :=
        discriminant_pos hm hq.le hE.le hR0.le (Or.inl ⟨hR0, mul_pos hq hE⟩)
      have hsq := discriminant_sq hq.le hE.le hm.le hR0.le
      have hnum_eq : (m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2 =
          2 * m ^ 2 + 2 * m * discriminant q E m R - 2 * m * q * E + 4 * m * q * E * R := by
        linear_combination hsq
      rw [hnum_eq]
      field_simp [hm.ne', hE.ne', hδ_pos.ne']
    refine Tendsto.congr' hev.symm ?_
    have hnum : Tendsto (fun E ↦ 2 * m ^ 2 / E + 2 * m * (discriminant q E m R / E) -
        2 * m * q + 4 * m * q * R) atTop (nhds (0 + 2 * m * q - 2 * m * q + 4 * m * q * R)) :=
      (((tendsto_const_nhds.div_atTop tendsto_id).add
        (hδ_div_E.const_mul (2 * m))).sub_const (2 * m * q)).add_const (4 * m * q * R)
    have hden : Tendsto (fun E ↦ 4 * m * (discriminant q E m R / E)) atTop (nhds (4 * m * q)) :=
      hδ_div_E.const_mul (4 * m)
    convert hnum.div hden (by positivity) using 1
    congr 1
    field
  have htot := he1_zero.add (hweight_lim.mul (he2_lim.sub he1_zero))
  convert htot using 1
  · ext E; rw [survivalFactor_def]; ring
  · ring

/-- Table 1 Row 4 season-length threshold (`E → +∞`, line 223): for `r > 0`, `R > 0`, and
`c + m * (1 - R) > 0`, `r * (R * exp(-(c + m * (1 - R)) * T)) > 1` holds if and only if
`T < ln(r * R) / (c + m * (1 - R))`. -/
theorem large_effort_persistence_iff_season {r c m R T : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hcmR : 0 < c + m * (1 - R)) :
    1 < r * (R * Real.exp (-(c + m * (1 - R)) * T)) ↔
      T < Real.log (r * R) / (c + m * (1 - R)) := by
  have h1 : 1 < r * (R * Real.exp (-(c + m * (1 - R)) * T)) ↔
      Real.exp ((c + m * (1 - R)) * T) < r * R := by
    rw [← mul_assoc, ← div_lt_iff₀ (Real.exp_pos _), one_div, neg_mul, Real.exp_neg, inv_inv]
  rw [h1, ← Real.lt_log_iff_exp_lt (mul_pos hr hR), mul_comm, ← lt_div_iff₀ hcmR]

/-- Table 1 Row 4 and Section 3.1 bullet 3 (`lines 224` and `289`): if the reserve fraction `R`
exceeds `(-r + √(r² + 4 r T m exp(T(c + m)))) / (2 r T m)` (with `r, T, m > 0`), then
`r * R * exp(-(c + m * (1 - R)) * T) > 1`, so population persistence holds for arbitrarily large
harvesting effort `E`. -/
theorem large_effort_persistence_of_reserve_gt_threshold {r c m R T : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hm : 0 < m)
    (hR : (-r + Real.sqrt (r ^ 2 + 4 * r * T * m * Real.exp (T * (c + m)))) /
      (2 * r * T * m) < R) :
    1 < r * (R * Real.exp (-(c + m * (1 - R)) * T)) := by
  have hden_pos : 0 < 2 * r * T * m := by positivity
  have hdisc_pos : 0 < r ^ 2 + 4 * r * T * m * Real.exp (T * (c + m)) := by positivity
  have hsqrt_gt : r < Real.sqrt (r ^ 2 + 4 * r * T * m * Real.exp (T * (c + m))) := by
    conv_lhs => rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg r)
      (by linarith [mul_pos (by positivity : 0 < 4 * r * T * m) (Real.exp_pos (T * (c + m)))])
  have hR_pos : 0 < R := lt_trans (div_pos (by linarith) hden_pos) hR
  have hmul : -r + Real.sqrt (r ^ 2 + 4 * r * T * m * Real.exp (T * (c + m))) <
      2 * r * T * m * R := by
    have := (div_lt_iff₀ hden_pos).mp hR
    linarith
  have hsq_lt : r ^ 2 + 4 * r * T * m * Real.exp (T * (c + m)) <
      (2 * r * T * m * R + r) ^ 2 := by
    have h1 : Real.sqrt (r ^ 2 + 4 * r * T * m * Real.exp (T * (c + m))) <
        2 * r * T * m * R + r := by linarith
    have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hdisc_pos.le] at h2
  have hquad : Real.exp (T * (c + m)) < r * R * (1 + m * T * R) := by
    have h4 : 4 * r * T * m * Real.exp (T * (c + m)) <
        4 * r * T * m * (r * R * (1 + m * T * R)) := by
      linarith [show (2 * r * T * m * R + r) ^ 2 - r ^ 2 =
        4 * r * T * m * (r * R * (1 + m * T * R)) by ring]
    exact lt_of_mul_lt_mul_left h4 (by positivity)
  have hexp_bound : 1 + m * T * R ≤ Real.exp (m * T * R) := by
    linarith [Real.add_one_le_exp (m * T * R)]
  have hprod : Real.exp (T * (c + m)) < r * R * Real.exp (m * T * R) :=
    lt_of_lt_of_le hquad (mul_le_mul_of_nonneg_left hexp_bound (by positivity))
  have hexp_split : Real.exp (-(c + m * (1 - R)) * T) =
      Real.exp (m * T * R) / Real.exp (T * (c + m)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp_split]
  have hexp_pos : 0 < Real.exp (T * (c + m)) := Real.exp_pos _
  rw [← mul_assoc, mul_div_assoc', lt_div_iff₀ hexp_pos]
  linarith

end Papers.arxiv_2601_20563
