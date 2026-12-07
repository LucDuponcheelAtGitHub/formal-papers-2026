module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, Xiaokuan Zhao, "Design of Transit Networks:
Global Optimization of Continuous Approximation Models via Geometric Programming",
arXiv:2603.16710 (v1), https://arxiv.org/abs/2603.16710v1. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2603_16710.Heterogeneous
public import Papers.arxiv_2603_16710.HeterogeneousGP

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinate Descent Benchmark Algorithm for Heterogeneous Networks (Appendix C)

Formalization of the alternating block coordinate descent algorithm from Appendix C
of Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, and Xiaokuan Zhao, *Design of Transit
Networks: Global Optimization of Continuous Approximation Models via Geometric Programming*
(`arXiv:2603.16710v1`).

## Main declarations

- **Block updates and capacity projection**:
  - `TransitNetwork.cdHeadwayNumerEW`, `TransitNetwork.cdHeadwayDenomEW`,
    `TransitNetwork.cdCandHeadwayEW`, `TransitNetwork.cdHeadwayNumerNS`,
    `TransitNetwork.cdHeadwayDenomNS`, `TransitNetwork.cdCandHeadwayNS`.
  - `TransitNetwork.cdDensityNumerEW`, `TransitNetwork.cdDensityDenomEW`,
    `TransitNetwork.cdCandDensityEW`, `TransitNetwork.cdDensityNumerNS`,
    `TransitNetwork.cdDensityDenomNS`, `TransitNetwork.cdCandDensityNS`.
  - `TransitNetwork.cdFeasibleHeadwayEW`, `TransitNetwork.cdFeasibleHeadwayNS`.
- **Single-coordinate block optimality & full sweep monotonicity**:
  - `TransitNetwork.cdCandHeadwayEW_isMinOn`, `TransitNetwork.cdFeasibleHeadwayEW_isMinOn`,
    `TransitNetwork.cdCandHeadwayNS_isMinOn`, `TransitNetwork.cdFeasibleHeadwayNS_isMinOn`,
    `TransitNetwork.cdCandDensityEW_isMinOn`, `TransitNetwork.cdCandDensityNS_isMinOn`.
  - `TransitNetwork.cdStepCandHEW`, `TransitNetwork.cdStepCandHNS`,
    `TransitNetwork.cdCandHeadways`, `TransitNetwork.cdClampHeadways`,
    `TransitNetwork.cdSweep`, `TransitNetwork.cdSweep_isPos`,
    `TransitNetwork.cdSweep_satisfiesCapacity`,
    `TransitNetwork.discreteHetTotalCost_cdSweep_le`,
    `TransitNetwork.discreteHetTotalCost_cdUnconstrainedSweep_le`,
    `TransitNetwork.cdSweep_cost_increase_of_binding_capacity`,
    `TransitNetwork.cdProjectHeadways`,
    `TransitNetwork.cdProjectHeadways_isPos`, `TransitNetwork.cdProjectHeadways_satisfiesCapacity`,
    `TransitNetwork.discreteHetTotalCost_cdProjectHeadways_le`.
- **Appendix C formula discrepancies and counterexamples**:
  - `TransitNetwork.printedCdHeadwayEW`, `TransitNetwork.printedCdDensityEW`,
    `TransitNetwork.paperBenchmark_printedCdHeadwayEW_suboptimal`,
    `TransitNetwork.paperBenchmark_printedCdDensityEW_suboptimal`.

## Source correspondence

- `IEEE-conference-template-062824.tex`:
  - Appendix C:
    - Eq. (21) (`IEEE-conference-template-062824.tex:580-593`): `cdCandHeadwayEW`,
      `cdCandHeadwayNS`, `cdCandHeadwayEW_isMinOn`, `cdCandHeadwayNS_isMinOn`,
      `printedCdHeadwayEW`.
    - Eq. (22) (`IEEE-conference-template-062824.tex:597-612`): `cdCandDensityEW`,
      `cdCandDensityNS`, `cdCandDensityEW_isMinOn`, `cdCandDensityNS_isMinOn`,
      `printedCdDensityEW`.
    - Eq. (23) and Steps 2-4 sweep (`IEEE-conference-template-062824.tex:576-621`):
      `cdFeasibleHeadwayEW`, `cdFeasibleHeadwayNS`, `cdFeasibleHeadwayEW_isMinOn`,
      `cdFeasibleHeadwayNS_isMinOn`, `cdCandHeadways`, `cdClampHeadways`, `cdSweep`,
      `cdSweep_isPos`, `cdSweep_satisfiesCapacity`, `discreteHetTotalCost_cdSweep_le`,
      `cdProjectHeadways`, `cdProjectHeadways_satisfiesCapacity`.

## Formalization Notes

Three formalization notes apply to the Appendix C update formulas and sweep procedure of
`arXiv:2603.16710v1`:
1. In Eq. (21) (`IEEE-conference-template-062824.tex:580-593`), the numerator prints
   `2 \delta_{EW}^{(m-1)}` instead of `4 \delta_{EW}^{(m-1)}` (omitting the factor of `2` from
   summing over both `{E, W}` directions), and the denominator prints the `{E, W}`-only
   alighting+boarding sum `\Delta \sum_n (\lambda_{bo}^{EW} + \lambda_{al}^{EW})` rather than
   the `{E, W}` transferring+boarding sum `\Delta \sum_n (\lambda_{bo}^{EW} + \lambda_{tr}^{EW})`
   from Eq. (4c).
2. In Eq. (22) (`IEEE-conference-template-062824.tex:597-612`), the numerator prints `\omega_w`
   instead of the perceived walking factor `\beta_w`, and relative to the `4 v_w [...]`
   denominator of the exact first-order condition (after cancelling `\Delta`), the bracket omits
   the bidirectional factor `2` on the agency-cost terms (`\pi_l |R| / \mu`,
   `(1 / \tilde{h}_{EW}) (...)`, and `(\tau \pi_h / \mu) \Delta \sum_n q_{NS}`) and the
   4-direction factor `4` on the stop-cost term `(\pi_s / \mu) \Delta \sum_n \delta_{NS}`, while
   retaining factor `1` on the perpendicular ride-dwell flux term
   `\tau \Delta \sum_n \lambda_{fl}^{NS}`. See `paperBenchmark_printedCdHeadwayEW_suboptimal` and
   `paperBenchmark_printedCdDensityEW_suboptimal`.
3. In Steps 2-4 (`IEEE-conference-template-062824.tex:576-621`), `cdSweep` executes Step 2
   unconstrained headways (`cdCandHeadways`), Step 3 line densities (`cdStepDeltaEW` then
   `cdStepDeltaNS`), and Step 4 capacity clamping (`cdClampHeadways`). This unconditionally
   preserves positivity (`cdSweep_isPos`) and capacity feasibility (`cdSweep_satisfiesCapacity`),
   and monotonically reduces total cost when Step 4 clamping is inactive
   (`discreteHetTotalCost_cdSweep_le`), though active capacity clamping can slightly raise cost
   relative to a binding capacity-feasible policy (`cdSweep_cost_increase_of_binding_capacity`).
-/

public section

namespace Papers.arxiv_2603_16710

namespace TransitNetwork

/-! ### 1. Elementary `A / x + B * x` Block Minimization Lemmas -/

section RecipLinear

private theorem recipLinear_ge_two_mul_sqrt {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 < x) :
    2 * Real.sqrt (A * B) ≤ A / x + B * x := by
  have hsq : 0 ≤ (Real.sqrt A / Real.sqrt x - Real.sqrt B * Real.sqrt x) ^ 2 := sq_nonneg _
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsub : (Real.sqrt A / Real.sqrt x - Real.sqrt B * Real.sqrt x) ^ 2 =
      Real.sqrt A ^ 2 / Real.sqrt x ^ 2 - 2 * (Real.sqrt A * Real.sqrt B) +
        Real.sqrt B ^ 2 * Real.sqrt x ^ 2 := by
    field_simp
    ring
  rw [hsub, Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sq_sqrt hx.le, ← Real.sqrt_mul hA] at hsq
  linarith

private theorem recipLinear_at_sqrt_div {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    0 < Real.sqrt (A / B) ∧
      A / Real.sqrt (A / B) + B * Real.sqrt (A / B) = 2 * Real.sqrt (A * B) := by
  have hx : 0 < Real.sqrt (A / B) := Real.sqrt_pos.mpr (div_pos hA hB)
  refine ⟨hx, ?_⟩
  have hsq : Real.sqrt (A / B) ^ 2 = A / B := Real.sq_sqrt (div_nonneg hA.le hB.le)
  have hab : A * B = (B * Real.sqrt (A / B)) ^ 2 := by
    calc
      A * B = B ^ 2 * (A / B) := by field_simp [hB.ne']
      _ = B ^ 2 * Real.sqrt (A / B) ^ 2 := by rw [hsq]
      _ = (B * Real.sqrt (A / B)) ^ 2 := by ring
  have hsqrt_ab : Real.sqrt (A * B) = B * Real.sqrt (A / B) := by
    rw [hab, Real.sqrt_sq (mul_nonneg hB.le hx.le)]
  have hdiv : A / Real.sqrt (A / B) = B * Real.sqrt (A / B) := by
    rw [div_eq_iff hx.ne']
    calc
      A = B * (A / B) := by field_simp [hB.ne']
      _ = B * Real.sqrt (A / B) ^ 2 := by rw [hsq]
      _ = B * Real.sqrt (A / B) * Real.sqrt (A / B) := by ring
  rw [hdiv, hsqrt_ab]
  ring

private theorem recipLinear_isMinOn_Ioi {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IsMinOn (fun x ↦ A / x + B * x) (Set.Ioi 0) (Real.sqrt (A / B)) := by
  intro x hx
  change A / Real.sqrt (A / B) + B * Real.sqrt (A / B) ≤ A / x + B * x
  rw [(recipLinear_at_sqrt_div hA hB).2]
  exact recipLinear_ge_two_mul_sqrt hA.le hB.le hx

private theorem recipLinear_isMinOn_Ioc {A B u : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) :
    IsMinOn (fun x ↦ A / x + B * x) (Set.Ioc 0 u) (min (Real.sqrt (A / B)) u) := by
  by_cases hle : Real.sqrt (A / B) ≤ u
  · rw [min_eq_left hle]
    exact fun x hx ↦ recipLinear_isMinOn_Ioi hA hB hx.1
  · push Not at hle
    rw [min_eq_right hle.le]
    have hu2 : B * u ^ 2 < A := by
      have hsq : u ^ 2 < Real.sqrt (A / B) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hu, abs_of_pos (Real.sqrt_pos.mpr (div_pos hA hB))]
        exact hle)
      rw [Real.sq_sqrt (div_nonneg hA.le hB.le), lt_div_iff₀ hB] at hsq
      linarith
    intro x hx
    change A / u + B * u ≤ A / x + B * x
    have hdiff : (A / x + B * x) - (A / u + B * u) =
        (u - x) * (A - B * x * u) / (x * u) := by
      field_simp [hx.1.ne', hu.ne']
      ring
    have hbxu : B * x * u ≤ B * u ^ 2 := by
      have h1 : B * x * u ≤ B * u * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 hB.le) hu.le
      linarith [show B * u * u = B * u ^ 2 by ring]
    have hnum : 0 ≤ (u - x) * (A - B * x * u) :=
      mul_nonneg (sub_nonneg.mpr hx.2) (by linarith)
    have hquot : 0 ≤ (u - x) * (A - B * x * u) / (x * u) :=
      div_nonneg hnum (mul_pos hx.1 hu).le
    linarith

end RecipLinear

/-! ### 2. Block Coordinate Descent Update Formulas (Appendix C) -/

section Updates

/-- Numerator inside the radical of the exact east/west headway block minimizer
(Eq. (21) corrected for the factor of `2` over `{E, W}`). -/
@[expose] noncomputable def cdHeadwayNumerEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  4 * pol.deltaEW n' *
    (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
     p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
     p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n)

/-- Denominator inside the radical of the exact east/west headway block minimizer
(`g.boTrEW n' / g.cellWidth`, corresponding to
`\Delta \sum_n (\lambda_{bo}^{EW} + \lambda_{tr}^{EW})`). -/
@[expose] noncomputable def cdHeadwayDenomEW {N : ℕ} (g : DiscreteHetGrid N) (n' : Fin N) : ℝ :=
  g.boTrEW n' / g.cellWidth

/-- Unconstrained candidate east/west headway `\tilde{h}_{EW}(n')` minimizing `discreteHetTotalCost`
with respect to `h_{EW}(n') > 0`. -/
@[expose] noncomputable def cdCandHeadwayEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  Real.sqrt (cdHeadwayNumerEW p g pol n' / cdHeadwayDenomEW g n')

/-- Numerator inside the radical of the exact north/south headway block minimizer. -/
@[expose] noncomputable def cdHeadwayNumerNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  4 * pol.deltaNS n *
    (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
     p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
     p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n')

/-- Denominator inside the radical of the exact north/south headway block minimizer. -/
@[expose] noncomputable def cdHeadwayDenomNS {N : ℕ} (g : DiscreteHetGrid N) (n : Fin N) : ℝ :=
  g.boTrNS n / g.cellWidth

/-- Unconstrained candidate north/south headway `\tilde{h}_{NS}(n)` minimizing
`discreteHetTotalCost` with respect to `h_{NS}(n) > 0`. -/
@[expose] noncomputable def cdCandHeadwayNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  Real.sqrt (cdHeadwayNumerNS p g pol n / cdHeadwayDenomNS g n)

/-- Numerator `A_{\delta,EW}(n') = \beta_w \text{boAlEW}(n') / (4 v_w)` of the `1 / \delta_{EW}(n')`
term in `discreteHetTotalCost`. -/
@[expose] noncomputable def cdDensityNumerEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (n' : Fin N) : ℝ :=
  p.walkFactor * g.boAlEW n' / (4 * p.walkSpeed)

/-- Denominator `B_{\delta,EW}(n')` of the linear `\delta_{EW}(n')` term in
`discreteHetTotalCost`. -/
@[expose] noncomputable def cdDensityDenomEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  2 * g.cellWidth *
    (p.unitLineCost * ((N : ℝ) * g.cellWidth) / p.vot +
     2 * p.unitStopCost / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n +
     (1 / pol.hEW n') *
       (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
        p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
        p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n) +
     p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.qNS n) +
  p.stopDelay * g.flEW n'

/-- Exact east/west line density update `\delta_{EW}(n')` minimizing `discreteHetTotalCost`
with respect to `\delta_{EW}(n') > 0`. -/
@[expose] noncomputable def cdCandDensityEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  Real.sqrt (cdDensityNumerEW p g n' / cdDensityDenomEW p g pol n')

/-- Numerator `A_{\delta,NS}(n) = \beta_w \text{boAlNS}(n) / (4 v_w)` of the `1 / \delta_{NS}(n)`
term in `discreteHetTotalCost`. -/
@[expose] noncomputable def cdDensityNumerNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (n : Fin N) : ℝ :=
  p.walkFactor * g.boAlNS n / (4 * p.walkSpeed)

/-- Denominator `B_{\delta,NS}(n)` of the linear `\delta_{NS}(n)` term in `discreteHetTotalCost`. -/
@[expose] noncomputable def cdDensityDenomNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  2 * g.cellWidth *
    (p.unitLineCost * ((N : ℝ) * g.cellWidth) / p.vot +
     2 * p.unitStopCost / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n' +
     (1 / pol.hNS n) *
       (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
        p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
        p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n') +
     p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.qEW n') +
  p.stopDelay * g.flNS n

/-- Exact north/south line density update `\delta_{NS}(n)` minimizing `discreteHetTotalCost`
with respect to `\delta_{NS}(n) > 0`. -/
@[expose] noncomputable def cdCandDensityNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  Real.sqrt (cdDensityNumerNS p g n / cdDensityDenomNS p g pol n)

/-- Capacity-projected feasible east/west headway update:
`\min\{\tilde{h}_{EW}(n'), C \delta_{EW}(n') / \lambda_{fl}^{EW}(n')\}` when
`\lambda_{fl}^{EW}(n') > 0`, and `\tilde{h}_{EW}(n')` when `\lambda_{fl}^{EW}(n') \le 0`. -/
@[expose] noncomputable def cdFeasibleHeadwayEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  if 0 < g.peakFlEW n' then
    min (cdCandHeadwayEW p g pol n') (p.vehCapacity * pol.deltaEW n' / g.peakFlEW n')
  else
    cdCandHeadwayEW p g pol n'

/-- Capacity-projected feasible north/south headway update. -/
@[expose] noncomputable def cdFeasibleHeadwayNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  if 0 < g.peakFlNS n then
    min (cdCandHeadwayNS p g pol n) (p.vehCapacity * pol.deltaNS n / g.peakFlNS n)
  else
    cdCandHeadwayNS p g pol n

end Updates

/-! ### 3. Exact Cost Decomposition and Single-Coordinate Block Optimality -/

section BlockOptimality

private def setHEW {N : ℕ} (pol : DiscreteHetPolicy N) (n' : Fin N) (h : ℝ) : DiscreteHetPolicy N :=
  { pol with hEW := Function.update pol.hEW n' h }

private def setHNS {N : ℕ} (pol : DiscreteHetPolicy N) (n : Fin N) (h : ℝ) : DiscreteHetPolicy N :=
  { pol with hNS := Function.update pol.hNS n h }

private def setDeltaEW {N : ℕ} (pol : DiscreteHetPolicy N) (n' : Fin N) (d : ℝ) :
    DiscreteHetPolicy N :=
  { pol with deltaEW := Function.update pol.deltaEW n' d }

private def setDeltaNS {N : ℕ} (pol : DiscreteHetPolicy N) (n : Fin N) (d : ℝ) :
    DiscreteHetPolicy N :=
  { pol with deltaNS := Function.update pol.deltaNS n d }

private theorem sum_update_sub {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (i : α)
    (v : ℝ) :
    (∑ j : α, Function.update f i v j) - (∑ j : α, f j) = v - f i := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem discreteHetTotalCost_setHEW_sub {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) (h : ℝ) (hcw : g.cellWidth ≠ 0) :
    discreteHetTotalCost p g (setHEW pol n' h) - discreteHetTotalCost p g pol =
      ((g.cellWidth / 2) * cdHeadwayNumerEW p g pol n' / h +
        (g.cellWidth / 2) * cdHeadwayDenomEW g n' * h) -
      ((g.cellWidth / 2) * cdHeadwayNumerEW p g pol n' / pol.hEW n' +
        (g.cellWidth / 2) * cdHeadwayDenomEW g n' * pol.hEW n') := by
  rw [discreteHetTotalCost_def, discreteHetTotalCost_def, discreteHetAgencyCost_def,
    discreteHetAgencyCost_def, discreteHetPassengerCost_def, discreteHetPassengerCost_def]
  simp only [setHEW, DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def]
  have hq :
      (∑ k : Fin N, pol.deltaEW k / Function.update pol.hEW n' h k) -
        (∑ k : Fin N, pol.deltaEW k / pol.hEW k) =
      pol.deltaEW n' / h - pol.deltaEW n' / pol.hEW n' := by
    have hfn : (fun k ↦ pol.deltaEW k / Function.update pol.hEW n' h k) =
        Function.update (fun k ↦ pol.deltaEW k / pol.hEW k) n' (pol.deltaEW n' / h) := by
      ext k; by_cases hk : k = n' <;> simp [hk]
    rw [hfn, sum_update_sub]
  have hq_mul :
      (∑ k : Fin N, (pol.deltaEW k / Function.update pol.hEW n' h k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) -
      (∑ k : Fin N, (pol.deltaEW k / pol.hEW k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) =
      (pol.deltaEW n' / h - pol.deltaEW n' / pol.hEW n') *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n) := by
    simp_rw [← Finset.sum_mul, ← sub_mul, hq]
  have hw :
      (∑ k : Fin N, g.boTrEW k * (Function.update pol.hEW n' h k / 2)) -
        (∑ k : Fin N, g.boTrEW k * (pol.hEW k / 2)) =
      g.boTrEW n' * (h / 2) - g.boTrEW n' * (pol.hEW n' / 2) := by
    have hfn : (fun k ↦ g.boTrEW k * (Function.update pol.hEW n' h k / 2)) =
        Function.update (fun k ↦ g.boTrEW k * (pol.hEW k / 2)) n' (g.boTrEW n' * (h / 2)) := by
      ext k; by_cases hk : k = n' <;> simp [hk]
    rw [hfn, sum_update_sub]
  rw [cdHeadwayNumerEW, cdHeadwayDenomEW]
  have hsum_dist :
      (∑ k : Fin N, pol.deltaEW k / Function.update pol.hEW n' h k) =
        (∑ k : Fin N, pol.deltaEW k / pol.hEW k) +
          (pol.deltaEW n' / h - pol.deltaEW n' / pol.hEW n') := by linarith
  have hsum_time :
      (∑ k : Fin N, (pol.deltaEW k / Function.update pol.hEW n' h k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) =
      (∑ k : Fin N, (pol.deltaEW k / pol.hEW k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) +
      (pol.deltaEW n' / h - pol.deltaEW n' / pol.hEW n') *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n) := by linarith
  have hsum_wait :
      (∑ k : Fin N, g.boTrEW k * (Function.update pol.hEW n' h k / 2)) =
        (∑ k : Fin N, g.boTrEW k * (pol.hEW k / 2)) +
          (g.boTrEW n' * (h / 2) - g.boTrEW n' * (pol.hEW n' / 2)) := by linarith
  have h1 :
      (∑ x : Fin N,
        (pol.deltaEW x / pol.hEW x) *
          ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) =
      (∑ x : Fin N,
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n) *
          (pol.deltaEW x / pol.hEW x)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden_cancel : (g.cellWidth / 2) * (g.boTrEW n' / g.cellWidth) = g.boTrEW n' / 2 := by
    field_simp [hcw]
  rw [hsum_dist, hsum_time, hsum_wait, hden_cancel, h1]
  generalize (∑ x : Fin N, g.boAlEW x / (4 * p.walkSpeed * pol.deltaEW x)) = S_alEW
  generalize (∑ x : Fin N, g.boAlNS x / (4 * p.walkSpeed * pol.deltaNS x)) = S_alNS; ring

private theorem discreteHetTotalCost_setHNS_sub {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) (h : ℝ) (hcw : g.cellWidth ≠ 0) :
    discreteHetTotalCost p g (setHNS pol n h) - discreteHetTotalCost p g pol =
      ((g.cellWidth / 2) * cdHeadwayNumerNS p g pol n / h +
        (g.cellWidth / 2) * cdHeadwayDenomNS g n * h) -
      ((g.cellWidth / 2) * cdHeadwayNumerNS p g pol n / pol.hNS n +
        (g.cellWidth / 2) * cdHeadwayDenomNS g n * pol.hNS n) := by
  rw [discreteHetTotalCost_def, discreteHetTotalCost_def, discreteHetAgencyCost_def,
    discreteHetAgencyCost_def, discreteHetPassengerCost_def, discreteHetPassengerCost_def]
  simp only [setHNS, DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def]
  have hq :
      (∑ k : Fin N, pol.deltaNS k / Function.update pol.hNS n h k) -
        (∑ k : Fin N, pol.deltaNS k / pol.hNS k) =
      pol.deltaNS n / h - pol.deltaNS n / pol.hNS n := by
    have hfn : (fun k ↦ pol.deltaNS k / Function.update pol.hNS n h k) =
        Function.update (fun k ↦ pol.deltaNS k / pol.hNS k) n (pol.deltaNS n / h) := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hfn, sum_update_sub]
  have hq_mul :
      (∑ k : Fin N, (pol.deltaNS k / Function.update pol.hNS n h k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) -
      (∑ k : Fin N, (pol.deltaNS k / pol.hNS k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) =
      (pol.deltaNS n / h - pol.deltaNS n / pol.hNS n) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n') := by
    simp_rw [← Finset.sum_mul, ← sub_mul, hq]
  have hw :
      (∑ k : Fin N, g.boTrNS k * (Function.update pol.hNS n h k / 2)) -
        (∑ k : Fin N, g.boTrNS k * (pol.hNS k / 2)) =
      g.boTrNS n * (h / 2) - g.boTrNS n * (pol.hNS n / 2) := by
    have hfn : (fun k ↦ g.boTrNS k * (Function.update pol.hNS n h k / 2)) =
        Function.update (fun k ↦ g.boTrNS k * (pol.hNS k / 2)) n (g.boTrNS n * (h / 2)) := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hfn, sum_update_sub]
  rw [cdHeadwayNumerNS, cdHeadwayDenomNS]
  have hsum_dist :
      (∑ k : Fin N, pol.deltaNS k / Function.update pol.hNS n h k) =
        (∑ k : Fin N, pol.deltaNS k / pol.hNS k) +
          (pol.deltaNS n / h - pol.deltaNS n / pol.hNS n) := by linarith
  have hsum_time :
      (∑ k : Fin N, (pol.deltaNS k / Function.update pol.hNS n h k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) =
      (∑ k : Fin N, (pol.deltaNS k / pol.hNS k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) +
      (pol.deltaNS n / h - pol.deltaNS n / pol.hNS n) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n') := by linarith
  have hsum_wait :
      (∑ k : Fin N, g.boTrNS k * (Function.update pol.hNS n h k / 2)) =
        (∑ k : Fin N, g.boTrNS k * (pol.hNS k / 2)) +
          (g.boTrNS n * (h / 2) - g.boTrNS n * (pol.hNS n / 2)) := by linarith
  have h1 :
      (∑ x : Fin N, (pol.deltaEW x / pol.hEW x) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) =
      (∑ x : Fin N, ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n) *
        (pol.deltaEW x / pol.hEW x)) := Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden_cancel : (g.cellWidth / 2) * (g.boTrNS n / g.cellWidth) = g.boTrNS n / 2 := by
    field_simp [hcw]
  rw [hsum_dist, hsum_time, hsum_wait, hden_cancel, h1]
  generalize (∑ x : Fin N, g.boAlEW x / (4 * p.walkSpeed * pol.deltaEW x)) = S_alEW
  generalize (∑ x : Fin N, g.boAlNS x / (4 * p.walkSpeed * pol.deltaNS x)) = S_alNS; ring

private theorem discreteHetTotalCost_setDeltaEW_sub {N : ℕ} (p : TransitParams)
    (g : DiscreteHetGrid N) (pol : DiscreteHetPolicy N) (n' : Fin N) (d : ℝ) :
    discreteHetTotalCost p g (setDeltaEW pol n' d) - discreteHetTotalCost p g pol =
      (cdDensityNumerEW p g n' / d + cdDensityDenomEW p g pol n' * d) -
      (cdDensityNumerEW p g n' / pol.deltaEW n' +
        cdDensityDenomEW p g pol n' * pol.deltaEW n') := by
  rw [discreteHetTotalCost_def, discreteHetTotalCost_def, discreteHetAgencyCost_def,
    discreteHetAgencyCost_def, discreteHetPassengerCost_def, discreteHetPassengerCost_def]
  simp only [setDeltaEW, DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def]
  have hd_sum :
      (∑ k : Fin N, Function.update pol.deltaEW n' d k) =
        (∑ k : Fin N, pol.deltaEW k) + (d - pol.deltaEW n') := by
    linarith [sum_update_sub pol.deltaEW n' d]
  have hq_sum :
      (∑ k : Fin N, Function.update pol.deltaEW n' d k / pol.hEW k) =
        (∑ k : Fin N, pol.deltaEW k / pol.hEW k) +
          (d / pol.hEW n' - pol.deltaEW n' / pol.hEW n') := by
    have hfn : (fun k ↦ Function.update pol.deltaEW n' d k / pol.hEW k) =
        Function.update (fun k ↦ pol.deltaEW k / pol.hEW k) n' (d / pol.hEW n') := by
      ext k; by_cases hk : k = n' <;> simp [hk]
    rw [hfn]
    linarith [sum_update_sub (fun k ↦ pol.deltaEW k / pol.hEW k) n' (d / pol.hEW n')]
  have hstop :
      (∑ k : Fin N, ∑ n : Fin N, Function.update pol.deltaEW n' d k * pol.deltaNS n) =
        (∑ k : Fin N, ∑ n : Fin N, pol.deltaEW k * pol.deltaNS n) +
          (d - pol.deltaEW n') * ∑ n : Fin N, pol.deltaNS n := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hd_sum]
    ring
  have htime_ew :
      (∑ k : Fin N, (Function.update pol.deltaEW n' d k / pol.hEW k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) =
      (∑ k : Fin N, (pol.deltaEW k / pol.hEW k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) +
      (d / pol.hEW n' - pol.deltaEW n' / pol.hEW n') *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n) := by
    simp_rw [← Finset.sum_mul]; rw [hq_sum]; ring
  have htime_ns :
      (∑ n : Fin N, (pol.deltaNS n / pol.hNS n) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ k : Fin N, Function.update pol.deltaEW n' d k)) =
      (∑ n : Fin N, (pol.deltaNS n / pol.hNS n) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ k : Fin N, pol.deltaEW k)) +
      (∑ n : Fin N, pol.deltaNS n / pol.hNS n) * (p.stopDelay * (d - pol.deltaEW n')) := by
    rw [hd_sum]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  have hacc :
      (∑ k : Fin N, g.boAlEW k / (4 * p.walkSpeed * Function.update pol.deltaEW n' d k)) =
        (∑ k : Fin N, g.boAlEW k / (4 * p.walkSpeed * pol.deltaEW k)) +
          (g.boAlEW n' / (4 * p.walkSpeed * d) -
            g.boAlEW n' / (4 * p.walkSpeed * pol.deltaEW n')) := by
    have hfn : (fun k ↦ g.boAlEW k / (4 * p.walkSpeed * Function.update pol.deltaEW n' d k)) =
        Function.update (fun k ↦ g.boAlEW k / (4 * p.walkSpeed * pol.deltaEW k)) n'
          (g.boAlEW n' / (4 * p.walkSpeed * d)) := by
      ext k; by_cases hk : k = n' <;> simp [hk]
    rw [hfn]; linarith [sum_update_sub (fun k ↦ g.boAlEW k / (4 * p.walkSpeed * pol.deltaEW k)) n'
      (g.boAlEW n' / (4 * p.walkSpeed * d))]
  have hfl :
      (∑ k : Fin N, g.flEW k * Function.update pol.deltaEW n' d k) =
        (∑ k : Fin N, g.flEW k * pol.deltaEW k) +
          (g.flEW n' * d - g.flEW n' * pol.deltaEW n') := by
    have hfn : (fun k ↦ g.flEW k * Function.update pol.deltaEW n' d k) =
        Function.update (fun k ↦ g.flEW k * pol.deltaEW k) n' (g.flEW n' * d) := by
      ext k; by_cases hk : k = n' <;> simp [hk]
    rw [hfn]; linarith [sum_update_sub (fun k ↦ g.flEW k * pol.deltaEW k) n' (g.flEW n' * d)]
  rw [htime_ns, hd_sum, hq_sum, hstop, htime_ew, hacc, hfl, cdDensityNumerEW, cdDensityDenomEW]
  simp only [DiscreteHetPolicy.qNS_def]; ring

private theorem discreteHetTotalCost_setDeltaNS_sub {N : ℕ} (p : TransitParams)
    (g : DiscreteHetGrid N) (pol : DiscreteHetPolicy N) (n : Fin N) (d : ℝ) :
    discreteHetTotalCost p g (setDeltaNS pol n d) - discreteHetTotalCost p g pol =
      (cdDensityNumerNS p g n / d + cdDensityDenomNS p g pol n * d) -
      (cdDensityNumerNS p g n / pol.deltaNS n +
        cdDensityDenomNS p g pol n * pol.deltaNS n) := by
  rw [discreteHetTotalCost_def, discreteHetTotalCost_def, discreteHetAgencyCost_def,
    discreteHetAgencyCost_def, discreteHetPassengerCost_def, discreteHetPassengerCost_def]
  simp only [setDeltaNS, DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def]
  have hd_sum :
      (∑ k : Fin N, Function.update pol.deltaNS n d k) =
        (∑ k : Fin N, pol.deltaNS k) + (d - pol.deltaNS n) := by
    linarith [sum_update_sub pol.deltaNS n d]
  have hq_sum :
      (∑ k : Fin N, Function.update pol.deltaNS n d k / pol.hNS k) =
        (∑ k : Fin N, pol.deltaNS k / pol.hNS k) + (d / pol.hNS n - pol.deltaNS n / pol.hNS n) := by
    have hfn : (fun k ↦ Function.update pol.deltaNS n d k / pol.hNS k) =
        Function.update (fun k ↦ pol.deltaNS k / pol.hNS k) n (d / pol.hNS n) := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hfn]; linarith [sum_update_sub (fun k ↦ pol.deltaNS k / pol.hNS k) n (d / pol.hNS n)]
  have hstop :
      (∑ n' : Fin N, ∑ k : Fin N, pol.deltaEW n' * Function.update pol.deltaNS n d k) =
        (∑ n' : Fin N, ∑ k : Fin N, pol.deltaEW n' * pol.deltaNS k) +
          (∑ n' : Fin N, pol.deltaEW n') * (d - pol.deltaNS n) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hd_sum]; ring
  have htime_ew :
      (∑ n' : Fin N, (pol.deltaEW n' / pol.hEW n') *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ k : Fin N, Function.update pol.deltaNS n d k)) =
      (∑ n' : Fin N, (pol.deltaEW n' / pol.hEW n') *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ k : Fin N, pol.deltaNS k)) +
      (∑ n' : Fin N, pol.deltaEW n' / pol.hEW n') * (p.stopDelay * (d - pol.deltaNS n)) := by
    rw [hd_sum]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  have htime_ns :
      (∑ k : Fin N, (Function.update pol.deltaNS n d k / pol.hNS k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) =
      (∑ k : Fin N, (pol.deltaNS k / pol.hNS k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) +
      (d / pol.hNS n - pol.deltaNS n / pol.hNS n) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n') := by
    simp_rw [← Finset.sum_mul]; rw [hq_sum]; ring
  have hacc :
      (∑ k : Fin N, g.boAlNS k / (4 * p.walkSpeed * Function.update pol.deltaNS n d k)) =
        (∑ k : Fin N, g.boAlNS k / (4 * p.walkSpeed * pol.deltaNS k)) +
          (g.boAlNS n / (4 * p.walkSpeed * d) -
            g.boAlNS n / (4 * p.walkSpeed * pol.deltaNS n)) := by
    have hfn : (fun k ↦ g.boAlNS k / (4 * p.walkSpeed * Function.update pol.deltaNS n d k)) =
        Function.update (fun k ↦ g.boAlNS k / (4 * p.walkSpeed * pol.deltaNS k)) n
          (g.boAlNS n / (4 * p.walkSpeed * d)) := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hfn]; linarith [sum_update_sub (fun k ↦ g.boAlNS k / (4 * p.walkSpeed * pol.deltaNS k)) n
      (g.boAlNS n / (4 * p.walkSpeed * d))]
  have hfl :
      (∑ k : Fin N, g.flNS k * Function.update pol.deltaNS n d k) =
        (∑ k : Fin N, g.flNS k * pol.deltaNS k) +
          (g.flNS n * d - g.flNS n * pol.deltaNS n) := by
    have hfn : (fun k ↦ g.flNS k * Function.update pol.deltaNS n d k) =
        Function.update (fun k ↦ g.flNS k * pol.deltaNS k) n (g.flNS n * d) := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hfn]; linarith [sum_update_sub (fun k ↦ g.flNS k * pol.deltaNS k) n (g.flNS n * d)]
  rw [htime_ew, hd_sum, hq_sum, hstop, htime_ns, hacc, hfl, cdDensityNumerNS, cdDensityDenomNS]
  simp only [DiscreteHetPolicy.qEW_def]; ring

private theorem cap_iff_le_div {C d fl h : ℝ} (hd : 0 < d) (hfl : 0 < fl) (hh : 0 < h) :
    fl / (d / h) ≤ C ↔ h ≤ C * d / fl := by
  rw [div_le_iff₀ (div_pos hd hh), mul_div_assoc', le_div_iff₀ hh, le_div_iff₀ hfl]
  constructor <;> intro hle <;> nlinarith

/-- **Unconstrained east/west headway block optimality**:
when `cdHeadwayNumerEW > 0` and `cdHeadwayDenomEW > 0` (with `g.cellWidth > 0`), `cdCandHeadwayEW`
is strictly positive and globally minimizes `discreteHetTotalCost` along coordinate `h_{EW}(n')`. -/
theorem cdCandHeadwayEW_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n' : Fin N} (hcw : 0 < g.cellWidth)
    (hnum : 0 < cdHeadwayNumerEW p g pol n') (hden : 0 < cdHeadwayDenomEW g n') :
    0 < cdCandHeadwayEW p g pol n' ∧
      IsMinOn (fun h ↦ discreteHetTotalCost p g { pol with hEW := Function.update pol.hEW n' h })
        (Set.Ioi 0) (cdCandHeadwayEW p g pol n') := by
  have hcw2 : (0 : ℝ) < g.cellWidth / 2 := by positivity
  refine ⟨Real.sqrt_pos.mpr (div_pos hnum hden), fun h hh ↦ ?_⟩
  change discreteHetTotalCost p g (setHEW pol n' (cdCandHeadwayEW p g pol n')) ≤
    discreteHetTotalCost p g (setHEW pol n' h)
  have hmin := recipLinear_isMinOn_Ioi (mul_pos hcw2 hnum) (mul_pos hcw2 hden) hh
  change _ ≤ _ at hmin
  rw [mul_div_mul_left _ _ hcw2.ne', ← cdCandHeadwayEW] at hmin
  linarith [discreteHetTotalCost_setHEW_sub p g pol n' (cdCandHeadwayEW p g pol n') hcw.ne',
    discreteHetTotalCost_setHEW_sub p g pol n' h hcw.ne']

/-- **Capacity-constrained east/west headway block optimality**: when `0 < g.peakFlEW n'`,
`cdFeasibleHeadwayEW p g pol n'` satisfies the capacity bound and minimizes `discreteHetTotalCost`
over all positive headways `h > 0` satisfying `g.peakFlEW n' / (pol.deltaEW n' / h) ≤ C`. -/
theorem cdFeasibleHeadwayEW_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n' : Fin N} (hp : p.IsPos) (hcw : 0 < g.cellWidth)
    (hd : 0 < pol.deltaEW n') (hfl : 0 < g.peakFlEW n')
    (hnum : 0 < cdHeadwayNumerEW p g pol n') (hden : 0 < cdHeadwayDenomEW g n') :
    0 < cdFeasibleHeadwayEW p g pol n' ∧
      g.peakFlEW n' / (pol.deltaEW n' / cdFeasibleHeadwayEW p g pol n') ≤ p.vehCapacity ∧
      IsMinOn (fun h ↦ discreteHetTotalCost p g { pol with hEW := Function.update pol.hEW n' h })
        {h : ℝ | 0 < h ∧ g.peakFlEW n' / (pol.deltaEW n' / h) ≤ p.vehCapacity}
        (cdFeasibleHeadwayEW p g pol n') := by
  let u := p.vehCapacity * pol.deltaEW n' / g.peakFlEW n'
  have hu : 0 < u := div_pos (mul_pos hp.vehCapacity_pos hd) hfl
  have hval : cdFeasibleHeadwayEW p g pol n' = min (cdCandHeadwayEW p g pol n') u := by
    simp [cdFeasibleHeadwayEW, hfl, u]
  have hpos : 0 < cdFeasibleHeadwayEW p g pol n' := by
    rw [hval]; exact lt_min (Real.sqrt_pos.mpr (div_pos hnum hden)) hu
  refine ⟨hpos, (cap_iff_le_div hd hfl hpos).mpr (by rw [hval]; exact min_le_right _ _),
    fun h hh ↦ ?_⟩
  change discreteHetTotalCost p g (setHEW pol n' (cdFeasibleHeadwayEW p g pol n')) ≤
    discreteHetTotalCost p g (setHEW pol n' h)
  have hcw2 : (0 : ℝ) < g.cellWidth / 2 := by positivity
  have hmin := recipLinear_isMinOn_Ioc (mul_pos hcw2 hnum) (mul_pos hcw2 hden) hu
    ⟨hh.1, (cap_iff_le_div hd hfl hh.1).mp hh.2⟩
  change _ ≤ _ at hmin
  rw [mul_div_mul_left _ _ hcw2.ne', ← cdCandHeadwayEW, ← hval] at hmin
  linarith [discreteHetTotalCost_setHEW_sub p g pol n' (cdFeasibleHeadwayEW p g pol n') hcw.ne',
    discreteHetTotalCost_setHEW_sub p g pol n' h hcw.ne']

/-- **Unconstrained north/south headway block optimality**: `cdCandHeadwayNS` is strictly
positive and globally minimizes `discreteHetTotalCost` along coordinate `h_{NS}(n) > 0`. -/
theorem cdCandHeadwayNS_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n : Fin N} (hcw : 0 < g.cellWidth)
    (hnum : 0 < cdHeadwayNumerNS p g pol n) (hden : 0 < cdHeadwayDenomNS g n) :
    0 < cdCandHeadwayNS p g pol n ∧
      IsMinOn (fun h ↦ discreteHetTotalCost p g { pol with hNS := Function.update pol.hNS n h })
        (Set.Ioi 0) (cdCandHeadwayNS p g pol n) := by
  have hcw2 : (0 : ℝ) < g.cellWidth / 2 := by positivity
  refine ⟨Real.sqrt_pos.mpr (div_pos hnum hden), fun h hh ↦ ?_⟩
  change discreteHetTotalCost p g (setHNS pol n (cdCandHeadwayNS p g pol n)) ≤
    discreteHetTotalCost p g (setHNS pol n h)
  have hmin := recipLinear_isMinOn_Ioi (mul_pos hcw2 hnum) (mul_pos hcw2 hden) hh
  change _ ≤ _ at hmin
  rw [mul_div_mul_left _ _ hcw2.ne', ← cdCandHeadwayNS] at hmin
  linarith [discreteHetTotalCost_setHNS_sub p g pol n (cdCandHeadwayNS p g pol n) hcw.ne',
    discreteHetTotalCost_setHNS_sub p g pol n h hcw.ne']

/-- **Capacity-constrained north/south headway block optimality**: when `0 < g.peakFlNS n`,
`cdFeasibleHeadwayNS p g pol n` satisfies the capacity bound and minimizes `discreteHetTotalCost`
over all positive headways `h > 0` satisfying `g.peakFlNS n / (pol.deltaNS n / h) ≤ C`. -/
theorem cdFeasibleHeadwayNS_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n : Fin N} (hp : p.IsPos) (hcw : 0 < g.cellWidth)
    (hd : 0 < pol.deltaNS n) (hfl : 0 < g.peakFlNS n)
    (hnum : 0 < cdHeadwayNumerNS p g pol n) (hden : 0 < cdHeadwayDenomNS g n) :
    0 < cdFeasibleHeadwayNS p g pol n ∧
      g.peakFlNS n / (pol.deltaNS n / cdFeasibleHeadwayNS p g pol n) ≤ p.vehCapacity ∧
      IsMinOn (fun h ↦ discreteHetTotalCost p g { pol with hNS := Function.update pol.hNS n h })
        {h : ℝ | 0 < h ∧ g.peakFlNS n / (pol.deltaNS n / h) ≤ p.vehCapacity}
        (cdFeasibleHeadwayNS p g pol n) := by
  let u := p.vehCapacity * pol.deltaNS n / g.peakFlNS n
  have hu : 0 < u := div_pos (mul_pos hp.vehCapacity_pos hd) hfl
  have hval : cdFeasibleHeadwayNS p g pol n = min (cdCandHeadwayNS p g pol n) u := by
    simp [cdFeasibleHeadwayNS, hfl, u]
  have hpos : 0 < cdFeasibleHeadwayNS p g pol n := by
    rw [hval]; exact lt_min (Real.sqrt_pos.mpr (div_pos hnum hden)) hu
  refine ⟨hpos, (cap_iff_le_div hd hfl hpos).mpr (by rw [hval]; exact min_le_right _ _),
    fun h hh ↦ ?_⟩
  change discreteHetTotalCost p g (setHNS pol n (cdFeasibleHeadwayNS p g pol n)) ≤
    discreteHetTotalCost p g (setHNS pol n h)
  have hcw2 : (0 : ℝ) < g.cellWidth / 2 := by positivity
  have hmin := recipLinear_isMinOn_Ioc (mul_pos hcw2 hnum) (mul_pos hcw2 hden) hu
    ⟨hh.1, (cap_iff_le_div hd hfl hh.1).mp hh.2⟩
  change _ ≤ _ at hmin
  rw [mul_div_mul_left _ _ hcw2.ne', ← cdCandHeadwayNS, ← hval] at hmin
  linarith [discreteHetTotalCost_setHNS_sub p g pol n (cdFeasibleHeadwayNS p g pol n) hcw.ne',
    discreteHetTotalCost_setHNS_sub p g pol n h hcw.ne']

/-- **East/west line-density block optimality**:
`cdCandDensityEW` is strictly positive and globally minimizes `discreteHetTotalCost` along
coordinate `\delta_{EW}(n') > 0`. -/
theorem cdCandDensityEW_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n' : Fin N}
    (hnum : 0 < cdDensityNumerEW p g n') (hden : 0 < cdDensityDenomEW p g pol n') :
    0 < cdCandDensityEW p g pol n' ∧
      IsMinOn
        (fun d ↦ discreteHetTotalCost p g { pol with deltaEW := Function.update pol.deltaEW n' d })
        (Set.Ioi 0) (cdCandDensityEW p g pol n') := by
  refine ⟨Real.sqrt_pos.mpr (div_pos hnum hden), fun d hd ↦ ?_⟩
  change discreteHetTotalCost p g (setDeltaEW pol n' (cdCandDensityEW p g pol n')) ≤
    discreteHetTotalCost p g (setDeltaEW pol n' d)
  have hmin := recipLinear_isMinOn_Ioi hnum hden hd
  change _ ≤ _ at hmin
  rw [← cdCandDensityEW] at hmin
  linarith [discreteHetTotalCost_setDeltaEW_sub p g pol n' (cdCandDensityEW p g pol n'),
    discreteHetTotalCost_setDeltaEW_sub p g pol n' d]

/-- **North/south line-density block optimality**:
`cdCandDensityNS` is strictly positive and globally minimizes `discreteHetTotalCost` along
coordinate `\delta_{NS}(n) > 0`. -/
theorem cdCandDensityNS_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n : Fin N}
    (hnum : 0 < cdDensityNumerNS p g n) (hden : 0 < cdDensityDenomNS p g pol n) :
    0 < cdCandDensityNS p g pol n ∧
      IsMinOn
        (fun d ↦ discreteHetTotalCost p g { pol with deltaNS := Function.update pol.deltaNS n d })
        (Set.Ioi 0) (cdCandDensityNS p g pol n) := by
  refine ⟨Real.sqrt_pos.mpr (div_pos hnum hden), fun d hd ↦ ?_⟩
  change discreteHetTotalCost p g (setDeltaNS pol n (cdCandDensityNS p g pol n)) ≤
    discreteHetTotalCost p g (setDeltaNS pol n d)
  have hmin := recipLinear_isMinOn_Ioi hnum hden hd
  change _ ≤ _ at hmin
  rw [← cdCandDensityNS] at hmin
  linarith [discreteHetTotalCost_setDeltaNS_sub p g pol n (cdCandDensityNS p g pol n),
    discreteHetTotalCost_setDeltaNS_sub p g pol n d]

/-! ### 3b. Full Coordinate Descent Sweep Monotonicity and Capacity Projection (Appendix C) -/

private theorem cdHeadwayBracket_pos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    {s : ℝ} (hs : 0 ≤ s) (k : Fin N) :
    0 < p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
      p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
      p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * s := by
  have hN : (0 : ℝ) < (N : ℝ) * g.cellWidth := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact Fin.elim0 k
    · exact mul_pos (Nat.cast_pos.mpr hNpos) hg.1
  have h1 := div_nonneg (mul_nonneg hp.unitVehDistCost_nonneg hN.le) hp.vot_pos.le
  have h2 := div_nonneg (mul_nonneg hp.unitVehTimeCost_nonneg hN.le)
    (mul_pos hp.vot_pos hp.cruiseSpeed_pos).le
  have h3 := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hp.unitVehTimeCost_nonneg
    hp.stopDelay_nonneg) hp.vot_pos.le) hg.1.le) hs
  rcases hcost with hd | ht
  · have : 0 < p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot :=
      div_pos (mul_pos hd hN) hp.vot_pos
    linarith
  · have : 0 < p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) :=
      div_pos (mul_pos ht hN) (mul_pos hp.vot_pos hp.cruiseSpeed_pos)
    linarith

private theorem cdHeadwayNumerEW_pos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost) (n' : Fin N) :
    0 < cdHeadwayNumerEW p g pol n' :=
  mul_pos (mul_pos (by norm_num) (hpol.1 n'))
    (cdHeadwayBracket_pos hp hg hcost (Finset.sum_nonneg fun n _ ↦ (hpol.2.1 n).le) n')

private theorem cdHeadwayNumerNS_pos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost) (n : Fin N) :
    0 < cdHeadwayNumerNS p g pol n :=
  mul_pos (mul_pos (by norm_num) (hpol.2.1 n))
    (cdHeadwayBracket_pos hp hg hcost (Finset.sum_nonneg fun n' _ ↦ (hpol.1 n').le) n)

private theorem cdDensityDenomEW_pos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost) (n' : Fin N) :
    0 < cdDensityDenomEW p g pol n' := by
  have hbr := cdHeadwayBracket_pos hp hg hcost
    (Finset.sum_nonneg (s := Finset.univ) fun n _ ↦ (hpol.2.1 n).le) n'
  have hN : 0 ≤ (N : ℝ) * g.cellWidth := mul_nonneg (Nat.cast_nonneg N) hg.1.le
  have h1 := div_nonneg (mul_nonneg hp.unitLineCost_nonneg hN) hp.vot_pos.le
  have h2 := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    hp.unitStopCost_nonneg) hp.vot_pos.le) hg.1.le)
    (Finset.sum_nonneg (s := Finset.univ) fun n _ ↦ (hpol.2.1 n).le)
  have h3 := mul_pos (one_div_pos.mpr (hpol.2.2.1 n')) hbr
  have h5 := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hp.unitVehTimeCost_nonneg
    hp.stopDelay_nonneg) hp.vot_pos.le) hg.1.le)
    (Finset.sum_nonneg (s := Finset.univ) fun n _ ↦ (DiscreteHetPolicy.qNS_pos hpol n).le)
  have h6 : 0 ≤ p.stopDelay * g.flEW n' := mul_nonneg hp.stopDelay_nonneg (hg.2.2.2.2.2.1 n')
  dsimp only [cdDensityDenomEW]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) hg.1) (by linarith)) h6

private theorem cdDensityDenomNS_pos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost) (n : Fin N) :
    0 < cdDensityDenomNS p g pol n := by
  have hbr := cdHeadwayBracket_pos hp hg hcost
    (Finset.sum_nonneg (s := Finset.univ) fun n' _ ↦ (hpol.1 n').le) n
  have hN : 0 ≤ (N : ℝ) * g.cellWidth := mul_nonneg (Nat.cast_nonneg N) hg.1.le
  have h1 := div_nonneg (mul_nonneg hp.unitLineCost_nonneg hN) hp.vot_pos.le
  have h2 := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    hp.unitStopCost_nonneg) hp.vot_pos.le) hg.1.le)
    (Finset.sum_nonneg (s := Finset.univ) fun n' _ ↦ (hpol.1 n').le)
  have h3 := mul_pos (one_div_pos.mpr (hpol.2.2.2 n)) hbr
  have h5 := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hp.unitVehTimeCost_nonneg
    hp.stopDelay_nonneg) hp.vot_pos.le) hg.1.le)
    (Finset.sum_nonneg (s := Finset.univ) fun n' _ ↦ (DiscreteHetPolicy.qEW_pos hpol n').le)
  have h6 : 0 ≤ p.stopDelay * g.flNS n := mul_nonneg hp.stopDelay_nonneg (hg.2.2.2.2.2.2.1 n)
  dsimp only [cdDensityDenomNS]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) hg.1) (by linarith)) h6

private theorem cdFeasibleHeadwayEW_pos_and_cap {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n' : Fin N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hnum : 0 < cdHeadwayNumerEW p g pol n') (hden : 0 < cdHeadwayDenomEW g n') :
    0 < cdFeasibleHeadwayEW p g pol n' ∧
      g.peakFlEW n' / (pol.deltaEW n' / cdFeasibleHeadwayEW p g pol n') ≤ p.vehCapacity := by
  by_cases hfl : 0 < g.peakFlEW n'
  · have h := cdFeasibleHeadwayEW_isMinOn hp hg.1 (hpol.1 n') hfl hnum hden; exact ⟨h.1, h.2.1⟩
  · have hfl0 : g.peakFlEW n' = 0 := le_antisymm (not_lt.mp hfl) (hg.2.2.2.2.2.2.2.2.2.1 n')
    simp only [cdFeasibleHeadwayEW, hfl, ↓reduceIte]; rw [hfl0, zero_div]
    exact ⟨Real.sqrt_pos.mpr (div_pos hnum hden), hp.vehCapacity_pos.le⟩

private theorem cdFeasibleHeadwayNS_pos_and_cap {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n : Fin N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hnum : 0 < cdHeadwayNumerNS p g pol n) (hden : 0 < cdHeadwayDenomNS g n) :
    0 < cdFeasibleHeadwayNS p g pol n ∧
      g.peakFlNS n / (pol.deltaNS n / cdFeasibleHeadwayNS p g pol n) ≤ p.vehCapacity := by
  by_cases hfl : 0 < g.peakFlNS n
  · have h := cdFeasibleHeadwayNS_isMinOn hp hg.1 (hpol.2.1 n) hfl hnum hden; exact ⟨h.1, h.2.1⟩
  · have hfl0 : g.peakFlNS n = 0 := le_antisymm (not_lt.mp hfl) (hg.2.2.2.2.2.2.2.2.2.2 n)
    simp only [cdFeasibleHeadwayNS, hfl, ↓reduceIte]; rw [hfl0, zero_div]
    exact ⟨Real.sqrt_pos.mpr (div_pos hnum hden), hp.vehCapacity_pos.le⟩

private theorem cdFeasibleHeadwayEW_le_of_cap {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n' : Fin N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcap : g.peakFlEW n' / pol.qEW n' ≤ p.vehCapacity)
    (hnum : 0 < cdHeadwayNumerEW p g pol n') (hden : 0 < cdHeadwayDenomEW g n') :
    discreteHetTotalCost p g
      { pol with hEW := Function.update pol.hEW n' (cdFeasibleHeadwayEW p g pol n') } ≤
      discreteHetTotalCost p g pol := by
  by_cases hfl : 0 < g.peakFlEW n'
  · simpa [Function.update_eq_self] using
      (cdFeasibleHeadwayEW_isMinOn hp hg.1 (hpol.1 n') hfl hnum hden).2.2
        ⟨hpol.2.2.1 n', by simpa [DiscreteHetPolicy.qEW_def] using hcap⟩
  · simpa [cdFeasibleHeadwayEW, hfl, Function.update_eq_self] using
      (cdCandHeadwayEW_isMinOn hg.1 hnum hden).2 (hpol.2.2.1 n')

private theorem cdFeasibleHeadwayNS_le_of_cap {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n : Fin N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcap : g.peakFlNS n / pol.qNS n ≤ p.vehCapacity)
    (hnum : 0 < cdHeadwayNumerNS p g pol n) (hden : 0 < cdHeadwayDenomNS g n) :
    discreteHetTotalCost p g
      { pol with hNS := Function.update pol.hNS n (cdFeasibleHeadwayNS p g pol n) } ≤
      discreteHetTotalCost p g pol := by
  by_cases hfl : 0 < g.peakFlNS n
  · simpa [Function.update_eq_self] using
      (cdFeasibleHeadwayNS_isMinOn hp hg.1 (hpol.2.1 n) hfl hnum hden).2.2
        ⟨hpol.2.2.2 n, by simpa [DiscreteHetPolicy.qNS_def] using hcap⟩
  · simpa [cdFeasibleHeadwayNS, hfl, Function.update_eq_self] using
      (cdCandHeadwayNS_isMinOn hg.1 hnum hden).2 (hpol.2.2.2 n)

/-- Sequential east/west unconstrained candidate headway block pass across `n' : Fin N`
(Step 2 of Appendix C, Eq. (21)). -/
@[expose] noncomputable def cdStepCandHEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  (List.finRange N).foldl
    (fun q n' ↦ { q with hEW := Function.update q.hEW n' (cdCandHeadwayEW p g q n') }) pol

/-- Sequential north/south unconstrained candidate headway block pass across `n : Fin N`
(Step 2 of Appendix C, Eq. (21)). -/
@[expose] noncomputable def cdStepCandHNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  (List.finRange N).foldl
    (fun q n ↦ { q with hNS := Function.update q.hNS n (cdCandHeadwayNS p g q n) }) pol

/-- Unconstrained candidate headway pass (`Step 2` of Appendix C, Eq. (21)), updating all
east/west and north/south headways via `cdCandHeadwayEW` and `cdCandHeadwayNS`. -/
@[expose] noncomputable def cdCandHeadways {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  cdStepCandHNS p g (cdStepCandHEW p g pol)

/-- Sequential east/west capacity-projected headway block pass across `n' : Fin N`. -/
@[expose] noncomputable def cdStepHEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  (List.finRange N).foldl
    (fun q n' ↦ { q with hEW := Function.update q.hEW n' (cdFeasibleHeadwayEW p g q n') }) pol

/-- Sequential north/south capacity-projected headway block pass across `n : Fin N`. -/
@[expose] noncomputable def cdStepHNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  (List.finRange N).foldl
    (fun q n ↦ { q with hNS := Function.update q.hNS n (cdFeasibleHeadwayNS p g q n) }) pol

/-- Sequential east/west line-density block pass across `n' : Fin N`
(Step 3 of Appendix C, Eq. (22)). -/
@[expose] noncomputable def cdStepDeltaEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  (List.finRange N).foldl
    (fun q n' ↦ { q with deltaEW := Function.update q.deltaEW n' (cdCandDensityEW p g q n') }) pol

/-- Sequential north/south line-density block pass across `n : Fin N`
(Step 3 of Appendix C, Eq. (22)). -/
@[expose] noncomputable def cdStepDeltaNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  (List.finRange N).foldl
    (fun q n ↦ { q with deltaNS := Function.update q.deltaNS n (cdCandDensityNS p g q n) }) pol

/-- Capacity-projecting headway pass, updating all east/west and north/south headways
via `cdFeasibleHeadwayEW` and `cdFeasibleHeadwayNS`. -/
@[expose] noncomputable def cdProjectHeadways {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  cdStepHNS p g (cdStepHEW p g pol)

/-- Capacity-clamping headway pass (`Step 4` of Appendix C, Eq. (23)), setting
`h_{EW}(n') = min(h_{EW}(n'), C * \delta_{EW}(n') / \lambda_{fl}^{EW}(n'))` when
`\lambda_{fl}^{EW}(n') > 0` (and keeping `h_{EW}(n')` when `\lambda_{fl}^{EW}(n') \le 0`), and
analogously for `h_{NS}(n)`. -/
@[expose] noncomputable def cdClampHeadways {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N where
  deltaEW := pol.deltaEW
  deltaNS := pol.deltaNS
  hEW n' := if 0 < g.peakFlEW n' then
    min (pol.hEW n') (p.vehCapacity * pol.deltaEW n' / g.peakFlEW n') else pol.hEW n'
  hNS n := if 0 < g.peakFlNS n then
    min (pol.hNS n) (p.vehCapacity * pol.deltaNS n / g.peakFlNS n) else pol.hNS n

/-- One complete alternating block coordinate descent sweep (`Steps 2–4` of Appendix C) across
all `4 N` decision coordinates: unconstrained headway update (`Step 2`), line-density update
(`Step 3`), and headway capacity clamping (`Step 4`). -/
@[expose] noncomputable def cdSweep {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  cdClampHeadways p g (cdStepDeltaNS p g (cdStepDeltaEW p g (cdCandHeadways p g pol)))

private theorem foldl_cap_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (step : DiscreteHetPolicy N → Fin N → DiscreteHetPolicy N)
    (cap : DiscreteHetPolicy N → Fin N → Prop)
    (inv : DiscreteHetPolicy N → DiscreteHetPolicy N → Prop)
    (hinv_refl : ∀ q, inv q q)
    (hinv_trans : ∀ q₁ q₂ q₃, inv q₁ q₂ → inv q₂ q₃ → inv q₁ q₃)
    (hstep : ∀ q (a : Fin N), q.IsPos →
      (step q a).IsPos ∧ cap (step q a) a ∧ inv q (step q a) ∧
        (∀ k ≠ a, cap q k → cap (step q a) k) ∧
        (cap q a → discreteHetTotalCost p g (step q a) ≤ discreteHetTotalCost p g q))
    (L : List (Fin N)) (q : DiscreteHetPolicy N) (hq : q.IsPos)
    (hout : ∀ k ∉ L, cap q k) :
    (L.foldl step q).IsPos ∧ (∀ k, cap (L.foldl step q) k) ∧ inv q (L.foldl step q) ∧
      ((∀ k ∈ L, cap q k) →
        discreteHetTotalCost p g (L.foldl step q) ≤ discreteHetTotalCost p g q) := by
  induction L generalizing q with
  | nil => exact ⟨hq, fun k ↦ hout k (by simp), hinv_refl q, fun _ ↦ le_rfl⟩
  | cons a tl ih =>
    have hs := hstep q a hq
    have hout1 : ∀ k ∉ tl, cap (step q a) k := fun k hk ↦ by
      by_cases hka : k = a
      · subst hka; exact hs.2.1
      · exact hs.2.2.2.1 k hka (hout k (by simp [hka, hk]))
    have hih := ih (step q a) hs.1 hout1
    refine ⟨hih.1, hih.2.1, hinv_trans q (step q a) _ hs.2.2.1 hih.2.2.1, fun hin ↦ ?_⟩
    have h2 := hih.2.2.2 fun k hk ↦ by
      by_cases hka : k = a
      · subst hka; exact hs.2.1
      · exact hs.2.2.2.1 k hka (hin k (by simp [hk]))
    exact h2.trans (hs.2.2.2.2 (hin a (by simp)))

private theorem cdStepHEW_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (pol : DiscreteHetPolicy N) (hpol : pol.IsPos) :
    (cdStepHEW p g pol).IsPos ∧
      (∀ n', g.peakFlEW n' / (cdStepHEW p g pol).qEW n' ≤ p.vehCapacity) ∧
      (∀ n, (cdStepHEW p g pol).deltaNS n = pol.deltaNS n) ∧
      (∀ n, (cdStepHEW p g pol).hNS n = pol.hNS n) ∧
      (discreteHetSatisfiesCapacity p g pol →
        discreteHetTotalCost p g (cdStepHEW p g pol) ≤ discreteHetTotalCost p g pol) := by
  have h := foldl_cap_spec p g
    (fun r n' ↦ { r with hEW := Function.update r.hEW n' (cdFeasibleHeadwayEW p g r n') })
    (fun r n' ↦ g.peakFlEW n' / r.qEW n' ≤ p.vehCapacity)
    (fun r₁ r₂ ↦ (∀ n, r₂.deltaNS n = r₁.deltaNS n) ∧ (∀ n, r₂.hNS n = r₁.hNS n))
    (fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)
    (fun _ _ _ h₁ h₂ ↦ ⟨fun n ↦ (h₂.1 n).trans (h₁.1 n), fun n ↦ (h₂.2 n).trans (h₁.2 n)⟩)
    (fun q a hq ↦ by
      have hnum := cdHeadwayNumerEW_pos hp hg hq hcost a
      have hden : 0 < cdHeadwayDenomEW g a := div_pos (hboTrEW a) hg.1
      have hf := cdFeasibleHeadwayEW_pos_and_cap hp hg hq hnum hden
      refine ⟨⟨hq.1, hq.2.1, fun n' ↦ ?_, hq.2.2.2⟩,
        by simpa [DiscreteHetPolicy.qEW_def] using hf.2,
        ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun k hk hc ↦ ?_, fun hc ↦
        cdFeasibleHeadwayEW_le_of_cap hp hg hq hc hnum hden⟩
      · by_cases hn : n' = a <;> simp [hn, hf.1, hq.2.2.1 n']
      · simpa [DiscreteHetPolicy.qEW_def, hk] using hc)
    (List.finRange N) pol hpol (fun n' hn' ↦ absurd (List.mem_finRange n') hn')
  exact ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.1.2, fun hc ↦ h.2.2.2 fun n' _ ↦ hc.1 n'⟩

private theorem cdStepHNS_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrNS : ∀ n, 0 < g.boTrNS n) (pol : DiscreteHetPolicy N) (hpol : pol.IsPos) :
    (cdStepHNS p g pol).IsPos ∧
      (∀ n, g.peakFlNS n / (cdStepHNS p g pol).qNS n ≤ p.vehCapacity) ∧
      (∀ n', (cdStepHNS p g pol).deltaEW n' = pol.deltaEW n') ∧
      (∀ n', (cdStepHNS p g pol).hEW n' = pol.hEW n') ∧
      ((∀ n, g.peakFlNS n / pol.qNS n ≤ p.vehCapacity) →
        discreteHetTotalCost p g (cdStepHNS p g pol) ≤ discreteHetTotalCost p g pol) := by
  have h := foldl_cap_spec p g
    (fun r n ↦ { r with hNS := Function.update r.hNS n (cdFeasibleHeadwayNS p g r n) })
    (fun r n ↦ g.peakFlNS n / r.qNS n ≤ p.vehCapacity)
    (fun r₁ r₂ ↦ (∀ n', r₂.deltaEW n' = r₁.deltaEW n') ∧ (∀ n', r₂.hEW n' = r₁.hEW n'))
    (fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)
    (fun _ _ _ h₁ h₂ ↦ ⟨fun n' ↦ (h₂.1 n').trans (h₁.1 n'), fun n' ↦ (h₂.2 n').trans (h₁.2 n')⟩)
    (fun q a hq ↦ by
      have hnum := cdHeadwayNumerNS_pos hp hg hq hcost a
      have hden : 0 < cdHeadwayDenomNS g a := div_pos (hboTrNS a) hg.1
      have hf := cdFeasibleHeadwayNS_pos_and_cap hp hg hq hnum hden
      refine ⟨⟨hq.1, hq.2.1, hq.2.2.1, fun n ↦ ?_⟩,
        by simpa [DiscreteHetPolicy.qNS_def] using hf.2,
        ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun k hk hc ↦ ?_, fun hc ↦
        cdFeasibleHeadwayNS_le_of_cap hp hg hq hc hnum hden⟩
      · by_cases hn : n = a <;> simp [hn, hf.1, hq.2.2.2 n]
      · simpa [DiscreteHetPolicy.qNS_def, hk] using hc)
    (List.finRange N) pol hpol (fun n hn ↦ absurd (List.mem_finRange n) hn)
  exact ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.1.2, fun hc ↦ h.2.2.2 fun n _ ↦ hc n⟩

private theorem foldl_pos_cost_le {N : ℕ} (p : TransitParams)
    (step : DiscreteHetPolicy N → Fin N → DiscreteHetPolicy N)
    (g : DiscreteHetGrid N)
    (hstep : ∀ q (k : Fin N), q.IsPos →
      (step q k).IsPos ∧ discreteHetTotalCost p g (step q k) ≤ discreteHetTotalCost p g q)
    (L : List (Fin N)) (q : DiscreteHetPolicy N) (hq : q.IsPos) :
    (L.foldl step q).IsPos ∧
      discreteHetTotalCost p g (L.foldl step q) ≤ discreteHetTotalCost p g q := by
  induction L generalizing q with
  | nil => exact ⟨hq, le_rfl⟩
  | cons a tl ih =>
    have h1 := hstep q a hq
    have h2 := ih (step q a) h1.1
    exact ⟨h2.1, h2.2.trans h1.2⟩

private theorem cdStepDeltaEW_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboAlEW : ∀ n', 0 < g.boAlEW n') (pol : DiscreteHetPolicy N) (hpol : pol.IsPos) :
    (cdStepDeltaEW p g pol).IsPos ∧
      discreteHetTotalCost p g (cdStepDeltaEW p g pol) ≤ discreteHetTotalCost p g pol := by
  refine foldl_pos_cost_le p _ g (fun q a hq ↦ ?_) (List.finRange N) pol hpol
  have hnum : 0 < cdDensityNumerEW p g a :=
    div_pos (mul_pos hp.walkFactor_pos (hboAlEW a)) (mul_pos (by norm_num) hp.walkSpeed_pos)
  have hopt := cdCandDensityEW_isMinOn hnum (cdDensityDenomEW_pos hp hg hq hcost a)
  refine ⟨⟨fun n' ↦ ?_, hq.2.1, hq.2.2.1, hq.2.2.2⟩, ?_⟩
  · by_cases hn : n' = a <;> simp [hn, hopt.1, hq.1 n']
  · simpa [Function.update_eq_self] using hopt.2 (hq.1 a)

private theorem cdStepDeltaNS_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboAlNS : ∀ n, 0 < g.boAlNS n) (pol : DiscreteHetPolicy N) (hpol : pol.IsPos) :
    (cdStepDeltaNS p g pol).IsPos ∧
      discreteHetTotalCost p g (cdStepDeltaNS p g pol) ≤ discreteHetTotalCost p g pol := by
  refine foldl_pos_cost_le p _ g (fun q a hq ↦ ?_) (List.finRange N) pol hpol
  have hnum : 0 < cdDensityNumerNS p g a :=
    div_pos (mul_pos hp.walkFactor_pos (hboAlNS a)) (mul_pos (by norm_num) hp.walkSpeed_pos)
  have hopt := cdCandDensityNS_isMinOn hnum (cdDensityDenomNS_pos hp hg hq hcost a)
  refine ⟨⟨hq.1, fun n ↦ ?_, hq.2.2.1, hq.2.2.2⟩, ?_⟩
  · by_cases hn : n = a <;> simp [hn, hopt.1, hq.2.1 n]
  · simpa [Function.update_eq_self] using hopt.2 (hq.2.1 a)

/-- `cdProjectHeadways` preserves strict policy positivity (`DiscreteHetPolicy.IsPos`). -/
theorem cdProjectHeadways_isPos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n) :
    (cdProjectHeadways p g pol).IsPos :=
  (cdStepHNS_spec p g hp hg hcost hboTrNS _
    (cdStepHEW_spec p g hp hg hcost hboTrEW pol hpol).1).1

/-- `cdProjectHeadways` enforces `discreteHetSatisfiesCapacity` across all `2 N` corridors. -/
theorem cdProjectHeadways_satisfiesCapacity {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n) :
    discreteHetSatisfiesCapacity p g (cdProjectHeadways p g pol) := by
  have hEW := cdStepHEW_spec p g hp hg hcost hboTrEW pol hpol
  have hNS := cdStepHNS_spec p g hp hg hcost hboTrNS (cdStepHEW p g pol) hEW.1
  refine ⟨fun n' ↦ ?_, hNS.2.1⟩
  have hq : (cdProjectHeadways p g pol).qEW n' = (cdStepHEW p g pol).qEW n' := by
    change (cdStepHNS p g (cdStepHEW p g pol)).qEW n' = (cdStepHEW p g pol).qEW n'
    rw [DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qEW_def, hNS.2.2.1, hNS.2.2.2.1]
  rw [hq]
  exact hEW.2.1 n'

/-- `cdProjectHeadways` monotonically decreases `discreteHetTotalCost` from any capacity-feasible
positive policy. -/
theorem discreteHetTotalCost_cdProjectHeadways_le {N : ℕ} {p : TransitParams}
    {g : DiscreteHetGrid N} {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg)
    (hpol : pol.IsPos) (hcap : discreteHetSatisfiesCapacity p g pol)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n) :
    discreteHetTotalCost p g (cdProjectHeadways p g pol) ≤ discreteHetTotalCost p g pol := by
  have hEW := cdStepHEW_spec p g hp hg hcost hboTrEW pol hpol
  have hNS := cdStepHNS_spec p g hp hg hcost hboTrNS (cdStepHEW p g pol) hEW.1
  have hcapNS : ∀ n, g.peakFlNS n / (cdStepHEW p g pol).qNS n ≤ p.vehCapacity := by
    intro n
    have hq : (cdStepHEW p g pol).qNS n = pol.qNS n := by
      rw [DiscreteHetPolicy.qNS_def, DiscreteHetPolicy.qNS_def, hEW.2.2.1, hEW.2.2.2.1]
    rw [hq]
    exact hcap.2 n
  exact (hNS.2.2.2.2 hcapNS).trans (hEW.2.2.2.2 hcap)

private theorem cdStepCandHEW_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (pol : DiscreteHetPolicy N) (hpol : pol.IsPos) :
    (cdStepCandHEW p g pol).IsPos ∧
      discreteHetTotalCost p g (cdStepCandHEW p g pol) ≤ discreteHetTotalCost p g pol := by
  refine foldl_pos_cost_le p _ g (fun q a hq ↦ ?_) (List.finRange N) pol hpol
  have hopt := cdCandHeadwayEW_isMinOn hg.1 (cdHeadwayNumerEW_pos hp hg hq hcost a)
    (div_pos (hboTrEW a) hg.1)
  refine ⟨⟨hq.1, hq.2.1, fun n' ↦ ?_, hq.2.2.2⟩, ?_⟩
  · by_cases hn : n' = a <;> simp [hn, hopt.1, hq.2.2.1 n']
  · simpa [Function.update_eq_self] using hopt.2 (hq.2.2.1 a)

private theorem cdStepCandHNS_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrNS : ∀ n, 0 < g.boTrNS n) (pol : DiscreteHetPolicy N) (hpol : pol.IsPos) :
    (cdStepCandHNS p g pol).IsPos ∧
      discreteHetTotalCost p g (cdStepCandHNS p g pol) ≤ discreteHetTotalCost p g pol := by
  refine foldl_pos_cost_le p _ g (fun q a hq ↦ ?_) (List.finRange N) pol hpol
  have hopt := cdCandHeadwayNS_isMinOn hg.1 (cdHeadwayNumerNS_pos hp hg hq hcost a)
    (div_pos (hboTrNS a) hg.1)
  refine ⟨⟨hq.1, hq.2.1, hq.2.2.1, fun n ↦ ?_⟩, ?_⟩
  · by_cases hn : n = a <;> simp [hn, hopt.1, hq.2.2.2 n]
  · simpa [Function.update_eq_self] using hopt.2 (hq.2.2.2 a)

private theorem clamp_pos {C d h fl : ℝ} (hC : 0 < C) (hd : 0 < d) (hh : 0 < h) :
    0 < if 0 < fl then min h (C * d / fl) else h := by
  split_ifs with hfl
  · exact lt_min hh (div_pos (mul_pos hC hd) hfl)
  · exact hh

private theorem clamp_cap {C d h fl : ℝ} (hC : 0 < C) (hd : 0 < d) (hh : 0 < h)
    (hfl0 : 0 ≤ fl) :
    fl / (d / (if 0 < fl then min h (C * d / fl) else h)) ≤ C := by
  split_ifs with hfl
  · have hpos := lt_min hh (div_pos (mul_pos hC hd) hfl)
    rw [div_le_iff₀ (div_pos hd hpos), mul_div_assoc', le_div_iff₀ hpos]
    calc fl * min h (C * d / fl) ≤ fl * (C * d / fl) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hfl.le
      _ = C * d := mul_div_cancel₀ _ hfl.ne'
  · rw [le_antisymm (not_lt.mp hfl) hfl0, zero_div]; exact hC.le

private theorem clamp_eq_self {C d h fl : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hcap : fl / (d / h) ≤ C) :
    (if 0 < fl then min h (C * d / fl) else h) = h := by
  split_ifs with hfl
  · rw [div_le_iff₀ (div_pos hd hh), mul_div_assoc', le_div_iff₀ hh] at hcap
    exact min_eq_left ((le_div_iff₀ hfl).mpr (by nlinarith))
  · rfl

private theorem cdClampHeadways_isPos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hpol : pol.IsPos) :
    (cdClampHeadways p g pol).IsPos :=
  ⟨hpol.1, hpol.2.1,
    fun n' ↦ clamp_pos hp.vehCapacity_pos (hpol.1 n') (hpol.2.2.1 n'),
    fun n ↦ clamp_pos hp.vehCapacity_pos (hpol.2.1 n) (hpol.2.2.2 n)⟩

private theorem cdClampHeadways_satisfiesCapacity {N : ℕ} {p : TransitParams}
    {g : DiscreteHetGrid N} {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg)
    (hpol : pol.IsPos) :
    discreteHetSatisfiesCapacity p g (cdClampHeadways p g pol) :=
  ⟨fun n' ↦ clamp_cap hp.vehCapacity_pos (hpol.1 n') (hpol.2.2.1 n') (hg.2.2.2.2.2.2.2.2.2.1 n'),
   fun n ↦ clamp_cap hp.vehCapacity_pos (hpol.2.1 n) (hpol.2.2.2 n) (hg.2.2.2.2.2.2.2.2.2.2 n)⟩

private theorem cdClampHeadways_eq_self_of_satisfiesCapacity {N : ℕ} {p : TransitParams}
    {g : DiscreteHetGrid N} {pol : DiscreteHetPolicy N} (hpol : pol.IsPos)
    (hcap : discreteHetSatisfiesCapacity p g pol) :
    cdClampHeadways p g pol = pol := by
  ext k
  · rfl
  · rfl
  · exact clamp_eq_self (hpol.1 k) (hpol.2.2.1 k)
      (by simpa [DiscreteHetPolicy.qEW_def] using hcap.1 k)
  · exact clamp_eq_self (hpol.2.1 k) (hpol.2.2.2 k)
      (by simpa [DiscreteHetPolicy.qNS_def] using hcap.2 k)

private theorem cdUnconstrainedSweep_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n)
    (hboAlEW : ∀ n', 0 < g.boAlEW n') (hboAlNS : ∀ n, 0 < g.boAlNS n) :
    let pol3 := cdStepDeltaNS p g (cdStepDeltaEW p g (cdCandHeadways p g pol))
    pol3.IsPos ∧ discreteHetTotalCost p g pol3 ≤ discreteHetTotalCost p g pol := by
  have hEW := cdStepCandHEW_spec p g hp hg hcost hboTrEW pol hpol
  have hNS := cdStepCandHNS_spec p g hp hg hcost hboTrNS _ hEW.1
  have hdEW := cdStepDeltaEW_spec p g hp hg hcost hboAlEW _ hNS.1
  have hdNS := cdStepDeltaNS_spec p g hp hg hcost hboAlNS _ hdEW.1
  exact ⟨hdNS.1, hdNS.2.trans (hdEW.2.trans (hNS.2.trans hEW.2))⟩

/-- A full coordinate descent sweep `cdSweep` preserves strict policy positivity
(`DiscreteHetPolicy.IsPos`). -/
theorem cdSweep_isPos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n)
    (hboAlEW : ∀ n', 0 < g.boAlEW n') (hboAlNS : ∀ n, 0 < g.boAlNS n) :
    (cdSweep p g pol).IsPos :=
  cdClampHeadways_isPos hp
    (cdUnconstrainedSweep_spec p g hp hg hpol hcost hboTrEW hboTrNS hboAlEW hboAlNS).1

/-- A full coordinate descent sweep `cdSweep` enforces `discreteHetSatisfiesCapacity` across all
`2 N` corridors (`Step 4` of Appendix C, Eq. (23)). -/
theorem cdSweep_satisfiesCapacity {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n)
    (hboAlEW : ∀ n', 0 < g.boAlEW n') (hboAlNS : ∀ n, 0 < g.boAlNS n) :
    discreteHetSatisfiesCapacity p g (cdSweep p g pol) :=
  cdClampHeadways_satisfiesCapacity hp hg
    (cdUnconstrainedSweep_spec p g hp hg hpol hcost hboTrEW hboTrNS hboAlEW hboAlNS).1

/-- Steps 2–3 of Appendix C (`cdCandHeadways` followed by `cdStepDeltaEW` and `cdStepDeltaNS`)
monotonically decrease `discreteHetTotalCost` from any positive policy `pol`. -/
theorem discreteHetTotalCost_cdUnconstrainedSweep_le {N : ℕ} {p : TransitParams}
    {g : DiscreteHetGrid N} {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg)
    (hpol : pol.IsPos) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n)
    (hboAlEW : ∀ n', 0 < g.boAlEW n') (hboAlNS : ∀ n, 0 < g.boAlNS n) :
    discreteHetTotalCost p g
        (cdStepDeltaNS p g (cdStepDeltaEW p g (cdCandHeadways p g pol))) ≤
      discreteHetTotalCost p g pol :=
  (cdUnconstrainedSweep_spec p g hp hg hpol hcost hboTrEW hboTrNS hboAlEW hboAlNS).2

/-- **Monotonic descent of the Appendix C sweep** when Step 4 capacity clamping is inactive: if the
unconstrained Step 2–3 iterate `cdStepDeltaNS p g (cdStepDeltaEW p g (cdCandHeadways p g pol))`
already satisfies `discreteHetSatisfiesCapacity`, then `cdSweep p g pol` never increases
`discreteHetTotalCost`. -/
theorem discreteHetTotalCost_cdSweep_le {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n)
    (hboAlEW : ∀ n', 0 < g.boAlEW n') (hboAlNS : ∀ n, 0 < g.boAlNS n)
    (hcap : discreteHetSatisfiesCapacity p g
      (cdStepDeltaNS p g (cdStepDeltaEW p g (cdCandHeadways p g pol)))) :
    discreteHetTotalCost p g (cdSweep p g pol) ≤ discreteHetTotalCost p g pol := by
  have h := cdUnconstrainedSweep_spec p g hp hg hpol hcost hboTrEW hboTrNS hboAlEW hboAlNS
  rw [cdSweep, cdClampHeadways_eq_self_of_satisfiesCapacity h.1 hcap]
  exact h.2

end BlockOptimality

/-! ### 4. Appendix C Formula Discrepancies and Counterexamples -/

section ErrataWitnesses

private theorem two_mul_sqrt_lt_recipLinear {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hne : x ^ 2 ≠ a / b) : 2 * Real.sqrt (a * b) < a / x + b * x := by
  refine lt_of_le_of_ne (recipLinear_ge_two_mul_sqrt ha.le hb.le hx) fun heq ↦ hne ?_
  have hsq : (a / x - b * x) ^ 2 = 0 := by
    have hid : (a / x - b * x) ^ 2 = (a / x + b * x) ^ 2 - 4 * ((a / x) * (b * x)) := by ring
    have hprod : (a / x) * (b * x) = a * b := by field_simp [hx.ne']
    have hrt : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
    rw [hid, ← heq, hprod,
      show (2 * Real.sqrt (a * b)) ^ 2 = 4 * Real.sqrt (a * b) ^ 2 by ring, hrt]
    ring
  have hdiff : a / x = b * x := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [div_eq_iff hx.ne'] at hdiff
  have hmul : b * x ^ 2 = a := by linarith [show b * x * x = b * x ^ 2 by ring]
  exact eq_div_of_mul_eq hb.ne' (by linarith)

/-- Verbatim printed candidate east/west headway formula in Appendix C, which prints `2
\delta_{EW}` instead of `4 \delta_{EW}`
in the numerator and divides by the `{E, W}`-only boarding+alighting row sum
`boAlEW_dir / g.cellWidth = \Delta \sum_n (\lambda_{bo}^{EW} + \lambda_{al}^{EW})` rather than
the `{E, W}` boarding+transferring row sum `g.boTrEW n' / g.cellWidth`. -/
@[expose] noncomputable def printedCdHeadwayEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (boAlEW_dir : ℝ) (n' : Fin N) : ℝ :=
  Real.sqrt
    ((2 * pol.deltaEW n' *
      (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
       p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
       p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n)) /
     (boAlEW_dir / g.cellWidth))

/-- Verbatim printed east/west line-density formula in Appendix C
(Eq. (22), `IEEE-conference-template-062824.tex:597-612`, evaluated at `\omega_w = \beta_w`),
which omits the factor `2` on agency-cost terms and the factor `4` on `\pi_s / \mu` inside the
`4 v_w [...]` denominator bracket. -/
@[expose] noncomputable def printedCdDensityEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  Real.sqrt
    ((p.walkFactor * (g.boAlEW n' / g.cellWidth) / (4 * p.walkSpeed)) /
     (p.unitLineCost * ((N : ℝ) * g.cellWidth) / p.vot +
      p.unitStopCost / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n +
      (1 / pol.hEW n') *
        (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
         p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
         p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n) +
      p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.qNS n +
      p.stopDelay * (g.flEW n' / g.cellWidth)))

/-- Concrete Erratum 4a counterexample on `paperBenchmarkParams 25`,
`DiscreteHetGrid.ofDemandField 2 5 asymmetricBenchmarkDemand`, and `benchmarkDiscreteHetPolicy` at
row `n' = 0`: the verbatim printed update `printedCdHeadwayEW` (with `{E, W}`-only
boarding+alighting sum `boAlEW_dir = 26,500`) does not equal the true block minimizer
`cdCandHeadwayEW` and yields strictly higher `discreteHetTotalCost`. -/
theorem paperBenchmark_printedCdHeadwayEW_suboptimal :
    let p := paperBenchmarkParams 25
    let g := DiscreteHetGrid.ofDemandField 2 5 asymmetricBenchmarkDemand
    let pol := benchmarkDiscreteHetPolicy
    let boAlEW_dir : ℝ := (5 : ℝ) ^ 2 * ∑ n : Fin 2,
      ((asymmetricBenchmarkDemand.bo .east (cellCenter 2 5 n, cellCenter 2 5 0) +
        asymmetricBenchmarkDemand.al .east (cellCenter 2 5 n, cellCenter 2 5 0)) +
       (asymmetricBenchmarkDemand.bo .west (cellCenter 2 5 n, cellCenter 2 5 0) +
        asymmetricBenchmarkDemand.al .west (cellCenter 2 5 n, cellCenter 2 5 0)))
    let hpr := printedCdHeadwayEW p g pol boAlEW_dir 0
    0 < hpr ∧ hpr ≠ cdCandHeadwayEW p g pol 0 ∧
      discreteHetTotalCost p g
          { pol with hEW := Function.update pol.hEW 0 (cdCandHeadwayEW p g pol 0) } <
        discreteHetTotalCost p g { pol with hEW := Function.update pol.hEW 0 hpr } := by
  intro p g pol boAlEW_dir hpr
  have hcw : g.cellWidth = 5 := rfl
  have hboTr : g.boTrEW 0 = 18000 := by
    simp only [g, DiscreteHetGrid.ofDemandField_boTrEW, Fin.sum_univ_two,
      asymmetricBenchmarkDemand_bo, asymmetricBenchmarkDemand_tr, cellCenter_def]
    norm_num
  have hboAl_dir : boAlEW_dir = 26500 := by
    simp only [boAlEW_dir, Fin.sum_univ_two, asymmetricBenchmarkDemand_bo,
      asymmetricBenchmarkDemand_al, cellCenter_def]
    norm_num
  have hnum : cdHeadwayNumerEW p g pol 0 = 512 / 25 := by
    simp only [cdHeadwayNumerEW, p, g, pol, paperBenchmarkParams_unitVehDistCost,
      paperBenchmarkParams_unitVehTimeCost, paperBenchmarkParams_vot,
      paperBenchmarkParams_cruiseSpeed, paperBenchmarkParams_stopDelay,
      DiscreteHetGrid.ofDemandField_cellWidth, benchmarkDiscreteHetPolicy_deltaEW,
      benchmarkDiscreteHetPolicy_deltaNS, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hden : cdHeadwayDenomEW g 0 = 3600 := by rw [cdHeadwayDenomEW, hboTr, hcw]; norm_num
  have hcand_val : cdCandHeadwayEW p g pol 0 = Real.sqrt (32 / 5625) := by
    rw [cdCandHeadwayEW, hnum, hden]; norm_num
  have hpr_val : hpr = Real.sqrt (64 / 33125) := by
    dsimp only [hpr]
    rw [printedCdHeadwayEW, hboAl_dir, hcw]
    simp only [p, pol, paperBenchmarkParams_unitVehDistCost,
      paperBenchmarkParams_unitVehTimeCost, paperBenchmarkParams_vot,
      paperBenchmarkParams_cruiseSpeed, paperBenchmarkParams_stopDelay,
      benchmarkDiscreteHetPolicy_deltaEW, benchmarkDiscreteHetPolicy_deltaNS, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpr_pos : 0 < hpr := by rw [hpr_val]; exact Real.sqrt_pos.mpr (by norm_num)
  have hsq_pr : hpr ^ 2 = 64 / 33125 := by rw [hpr_val, Real.sq_sqrt (by norm_num)]
  have hne : hpr ≠ cdCandHeadwayEW p g pol 0 := by
    rw [hpr_val, hcand_val]; intro heq
    have hsq := congrArg (fun x ↦ x ^ 2) heq
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hsub1 := discreteHetTotalCost_setHEW_sub p g pol 0 (cdCandHeadwayEW p g pol 0)
    (by rw [hcw]; norm_num)
  have hsub2 := discreteHetTotalCost_setHEW_sub p g pol 0 hpr (by rw [hcw]; norm_num)
  have hA : (g.cellWidth / 2) * cdHeadwayNumerEW p g pol 0 = 256 / 5 := by
    rw [hcw, hnum]; norm_num
  have hB : (g.cellWidth / 2) * cdHeadwayDenomEW g 0 = 9000 := by
    rw [hcw, hden]; norm_num
  have hat_opt := (recipLinear_at_sqrt_div (by norm_num : (0 : ℝ) < 256 / 5)
    (by norm_num : (0 : ℝ) < 9000)).2
  have hopt_eq : (256 / 5) / cdCandHeadwayEW p g pol 0 + 9000 * cdCandHeadwayEW p g pol 0 =
      2 * Real.sqrt ((256 / 5) * 9000) := by
    have hr : (256 / 5 : ℝ) / 9000 = 32 / 5625 := by norm_num
    rw [hcand_val, ← hr]; exact hat_opt
  have hpr_gt : 2 * Real.sqrt ((256 / 5) * 9000) < (256 / 5) / hpr + 9000 * hpr :=
    two_mul_sqrt_lt_recipLinear (by norm_num) (by norm_num) hpr_pos (by rw [hsq_pr]; norm_num)
  refine ⟨hpr_pos, hne, ?_⟩
  change discreteHetTotalCost p g (setHEW pol 0 (cdCandHeadwayEW p g pol 0)) <
    discreteHetTotalCost p g (setHEW pol 0 hpr)
  rw [hA, hB] at hsub1 hsub2
  linarith

/-- Concrete Erratum 4b counterexample on `paperBenchmarkParams 25`,
`DiscreteHetGrid.ofDemandField 2 5 asymmetricBenchmarkDemand`, and `benchmarkDiscreteHetPolicy` at
row `n' = 0`: `printedCdDensityEW` differs from `cdCandDensityEW` and yields strictly higher
`discreteHetTotalCost`. -/
theorem paperBenchmark_printedCdDensityEW_suboptimal :
    let p := paperBenchmarkParams 25
    let g := DiscreteHetGrid.ofDemandField 2 5 asymmetricBenchmarkDemand
    let pol := benchmarkDiscreteHetPolicy
    let dpr := printedCdDensityEW p g pol 0
    0 < dpr ∧ dpr ≠ cdCandDensityEW p g pol 0 ∧
      discreteHetTotalCost p g
          { pol with deltaEW := Function.update pol.deltaEW 0 (cdCandDensityEW p g pol 0) } <
        discreteHetTotalCost p g { pol with deltaEW := Function.update pol.deltaEW 0 dpr } := by
  intro p g pol dpr
  have huniv : (Finset.univ : Finset Direction) = {.east, .west, .north, .south} := by decide
  have hboAl : g.boAlEW 0 = 53000 := by
    simp only [g, DiscreteHetGrid.ofDemandField_boAlEW, Fin.sum_univ_two, huniv, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, asymmetricBenchmarkDemand_bo, asymmetricBenchmarkDemand_al,
      cellCenter_def]
    norm_num
  have hflEW : g.flEW 0 = 73750 := by
    simp only [g, DiscreteHetGrid.ofDemandField_flEW, Fin.sum_univ_two,
      asymmetricBenchmarkDemand_fl_north, asymmetricBenchmarkDemand_fl_south, cellCenter_def]
    norm_num
  have hnum : cdDensityNumerEW p g 0 = 13250 := by
    rw [cdDensityNumerEW, hboAl]
    simp only [p, paperBenchmarkParams_walkFactor, paperBenchmarkParams_walkSpeed]; norm_num
  have hden : cdDensityDenomEW p g pol 0 = 16841 / 20 := by
    rw [cdDensityDenomEW, hflEW]
    simp only [p, g, pol, paperBenchmarkParams_unitLineCost, paperBenchmarkParams_unitStopCost,
      paperBenchmarkParams_unitVehDistCost, paperBenchmarkParams_unitVehTimeCost,
      paperBenchmarkParams_vot, paperBenchmarkParams_cruiseSpeed, paperBenchmarkParams_stopDelay,
      DiscreteHetGrid.ofDemandField_cellWidth, DiscreteHetPolicy.qNS_def,
      benchmarkDiscreteHetPolicy_deltaNS, benchmarkDiscreteHetPolicy_hEW,
      benchmarkDiscreteHetPolicy_hNS, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcand_val : cdCandDensityEW p g pol 0 = Real.sqrt (265000 / 16841) := by
    rw [cdCandDensityEW, hnum, hden]; norm_num
  have hpr_val : dpr = Real.sqrt (795000 / 43699) := by
    dsimp only [dpr]
    rw [printedCdDensityEW, hboAl, hflEW]
    simp only [p, g, pol, paperBenchmarkParams_walkFactor, paperBenchmarkParams_walkSpeed,
      paperBenchmarkParams_unitLineCost, paperBenchmarkParams_unitStopCost,
      paperBenchmarkParams_unitVehDistCost, paperBenchmarkParams_unitVehTimeCost,
      paperBenchmarkParams_vot, paperBenchmarkParams_cruiseSpeed, paperBenchmarkParams_stopDelay,
      DiscreteHetGrid.ofDemandField_cellWidth, DiscreteHetPolicy.qNS_def,
      benchmarkDiscreteHetPolicy_deltaNS, benchmarkDiscreteHetPolicy_hEW,
      benchmarkDiscreteHetPolicy_hNS, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpr_pos : 0 < dpr := by rw [hpr_val]; exact Real.sqrt_pos.mpr (by norm_num)
  have hsq_pr : dpr ^ 2 = 795000 / 43699 := by rw [hpr_val, Real.sq_sqrt (by norm_num)]
  have hne : dpr ≠ cdCandDensityEW p g pol 0 := by
    rw [hpr_val, hcand_val]; intro heq
    have hsq := congrArg (fun x ↦ x ^ 2) heq
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hsub1 := discreteHetTotalCost_setDeltaEW_sub p g pol 0 (cdCandDensityEW p g pol 0)
  have hsub2 := discreteHetTotalCost_setDeltaEW_sub p g pol 0 dpr
  have hat_opt := (recipLinear_at_sqrt_div (by norm_num : (0 : ℝ) < 13250)
    (by norm_num : (0 : ℝ) < 16841 / 20)).2
  have hopt_eq : 13250 / cdCandDensityEW p g pol 0 + (16841 / 20) * cdCandDensityEW p g pol 0 =
      2 * Real.sqrt (13250 * (16841 / 20)) := by
    have hr : (13250 : ℝ) / (16841 / 20) = 265000 / 16841 := by norm_num
    rw [hcand_val, ← hr]; exact hat_opt
  have hpr_gt : 2 * Real.sqrt (13250 * (16841 / 20)) <
      13250 / dpr + (16841 / 20) * dpr :=
    two_mul_sqrt_lt_recipLinear (by norm_num) (by norm_num) hpr_pos (by rw [hsq_pr]; norm_num)
  refine ⟨hpr_pos, hne, ?_⟩
  change discreteHetTotalCost p g (setDeltaEW pol 0 (cdCandDensityEW p g pol 0)) <
    discreteHetTotalCost p g (setDeltaEW pol 0 dpr)
  rw [hnum, hden] at hsub1 hsub2
  linarith

/-- Witness showing that when Step 4 capacity clamping activates (`hcap` at Step 3 fails), the
Appendix C sweep `cdSweep` preserves `discreteHetSatisfiesCapacity` yet can strictly increase
`discreteHetTotalCost` from a capacity-feasible positive policy (`83 < 167 / 2`) on a grid
realized from a nonnegative `DemandField`. -/
theorem cdSweep_cost_increase_of_binding_capacity :
    let p : TransitParams := ⟨1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0⟩
    let lam : DemandField :=
      { bo := fun _ _ ↦ 4, al := fun _ _ ↦ 5, fl := fun _ _ ↦ 8, tr := fun _ _ ↦ 0 }
    let g := DiscreteHetGrid.ofDemandField 1 1 lam
    let pol : DiscreteHetPolicy 1 := ⟨![2], ![2], ![1 / 4], ![1 / 4]⟩
    p.IsPos ∧ g.IsNonneg ∧ pol.IsPos ∧ discreteHetSatisfiesCapacity p g pol ∧
      discreteHetSatisfiesCapacity p g (cdSweep p g pol) ∧
      discreteHetTotalCost p g pol < discreteHetTotalCost p g (cdSweep p g pol) := by
  intro p lam g pol
  have hp : p.IsPos := by rw [TransitParams.isPos_def]; dsimp only [p]; norm_num
  have hlam : lam.IsNonnegOn ((1 : ℕ) * (1 : ℝ)) := fun _ _ _ _ _ ↦ by norm_num [lam]
  have hg : g.IsNonneg := DiscreteHetGrid.ofDemandField_isNonneg (by norm_num) hlam
  let g0 : DiscreteHetGrid 1 := ⟨1, ![36], ![36], ![8], ![8], ![16], ![16], 32, 0, ![8], ![8]⟩
  have hg_eq : g = g0 := by
    have hcard : Fintype.card Direction = 4 := by decide
    ext <;> simp [g, g0, lam, hcard] <;> norm_num
  have hpol : pol.IsPos := by simp [pol]
  refine ⟨hp, hg, hpol, ?_⟩
  rw [hg_eq]
  have hcap0 : discreteHetSatisfiesCapacity p g0 pol := by
    simp [DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def, p, g0, pol]; norm_num
  have hcap1 : discreteHetSatisfiesCapacity p g0 (cdSweep p g0 pol) :=
    cdSweep_satisfiesCapacity hp (hg_eq ▸ hg) hpol (Or.inr (by norm_num))
      (fun _ ↦ by norm_num [g0]) (fun _ ↦ by norm_num [g0])
      (fun _ ↦ by norm_num [g0]) (fun _ ↦ by norm_num [g0])
  have hsq : ∀ {a b : ℝ}, 0 ≤ b → a = b ^ 2 → Real.sqrt a = b := fun hb h ↦ h ▸ Real.sqrt_sq hb
  have hfr : List.finRange 1 = [0] := by decide
  have hcandEW : cdCandHeadwayEW p g0 pol 0 = 1 := by
    dsimp only [cdCandHeadwayEW]; refine hsq (by norm_num) ?_
    simp [cdHeadwayNumerEW, cdHeadwayDenomEW, p, g0, pol]; norm_num
  have hstep1 : cdStepCandHEW p g0 pol = ⟨![2], ![2], ![1], ![1 / 4]⟩ := by
    rw [cdStepCandHEW, hfr]; simp only [List.foldl_cons, List.foldl_nil, hcandEW]
    ext k <;> fin_cases k <;> simp [pol]
  have hcandNS : cdCandHeadwayNS p g0 (cdStepCandHEW p g0 pol) 0 = 1 := by
    dsimp only [cdCandHeadwayNS]; refine hsq (by norm_num) ?_
    simp [cdHeadwayNumerNS, cdHeadwayDenomNS, hstep1, p, g0]; norm_num
  have hstep2 : cdCandHeadways p g0 pol = ⟨![2], ![2], ![1], ![1]⟩ := by
    rw [cdCandHeadways, cdStepCandHNS, hfr]; simp only [List.foldl_cons, List.foldl_nil, hcandNS]
    ext k <;> fin_cases k <;> simp [hstep1]
  have hdEW : cdCandDensityEW p g0 (cdCandHeadways p g0 pol) 0 = 3 / 2 := by
    dsimp only [cdCandDensityEW]; refine hsq (by norm_num) ?_
    simp [cdDensityNumerEW, cdDensityDenomEW, hstep2, p, g0]; norm_num
  have hstep3 : cdStepDeltaEW p g0 (cdCandHeadways p g0 pol) = ⟨![3 / 2], ![2], ![1], ![1]⟩ := by
    rw [cdStepDeltaEW, hfr]; simp only [List.foldl_cons, List.foldl_nil, hdEW]
    ext k <;> fin_cases k <;> simp [hstep2]
  have hdNS : cdCandDensityNS p g0 (cdStepDeltaEW p g0 (cdCandHeadways p g0 pol)) 0 = 3 / 2 := by
    dsimp only [cdCandDensityNS]; refine hsq (by norm_num) ?_
    simp [cdDensityNumerNS, cdDensityDenomNS, hstep3, DiscreteHetPolicy.qEW_def, p, g0]; norm_num
  have hstep4 : cdStepDeltaNS p g0 (cdStepDeltaEW p g0 (cdCandHeadways p g0 pol)) =
      ⟨![3 / 2], ![3 / 2], ![1], ![1]⟩ := by
    rw [cdStepDeltaNS, hfr]; simp only [List.foldl_cons, List.foldl_nil, hdNS]
    ext k <;> fin_cases k <;> simp [hstep3]
  have hsw : cdSweep p g0 pol = ⟨![3 / 2], ![3 / 2], ![3 / 16], ![3 / 16]⟩ := by
    ext k <;> fin_cases k <;> simp [cdSweep, cdClampHeadways, hstep4, p, g0] <;> norm_num
  have hc0 : discreteHetTotalCost p g0 pol = 83 := by
    rw [discreteHetTotalCost_def, discreteHetAgencyCost_def, discreteHetPassengerCost_def]
    simp only [DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def, Fin.sum_univ_one,
      Matrix.cons_val_zero, p, g0, pol]; norm_num
  have hc1 : discreteHetTotalCost p g0 (cdSweep p g0 pol) = 167 / 2 := by
    rw [hsw, discreteHetTotalCost_def, discreteHetAgencyCost_def, discreteHetPassengerCost_def]
    simp only [DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def, Fin.sum_univ_one,
      Matrix.cons_val_zero, p, g0]; norm_num
  exact ⟨hcap0, hcap1, by rw [hc0, hc1]; norm_num⟩

end ErrataWitnesses

end TransitNetwork

end Papers.arxiv_2603_16710
