module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Moreira, "An Alternative Settlement
   Rule for State-of-Charge-Limited Resources in Electricity Markets", arXiv:2610.39313v1
   (2026-10-29), https://arxiv.org/abs/2610.39313. Original paper copyright (c) 2026 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2610_39313.Defs
public import Papers.arxiv_2610_39313.StorageSinglePeriod
import Papers.arxiv_2610_39313.Generator

/-!
# Counterexamples and Nonnegativity Guards for Source Statement Discrepancies

Provides genuine-carrier counterexamples and structural nonnegativity guards demonstrating the
exact hypothesis boundaries identified while formalizing Alexandre Moreira, *An Alternative
Settlement Rule for State-of-Charge-Limited Resources in Electricity Markets* (`arXiv:2610.39313v1`,
`2026-10-29`).

## Main declarations

- **Generator price & two-settlement discrepancies**:
  `Papers.arxiv_2610_39313.generator_price_lt_cost_counterexample`,
  `Papers.arxiv_2610_39313.generator_twoSettlement_neg_counterexample`.
- **Sensitivity sign & RT strong-duality price typo**:
  `Papers.arxiv_2610_39313.storage_rt_strong_duality_da_price_counterexample`,
  `Papers.arxiv_2610_39313.generator_negProfit_capacity_deriv_counterexample`,
  `Papers.arxiv_2610_39313.storage_negProfit_initSoc_deriv_counterexample`,
  `Papers.arxiv_2610_39313.storage_dualProfit_nonneg_of_dualFeasible`.
- **Proposition 1 boundary counterexamples & reachability obstructions**:
  `Papers.arxiv_2610_39313.prop1_step1_simultaneous_charge_counterexample`,
  `Papers.arxiv_2610_39313.prop1_low_rt_price_counterexample`,
  `Papers.arxiv_2610_39313.prop1_degenerate_da_price_counterexample`,
  `Papers.arxiv_2610_39313.prop1_zero_vRT_dual_counterexample`,
  `Papers.arxiv_2610_39313.storage_twoSettlementProfit_nonneg_of_priceRT_le`,
  `Papers.arxiv_2610_39313.prop1_threshold_unreachable_of_priceRT_le`.

## Source correspondence

Discrepancies documented in Section III-A, Section III-B (Eqs. (17)–(18), Proposition 1,
Eqs. (23), (26)–(28), and the Remark) of `arXiv:2610.39313v1` (`2026-10-29`). See
`README.md#formalization-notes` for the corresponding sharp repairs in `Generator` and
`StorageSinglePeriod`.
-/

public section

namespace Papers.arxiv_2610_39313

/-! ### Section III-A: Generator price inequalities and two-settlement sign conditions -/

/-- Counterexample to the unqualified inequalities `λ^{DA} ≥ C_g` and `λ^{RT} ≥ C_g` and strict
positivity of `(p^{G}, \overline{\pi}^{G})` in Section III-A: for `g.cost = 20`, `g.capacity = 50`,
and clearing price `10 < 20`, the unique optimal dispatch `p = 0` with `y = ⟨10, 0⟩` achieves
strong duality with `p = 0`, `y.piOver = 0`, and `¬ (g.cost ≤ 10)`. -/
theorem generator_price_lt_cost_counterexample :
    let g : Generator := ⟨20, 50, by norm_num⟩
    let p : ℝ := 0
    let y : GeneratorDual := ⟨10, 0⟩
    IsGeneratorOptimal g 10 p ∧ IsGeneratorDualOptimal g 10 y ∧
      generatorNegProfit g 10 p = generatorDualObj g y ∧
      p = 0 ∧ y.piOver = 0 ∧ ¬ (g.cost ≤ 10) := by
  let g : Generator := ⟨20, 50, by norm_num⟩
  let p : ℝ := 0
  let y : GeneratorDual := ⟨10, 0⟩
  have hp : IsGeneratorOptimal g 10 p :=
    isGeneratorOptimal_zero_of_le_cost g (by norm_num [g])
  have hy_feas : IsGeneratorDualFeasible g 10 y := by
    rw [isGeneratorDualFeasible_iff]
    refine ⟨by norm_num, le_rfl, by norm_num [y, g]⟩
  have hEq : generatorNegProfit g 10 p = generatorDualObj g y := by
    rw [generatorNegProfit_def, generatorProfit_def, generatorDualObj_def]
    norm_num [p, y]
  have hy_opt : IsGeneratorDualOptimal g 10 y := by
    rw [isGeneratorDualOptimal_iff]
    refine ⟨hy_feas, fun y' hy' ↦ ?_⟩
    rw [← hEq]
    exact generator_weakDuality hp.isGeneratorFeasible hy'
  refine ⟨hp, hy_opt, hEq, rfl, rfl, by norm_num [g]⟩

/-- Counterexample to the unqualified necessary condition `TP^G_g < 0 → p^{G,RT}_g < p^{G,DA}_g ∧
λ^{RT} > λ^{DA}` in Section III-A: with `g.cost = 20`, `g.capacity = 50`, `λ^{DA} = 10`,
`λ^{RT} = 5`, `p^{DA} = 0` (DA-optimal), and feasible out-of-merit `p^{RT} = 10`, we have
`TP^G_g = -150 < 0` while `p^{DA} < p^{RT}` and `λ^{RT} < λ^{DA}`. -/
theorem generator_twoSettlement_neg_counterexample :
    let g : Generator := ⟨20, 50, by norm_num⟩
    let pDA : ℝ := 0
    let pRT : ℝ := 10
    IsGeneratorOptimal g 10 pDA ∧ IsGeneratorFeasible g pRT ∧
      generatorTwoSettlementProfit g 10 5 pDA pRT = -150 ∧
      generatorTwoSettlementProfit g 10 5 pDA pRT < 0 ∧
      ¬ (pRT < pDA) ∧ ¬ ((10 : ℝ) < 5) := by
  let g : Generator := ⟨20, 50, by norm_num⟩
  let pDA : ℝ := 0
  let pRT : ℝ := 10
  have hpDA : IsGeneratorOptimal g 10 pDA :=
    isGeneratorOptimal_zero_of_le_cost g (by norm_num [g])
  have hpRT : IsGeneratorFeasible g pRT := by
    rw [isGeneratorFeasible_iff]; norm_num [pRT, g]
  have htp : generatorTwoSettlementProfit g 10 5 pDA pRT = -150 := by
    rw [generatorTwoSettlementProfit_def]; norm_num [g, pDA, pRT]
  refine ⟨hpDA, hpRT, htp, by linarith, by norm_num [pDA, pRT], by norm_num⟩

/-! ### Section III-B: RT strong-duality price typo, derivative signs, and dual profit -/

/-- Disproof of the literal `\lambda^{DA}` expression printed in Eq. (18)
using a nondegenerate RT optimal primal–dual pair (`λ^{DA} = 10`, `λ^{RT} = 30`, `v^{RT}_0 = 1`):
`storageProfit s 30 dRT = storageDualProfit s 1 μRT = 22.5`, whereas replacing `λ^{RT}` by `λ^{DA}`
yields `4.5 ≠ 22.5`. -/
theorem storage_rt_strong_duality_da_price_counterexample :
    let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    let dRT : StorageSchedule := ⟨9 / 10, 0, 0⟩
    let μRT : StorageDual := ⟨45 / 2, 1475 / 100, 0, 0, 0, 45 / 2, 0⟩
    IsStorageOptimal s 1 30 dRT ∧ IsStorageDualOptimal s 1 30 μRT ∧
      storageProfit s 30 dRT = storageDualProfit s 1 μRT ∧
      storageProfit s 10 dRT ≠ storageDualProfit s 1 μRT := by
  let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  let dRT : StorageSchedule := ⟨9 / 10, 0, 0⟩
  let μRT : StorageDual := ⟨45 / 2, 1475 / 100, 0, 0, 0, 45 / 2, 0⟩
  have hW := storage_prop1_intendedDomain_witness
  have hdRT : IsStorageOptimal s 1 30 dRT := hW.2.1
  have hμRT : IsStorageDualOptimal s 1 30 μRT := hW.2.2.1
  have hEq : storageProfit s 30 dRT = storageDualProfit s 1 μRT := by
    rw [storageProfit_def, storageDualProfit_def]
    norm_num [s, dRT, μRT]
  have hNe : storageProfit s 10 dRT ≠ storageDualProfit s 1 μRT := by
    rw [storageProfit_def, storageDualProfit_def]
    norm_num [s, dRT, μRT]
  exact ⟨hdRT, hμRT, hEq, hNe⟩

/-- Disproof of `∂ q^{G,DA}_g / ∂ \overline{P}^G_g ≥ 0` in the Section III-B Remark: for
`cost = 20 < 30 = price`, the minimization objective
`q^{G,DA}_g(cap) = -(max (price - cost) 0 * cap)` has derivative `-10 < 0` at `cap₀ = 50`, so
no `d ≥ 0` can be its derivative. -/
theorem generator_negProfit_capacity_deriv_counterexample :
    ∀ d : ℝ,
      HasDerivAt (fun cap ↦ -(max ((30 : ℝ) - 20) 0 * cap)) d 50 → ¬ (0 ≤ d) := by
  intro d hd
  have htrue := hasDerivAt_generatorOptimalNegProfit_capacity (by norm_num : (20 : ℝ) < 30) 50
  have heq : d = -(30 - 20) := hd.unique htrue
  linarith

/-- Disproof of `\pi^{St,RT,1}_k = ∂ q^{St,RT}_k / ∂ v^{RT,\dagger}_{k,0}` in
Eq. (26) (and the DA analogue): for `s` (`η = 9/10`, `C^{deg} = 5`),
`priceRT = 30`, and `v0 = 1`, we have `μRT.pi1 = 22.5 > 0`, whereas the minimization value
`q^{St,RT}_k(v) = -storageDischargeProfit s 30 v` has derivative `-22.5 ≠ 22.5`. -/
theorem storage_negProfit_initSoc_deriv_counterexample :
    let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    let μRT : StorageDual := ⟨45 / 2, 1475 / 100, 0, 0, 0, 45 / 2, 0⟩
    IsStorageDualOptimal s 1 30 μRT ∧
      ¬ HasDerivAt (fun v ↦ -storageDischargeProfit s 30 v) μRT.pi1 1 ∧
      HasDerivAt (fun v ↦ -storageDischargeProfit s 30 v) (-μRT.pi1) 1 := by
  let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  let μRT : StorageDual := ⟨45 / 2, 1475 / 100, 0, 0, 0, 45 / 2, 0⟩
  have hW := storage_prop1_intendedDomain_witness
  have hμRT : IsStorageDualOptimal s 1 30 μRT := hW.2.2.1
  have htrue : HasDerivAt (fun v ↦ -storageDischargeProfit s 30 v) (-μRT.pi1) 1 := by
    have h := hasDerivAt_storageDischargeNegProfit_initSoc
      (s := s) (price := 30) (v0 := 1) (by norm_num [s])
    have hval : -(s.efficiency * (30 - s.degCost)) = -μRT.pi1 := by norm_num [s, μRT]
    exact hval ▸ h
  refine ⟨hμRT, fun hwrong ↦ ?_, htrue⟩
  have heq : μRT.pi1 = -μRT.pi1 := hwrong.unique htrue
  norm_num [μRT] at heq

/-- Guard complementing the Eq. (17) discussion: for any dual feasible
multiplier `μ` and physically valid initial SOC `0 ≤ initSoc ≤ s.socCap`, dual feasibility forces
`0 ≤ μ.pi1 + μ.pi7`, so `0 ≤ storageDualProfit s initSoc μ` holds unconditionally even when
`μ.pi1 < 0`. -/
theorem storage_dualProfit_nonneg_of_dualFeasible {s : StorageUnit} {initSoc price : ℝ}
    {μ : StorageDual} (hv0 : 0 ≤ initSoc) (hvCap : initSoc ≤ s.socCap)
    (hμ : IsStorageDualFeasible s price μ) :
    0 ≤ storageDualProfit s initSoc μ := by
  rw [isStorageDualFeasible_iff] at hμ
  obtain ⟨_, h3, _, h5, h6, h7, _, _, h6eq⟩ := hμ
  have htail : 0 ≤ μ.pi3 * s.chargeCap + μ.pi5 * s.dischargeCap :=
    add_nonneg (mul_nonneg h3 s.chargeCap_nonneg) (mul_nonneg h5 s.dischargeCap_nonneg)
  have hs6 : 0 ≤ μ.pi1 + μ.pi7 := h6eq ▸ h6
  have hsoc : 0 ≤ μ.pi1 * initSoc + μ.pi7 * s.socCap := by
    by_cases hpi1 : 0 ≤ μ.pi1
    · exact add_nonneg (mul_nonneg hpi1 hv0) (mul_nonneg h7 s.socCap_nonneg)
    · have hpi1_neg : μ.pi1 < 0 := lt_of_not_ge hpi1
      have h1 : μ.pi1 * s.socCap ≤ μ.pi1 * initSoc := mul_le_mul_of_nonpos_left hvCap hpi1_neg.le
      have h2 : 0 ≤ (μ.pi1 + μ.pi7) * s.socCap := mul_nonneg hs6 s.socCap_nonneg
      linarith
  rw [storageDualProfit_def]
  linarith

/-! ### Proposition 1: Step 1, Step 2, Step 3, and threshold-reachability boundaries -/

/-- Counterexample to Step 1 (Eq. (23)) of Proposition 1 without excluding
simultaneous charge and discharge: for `s` with `η = 1` and `C^{deg} = 0`, `v^{DA}_0 = 10`,
`v^{RT}_0 = 5`, `λ^{DA} = 20`, and `λ^{RT} = 40`, the schedule `dRT = ⟨10, 5, 0⟩` is RT-optimal
and yet satisfies `dRT.discharge = 10 > 5 = s.efficiency * v^{RT}_0` and
`dRT.discharge = dDA.discharge`. -/
theorem prop1_step1_simultaneous_charge_counterexample :
    let s : StorageUnit := ⟨10, 10, 10, 1, 0, by norm_num, by norm_num, by norm_num,
      by norm_num, le_rfl, le_rfl⟩
    let dDA : StorageSchedule := ⟨10, 0, 0⟩
    let dRT : StorageSchedule := ⟨10, 5, 0⟩
    IsStorageOptimal s 10 20 dDA ∧ IsStorageOptimal s 5 40 dRT ∧
      0 < socGap 10 5 ∧ dDA.discharge = s.efficiency * 10 ∧
      ¬ (dRT.discharge ≤ s.efficiency * 5) ∧ ¬ (dRT.discharge < dDA.discharge) := by
  let s : StorageUnit := ⟨10, 10, 10, 1, 0, by norm_num, by norm_num, by norm_num,
    by norm_num, le_rfl, le_rfl⟩
  let dDA : StorageSchedule := ⟨10, 0, 0⟩
  let dRT : StorageSchedule := ⟨10, 5, 0⟩
  have hdDA : IsStorageOptimal s 10 20 dDA := by
    rw [isStorageOptimal_iff]
    refine ⟨?_, fun d' hd' ↦ ?_⟩
    · rw [isStorageFeasible_iff]
      refine ⟨by norm_num [s, dDA], le_rfl, by norm_num [s], by norm_num [dDA],
        by norm_num [s, dDA], le_rfl, by norm_num [s]⟩
    · rw [storageNegProfit_def, storageNegProfit_def, neg_le_neg_iff, storageProfit_def,
        storageProfit_def]
      have hsub := storage_discharge_sub_sq_charge_le hd'
      norm_num [s, dDA] at hsub ⊢
      linarith
  have hdRT : IsStorageOptimal s 5 40 dRT := by
    rw [isStorageOptimal_iff]
    refine ⟨?_, fun d' hd' ↦ ?_⟩
    · rw [isStorageFeasible_iff]
      refine ⟨by norm_num [s, dRT], by norm_num [dRT], by norm_num [s, dRT],
        by norm_num [dRT], by norm_num [s, dRT], le_rfl, by norm_num [s]⟩
    · rw [storageNegProfit_def, storageNegProfit_def, neg_le_neg_iff, storageProfit_def,
        storageProfit_def]
      have hsub := storage_discharge_sub_sq_charge_le hd'
      norm_num [s, dRT] at hsub ⊢
      linarith
  refine ⟨hdDA, hdRT, by rw [socGap_def]; norm_num, by norm_num [s, dDA], by norm_num [s, dRT],
    by norm_num [dDA, dRT]⟩

/-- Counterexample showing that Proposition 1's upper bound Eq. (22) fails when
`λ^{RT} < C^{deg}`: with `η = 9/10`, `C^{deg} = 5`, `λ^{DA} = 10`, `λ^{RT} = 1`, `v^{DA}_0 = 10`,
`v^{RT}_0 = 1`, `dDA = ⟨9, 0, 0⟩`, `dRT = ⟨0, 0, 1⟩`, and `μRT = ⟨0, 6, 0, 4, 0, 0, 0⟩`, both
markets are optimal (`TP^{St} = 81 > 45 = Π^{DA} - μRT.pi1 * Δv`). -/
theorem prop1_low_rt_price_counterexample :
    let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    let dDA : StorageSchedule := ⟨9, 0, 0⟩
    let dRT : StorageSchedule := ⟨0, 0, 1⟩
    let μRT : StorageDual := ⟨0, 6, 0, 4, 0, 0, 0⟩
    IsStorageOptimal s 10 10 dDA ∧ IsStorageOptimal s 1 1 dRT ∧
      IsStorageDualOptimal s 1 1 μRT ∧ dDA.discharge = s.efficiency * 10 ∧
      0 < socGap 10 1 ∧
      ¬ (storageTwoSettlementProfit s 10 1 dDA dRT ≤
        storageProfit s 10 dDA - μRT.pi1 * socGap 10 1) ∧
      0 < storageTwoSettlementProfit s 10 1 dDA dRT := by
  let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  let dDA : StorageSchedule := ⟨9, 0, 0⟩
  let dRT : StorageSchedule := ⟨0, 0, 1⟩
  let μRT : StorageDual := ⟨0, 6, 0, 4, 0, 0, 0⟩
  have hdDA : IsStorageOptimal s 10 10 dDA := storage_prop1_intendedDomain_witness.1
  have hdRT_feas : IsStorageFeasible s 1 dRT := by
    rw [isStorageFeasible_iff]
    refine ⟨by norm_num [dRT], le_rfl, by norm_num [s], le_rfl, by norm_num [s],
      by norm_num [dRT], by norm_num [s, dRT]⟩
  have hμRT_feas : IsStorageDualFeasible s 1 μRT := by
    rw [isStorageDualFeasible_iff]
    refine ⟨by norm_num [μRT], le_rfl, by norm_num [μRT], le_rfl, le_rfl, le_rfl,
      by norm_num [s, μRT], by norm_num [s, μRT], by norm_num [μRT]⟩
  have hEqRT : storageProfit s 1 dRT = storageDualProfit s 1 μRT := by
    rw [storageProfit_def, storageDualProfit_def]
    norm_num [s, dRT, μRT]
  have hdRT : IsStorageOptimal s 1 1 dRT := by
    rw [isStorageOptimal_iff]
    refine ⟨hdRT_feas, fun d' hd' ↦ ?_⟩
    rw [storageNegProfit_def, storageNegProfit_def, neg_le_neg_iff, hEqRT]
    exact storage_weakDuality hd' hμRT_feas
  have hμRT : IsStorageDualOptimal s 1 1 μRT := by
    rw [isStorageDualOptimal_iff]
    refine ⟨hμRT_feas, fun μ' hμ' ↦ ?_⟩
    rw [← hEqRT]
    exact storage_weakDuality hdRT_feas hμ'
  have htp : storageTwoSettlementProfit s 10 1 dDA dRT = 81 := by
    rw [storageTwoSettlementProfit_def, storageProfit_def, storageIncrementalRTProfit_def]
    norm_num [s, dDA, dRT]
  have hrhs : storageProfit s 10 dDA - μRT.pi1 * socGap 10 1 = 45 := by
    rw [storageProfit_def, socGap_def]
    norm_num [s, dDA, μRT]
  refine ⟨hdDA, hdRT, hμRT, by norm_num [s, dDA], by rw [socGap_def]; norm_num, ?_, ?_⟩
  · rw [htp, hrhs]; norm_num
  · rw [htp]; norm_num

/-- Counterexample showing that Proposition 1's upper bound Eq. (22) also fails
when `λ^{DA} = -C^{deg} = 0` allows simultaneous DA charging alongside `p^{dis,DA} = η v^{DA}_0`:
with `η = 1`, `C^{deg} = 0`, `λ^{DA} = 0`, `λ^{RT} = 10`, `v^{DA}_0 = 10`, `v^{RT}_0 = 9`,
`dDA = ⟨10, 5, 5⟩`, `dRT = ⟨9, 0, 0⟩`, and `μRT = ⟨10, 0, 0, 0, 0, 10, 0⟩`, we have
`TP^{St} = 40 > -10 = Π^{DA} - μRT.pi1 * Δv`. -/
theorem prop1_degenerate_da_price_counterexample :
    let s : StorageUnit := ⟨10, 10, 10, 1, 0, by norm_num, by norm_num, by norm_num,
      by norm_num, le_rfl, le_rfl⟩
    let dDA : StorageSchedule := ⟨10, 5, 5⟩
    let dRT : StorageSchedule := ⟨9, 0, 0⟩
    let μRT : StorageDual := ⟨10, 0, 0, 0, 0, 10, 0⟩
    IsStorageOptimal s 10 0 dDA ∧ IsStorageOptimal s 9 10 dRT ∧
      IsStorageDualOptimal s 9 10 μRT ∧ dDA.discharge = s.efficiency * 10 ∧
      0 < socGap 10 9 ∧
      ¬ (storageTwoSettlementProfit s 0 10 dDA dRT ≤
        storageProfit s 0 dDA - μRT.pi1 * socGap 10 9) := by
  let s : StorageUnit := ⟨10, 10, 10, 1, 0, by norm_num, by norm_num, by norm_num,
    by norm_num, le_rfl, le_rfl⟩
  let dDA : StorageSchedule := ⟨10, 5, 5⟩
  let dRT : StorageSchedule := ⟨9, 0, 0⟩
  let μRT : StorageDual := ⟨10, 0, 0, 0, 0, 10, 0⟩
  have hdDA : IsStorageOptimal s 10 0 dDA := by
    rw [isStorageOptimal_iff]
    refine ⟨?_, fun d' hd' ↦ ?_⟩
    · rw [isStorageFeasible_iff]
      refine ⟨by norm_num [s, dDA], by norm_num [dDA], by norm_num [s, dDA],
        by norm_num [dDA], by norm_num [s, dDA], by norm_num [dDA], by norm_num [s, dDA]⟩
    · rw [storageNegProfit_def, storageNegProfit_def, neg_le_neg_iff, storageProfit_def,
        storageProfit_def]
      norm_num [s, dDA]
  have hdRT_feas : IsStorageFeasible s 9 dRT := by
    rw [isStorageFeasible_iff]
    refine ⟨by norm_num [s, dRT], le_rfl, by norm_num [s], by norm_num [dRT],
      by norm_num [s, dRT], le_rfl, by norm_num [s]⟩
  have hμRT_feas : IsStorageDualFeasible s 10 μRT := by
    rw [isStorageDualFeasible_iff]
    refine ⟨by norm_num [s, μRT], le_rfl, by norm_num [s, μRT], le_rfl, by norm_num [μRT], le_rfl,
      by norm_num [s, μRT], by norm_num [s, μRT], by norm_num [μRT]⟩
  have hEqRT : storageProfit s 10 dRT = storageDualProfit s 9 μRT := by
    rw [storageProfit_def, storageDualProfit_def]
    norm_num [s, dRT, μRT]
  have hdRT : IsStorageOptimal s 9 10 dRT := by
    rw [isStorageOptimal_iff]
    refine ⟨hdRT_feas, fun d' hd' ↦ ?_⟩
    rw [storageNegProfit_def, storageNegProfit_def, neg_le_neg_iff, hEqRT]
    exact storage_weakDuality hd' hμRT_feas
  have hμRT : IsStorageDualOptimal s 9 10 μRT := by
    rw [isStorageDualOptimal_iff]
    refine ⟨hμRT_feas, fun μ' hμ' ↦ ?_⟩
    rw [← hEqRT]
    exact storage_weakDuality hdRT_feas hμ'
  have htp : storageTwoSettlementProfit s 0 10 dDA dRT = 40 := by
    rw [storageTwoSettlementProfit_def, storageProfit_def, storageIncrementalRTProfit_def]
    norm_num [s, dDA, dRT]
  have hrhs : storageProfit s 0 dDA - μRT.pi1 * socGap 10 9 = -10 := by
    rw [storageProfit_def, socGap_def]
    norm_num [s, dDA, μRT]
  refine ⟨hdDA, hdRT, hμRT, by norm_num [s, dDA], by rw [socGap_def]; norm_num, ?_⟩
  rw [htp, hrhs]; norm_num

/-- Counterexample showing non-uniqueness of `\pi^{St,RT,1}_k` and failure of
Eq. (22) at the boundary `v^{RT}_0 = 0` (`Δv = v^{DA}_0`): with
`s` (`η = 9/10`, `C^{deg} = 5`), `v^{DA}_0 = 10`, `v^{RT}_0 = 0`, `λ^{DA} = 10`, `λ^{RT} = 30`,
and `μRT = ⟨350 / 9, 0, 0, 1475 / 81, 0, 350 / 9, 0⟩`, `μRT` is RT dual-optimal and yet
`TP^{St} = -180 > -3095 / 9 = Π^{DA} - μRT.pi1 * Δv`. -/
theorem prop1_zero_vRT_dual_counterexample :
    let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    let dDA : StorageSchedule := ⟨9, 0, 0⟩
    let dRT : StorageSchedule := ⟨0, 0, 0⟩
    let μRT : StorageDual := ⟨350 / 9, 0, 0, 1475 / 81, 0, 350 / 9, 0⟩
    IsStorageOptimal s 10 10 dDA ∧ IsStorageOptimal s 0 30 dRT ∧
      IsStorageDualOptimal s 0 30 μRT ∧ dDA.discharge = s.efficiency * 10 ∧
      0 < socGap 10 0 ∧
      ¬ (storageTwoSettlementProfit s 10 30 dDA dRT ≤
        storageProfit s 10 dDA - μRT.pi1 * socGap 10 0) := by
  let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  let dDA : StorageSchedule := ⟨9, 0, 0⟩
  let dRT : StorageSchedule := ⟨0, 0, 0⟩
  let μRT : StorageDual := ⟨350 / 9, 0, 0, 1475 / 81, 0, 350 / 9, 0⟩
  have hdDA : IsStorageOptimal s 10 10 dDA := storage_prop1_intendedDomain_witness.1
  have hdRT_feas : IsStorageFeasible s 0 dRT := by
    rw [isStorageFeasible_iff]
    refine ⟨by norm_num [dRT], le_rfl, by norm_num [s], le_rfl, by norm_num [s],
      le_rfl, by norm_num [s]⟩
  have hμRT_feas : IsStorageDualFeasible s 30 μRT := by
    rw [isStorageDualFeasible_iff]
    refine ⟨le_rfl, le_rfl, by norm_num [μRT], le_rfl, by norm_num [μRT], le_rfl,
      by norm_num [s, μRT], by norm_num [s, μRT], by norm_num [μRT]⟩
  have hEqRT : storageProfit s 30 dRT = storageDualProfit s 0 μRT := by
    rw [storageProfit_def, storageDualProfit_def]
    norm_num [s, dRT, μRT]
  have hdRT : IsStorageOptimal s 0 30 dRT := by
    rw [isStorageOptimal_iff]
    refine ⟨hdRT_feas, fun d' hd' ↦ ?_⟩
    rw [storageNegProfit_def, storageNegProfit_def, neg_le_neg_iff, hEqRT]
    exact storage_weakDuality hd' hμRT_feas
  have hμRT : IsStorageDualOptimal s 0 30 μRT := by
    rw [isStorageDualOptimal_iff]
    refine ⟨hμRT_feas, fun μ' hμ' ↦ ?_⟩
    rw [← hEqRT]
    exact storage_weakDuality hdRT_feas hμ'
  have htp : storageTwoSettlementProfit s 10 30 dDA dRT = -180 := by
    rw [storageTwoSettlementProfit_def, storageProfit_def, storageIncrementalRTProfit_def]
    norm_num [s, dDA, dRT]
  have hrhs : storageProfit s 10 dDA - μRT.pi1 * socGap 10 0 = -(3095 / 9) := by
    rw [storageProfit_def, socGap_def]
    norm_num [s, dDA, μRT]
  refine ⟨hdDA, hdRT, hμRT, by norm_num [s, dDA], by rw [socGap_def]; norm_num, ?_⟩
  rw [htp, hrhs]; norm_num

/-- Sharp obstruction explaining why `λ^{RT} > λ^{DA}` is required in Proposition 1: whenever
`-s.degCost < priceDA`, `priceRT ≤ priceDA`, `dDA` is DA-optimal with `dDA.discharge =
s.efficiency * vDA0`, `0 ≤ vRT0 ≤ s.socCap`, and `dRT` is RT-optimal, the combined two-settlement
profit is unconditionally nonnegative (`0 ≤ TP^{St}_k`) across all `vRT0 ∈ [0, s.socCap]`. -/
theorem storage_twoSettlementProfit_nonneg_of_priceRT_le {s : StorageUnit}
    {vDA0 vRT0 priceDA priceRT : ℝ} {dDA dRT : StorageSchedule}
    (hDA_price : -s.degCost < priceDA) (hprice : priceRT ≤ priceDA)
    (hdDA : IsStorageOptimal s vDA0 priceDA dDA) (hDA_full : dDA.discharge = s.efficiency * vDA0)
    (hvRT0 : 0 ≤ vRT0) (hvRT_cap : vRT0 ≤ s.socCap)
    (hdRT : IsStorageOptimal s vRT0 priceRT dRT) :
    0 ≤ storageTwoSettlementProfit s priceDA priceRT dDA dRT := by
  have hc0 : dDA.charge = 0 := storage_charge_eq_zero_of_full_discharge hDA_price hdDA hDA_full
  have hRT_nn : 0 ≤ storageProfit s priceRT dRT :=
    storage_profit_nonneg_of_feasible_init hvRT0 hvRT_cap hdRT
  have hdis_nn : 0 ≤ dDA.discharge := hdDA.isStorageFeasible.discharge_nonneg
  have hspread : 0 ≤ (dDA.discharge - dDA.charge) * (priceDA - priceRT) := by
    rw [hc0, sub_zero]
    exact mul_nonneg hdis_nn (sub_nonneg.mpr hprice)
  rw [storageTwoSettlementProfit_eq_da_diff_add_rt]
  exact add_nonneg hspread hRT_nn

/-- When `s.degCost < priceRT ≤ priceDA` and `0 ≤ vDA0`, no physically valid `vRT0 ≥ 0` can reach
Proposition 1's gap threshold `Π^{DA}_k / (η_k (λ^{RT} - C^{deg}_k)) < v^{DA}_0 - v^{RT}_0`. -/
theorem prop1_threshold_unreachable_of_priceRT_le {s : StorageUnit}
    {vDA0 vRT0 priceDA priceRT : ℝ} {dDA : StorageSchedule}
    (hvDA : 0 ≤ vDA0) (hRT_price : s.degCost < priceRT) (hprice : priceRT ≤ priceDA)
    (hdDA : IsStorageOptimal s vDA0 priceDA dDA) (hDA_full : dDA.discharge = s.efficiency * vDA0)
    (hvRT0 : 0 ≤ vRT0) :
    ¬ (storageProfit s priceDA dDA / (s.efficiency * (priceRT - s.degCost)) <
      socGap vDA0 vRT0) := by
  have hDA_price : -s.degCost < priceDA := by linarith [s.degCost_nonneg]
  have hc0 : dDA.charge = 0 := storage_charge_eq_zero_of_full_discharge hDA_price hdDA hDA_full
  have hprof : storageProfit s priceDA dDA = s.efficiency * vDA0 * (priceDA - s.degCost) := by
    rw [storageProfit_def, hc0, hDA_full]
    ring
  have hden_pos : 0 < s.efficiency * (priceRT - s.degCost) :=
    mul_pos s.efficiency_pos (sub_pos.mpr hRT_price)
  intro hlt
  rw [hprof, socGap_def, div_lt_iff₀ hden_pos] at hlt
  have hge1 : vDA0 - vRT0 ≤ vDA0 := by linarith
  have hge2 : (vDA0 - vRT0) * (s.efficiency * (priceRT - s.degCost)) ≤
      vDA0 * (s.efficiency * (priceRT - s.degCost)) :=
    mul_le_mul_of_nonneg_right hge1 hden_pos.le
  have hge3 : s.efficiency * vDA0 * (priceRT - s.degCost) ≤
      s.efficiency * vDA0 * (priceDA - s.degCost) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg s.efficiency_pos.le hvDA)
  linarith

end Papers.arxiv_2610_39313

end
