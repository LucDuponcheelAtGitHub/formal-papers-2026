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
import Papers.arxiv_2610_39313.StorageSinglePeriod

/-!
# Proposed Max Settlement Rule and Conceptual Multi-Period Examples

Formalizes the proposed max-rule settlement `TP^{St,new}_k = max(Π^{DA}_k + Π^{RT,incr}_k,
Π^{RT-only}_k)`, Proposition 2 (weak dominance, strict loss elimination, negative-legs partial loss
reduction, opportunity-cost limitation, and monotonicity under initial-SOC depletion), multi-period
two-settlement accounting, and exact verification of Conceptual Examples 1–3.

## Main declarations

- **Max-rule loss-reduction properties (Proposition 2)**:
  `Papers.arxiv_2610_39313.maxRuleProfit_ge_standard`,
  `Papers.arxiv_2610_39313.maxRuleProfit_ge_rtOnly`,
  `Papers.arxiv_2610_39313.maxRuleProfit_eq_rtOnly_of_le`,
  `Papers.arxiv_2610_39313.maxRuleProfit_nonneg_of_rtOnly_nonneg`,
  `Papers.arxiv_2610_39313.maxRuleProfit_eliminates_loss`,
  `Papers.arxiv_2610_39313.maxRuleProfit_neg_of_both_neg`,
  `Papers.arxiv_2610_39313.singlePeriod_maxRule_nonneg_of_feasible_init`,
  `Papers.arxiv_2610_39313.exists_maxRule_opportunity_cost_lt_da`,
  `Papers.arxiv_2610_39313.storage_maxRule_rtOnly_mono_initSoc`.
- **Multi-period storage accounting**:
  `Papers.arxiv_2610_39313.multiPeriodTwoSettlementProfit_eq_da_diff_add_rt`,
  `Papers.arxiv_2610_39313.multiPeriodMaxRuleProfit_ge_standard`,
  `Papers.arxiv_2610_39313.multiPeriodMaxRuleProfit_eliminates_loss`,
  `Papers.arxiv_2610_39313.multiPeriodMaxRuleProfit_neg_of_both_neg`.
- **Conceptual Example 1 (Buy back)**:
  `Papers.arxiv_2610_39313.example1Unit`, `Papers.arxiv_2610_39313.example1DAPrices`,
  `Papers.arxiv_2610_39313.example1RTPrices`, `Papers.arxiv_2610_39313.example1DASchedule`,
  `Papers.arxiv_2610_39313.example1RTSchedule`, `Papers.arxiv_2610_39313.example1_da_feasible`,
  `Papers.arxiv_2610_39313.example1_rt_feasible`, `Papers.arxiv_2610_39313.example1_da_isOptimal`,
  `Papers.arxiv_2610_39313.example1_profits_eq`.
- **Conceptual Example 2 (Sell back)**:
  `Papers.arxiv_2610_39313.example2Unit`, `Papers.arxiv_2610_39313.example2DAPrices`,
  `Papers.arxiv_2610_39313.example2RTPrices`, `Papers.arxiv_2610_39313.example2DASchedule`,
  `Papers.arxiv_2610_39313.example2RTSchedule`, `Papers.arxiv_2610_39313.example2_da_feasible`,
  `Papers.arxiv_2610_39313.example2_rt_feasible`, `Papers.arxiv_2610_39313.example2_profits_eq`.
- **Conceptual Example 3 (Buy and sell back)**:
  `Papers.arxiv_2610_39313.example3RTSchedule`, `Papers.arxiv_2610_39313.example3_rt_feasible`,
  `Papers.arxiv_2610_39313.example3_profits_eq`.

## Source correspondence

Sections IV and V of Alexandre Moreira, *An Alternative Settlement Rule for State-of-Charge-Limited
Resources in Electricity Markets* (`arXiv:2610.39313v1`, `2026-10-29`):
- Section IV (Eq. (29), Proposition 2, Section IV-B): max-rule definition, weak dominance, loss
  elimination, partial loss reduction, opportunity-cost distinction, and RT-only monotonicity under
  SOC depletion.
- Section V (Tables II–VII):
  - Example 1 (Section V-A): `250`, `500`, `-3500`, `-3250`, `500`, including global DA optimality.
  - Example 2 (Section V-B): `2000`, `3000`, `-2200`, `-200`, `3000`.
  - Example 3 (Section V-C): `2000`, `-3000`, `-8200`, `-6200`, `-3000`.
-/

public section

namespace Papers.arxiv_2610_39313

/-! ### Max-rule settlement properties (Proposition 2) -/

/-- The max-rule profit weakly dominates the standard two-settlement profit in every scenario. -/
theorem maxRuleProfit_ge_standard (daProfit rtIncrProfit rtOnlyProfit : ℝ) :
    daProfit + rtIncrProfit ≤ maxRuleProfit daProfit rtIncrProfit rtOnlyProfit := by
  rw [maxRuleProfit_def]
  exact le_max_left _ _

/-- The max-rule profit is at least the RT-only profit leg. -/
theorem maxRuleProfit_ge_rtOnly (daProfit rtIncrProfit rtOnlyProfit : ℝ) :
    rtOnlyProfit ≤ maxRuleProfit daProfit rtIncrProfit rtOnlyProfit := by
  rw [maxRuleProfit_def]
  exact le_max_right _ _

/-- When the standard two-settlement leg does not exceed the RT-only leg, the max rule selects
the RT-only profit. -/
theorem maxRuleProfit_eq_rtOnly_of_le {daProfit rtIncrProfit rtOnlyProfit : ℝ}
    (hle : daProfit + rtIncrProfit ≤ rtOnlyProfit) :
    maxRuleProfit daProfit rtIncrProfit rtOnlyProfit = rtOnlyProfit := by
  rw [maxRuleProfit_def, max_eq_right hle]

/-- When the RT-only profit leg is nonnegative, the max-rule profit is nonnegative. -/
theorem maxRuleProfit_nonneg_of_rtOnly_nonneg {daProfit rtIncrProfit rtOnlyProfit : ℝ}
    (hrt : 0 ≤ rtOnlyProfit) :
    0 ≤ maxRuleProfit daProfit rtIncrProfit rtOnlyProfit :=
  hrt.trans (maxRuleProfit_ge_rtOnly daProfit rtIncrProfit rtOnlyProfit)

/-- **Proposition 2 (strict loss elimination)**: when `Π^{RT-only} ≥ 0` and `Π^{DA} +
Π^{RT,incr} < 0`, the max rule equals `Π^{RT-only}` and strictly eliminates the loss. -/
theorem maxRuleProfit_eliminates_loss {daProfit rtIncrProfit rtOnlyProfit : ℝ}
    (hrt : 0 ≤ rtOnlyProfit) (hstd : daProfit + rtIncrProfit < 0) :
    maxRuleProfit daProfit rtIncrProfit rtOnlyProfit = rtOnlyProfit ∧
      daProfit + rtIncrProfit < 0 ∧
      0 ≤ maxRuleProfit daProfit rtIncrProfit rtOnlyProfit :=
  ⟨maxRuleProfit_eq_rtOnly_of_le (hstd.le.trans hrt), hstd,
    maxRuleProfit_nonneg_of_rtOnly_nonneg hrt⟩

/-- **Proposition 2 (negative both legs)**: when both the standard two-settlement leg and the
RT-only leg are negative, the max-rule profit remains negative while never falling below either
leg. -/
theorem maxRuleProfit_neg_of_both_neg {daProfit rtIncrProfit rtOnlyProfit : ℝ}
    (hstd : daProfit + rtIncrProfit < 0) (hrt : rtOnlyProfit < 0) :
    daProfit + rtIncrProfit ≤ maxRuleProfit daProfit rtIncrProfit rtOnlyProfit ∧
      rtOnlyProfit ≤ maxRuleProfit daProfit rtIncrProfit rtOnlyProfit ∧
      maxRuleProfit daProfit rtIncrProfit rtOnlyProfit < 0 := by
  refine ⟨maxRuleProfit_ge_standard _ _ _, maxRuleProfit_ge_rtOnly _ _ _, ?_⟩
  rw [maxRuleProfit_def, max_lt_iff]
  exact ⟨hstd, hrt⟩

/-- In the unconstrained single-period storage LP with `0 ≤ vRT0 ≤ s.socCap`, any optimal RT
schedule earns `0 ≤ Π^{RT-only}`, so the max-rule total settlement profit is unconditionally
nonnegative. -/
theorem singlePeriod_maxRule_nonneg_of_feasible_init {s : StorageUnit} {vRT0 priceDA priceRT : ℝ}
    {dDA dRT : StorageSchedule} (hv0 : 0 ≤ vRT0) (hvCap : vRT0 ≤ s.socCap)
    (hdRT : IsStorageOptimal s vRT0 priceRT dRT) :
    0 ≤ maxRuleProfit (storageProfit s priceDA dDA)
      (storageIncrementalRTProfit s priceRT dDA dRT) (storageProfit s priceRT dRT) :=
  maxRuleProfit_nonneg_of_rtOnly_nonneg (storage_profit_nonneg_of_feasible_init hv0 hvCap hdRT)

/-- Opportunity-cost limitation witness (Section IV-A): the max rule eliminates the negative
two-settlement shortfall (`TP^{St} = -157.5 < 0 ≤ 22.5 = TP^{St,new}`), yet the resulting
RT-only profit `22.5` remains strictly below the DA-only profit `45`. -/
theorem exists_maxRule_opportunity_cost_lt_da :
    let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    let dDA : StorageSchedule := ⟨9, 0, 0⟩
    let dRT : StorageSchedule := ⟨9 / 10, 0, 0⟩
    let daP := storageProfit s 10 dDA
    let rtIncr := storageIncrementalRTProfit s 30 dDA dRT
    let rtOnly := storageProfit s 30 dRT
    IsStorageOptimal s 10 10 dDA ∧ IsStorageOptimal s 1 30 dRT ∧
      daP + rtIncr < 0 ∧ maxRuleProfit daP rtIncr rtOnly = rtOnly ∧
      0 ≤ maxRuleProfit daP rtIncr rtOnly ∧ rtOnly < daP := by
  let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  let dDA : StorageSchedule := ⟨9, 0, 0⟩
  let dRT : StorageSchedule := ⟨9 / 10, 0, 0⟩
  have hW := storage_prop1_intendedDomain_witness
  have hdDA : IsStorageOptimal s 10 10 dDA := hW.1
  have hdRT : IsStorageOptimal s 1 30 dRT := hW.2.1
  have hda : storageProfit s 10 dDA = 45 := hW.2.2.2.1
  have htp : storageTwoSettlementProfit s 10 30 dDA dRT = -(315 / 2) := hW.2.2.2.2.2.2.1
  have hstd_eq : storageProfit s 10 dDA + storageIncrementalRTProfit s 30 dDA dRT = -(315 / 2) := by
    rw [← storageTwoSettlementProfit_def]; exact htp
  have hrt : storageProfit s 30 dRT = 45 / 2 := by
    rw [storageProfit_def]; norm_num [s, dRT]
  have helim := maxRuleProfit_eliminates_loss (by rw [hrt]; norm_num : 0 ≤ storageProfit s 30 dRT)
    (by rw [hstd_eq]; norm_num)
  refine ⟨hdDA, hdRT, by rw [hstd_eq]; norm_num, helim.1, helim.2.2, ?_⟩
  rw [hda, hrt]; norm_num

/-- Strategic SOC depletion before RT cannot increase the RT-only profit leg in the high-price
discharging regime (`s.degCost ≤ priceRT` and `0 ≤ vLow ≤ vHigh ≤ s.socCap`). -/
theorem storage_maxRule_rtOnly_mono_initSoc {s : StorageUnit} {priceRT vLow vHigh : ℝ}
    {dLow dHigh : StorageSchedule} (hv0 : 0 ≤ vLow) (hvCap : vHigh ≤ s.socCap)
    (hvle : vLow ≤ vHigh) (hp : s.degCost ≤ priceRT)
    (hdLow : IsStorageOptimal s vLow priceRT dLow)
    (hdHigh : IsStorageOptimal s vHigh priceRT dHigh) :
    storageProfit s priceRT dLow ≤ storageProfit s priceRT dHigh :=
  storage_profit_mono_initSoc hv0 (hvle.trans hvCap) (hv0.trans hvle) hvCap hvle hp hdLow hdHigh

/-! ### Multi-period storage two-settlement decomposition and max rule -/

/-- Exact cancellation of DA degradation costs in the multi-period two-settlement profit:
`TP^{St}_k = ∑ t, (p^{dis,DA}_{k,t} - p^{ch,DA}_{k,t})(λ^{DA}_t - λ^{RT}_t) + Π^{RT-only}_k`. -/
theorem multiPeriodTwoSettlementProfit_eq_da_diff_add_rt (s : StorageUnit) {T : ℕ}
    (pricesDA pricesRT : Fin T → ℝ) (schedDA schedRT : MultiPeriodStorageSchedule T) :
    multiPeriodTwoSettlementProfit s pricesDA pricesRT schedDA schedRT =
      (∑ t : Fin T, (schedDA.discharge t - schedDA.charge t) * (pricesDA t - pricesRT t)) +
        multiPeriodProfit s pricesRT schedRT := by
  rw [multiPeriodTwoSettlementProfit_def s, multiPeriodProfit_def s, multiPeriodProfit_def s,
    multiPeriodIncrementalRTProfit_def s, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Multi-period max-rule settlement weakly dominates the standard two-settlement outcome. -/
theorem multiPeriodMaxRuleProfit_ge_standard (s : StorageUnit) {T : ℕ}
    (pricesDA pricesRT : Fin T → ℝ) (schedDA schedRT : MultiPeriodStorageSchedule T) :
    multiPeriodTwoSettlementProfit s pricesDA pricesRT schedDA schedRT ≤
      multiPeriodMaxRuleProfit s pricesDA pricesRT schedDA schedRT := by
  rw [multiPeriodMaxRuleProfit_def s, multiPeriodTwoSettlementProfit_def s]
  exact maxRuleProfit_ge_standard _ _ _

/-- Multi-period strict loss elimination under the max rule when `Π^{RT-only} ≥ 0` and
`TP^{St} < 0`. -/
theorem multiPeriodMaxRuleProfit_eliminates_loss {s : StorageUnit} {T : ℕ}
    {pricesDA pricesRT : Fin T → ℝ} {schedDA schedRT : MultiPeriodStorageSchedule T}
    (hrt : 0 ≤ multiPeriodProfit s pricesRT schedRT)
    (hstd : multiPeriodTwoSettlementProfit s pricesDA pricesRT schedDA schedRT < 0) :
    multiPeriodMaxRuleProfit s pricesDA pricesRT schedDA schedRT =
        multiPeriodProfit s pricesRT schedRT ∧
      0 ≤ multiPeriodMaxRuleProfit s pricesDA pricesRT schedDA schedRT := by
  rw [multiPeriodMaxRuleProfit_def]
  rw [multiPeriodTwoSettlementProfit_def] at hstd
  have h := maxRuleProfit_eliminates_loss hrt hstd
  exact ⟨h.1, h.2.2⟩

/-- Multi-period partial loss reduction when both the standard two-settlement and RT-only legs
are negative. -/
theorem multiPeriodMaxRuleProfit_neg_of_both_neg {s : StorageUnit} {T : ℕ}
    {pricesDA pricesRT : Fin T → ℝ} {schedDA schedRT : MultiPeriodStorageSchedule T}
    (hstd : multiPeriodTwoSettlementProfit s pricesDA pricesRT schedDA schedRT < 0)
    (hrt : multiPeriodProfit s pricesRT schedRT < 0) :
    multiPeriodTwoSettlementProfit s pricesDA pricesRT schedDA schedRT ≤
        multiPeriodMaxRuleProfit s pricesDA pricesRT schedDA schedRT ∧
      multiPeriodProfit s pricesRT schedRT ≤
        multiPeriodMaxRuleProfit s pricesDA pricesRT schedDA schedRT ∧
      multiPeriodMaxRuleProfit s pricesDA pricesRT schedDA schedRT < 0 := by
  rw [multiPeriodTwoSettlementProfit_def] at hstd ⊢
  rw [multiPeriodMaxRuleProfit_def]
  exact maxRuleProfit_neg_of_both_neg hstd hrt

/-! ### Conceptual Examples 1–3 (Section V) -/

/-- Storage unit in Conceptual Example 1: `Pbar^{ch} = Pbar^{dis} = 10` MW, `Vbar = 10` MWh,
`η = 1`, `C^{deg} = 0`. -/
@[expose] def example1Unit : StorageUnit :=
  ⟨10, 10, 10, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, le_rfl⟩

/-- Day-ahead prices `[75, 75, 100]` ($/MWh) in Conceptual Example 1 (Table II). -/
@[expose] def example1DAPrices : Fin 3 → ℝ :=
  fun | 0 => 75 | 1 => 75 | 2 => 100

/-- Real-time prices `[100, 150, 500]` ($/MWh) in Conceptual Example 1 (Table II). -/
@[expose] def example1RTPrices : Fin 3 → ℝ :=
  fun | 0 => 100 | 1 => 150 | 2 => 500

/-- Day-ahead schedule in Conceptual Example 1 (Table III): charge 10 in `t=1`, discharge 10 in
`t=3`, SOC trajectory `[0, 10, 10, 0]`. -/
@[expose] def example1DASchedule : MultiPeriodStorageSchedule 3 :=
  ⟨fun | 0 => 10 | 1 => 0 | 2 => 0,
   fun | 0 => 0 | 1 => 0 | 2 => 10,
   fun | 0 => 0 | 1 => 10 | 2 => 10 | 3 => 0⟩

/-- Real-time schedule in Conceptual Example 1 (Table III): charge 10 in `t=1`, forced discharge
10 in `t=2`, buy-back in `t=3`, SOC trajectory `[0, 10, 0, 0]`. -/
@[expose] def example1RTSchedule : MultiPeriodStorageSchedule 3 :=
  ⟨fun | 0 => 10 | 1 => 0 | 2 => 0,
   fun | 0 => 0 | 1 => 10 | 2 => 0,
   fun | 0 => 0 | 1 => 10 | 2 => 0 | 3 => 0⟩

/-- The day-ahead schedule in Conceptual Example 1 is physically feasible from `initSoc = 0`. -/
theorem example1_da_feasible :
    IsMultiPeriodStorageFeasible example1Unit 3 0 example1DASchedule := by
  rw [isMultiPeriodStorageFeasible_iff]
  refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun i ↦ ?_⟩
  · fin_cases t <;> norm_num [example1DASchedule, example1Unit]
  · fin_cases t <;> norm_num [example1DASchedule, example1Unit]
  · fin_cases t <;> norm_num [example1DASchedule, example1Unit]
  · fin_cases i <;> norm_num [example1DASchedule, example1Unit]

/-- The real-time schedule in Conceptual Example 1 is physically feasible from `initSoc = 0`. -/
theorem example1_rt_feasible :
    IsMultiPeriodStorageFeasible example1Unit 3 0 example1RTSchedule := by
  rw [isMultiPeriodStorageFeasible_iff]
  refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun i ↦ ?_⟩
  · fin_cases t <;> norm_num [example1RTSchedule, example1Unit]
  · fin_cases t <;> norm_num [example1RTSchedule, example1Unit]
  · fin_cases t <;> norm_num [example1RTSchedule, example1Unit]
  · fin_cases i <;> norm_num [example1RTSchedule, example1Unit]

/-- The day-ahead schedule in Conceptual Example 1 is globally DA-optimal among all 3-period
feasible schedules starting from `initSoc = 0`. -/
theorem example1_da_isOptimal :
    IsMultiPeriodStorageOptimal example1Unit 3 0 example1DAPrices example1DASchedule := by
  rw [isMultiPeriodStorageOptimal_iff]
  refine ⟨example1_da_feasible, fun sched' hfeas' ↦ ?_⟩
  rw [isMultiPeriodStorageFeasible_iff] at hfeas'
  obtain ⟨hv0, hstep, -, -, hsoc⟩ := hfeas'
  have hs0 : sched'.soc 1 = sched'.soc 0 - sched'.discharge 0 + sched'.charge 0 := by
    have h := hstep 0; simpa [example1Unit] using h
  have hs1 : sched'.soc 2 = sched'.soc 1 - sched'.discharge 1 + sched'.charge 1 := by
    have h := hstep 1; simpa [example1Unit] using h
  have hs2 : sched'.soc 3 = sched'.soc 2 - sched'.discharge 2 + sched'.charge 2 := by
    have h := hstep 2; simpa [example1Unit] using h
  have hv2_le : sched'.soc 2 ≤ 10 := by simpa [example1Unit] using (hsoc 2).2
  have hv3_nn : 0 ≤ sched'.soc 3 := (hsoc 3).1
  rw [multiPeriodProfit_def, multiPeriodProfit_def]
  simp only [Fin.sum_univ_three, example1Unit, example1DAPrices, example1DASchedule,
    mul_zero, sub_zero]
  norm_num
  linarith

/-- Exact profit outcomes for Conceptual Example 1: `Π^{DA} = 250`, `Π^{RT-only} = 500`,
`Π^{RT,incr} = -3500`, `TP^{St} = -3250`, and `TP^{St,new} = 500`, together with the
dispatch deviations `Δp^{ch} = [0, 0, 0]` and `Δp^{dis} = [0, 10, -10]`. -/
theorem example1_profits_eq :
    multiPeriodProfit example1Unit example1DAPrices example1DASchedule = 250 ∧
      multiPeriodProfit example1Unit example1RTPrices example1RTSchedule = 500 ∧
      multiPeriodIncrementalRTProfit example1Unit example1RTPrices
        example1DASchedule example1RTSchedule = -3500 ∧
      multiPeriodTwoSettlementProfit example1Unit example1DAPrices example1RTPrices
        example1DASchedule example1RTSchedule = -3250 ∧
      multiPeriodMaxRuleProfit example1Unit example1DAPrices example1RTPrices
        example1DASchedule example1RTSchedule = 500 ∧
      (∀ t : Fin 3, example1RTSchedule.charge t - example1DASchedule.charge t = 0) ∧
      example1RTSchedule.discharge 0 - example1DASchedule.discharge 0 = 0 ∧
      example1RTSchedule.discharge 1 - example1DASchedule.discharge 1 = 10 ∧
      example1RTSchedule.discharge 2 - example1DASchedule.discharge 2 = -10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun t ↦ ?_, ?_, ?_, ?_⟩
  · rw [multiPeriodProfit_def]
    simp [Fin.sum_univ_three, example1Unit, example1DAPrices, example1DASchedule]
    norm_num
  · rw [multiPeriodProfit_def]
    simp [Fin.sum_univ_three, example1Unit, example1RTPrices, example1RTSchedule]
    norm_num
  · rw [multiPeriodIncrementalRTProfit_def]
    simp [Fin.sum_univ_three, example1Unit, example1RTPrices, example1DASchedule,
      example1RTSchedule]
    norm_num
  · rw [multiPeriodTwoSettlementProfit_def, multiPeriodProfit_def,
      multiPeriodIncrementalRTProfit_def]
    simp [Fin.sum_univ_three, example1Unit, example1DAPrices, example1RTPrices,
      example1DASchedule, example1RTSchedule]
    norm_num
  · rw [multiPeriodMaxRuleProfit_def, maxRuleProfit_def, multiPeriodProfit_def,
      multiPeriodProfit_def, multiPeriodIncrementalRTProfit_def]
    simp [Fin.sum_univ_three, example1Unit, example1DAPrices, example1RTPrices,
      example1DASchedule, example1RTSchedule]
    norm_num
  · fin_cases t <;> simp [example1RTSchedule, example1DASchedule]
  · simp [example1RTSchedule, example1DASchedule]
  · simp [example1RTSchedule, example1DASchedule]
  · simp [example1RTSchedule, example1DASchedule]

/-- Storage unit in Conceptual Examples 2 and 3: `Pbar^{ch} = Pbar^{dis} = 20` MW, `Vbar = 20` MWh,
`η = 1`, `C^{deg} = 0`. -/
@[expose] def example2Unit : StorageUnit :=
  ⟨20, 20, 20, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, le_rfl⟩

/-- Day-ahead prices `[50, 70, 50, 150]` ($/MWh) in Conceptual Examples 2 and 3 (Tables IV, VI). -/
@[expose] def example2DAPrices : Fin 4 → ℝ :=
  fun | 0 => 50 | 1 => 70 | 2 => 50 | 3 => 150

/-- Real-time prices `[180, 320, 100, 400]` ($/MWh) in Conceptual Examples 2 and 3. -/
@[expose] def example2RTPrices : Fin 4 → ℝ :=
  fun | 0 => 180 | 1 => 320 | 2 => 100 | 3 => 400

/-- Day-ahead schedule in Conceptual Examples 2 and 3 (Tables V, VII): charge `[10, 0, 10, 0]`,
discharge `[0, 0, 0, 20]`, SOC `[0, 10, 10, 20, 0]`. -/
@[expose] def example2DASchedule : MultiPeriodStorageSchedule 4 :=
  ⟨fun | 0 => 10 | 1 => 0 | 2 => 10 | 3 => 0,
   fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 20,
   fun | 0 => 0 | 1 => 10 | 2 => 10 | 3 => 20 | 4 => 0⟩

/-- Real-time schedule in Conceptual Example 2 (Table V): forced charge in `t=2` and sell-back
in `t=3`, SOC `[0, 10, 20, 20, 0]`. -/
@[expose] def example2RTSchedule : MultiPeriodStorageSchedule 4 :=
  ⟨fun | 0 => 10 | 1 => 10 | 2 => 0 | 3 => 0,
   fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 20,
   fun | 0 => 0 | 1 => 10 | 2 => 20 | 3 => 20 | 4 => 0⟩

/-- Real-time schedule in Conceptual Example 3 (Table VII): forced charge in `t=2` followed by
discharge 20 in `t=3`, SOC `[0, 10, 20, 0, 0]`. -/
@[expose] def example3RTSchedule : MultiPeriodStorageSchedule 4 :=
  ⟨fun | 0 => 10 | 1 => 10 | 2 => 0 | 3 => 0,
   fun | 0 => 0 | 1 => 0 | 2 => 20 | 3 => 0,
   fun | 0 => 0 | 1 => 10 | 2 => 20 | 3 => 0 | 4 => 0⟩

/-- The day-ahead schedule in Conceptual Examples 2 and 3 is feasible from `initSoc = 0`. -/
theorem example2_da_feasible :
    IsMultiPeriodStorageFeasible example2Unit 4 0 example2DASchedule := by
  rw [isMultiPeriodStorageFeasible_iff]
  refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun i ↦ ?_⟩
  · fin_cases t <;> norm_num [example2DASchedule, example2Unit]
  · fin_cases t <;> norm_num [example2DASchedule, example2Unit]
  · fin_cases t <;> norm_num [example2DASchedule, example2Unit]
  · fin_cases i <;> norm_num [example2DASchedule, example2Unit]

/-- The real-time schedule in Conceptual Example 2 is feasible from `initSoc = 0`. -/
theorem example2_rt_feasible :
    IsMultiPeriodStorageFeasible example2Unit 4 0 example2RTSchedule := by
  rw [isMultiPeriodStorageFeasible_iff]
  refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun i ↦ ?_⟩
  · fin_cases t <;> norm_num [example2RTSchedule, example2Unit]
  · fin_cases t <;> norm_num [example2RTSchedule, example2Unit]
  · fin_cases t <;> norm_num [example2RTSchedule, example2Unit]
  · fin_cases i <;> norm_num [example2RTSchedule, example2Unit]

/-- Exact profit outcomes for Conceptual Example 2 (sell-back scenario): `Π^{DA} = 2000`,
`Π^{RT-only} = 3000`, `Π^{RT,incr} = -2200`, `TP^{St} = -200`, and `TP^{St,new} = 3000`. -/
theorem example2_profits_eq :
    multiPeriodProfit example2Unit example2DAPrices example2DASchedule = 2000 ∧
      multiPeriodProfit example2Unit example2RTPrices example2RTSchedule = 3000 ∧
      multiPeriodIncrementalRTProfit example2Unit example2RTPrices
        example2DASchedule example2RTSchedule = -2200 ∧
      multiPeriodTwoSettlementProfit example2Unit example2DAPrices example2RTPrices
        example2DASchedule example2RTSchedule = -200 ∧
      multiPeriodMaxRuleProfit example2Unit example2DAPrices example2RTPrices
        example2DASchedule example2RTSchedule = 3000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [multiPeriodProfit_def]
    simp [Fin.sum_univ_four, example2Unit, example2DAPrices, example2DASchedule]
    norm_num
  · rw [multiPeriodProfit_def]
    simp [Fin.sum_univ_four, example2Unit, example2RTPrices, example2RTSchedule]
    norm_num
  · rw [multiPeriodIncrementalRTProfit_def]
    simp [Fin.sum_univ_four, example2Unit, example2RTPrices, example2DASchedule,
      example2RTSchedule]
    norm_num
  · rw [multiPeriodTwoSettlementProfit_def, multiPeriodProfit_def,
      multiPeriodIncrementalRTProfit_def]
    simp [Fin.sum_univ_four, example2Unit, example2DAPrices, example2RTPrices,
      example2DASchedule, example2RTSchedule]
    norm_num
  · rw [multiPeriodMaxRuleProfit_def, maxRuleProfit_def, multiPeriodProfit_def,
      multiPeriodProfit_def, multiPeriodIncrementalRTProfit_def]
    simp [Fin.sum_univ_four, example2Unit, example2DAPrices, example2RTPrices,
      example2DASchedule, example2RTSchedule]
    norm_num

/-- The real-time schedule in Conceptual Example 3 is feasible from `initSoc = 0`. -/
theorem example3_rt_feasible :
    IsMultiPeriodStorageFeasible example2Unit 4 0 example3RTSchedule := by
  rw [isMultiPeriodStorageFeasible_iff]
  refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun i ↦ ?_⟩
  · fin_cases t <;> norm_num [example3RTSchedule, example2Unit]
  · fin_cases t <;> norm_num [example3RTSchedule, example2Unit]
  · fin_cases t <;> norm_num [example3RTSchedule, example2Unit]
  · fin_cases i <;> norm_num [example3RTSchedule, example2Unit]

/-- Exact profit outcomes for Conceptual Example 3 (buy- and sell-back scenario): `Π^{DA} = 2000`,
`Π^{RT-only} = -3000`, `Π^{RT,incr} = -8200`, `TP^{St} = -6200`, and `TP^{St,new} = -3000`,
illustrating strict loss mitigation (`-6200 < -3000 < 0`) when both settlement legs are
negative. -/
theorem example3_profits_eq :
    multiPeriodProfit example2Unit example2DAPrices example2DASchedule = 2000 ∧
      multiPeriodProfit example2Unit example2RTPrices example3RTSchedule = -3000 ∧
      multiPeriodIncrementalRTProfit example2Unit example2RTPrices
        example2DASchedule example3RTSchedule = -8200 ∧
      multiPeriodTwoSettlementProfit example2Unit example2DAPrices example2RTPrices
        example2DASchedule example3RTSchedule = -6200 ∧
      multiPeriodMaxRuleProfit example2Unit example2DAPrices example2RTPrices
        example2DASchedule example3RTSchedule = -3000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [multiPeriodProfit_def]
    simp [Fin.sum_univ_four, example2Unit, example2DAPrices, example2DASchedule]
    norm_num
  · rw [multiPeriodProfit_def]
    simp [Fin.sum_univ_four, example2Unit, example2RTPrices, example3RTSchedule]
    norm_num
  · rw [multiPeriodIncrementalRTProfit_def]
    simp [Fin.sum_univ_four, example2Unit, example2RTPrices, example2DASchedule,
      example3RTSchedule]
    norm_num
  · rw [multiPeriodTwoSettlementProfit_def, multiPeriodProfit_def,
      multiPeriodIncrementalRTProfit_def]
    simp [Fin.sum_univ_four, example2Unit, example2DAPrices, example2RTPrices,
      example2DASchedule, example3RTSchedule]
    norm_num
  · rw [multiPeriodMaxRuleProfit_def, maxRuleProfit_def, multiPeriodProfit_def,
      multiPeriodProfit_def, multiPeriodIncrementalRTProfit_def]
    simp [Fin.sum_univ_four, example2Unit, example2DAPrices, example2RTPrices,
      example2DASchedule, example3RTSchedule]
    norm_num

end Papers.arxiv_2610_39313

end
