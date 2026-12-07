module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Caelenberg, Akylas
   Stratigakos, Elina Spyrou, "Constructing Deployment Scenarios for Reserve Deliverability via
   Adaptive Robust Optimization", arXiv:2603.16752, https://arxiv.org/abs/2603.16752. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16752.DeploymentAlgorithms
public import Papers.arxiv_2603_16752.NetworkDeliverability

/-!
# Witness Constructions, Source Discrepancy Counterexamples, and Joint Inhabitation

Concrete finite-network witnesses for the three mathematical errata identified in the source
preprint, together with a joint intended-domain inhabitation certificate on the illustrative
five-bus power system, formalized under standard Lean axioms.

## Main declarations

- `radial3Inc`, `radial3Grid`, `radial3Forecast`, `radial3Schedule`, `radial3Error`,
  `erratum_adm_inner_strict_duality_gap`: KCL-consistent, day-ahead feasible 3-bus radial grid
  witnessing a strict second-stage LP duality gap (`2000` vs. at most `1000`) when the equality
  power-balance dual multiplier is restricted by `|balanceDual| ≤ 1000` (the uniform penalty
  entry).
- `twoBusInitInc`, `twoBusInitGrid`, `twoBusInitForecast`, `twoBusInitSchedule`,
  `erratum_init_vertex_suboptimal`: KCL-consistent, day-ahead feasible 2-bus grid witnessing strict
  suboptimality (`1 < 3`) of the single-vertex ADM box initialization `initVertexPaper` relative
  to `initVertexNeg`.
- `twoBusZeroInc`, `twoBusZeroGrid`, `twoBusZeroForecast`, `twoBusZeroSchedule`,
  `twoBusZeroMasterEta`, `erratum_ccg_literal_nontermination`: KCL-consistent, day-ahead feasible
  2-bus grid where `ccgStepLiteral` stalls at `⟨∅, 0, 0, 0⟩` for all iteration bounds and step
  counts while exact-oracle `CcgRun` terminates finitely at global ARO optimality.
- `intended_domain_joint_inhabitation`: simultaneous verification of all standing, feasibility,
  DSW and ARO optimality, undeliverability, ADM trajectory, and finite CCG termination conditions
  on the five-bus benchmark.

## Source correspondence

From `main.tex` (`arXiv:2603.16752v3`):
- Section III-C: inner dual Eq. (10) (Eq. (10c)), ADM box initialization Eq. (11),
  and CCG loop Algorithm 1.
- Section IV-B & `5bus.tex`: illustrative 5-bus network.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical statements and repairs of the three
counterexamples verified in this module.
-/

public section
noncomputable section

open Filter Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2603_16752

private lemma empiricalQuantile_two_of_lt {sample : Fin 2 → ℝ} (h01 : sample 0 < sample 1) :
    empiricalQuantile sample (3 / 4) = sample 1 ∧
      empiricalQuantile sample (1 / 4) = sample 0 := by
  have hLe : ∀ k : Fin 2, sample 0 ≤ sample k ∧ sample k ≤ sample 1 := fun k ↦ by
    fin_cases k
    · exact ⟨le_rfl, h01.le⟩
    · exact ⟨h01.le, le_rfl⟩
  refine ⟨empiricalQuantile_eq_of_cdf_bounds sample (by norm_num) (by norm_num)
      (fun y hy ↦ ?_) ?_,
    empiricalQuantile_eq_of_cdf_bounds sample (by norm_num) (by norm_num)
      (fun y hy ↦ ?_) ?_⟩
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fin.sum_univ_two]
    have h0 : (Set.Iic y).indicator (1 : ℝ → ℝ) (sample 0) ≤ 1 :=
      Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    have h1 : (Set.Iic y).indicator (1 : ℝ → ℝ) (sample 1) = 0 :=
      Set.indicator_of_notMem (not_le_of_gt hy) _
    rw [show ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num, h1]
    linarith
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply]
    have hind : ∀ k : Fin 2, (Set.Iic (sample 1)).indicator (1 : ℝ → ℝ) (sample k) = 1 :=
      fun k ↦ Set.indicator_of_mem (Set.mem_Iic.mpr (hLe k).2) _
    simp only [hind, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply]
    have hind : ∀ k : Fin 2, (Set.Iic y).indicator (1 : ℝ → ℝ) (sample k) = 0 :=
      fun k ↦ Set.indicator_of_notMem (not_le_of_gt (hy.trans_le (hLe k).1)) _
    simp only [hind, Finset.sum_const_zero, mul_zero]
    norm_num
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fin.sum_univ_two]
    have h0 : (Set.Iic (sample 0)).indicator (1 : ℝ → ℝ) (sample 0) = 1 :=
      Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl) _
    have h1 : 0 ≤ (Set.Iic (sample 0)).indicator (1 : ℝ → ℝ) (sample 1) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [show ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num, h0]
    linarith

private lemma boxBounds_two_of_le {N : Type*} (fc : DemandForecast N (Fin 2))
    (hle : ∀ n, fc.scenarios 0 n ≤ fc.scenarios 1 n) :
    boxLower fc = fc.scenarios 0 ∧ boxUpper fc = fc.scenarios 1 := by
  refine ⟨funext fun n ↦ ?_, funext fun n ↦ ?_⟩
  · rw [boxLower_apply]
    refine le_antisymm (Finset.inf'_le (f := fun k ↦ fc.scenarios k n) (Finset.mem_univ 0))
      (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
    fin_cases k
    · exact le_rfl
    · exact hle n
  · rw [boxUpper_apply]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_)
      (Finset.le_sup' (f := fun k ↦ fc.scenarios k n) (Finset.mem_univ 1))
    fin_cases k
    · exact hle n
    · exact le_rfl

/-! ### 1. Inner Real-Time Dual Multiplier Bound Counterexample -/

/-- Directed transmission incidence for the 3-bus radial path `0 → 1 → 2`. -/
def radial3Inc : LineIncidence (Fin 3) (Fin 2) where
  fromBus := ![0, 1]
  toBus := ![1, 2]

/-- Three-bus radial power grid with slack bus `0` and generators at buses `1` and `2`. -/
def radial3Grid : PowerGrid (Fin 3) (Fin 2) (Fin 2) where
  ptdf := Matrix.of fun l n ↦ match l, n with
    | 0, 0 => 0 | 0, 1 => -1 | 0, 2 => -1
    | 1, 0 => 0 | 1, 1 =>  0 | 1, 2 => -1
  genBus := ElectricalNetwork.assignmentMatrix ![1, 2]
  lineMax := ![1, 1]
  genMin := ![0, 0]
  genMax := ![10, 10]
  costEnergy := ![1, 1]
  costResUp := ![1, 1]
  costResDown := ![1, 1]
  violPenaltyGenUp := fun _ ↦ 1000
  violPenaltyGenDown := fun _ ↦ 1000
  violPenaltyLineUp := fun _ ↦ 1000
  violPenaltyLineDown := fun _ ↦ 1000

/-- Net demand forecast on the 3-bus radial grid with reliability level `1 / 2`. -/
def radial3Forecast : DemandForecast (Fin 3) (Fin 2) where
  nominal := ![1, 0, 0]
  scenarios := ![ ![-1, 0, 0], ![1, 0, 0] ]
  reliability := 1 / 2

/-- Day-ahead energy and reserve schedule for `radial3Grid` saturating both lines in reverse. -/
def radial3Schedule : DayAheadSchedule (Fin 2) where
  gen := ![0, 1]
  resUp := ![0, 1]
  resDown := ![0, 1]

/-- Realized forecast error `![1, 0, 0]` at the slack bus of `radial3Grid`. -/
def radial3Error : Fin 3 → ℝ := ![1, 0, 0]

private lemma isKclConsistentPTDF_radial3 : IsKclConsistentPTDF radial3Grid radial3Inc := by
  rw [isKclConsistentPTDF_iff]
  intro P hbal n
  rw [Fin.sum_univ_three] at hbal
  fin_cases n <;>
    simp [radial3Grid, radial3Inc, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three]
  linarith

private lemma radial3_reqRes :
    reqResUp radial3Forecast = 1 ∧ reqResDown radial3Forecast = -1 := by
  have hlt : scenarioAggError radial3Forecast 0 < scenarioAggError radial3Forecast 1 := by
    simp [scenarioAggError_apply, radial3Forecast, Fin.sum_univ_three]
  have hq := empiricalQuantile_two_of_lt hlt
  rw [reqResUp_apply, reqResDown_apply,
    show (1 + radial3Forecast.reliability) / 2 = 3 / 4 by norm_num [radial3Forecast],
    show (1 - radial3Forecast.reliability) / 2 = 1 / 4 by norm_num [radial3Forecast]]
  simpa [scenarioAggError_apply, radial3Forecast, Fin.sum_univ_three] using hq

private lemma isDaFeasible_radial3Schedule :
    IsDaFeasible radial3Grid radial3Forecast radial3Schedule := by
  rw [isDaFeasible_iff, radial3_reqRes.1, radial3_reqRes.2]
  have hFlow : ∀ l : Fin 2,
      daFlow radial3Grid radial3Forecast radial3Schedule l ≤ radial3Grid.lineMax l ∧
      -daFlow radial3Grid radial3Forecast radial3Schedule l ≤ radial3Grid.lineMax l := fun l ↦ by
    fin_cases l <;>
      simp [daFlow_apply, radial3Grid, radial3Schedule, radial3Forecast,
        ElectricalNetwork.assignmentMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three]
  refine ⟨by simp [radial3Schedule, radial3Forecast, Fin.sum_univ_two, Fin.sum_univ_three],
    by simp [radial3Schedule, Fin.sum_univ_two],
    by simp [radial3Schedule, Fin.sum_univ_two],
    fun l ↦ (hFlow l).1, fun l ↦ (hFlow l).2,
    fun g ↦ by fin_cases g <;> simp [radial3Schedule, radial3Grid]; norm_num,
    fun g ↦ by fin_cases g <;> simp [radial3Schedule, radial3Grid],
    fun g ↦ by fin_cases g <;> simp [radial3Schedule],
    fun g ↦ by fin_cases g <;> simp [radial3Schedule],
    fun g ↦ by fin_cases g <;> simp [radial3Schedule]⟩

private lemma radial3Error_mem_uncertaintySet : radial3Error ∈ uncertaintySet radial3Forecast := by
  rw [mem_uncertaintySet_iff, radial3_reqRes.1, radial3_reqRes.2]
  have hScen : radial3Error = radial3Forecast.scenarios 1 := rfl
  refine ⟨⟨by simp [aggError_apply, radial3Error, Fin.sum_univ_three],
      by simp [aggError_apply, radial3Error, Fin.sum_univ_three]⟩,
    hScen ▸ boxLower_le_scenario radial3Forecast 1, hScen ▸ scenario_le_boxUpper radial3Forecast 1⟩

private lemma rtValue_radial3Error :
    rtValue radial3Grid radial3Forecast radial3Schedule radial3Error = 2000 := by
  let yWit : RealTimeRecourse (Fin 2) (Fin 2) :=
    ⟨![0, 1], ![0, 0], ![0, 0], ![0, 0], ![1, 1]⟩
  have hyWit : IsRtFeasible radial3Grid radial3Forecast radial3Schedule radial3Error yWit := by
    rw [isRtFeasible_iff]
    have hLine : ∀ l : Fin 2,
        (radial3Grid.ptdf *ᵥ (radial3Grid.genBus *ᵥ yWit.recGen - radial3Error)) l ≤
          radial3Grid.lineMax l - daFlow radial3Grid radial3Forecast radial3Schedule l +
            yWit.slackLineUp l ∧
        -(radial3Grid.ptdf *ᵥ (radial3Grid.genBus *ᵥ yWit.recGen - radial3Error)) l ≤
          radial3Grid.lineMax l + daFlow radial3Grid radial3Forecast radial3Schedule l +
            yWit.slackLineDown l := fun l ↦ by
      fin_cases l <;>
        simp [yWit, daFlow_apply, radial3Grid, radial3Schedule, radial3Forecast, radial3Error,
          ElectricalNetwork.assignmentMatrix_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Fin.sum_univ_three] <;>
        norm_num
    refine ⟨by simp [yWit, aggError_apply, radial3Error, Fin.sum_univ_two, Fin.sum_univ_three],
      fun l ↦ (hLine l).1, fun l ↦ (hLine l).2,
      fun g ↦ by fin_cases g <;> simp [yWit, radial3Schedule],
      fun g ↦ by fin_cases g <;> simp [yWit, radial3Schedule],
      fun g ↦ by fin_cases g <;> simp [yWit],
      fun g ↦ by fin_cases g <;> simp [yWit],
      fun l ↦ by fin_cases l <;> simp [yWit],
      fun l ↦ by fin_cases l <;> simp [yWit]⟩
  have hViolNn :
      (∀ g, 0 ≤ radial3Grid.violPenaltyGenUp g) ∧
        (∀ g, 0 ≤ radial3Grid.violPenaltyGenDown g) ∧
        (∀ l, 0 ≤ radial3Grid.violPenaltyLineUp l) ∧
        (∀ l, 0 ≤ radial3Grid.violPenaltyLineDown l) :=
    ⟨fun _ ↦ by norm_num [radial3Grid], fun _ ↦ by norm_num [radial3Grid],
     fun _ ↦ by norm_num [radial3Grid], fun _ ↦ by norm_num [radial3Grid]⟩
  have hUpper : rtValue radial3Grid radial3Forecast radial3Schedule radial3Error ≤ 2000 := by
    refine (rtValue_le_of_isRtFeasible hViolNn hyWit).trans_eq ?_
    simp [rtPenalty_apply, yWit, radial3Grid, Fin.sum_univ_two]; norm_num
  let piOpt : DualMultipliers (Fin 2) (Fin 2) :=
    ⟨2000, ![0, 0], ![1000, 1000], ![1000, 0], ![0, 0]⟩
  have hPiOpt : IsRtDualFeasible radial3Grid piOpt := by
    rw [isRtDualFeasible_iff]
    refine ⟨fun g ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_,
      fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
    all_goals
      first
      | (fin_cases g <;>
          simp [piOpt, radial3Grid, Matrix.mul_apply, ElectricalNetwork.assignmentMatrix_apply,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
          norm_num)
      | (fin_cases l <;> simp [piOpt, radial3Grid])
  have hLower : 2000 ≤ rtValue radial3Grid radial3Forecast radial3Schedule radial3Error := by
    refine le_trans ?_ (le_rtValue_of_isRtDualFeasible hPiOpt)
    simp [rtDualObj_apply, piOpt, aggError_apply, daFlow_apply, radial3Grid, radial3Forecast,
      radial3Schedule, radial3Error, ElectricalNetwork.assignmentMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  exact le_antisymm hUpper hLower

/-- **Strict duality gap under bounded equality dual multiplier**: on the KCL-consistent,
day-ahead feasible 3-bus radial grid `radial3Grid` (with uniform violation penalty `1000`),
the second-stage penalty under `radial3Error` is `2000`, whereas restricting the real-time
power-balance multiplier by `|π.balanceDual| ≤ 1000` forces `rtDualObj ≤ 1000 < 2000` for
every dual-feasible `π`. -/
theorem erratum_adm_inner_strict_duality_gap :
    IsKclConsistentPTDF radial3Grid radial3Inc ∧
      0 < radial3Forecast.reliability ∧ radial3Forecast.reliability < 1 ∧
      IsDaFeasible radial3Grid radial3Forecast radial3Schedule ∧
      radial3Error ∈ uncertaintySet radial3Forecast ∧
      rtValue radial3Grid radial3Forecast radial3Schedule radial3Error = 2000 ∧
      (∀ π : DualMultipliers (Fin 2) (Fin 2),
        IsRtDualFeasible radial3Grid π →
        |π.balanceDual| ≤ 1000 →
        rtDualObj radial3Grid radial3Forecast radial3Schedule radial3Error π ≤ 1000 ∧
          rtDualObj radial3Grid radial3Forecast radial3Schedule radial3Error π <
            rtValue radial3Grid radial3Forecast radial3Schedule radial3Error) := by
  refine ⟨isKclConsistentPTDF_radial3, by norm_num [radial3Forecast],
    by norm_num [radial3Forecast], isDaFeasible_radial3Schedule, radial3Error_mem_uncertaintySet,
    rtValue_radial3Error, fun π hπ hbox ↦ ?_⟩
  have hObj : rtDualObj radial3Grid radial3Forecast radial3Schedule radial3Error π =
      π.balanceDual - 2 * π.lineDualUp 0 - 2 * π.lineDualUp 1 -
        π.genDualUp 1 - π.genDualDown 1 := by
    simp [rtDualObj_apply, aggError_apply, daFlow_apply, radial3Grid, radial3Forecast,
      radial3Schedule, radial3Error, ElectricalNetwork.assignmentMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have hBal : π.balanceDual ≤ 1000 := (le_abs_self π.balanceDual).trans hbox
  have hLe : rtDualObj radial3Grid radial3Forecast radial3Schedule radial3Error π ≤ 1000 := by
    linarith [hπ.lineDualUpNonneg 0, hπ.lineDualUpNonneg 1,
      hπ.genDualUpNonneg 1, hπ.genDualDownNonneg 1]
  exact ⟨hLe, rtValue_radial3Error ▸ lt_of_le_of_lt hLe (by norm_num)⟩

/-! ### 2. Single-Vertex Box Initialization Suboptimality Counterexample -/

/-- Directed transmission incidence for the 2-bus network (`0 → 1`). -/
def twoBusInitInc : LineIncidence (Fin 2) (Fin 1) where
  fromBus := fun _ ↦ 0
  toBus := fun _ ↦ 1

/-- Two-bus power grid with slack bus `0` witnessing suboptimality of `initVertexPaper`. -/
def twoBusInitGrid : PowerGrid (Fin 2) (Fin 1) (Fin 2) where
  ptdf := Matrix.of fun _ n ↦ if n = 0 then 0 else -1
  genBus := ElectricalNetwork.assignmentMatrix ![0, 1]
  lineMax := ![10]
  genMin := ![0, 0]
  genMax := ![10, 10]
  costEnergy := ![1, 1]
  costResUp := ![1, 1]
  costResDown := ![1, 1]
  violPenaltyGenUp := fun _ ↦ 1000
  violPenaltyGenDown := fun _ ↦ 1000
  violPenaltyLineUp := fun _ ↦ 1000
  violPenaltyLineDown := fun _ ↦ 1000

/-- Two-bus net demand forecast with asymmetric box `[0, 0] × [-4, 0]` and reliability `1 / 2`. -/
def twoBusInitForecast : DemandForecast (Fin 2) (Fin 2) where
  nominal := ![0, 4]
  scenarios := ![ ![0, -4], ![0, 0] ]
  reliability := 1 / 2

/-- Day-ahead feasible schedule on `twoBusInitGrid` inducing positive line flow `daFlow = 1`. -/
def twoBusInitSchedule : DayAheadSchedule (Fin 2) where
  gen := ![1, 3]
  resUp := ![0, 0]
  resDown := ![1, 3]

private lemma isKclConsistentPTDF_twoBusInit :
    IsKclConsistentPTDF twoBusInitGrid twoBusInitInc := by
  rw [isKclConsistentPTDF_iff]
  intro P hbal n
  rw [Fin.sum_univ_two] at hbal
  fin_cases n <;>
    simp [twoBusInitGrid, twoBusInitInc, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linarith

private lemma twoBusInit_reqRes :
    reqResUp twoBusInitForecast = 0 ∧ reqResDown twoBusInitForecast = -4 := by
  have hlt : scenarioAggError twoBusInitForecast 0 < scenarioAggError twoBusInitForecast 1 := by
    simp [scenarioAggError_apply, twoBusInitForecast, Fin.sum_univ_two]
  have hq := empiricalQuantile_two_of_lt hlt
  rw [reqResUp_apply, reqResDown_apply,
    show (1 + twoBusInitForecast.reliability) / 2 = 3 / 4 by norm_num [twoBusInitForecast],
    show (1 - twoBusInitForecast.reliability) / 2 = 1 / 4 by norm_num [twoBusInitForecast]]
  simpa [scenarioAggError_apply, twoBusInitForecast, Fin.sum_univ_two] using hq

private lemma isDaFeasible_twoBusInitSchedule :
    IsDaFeasible twoBusInitGrid twoBusInitForecast twoBusInitSchedule := by
  rw [isDaFeasible_iff, twoBusInit_reqRes.1, twoBusInit_reqRes.2]
  have hFlow : ∀ l : Fin 1,
      daFlow twoBusInitGrid twoBusInitForecast twoBusInitSchedule l ≤
        twoBusInitGrid.lineMax l ∧
      -daFlow twoBusInitGrid twoBusInitForecast twoBusInitSchedule l ≤
        twoBusInitGrid.lineMax l := fun l ↦ by
    fin_cases l
    simp [daFlow_apply, twoBusInitGrid, twoBusInitSchedule, twoBusInitForecast,
      ElectricalNetwork.assignmentMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨by simp [twoBusInitSchedule, twoBusInitForecast, Fin.sum_univ_two]; norm_num,
    by simp [twoBusInitSchedule, Fin.sum_univ_two],
    by simp [twoBusInitSchedule, Fin.sum_univ_two]; norm_num,
    fun l ↦ (hFlow l).1, fun l ↦ (hFlow l).2,
    fun g ↦ by fin_cases g <;> simp [twoBusInitSchedule, twoBusInitGrid]; norm_num,
    fun g ↦ by fin_cases g <;> simp [twoBusInitSchedule, twoBusInitGrid],
    fun g ↦ by fin_cases g <;> simp [twoBusInitSchedule],
    fun g ↦ by fin_cases g <;> simp [twoBusInitSchedule],
    fun g ↦ by fin_cases g <;> simp [twoBusInitSchedule]⟩

private lemma twoBusInit_boxBounds :
    boxLower twoBusInitForecast = ![0, -4] ∧ boxUpper twoBusInitForecast = ![0, 0] :=
  boxBounds_two_of_le twoBusInitForecast fun n ↦ by
    fin_cases n <;> simp [twoBusInitForecast]

/-- **Single-vertex box initialization suboptimality**: on the KCL-consistent, day-ahead feasible
2-bus grid `twoBusInitGrid` with asymmetric box `[0, 0] × [-4, 0]`, `initVertexNeg` belongs to
`uncertaintyBox twoBusInitForecast` and achieves line-flow deviation `3`, strictly exceeding the
deviation `1` achieved by `initVertexPaper`. -/
theorem erratum_init_vertex_suboptimal :
    IsKclConsistentPTDF twoBusInitGrid twoBusInitInc ∧
      0 < twoBusInitForecast.reliability ∧ twoBusInitForecast.reliability < 1 ∧
      IsDaFeasible twoBusInitGrid twoBusInitForecast twoBusInitSchedule ∧
      initVertexNeg twoBusInitGrid twoBusInitForecast 0 ∈ uncertaintyBox twoBusInitForecast ∧
      |daFlow twoBusInitGrid twoBusInitForecast twoBusInitSchedule 0 -
        (twoBusInitGrid.ptdf *ᵥ
          initVertexPaper twoBusInitGrid twoBusInitForecast twoBusInitSchedule 0) 0| = 1 ∧
      |daFlow twoBusInitGrid twoBusInitForecast twoBusInitSchedule 0 -
        (twoBusInitGrid.ptdf *ᵥ initVertexNeg twoBusInitGrid twoBusInitForecast 0) 0| = 3 := by
  have hFlow : daFlow twoBusInitGrid twoBusInitForecast twoBusInitSchedule 0 = 1 := by
    simp [daFlow_apply, twoBusInitGrid, twoBusInitForecast, twoBusInitSchedule,
      ElectricalNetwork.assignmentMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hPaper : (twoBusInitGrid.ptdf *ᵥ
      initVertexPaper twoBusInitGrid twoBusInitForecast twoBusInitSchedule 0) 0 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, initVertexPaper_apply, hFlow,
      Real.sign_one, one_mul, twoBusInit_boxBounds.1, twoBusInit_boxBounds.2]
    simp [twoBusInitGrid]
  have hNeg : (twoBusInitGrid.ptdf *ᵥ
      initVertexNeg twoBusInitGrid twoBusInitForecast 0) 0 = 4 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, initVertexNeg_apply,
      twoBusInit_boxBounds.1, twoBusInit_boxBounds.2]
    simp [twoBusInitGrid]
  refine ⟨isKclConsistentPTDF_twoBusInit, by norm_num [twoBusInitForecast],
    by norm_num [twoBusInitForecast], isDaFeasible_twoBusInitSchedule,
    initVertexNeg_mem_uncertaintyBox twoBusInitGrid twoBusInitForecast 0, ?_, ?_⟩
  · rw [hFlow, hPaper]; norm_num
  · rw [hFlow, hNeg]; norm_num

/-! ### 3. Literal CCG Loop Non-Termination Counterexample -/

/-- Directed transmission incidence for the zero-violation 2-bus witness (`0 → 1`). -/
def twoBusZeroInc : LineIncidence (Fin 2) (Fin 1) where
  fromBus := fun _ ↦ 0
  toBus := fun _ ↦ 1

/-- Two-bus power grid with slack bus `0` where the unconstrained DA schedule is already
robust against all forecast errors in `uncertaintySet`. -/
def twoBusZeroGrid : PowerGrid (Fin 2) (Fin 1) (Fin 2) where
  ptdf := Matrix.of fun _ n ↦ if n = 0 then 0 else -1
  genBus := ElectricalNetwork.assignmentMatrix ![0, 1]
  lineMax := ![10]
  genMin := ![0, 0]
  genMax := ![10, 10]
  costEnergy := ![1, 1]
  costResUp := ![1, 1]
  costResDown := ![1, 1]
  violPenaltyGenUp := fun _ ↦ 1000
  violPenaltyGenDown := fun _ ↦ 1000
  violPenaltyLineUp := fun _ ↦ 1000
  violPenaltyLineDown := fun _ ↦ 1000

/-- Two-bus net demand forecast with symmetric uncertainty at bus `1` and reliability `1 / 2`. -/
def twoBusZeroForecast : DemandForecast (Fin 2) (Fin 2) where
  nominal := ![1, 1]
  scenarios := ![ ![0, -1], ![0, 1] ]
  reliability := 1 / 2

/-- Day-ahead optimal schedule for `twoBusZeroGrid` procuring local reserves at bus `1`. -/
def twoBusZeroSchedule : DayAheadSchedule (Fin 2) where
  gen := ![1, 1]
  resUp := ![0, 1]
  resDown := ![0, 1]

/-- Optimal nonnegative master epigraph value over scenario set `V` for `twoBusZeroGrid`. -/
def twoBusZeroMasterEta (V : Set (Fin 2 → ℝ)) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧ ∃ x, IsMasterFeasible twoBusZeroGrid twoBusZeroForecast V x η}

private lemma isKclConsistentPTDF_twoBusZero :
    IsKclConsistentPTDF twoBusZeroGrid twoBusZeroInc := by
  rw [isKclConsistentPTDF_iff]
  intro P hbal n
  rw [Fin.sum_univ_two] at hbal
  fin_cases n <;>
    simp [twoBusZeroGrid, twoBusZeroInc, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linarith

private lemma twoBusZero_reqRes :
    reqResUp twoBusZeroForecast = 1 ∧ reqResDown twoBusZeroForecast = -1 := by
  have hlt : scenarioAggError twoBusZeroForecast 0 < scenarioAggError twoBusZeroForecast 1 := by
    simp [scenarioAggError_apply, twoBusZeroForecast, Fin.sum_univ_two]
  have hq := empiricalQuantile_two_of_lt hlt
  rw [reqResUp_apply, reqResDown_apply,
    show (1 + twoBusZeroForecast.reliability) / 2 = 3 / 4 by norm_num [twoBusZeroForecast],
    show (1 - twoBusZeroForecast.reliability) / 2 = 1 / 4 by norm_num [twoBusZeroForecast]]
  simpa [scenarioAggError_apply, twoBusZeroForecast, Fin.sum_univ_two] using hq

private lemma twoBusZero_boxBounds :
    boxLower twoBusZeroForecast = ![0, -1] ∧ boxUpper twoBusZeroForecast = ![0, 1] :=
  boxBounds_two_of_le twoBusZeroForecast fun n ↦ by
    fin_cases n <;> simp [twoBusZeroForecast]

private lemma isDaFeasible_twoBusZeroSchedule :
    IsDaFeasible twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule := by
  rw [isDaFeasible_iff, twoBusZero_reqRes.1, twoBusZero_reqRes.2]
  have hFlow : ∀ l : Fin 1,
      daFlow twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule l ≤
        twoBusZeroGrid.lineMax l ∧
      -daFlow twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule l ≤
        twoBusZeroGrid.lineMax l := fun l ↦ by
    fin_cases l
    simp [daFlow_apply, twoBusZeroGrid, twoBusZeroSchedule, twoBusZeroForecast,
      ElectricalNetwork.assignmentMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨by simp [twoBusZeroSchedule, twoBusZeroForecast, Fin.sum_univ_two],
    by simp [twoBusZeroSchedule, Fin.sum_univ_two],
    by simp [twoBusZeroSchedule, Fin.sum_univ_two],
    fun l ↦ (hFlow l).1, fun l ↦ (hFlow l).2,
    fun g ↦ by fin_cases g <;> simp [twoBusZeroSchedule, twoBusZeroGrid]; norm_num,
    fun g ↦ by fin_cases g <;> simp [twoBusZeroSchedule, twoBusZeroGrid],
    fun g ↦ by fin_cases g <;> simp [twoBusZeroSchedule],
    fun g ↦ by fin_cases g <;> simp [twoBusZeroSchedule],
    fun g ↦ by fin_cases g <;> simp [twoBusZeroSchedule]⟩

private lemma isDaOptimal_twoBusZeroSchedule :
    IsDaOptimal twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule := by
  rw [isDaOptimal_iff]
  refine ⟨isDaFeasible_twoBusZeroSchedule, fun x' hx' ↦ ?_⟩
  have hCost0 : daCost twoBusZeroGrid twoBusZeroSchedule = 4 := by
    simp [daCost_apply, twoBusZeroGrid, twoBusZeroSchedule, Fin.sum_univ_two]; norm_num
  have hBal := hx'.powerBalance
  have hUp := hx'.resUpReq
  have hDn := hx'.resDownReq
  rw [twoBusZero_reqRes.1] at hUp
  rw [twoBusZero_reqRes.2] at hDn
  rw [hCost0]
  simp only [daCost_apply, twoBusZeroGrid, twoBusZeroForecast, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hBal hUp hDn ⊢
  linarith

private lemma twoBusZeroMasterEta_empty : twoBusZeroMasterEta ∅ = 0 := by
  have hFeas0 : IsMasterFeasible twoBusZeroGrid twoBusZeroForecast ∅ twoBusZeroSchedule 0 :=
    (isMasterFeasible_iff twoBusZeroGrid twoBusZeroForecast ∅ twoBusZeroSchedule 0).mpr
      ⟨isDaFeasible_twoBusZeroSchedule, fun _ h ↦ False.elim h⟩
  have hMem : (0 : ℝ) ∈
      {η : ℝ | 0 ≤ η ∧ ∃ x, IsMasterFeasible twoBusZeroGrid twoBusZeroForecast ∅ x η} :=
    ⟨le_rfl, twoBusZeroSchedule, hFeas0⟩
  exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hMem) (le_csInf ⟨0, hMem⟩ fun _ h ↦ h.1)

private lemma twoBusZeroGrid_violPenalty_nonneg :
    (∀ g, 0 ≤ twoBusZeroGrid.violPenaltyGenUp g) ∧
      (∀ g, 0 ≤ twoBusZeroGrid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ twoBusZeroGrid.violPenaltyLineUp l) ∧
      (∀ l, 0 ≤ twoBusZeroGrid.violPenaltyLineDown l) :=
  ⟨fun _ ↦ by norm_num [twoBusZeroGrid], fun _ ↦ by norm_num [twoBusZeroGrid],
   fun _ ↦ by norm_num [twoBusZeroGrid], fun _ ↦ by norm_num [twoBusZeroGrid]⟩

private lemma worstCaseRtValue_twoBusZeroSchedule :
    worstCaseRtValue twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule = 0 := by
  have hZero : ∀ ξ ∈ uncertaintySet twoBusZeroForecast,
      rtValue twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule ξ = 0 := by
    intro ξ hξ
    rw [mem_uncertaintySet_iff, twoBusZero_boxBounds.1, twoBusZero_boxBounds.2] at hξ
    rcases hξ with ⟨_, hLo, hHi⟩
    have h0 : ξ 0 = 0 := le_antisymm (by simpa using hHi 0) (by simpa using hLo 0)
    have h1Lo : -1 ≤ ξ 1 := by simpa using hLo 1
    have h1Hi : ξ 1 ≤ 1 := by simpa using hHi 1
    let pRec : Fin 2 → ℝ := ![0, ξ 1]
    refine deliverable_of_nodal_reserve twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule ξ
      isDaFeasible_twoBusZeroSchedule twoBusZeroGrid_violPenalty_nonneg pRec ?_ ?_ ?_ ?_
    · ext n; fin_cases n <;>
        simp [pRec, twoBusZeroGrid, ElectricalNetwork.assignmentMatrix_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
    · simp [pRec, aggError_apply, Fin.sum_univ_two, h0]
    · intro g; fin_cases g <;> simp [pRec, twoBusZeroSchedule]; linarith
    · intro g; fin_cases g <;> simp [pRec, twoBusZeroSchedule]; linarith
  obtain ⟨ξ₀, hξ₀⟩ := uncertaintySet_nonempty twoBusZeroForecast
    (by norm_num [twoBusZeroForecast]) (by norm_num [twoBusZeroForecast])
  rw [worstCaseRtValue_apply]
  refine le_antisymm (csSup_le ⟨_, ξ₀, hξ₀, rfl⟩ ?_) ?_
  · rintro _ ⟨ξ, hξ, rfl⟩; exact (hZero ξ hξ).le
  · have hle := le_csSup ((isCompact_uncertaintySet twoBusZeroForecast).image
      (continuous_rtValue twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule
        twoBusZeroGrid_violPenalty_nonneg)).bddAbove ⟨ξ₀, hξ₀, rfl⟩
    rwa [hZero ξ₀ hξ₀] at hle

/-- **Literal CCG loop non-termination at zero gap vs. repaired finite termination**: on the
KCL-consistent, day-ahead feasible 2-bus grid `twoBusZeroGrid`, `twoBusZeroSchedule` is day-ahead
optimal with master epigraph value `0` on `∅` and `worstCaseRtValue = 0`. Iterating
`ccgStepLiteral` `n` times from `⟨∅, 0, 0, 0⟩` remains fixed at `⟨∅, 0, 0, 0⟩` with
`ub - lb ≥ 0 ∧ iter ≤ maxIter` for every `maxIter` and `n`, whereas exact-oracle `CcgRun`
terminates finitely at global ARO optimality. -/
theorem erratum_ccg_literal_nontermination :
    IsKclConsistentPTDF twoBusZeroGrid twoBusZeroInc ∧
      0 < twoBusZeroForecast.reliability ∧ twoBusZeroForecast.reliability < 1 ∧
      IsDaFeasible twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule ∧
      IsDaOptimal twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule ∧
      twoBusZeroMasterEta ∅ = 0 ∧
      worstCaseRtValue twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule = 0 ∧
      (∀ (maxIter n : ℕ) (subScenario : Set (Fin 2 → ℝ) → Fin 2 → ℝ),
        let st := (ccgStepLiteral maxIter twoBusZeroMasterEta
          (fun _ ↦ worstCaseRtValue twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule)
          subScenario)^[n] ⟨∅, 0, 0, 0⟩
        st = ⟨∅, 0, 0, 0⟩ ∧ st.ub - st.lb ≥ 0 ∧ st.iter ≤ maxIter) ∧
      (∃ run : CcgRun twoBusZeroGrid twoBusZeroForecast,
        ∃ j ≤ (finite_extremePoints_uncertaintySet twoBusZeroForecast).toFinset.card,
          worstCaseRtValue twoBusZeroGrid twoBusZeroForecast (run.x j) ≤ run.eta j ∧
            IsAroOptimal twoBusZeroGrid twoBusZeroForecast (run.x j)) := by
  refine ⟨isKclConsistentPTDF_twoBusZero, by norm_num [twoBusZeroForecast],
    by norm_num [twoBusZeroForecast], isDaFeasible_twoBusZeroSchedule,
    isDaOptimal_twoBusZeroSchedule, twoBusZeroMasterEta_empty,
    worstCaseRtValue_twoBusZeroSchedule, fun maxIter n subScenario ↦ ?_, ?_⟩
  · have hFix : ∀ k : ℕ, (ccgStepLiteral maxIter twoBusZeroMasterEta
        (fun _ ↦ worstCaseRtValue twoBusZeroGrid twoBusZeroForecast twoBusZeroSchedule)
        subScenario)^[k] ⟨∅, 0, 0, 0⟩ = ⟨∅, 0, 0, 0⟩ := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        exact ccgStepLiteral_fixed_point_at_zero maxIter twoBusZeroMasterEta _ subScenario
          ⟨∅, 0, 0, 0⟩ rfl rfl (Nat.zero_le maxIter)
          twoBusZeroMasterEta_empty worstCaseRtValue_twoBusZeroSchedule
    refine ⟨hFix n, ?_⟩
    rw [hFix n]
    exact ⟨by norm_num, Nat.zero_le maxIter⟩
  · have hne : (daFeasibleVecSet twoBusZeroGrid twoBusZeroForecast).Nonempty :=
      ⟨daScheduleEquiv (Fin 2) twoBusZeroSchedule, by
        rw [mem_daFeasibleVecSet_iff, (daScheduleEquiv (Fin 2)).symm_apply_apply]
        exact isDaFeasible_twoBusZeroSchedule⟩
    obtain ⟨run⟩ := exists_ccgRun twoBusZeroGrid twoBusZeroForecast
      (by norm_num [twoBusZeroForecast]) (by norm_num [twoBusZeroForecast])
      twoBusZeroGrid_violPenalty_nonneg hne
    exact ⟨run, ccg_finite_termination (by norm_num [twoBusZeroForecast])
      (by norm_num [twoBusZeroForecast]) twoBusZeroGrid_violPenalty_nonneg run⟩

/-! ### 4. Joint Intended-Domain Inhabitation on the Five-Bus Benchmark -/

/-- **Joint intended-domain inhabitation**: simultaneous verification on the five-bus benchmark
(`fiveBusGrid`, `fiveBusForecast`, `fiveBusInc`, `fiveBusGenBus`, `fiveBusDswSchedule`,
`fiveBusCcgSchedule`) of interior reliability, strictly positive componentwise violation penalties,
KCL consistency, generator bus assignment, uncertainty-set nonemptiness, DSW day-ahead optimality
and reserve undeliverability, CCG day-ahead feasibility, zero-slack master feasibility, zero
worst-case penalty, global ARO optimality, ADM initialization at `extScenarioUp`, and finite CCG
termination. -/
theorem intended_domain_joint_inhabitation :
    0 < fiveBusForecast.reliability ∧ fiveBusForecast.reliability < 1 ∧
      (∀ g, 0 < fiveBusGrid.violPenaltyGenUp g) ∧
      (∀ g, 0 < fiveBusGrid.violPenaltyGenDown g) ∧
      (∀ l, 0 < fiveBusGrid.violPenaltyLineUp l) ∧
      (∀ l, 0 < fiveBusGrid.violPenaltyLineDown l) ∧
      IsKclConsistentPTDF fiveBusGrid fiveBusInc ∧
      IsGenAtBus fiveBusGrid fiveBusGenBus ∧
      (uncertaintySet fiveBusForecast).Nonempty ∧
      IsDaOptimal fiveBusGrid fiveBusForecast fiveBusDswSchedule ∧
      0 < worstCaseRtValue fiveBusGrid fiveBusForecast fiveBusDswSchedule ∧
      IsDaFeasible fiveBusGrid fiveBusForecast fiveBusCcgSchedule ∧
      IsMasterFeasible fiveBusGrid fiveBusForecast
        (Set.extremePoints ℝ (uncertaintySet fiveBusForecast)) fiveBusCcgSchedule 0 ∧
      worstCaseRtValue fiveBusGrid fiveBusForecast fiveBusCcgSchedule = 0 ∧
      IsAroOptimal fiveBusGrid fiveBusForecast fiveBusCcgSchedule ∧
      (∃ adm : AdmRun fiveBusGrid fiveBusForecast fiveBusCcgSchedule,
        adm.xi 0 = extScenarioUp fiveBusForecast
          (by change (0 : ℝ) < 19 / 20; norm_num)
          (by change (19 / 20 : ℝ) < 1; norm_num)) ∧
      (∃ (ccg : CcgRun fiveBusGrid fiveBusForecast) (J : ℕ),
        worstCaseRtValue fiveBusGrid fiveBusForecast (ccg.x J) ≤ ccg.eta J) := by
  have h0 : 0 < fiveBusForecast.reliability := by change (0 : ℝ) < 19 / 20; norm_num
  have h1 : fiveBusForecast.reliability < 1 := by change (19 / 20 : ℝ) < 1; norm_num
  have hviolGenUp : ∀ g, 0 < fiveBusGrid.violPenaltyGenUp g :=
    fun _ ↦ by change (0 : ℝ) < 1000; norm_num
  have hviolGenDn : ∀ g, 0 < fiveBusGrid.violPenaltyGenDown g :=
    fun _ ↦ by change (0 : ℝ) < 1000; norm_num
  have hviolLineUp : ∀ l, 0 < fiveBusGrid.violPenaltyLineUp l :=
    fun _ ↦ by change (0 : ℝ) < 1000; norm_num
  have hviolLineDn : ∀ l, 0 < fiveBusGrid.violPenaltyLineDown l :=
    fun _ ↦ by change (0 : ℝ) < 1000; norm_num
  have hviolNn : (∀ g, 0 ≤ fiveBusGrid.violPenaltyGenUp g) ∧
      (∀ g, 0 ≤ fiveBusGrid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ fiveBusGrid.violPenaltyLineUp l) ∧
      (∀ l, 0 ≤ fiveBusGrid.violPenaltyLineDown l) :=
    ⟨fun g ↦ (hviolGenUp g).le, fun g ↦ (hviolGenDn g).le,
     fun l ↦ (hviolLineUp l).le, fun l ↦ (hviolLineDn l).le⟩
  have hMaster0 : IsMasterFeasible fiveBusGrid fiveBusForecast
      (Set.extremePoints ℝ (uncertaintySet fiveBusForecast)) fiveBusCcgSchedule 0 := by
    have hm := isMasterFeasible_worstCaseRtValue
      (V := Set.extremePoints ℝ (uncertaintySet fiveBusForecast))
      extremePoints_subset hviolNn isDaFeasible_fiveBusCcgSchedule
    rwa [worstCaseRtValue_fiveBusCcgSchedule] at hm
  have hne : (daFeasibleVecSet fiveBusGrid fiveBusForecast).Nonempty :=
    ⟨daScheduleEquiv (Fin 4) fiveBusCcgSchedule, by
      rw [mem_daFeasibleVecSet_iff, (daScheduleEquiv (Fin 4)).symm_apply_apply]
      exact isDaFeasible_fiveBusCcgSchedule⟩
  obtain ⟨ccg⟩ := exists_ccgRun fiveBusGrid fiveBusForecast h0 h1 hviolNn hne
  obtain ⟨J, _, hJle, _⟩ := ccg_finite_termination h0 h1 hviolNn ccg
  obtain ⟨adm, hadm⟩ := exists_admRun fiveBusGrid fiveBusForecast fiveBusCcgSchedule
    h0 h1 hviolNn (extScenarioUp fiveBusForecast h0 h1)
    (extScenarioUp_mem_uncertaintySet fiveBusForecast h0 h1)
  exact ⟨h0, h1, hviolGenUp, hviolGenDn, hviolLineUp, hviolLineDn,
    isKclConsistentPTDF_fiveBus, isGenAtBus_fiveBus,
    uncertaintySet_nonempty fiveBusForecast h0 h1, isDaOptimal_fiveBusDswSchedule,
    fiveBusDswSchedule_undeliverable.2.2, isDaFeasible_fiveBusCcgSchedule,
    hMaster0, worstCaseRtValue_fiveBusCcgSchedule, isAroOptimal_fiveBusCcgSchedule,
    ⟨adm, hadm⟩, ⟨ccg, J, hJle⟩⟩

end Papers.arxiv_2603_16752
