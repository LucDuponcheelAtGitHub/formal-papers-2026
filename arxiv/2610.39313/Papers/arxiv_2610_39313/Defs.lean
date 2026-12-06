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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

/-!
# Market Resource Definitions for Two-Settlement Electricity Markets

Canonical mathematical definitions for conventional (state-of-charge-unlimited) generators and
state-of-charge-limited energy storage units in two-settlement (day-ahead and real-time) electricity
markets, together with single-period and multi-period profit, dual multiplier, and max-rule
settlement formulations.

## Main declarations

- **Conventional generators**: `Generator`, `GeneratorDual`,
  `Papers.arxiv_2610_39313.IsGeneratorFeasible`, `Papers.arxiv_2610_39313.generatorProfit`,
  `Papers.arxiv_2610_39313.generatorNegProfit`, `Papers.arxiv_2610_39313.IsGeneratorOptimal`,
  `Papers.arxiv_2610_39313.generatorLagrangian`, `Papers.arxiv_2610_39313.IsGeneratorDualFeasible`,
  `Papers.arxiv_2610_39313.generatorDualObj`, `Papers.arxiv_2610_39313.IsGeneratorDualOptimal`,
  `Papers.arxiv_2610_39313.generatorTwoSettlementProfit`.
- **Single-period storage**: `Papers.arxiv_2610_39313.StorageUnit`,
  `Papers.arxiv_2610_39313.StorageSchedule`, `Papers.arxiv_2610_39313.StorageDual`,
  `Papers.arxiv_2610_39313.IsStorageFeasible`, `Papers.arxiv_2610_39313.storageProfit`,
  `Papers.arxiv_2610_39313.storageNegProfit`, `Papers.arxiv_2610_39313.IsStorageOptimal`,
  `Papers.arxiv_2610_39313.storageLagrangian`, `Papers.arxiv_2610_39313.storageDualProfit`,
  `Papers.arxiv_2610_39313.IsStorageDualFeasible`, `Papers.arxiv_2610_39313.IsStorageDualOptimal`,
  `Papers.arxiv_2610_39313.socGap`, `Papers.arxiv_2610_39313.storageIncrementalRTProfit`,
  `Papers.arxiv_2610_39313.storageTwoSettlementProfit`, `Papers.arxiv_2610_39313.maxRuleProfit`.
- **Multi-period storage**: `Papers.arxiv_2610_39313.MultiPeriodStorageSchedule`,
  `IsMultiPeriodStorageFeasible`, `multiPeriodProfit`,
  `Papers.arxiv_2610_39313.multiPeriodIncrementalRTProfit`,
  `multiPeriodTwoSettlementProfit`, `multiPeriodMaxRuleProfit`,
  `Papers.arxiv_2610_39313.IsMultiPeriodStorageOptimal`.

## Source correspondence

Foundational objects and settlement expressions from Section III, Section IV, and Section V of
Alexandre Moreira, *An Alternative Settlement Rule for State-of-Charge-Limited Resources in
Electricity Markets* (`arXiv:2610.39313v1`, `2026-10-29`):
- Section III-A (Eqs. (1)–(2), Eqs. (8)–(9)): generator models and two-settlement profit.
- Section III-B (Eqs. (12)–(16), Eq. (19), Eq. (20), Eq. (21)): single-period storage model, dual
  variables, SOC gap, and two-settlement profit.
- Section IV (Eq. (29)): max-rule settlement profit.
- Section V: multi-period storage schedule and settlement accounting across finite time horizons.
-/

public section

namespace Papers.arxiv_2610_39313

/-! ### Conventional (SOC-unlimited) generators -/

/-- A conventional generator with linear marginal generation cost `cost` ($C_g$) and nonnegative
nameplate generation capacity `capacity` ($\overline{P}^G_g \ge 0$). -/
@[ext]
structure Generator where
  /-- Marginal generation cost $C_g$. -/
  cost : ℝ
  /-- Installed generation capacity $\overline{P}^G_g$. -/
  capacity : ℝ
  /-- Nameplate capacity is nonnegative. -/
  capacity_nonneg : 0 ≤ capacity

/-- Dual multipliers $(\underline{\pi}^G_g, \overline{\pi}^G_g)$ for the generator capacity
constraints $0 \le p \le \overline{P}^G_g$. -/
@[ext]
structure GeneratorDual where
  /-- Dual multiplier $\underline{\pi}^G_g$ for the lower bound $0 \le p$. -/
  piUnder : ℝ
  /-- Dual multiplier $\overline{\pi}^G_g$ for the upper bound $p \le \overline{P}^G_g$. -/
  piOver : ℝ

/-- A dispatch `p` is primal feasible for generator `g` when `0 ≤ p ≤ g.capacity`. -/
@[expose] def IsGeneratorFeasible (g : Generator) (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ g.capacity

lemma isGeneratorFeasible_def (g : Generator) (p : ℝ) :
    IsGeneratorFeasible g p = (0 ≤ p ∧ p ≤ g.capacity) := by rfl

@[grind =] lemma isGeneratorFeasible_iff {g : Generator} {p : ℝ} :
    IsGeneratorFeasible g p ↔ 0 ≤ p ∧ p ≤ g.capacity := by exact .rfl

/-- Lower bound `0 ≤ p` for a feasible generator dispatch. -/
theorem IsGeneratorFeasible.nonneg {g : Generator} {p : ℝ}
    (hp : IsGeneratorFeasible g p) : 0 ≤ p := hp.1

/-- Upper bound `p ≤ g.capacity` for a feasible generator dispatch. -/
theorem IsGeneratorFeasible.le_capacity {g : Generator} {p : ℝ}
    (hp : IsGeneratorFeasible g p) : p ≤ g.capacity := hp.2

/-- Single-period generator profit $p (\lambda - C_g)$ at clearing price `price`. -/
def generatorProfit (g : Generator) (price p : ℝ) : ℝ :=
  p * (price - g.cost)

lemma generatorProfit_def (g : Generator) (price p : ℝ) :
    generatorProfit g price p = p * (price - g.cost) := by rfl

/-- Negative profit objective $-p(\lambda - C_g)$ minimized in the single-period generator LP. -/
def generatorNegProfit (g : Generator) (price p : ℝ) : ℝ :=
  -generatorProfit g price p

lemma generatorNegProfit_def (g : Generator) (price p : ℝ) :
    generatorNegProfit g price p = -generatorProfit g price p := by rfl

/-- Primal optimality for the single-period generator LP: `p` is feasible and minimizes
`generatorNegProfit g price`. -/
@[expose] def IsGeneratorOptimal (g : Generator) (price p : ℝ) : Prop :=
  IsGeneratorFeasible g p ∧
    ∀ p', IsGeneratorFeasible g p' → generatorNegProfit g price p ≤ generatorNegProfit g price p'

lemma isGeneratorOptimal_def (g : Generator) (price p : ℝ) :
    IsGeneratorOptimal g price p =
      (IsGeneratorFeasible g p ∧
        ∀ p', IsGeneratorFeasible g p' →
          generatorNegProfit g price p ≤ generatorNegProfit g price p') := by rfl

@[grind =] lemma isGeneratorOptimal_iff {g : Generator} {price p : ℝ} :
    IsGeneratorOptimal g price p ↔
      IsGeneratorFeasible g p ∧
        ∀ p', IsGeneratorFeasible g p' →
          generatorNegProfit g price p ≤ generatorNegProfit g price p' := by exact .rfl

/-- A primal optimal generator dispatch is feasible. -/
theorem IsGeneratorOptimal.isGeneratorFeasible {g : Generator} {price p : ℝ}
    (hp : IsGeneratorOptimal g price p) : IsGeneratorFeasible g p := hp.1

/-- A primal optimal generator dispatch achieves profit at least that of any feasible dispatch. -/
theorem IsGeneratorOptimal.le_profit {g : Generator} {price p p' : ℝ}
    (hp : IsGeneratorOptimal g price p) (hp' : IsGeneratorFeasible g p') :
    generatorProfit g price p' ≤ generatorProfit g price p := by
  have h := hp.2 p' hp'
  rw [generatorNegProfit_def, generatorNegProfit_def] at h
  exact neg_le_neg_iff.mp h

/-- Lagrangian $\mathcal{L}^G_g(p, \underline{\pi}, \overline{\pi})$ for the single-period
generator LP. -/
def generatorLagrangian (g : Generator) (price p : ℝ) (y : GeneratorDual) : ℝ :=
  -p * (price - g.cost) - y.piUnder * p + y.piOver * (p - g.capacity)

lemma generatorLagrangian_def (g : Generator) (price p : ℝ) (y : GeneratorDual) :
    generatorLagrangian g price p y =
      -p * (price - g.cost) - y.piUnder * p + y.piOver * (p - g.capacity) := by rfl

/-- Dual feasibility for the single-period generator LP: nonnegative multipliers satisfying
stationarity $\overline{\pi} - \underline{\pi} = \lambda - C_g$. -/
@[expose] def IsGeneratorDualFeasible (g : Generator) (price : ℝ) (y : GeneratorDual) : Prop :=
  0 ≤ y.piUnder ∧ 0 ≤ y.piOver ∧ y.piOver - y.piUnder = price - g.cost

lemma isGeneratorDualFeasible_def (g : Generator) (price : ℝ) (y : GeneratorDual) :
    IsGeneratorDualFeasible g price y =
      (0 ≤ y.piUnder ∧ 0 ≤ y.piOver ∧ y.piOver - y.piUnder = price - g.cost) := by rfl

@[grind =] lemma isGeneratorDualFeasible_iff {g : Generator} {price : ℝ}
    {y : GeneratorDual} :
    IsGeneratorDualFeasible g price y ↔
      0 ≤ y.piUnder ∧ 0 ≤ y.piOver ∧ y.piOver - y.piUnder = price - g.cost := by exact .rfl

/-- Generator dual objective $-\overline{\pi}^G_g \overline{P}^G_g$ (for the minimization dual). -/
def generatorDualObj (g : Generator) (y : GeneratorDual) : ℝ :=
  -y.piOver * g.capacity

lemma generatorDualObj_def (g : Generator) (y : GeneratorDual) :
    generatorDualObj g y = -y.piOver * g.capacity := by rfl

/-- Dual optimality for the single-period generator LP: `y` is dual feasible and maximizes
`generatorDualObj g`. -/
@[expose] def IsGeneratorDualOptimal (g : Generator) (price : ℝ) (y : GeneratorDual) : Prop :=
  IsGeneratorDualFeasible g price y ∧
    ∀ y', IsGeneratorDualFeasible g price y' → generatorDualObj g y' ≤ generatorDualObj g y

lemma isGeneratorDualOptimal_def (g : Generator) (price : ℝ) (y : GeneratorDual) :
    IsGeneratorDualOptimal g price y =
      (IsGeneratorDualFeasible g price y ∧
        ∀ y', IsGeneratorDualFeasible g price y' →
          generatorDualObj g y' ≤ generatorDualObj g y) := by rfl

@[grind =] lemma isGeneratorDualOptimal_iff {g : Generator} {price : ℝ}
    {y : GeneratorDual} :
    IsGeneratorDualOptimal g price y ↔
      IsGeneratorDualFeasible g price y ∧
        ∀ y', IsGeneratorDualFeasible g price y' →
          generatorDualObj g y' ≤ generatorDualObj g y := by exact .rfl

/-- Two-settlement total profit $TP^G_g = p^{G,DA}_g(\lambda^{DA} - C_g) +
(p^{G,RT}_g - p^{G,DA}_g)(\lambda^{RT} - C_g)$ for generator `g`. -/
def generatorTwoSettlementProfit (g : Generator) (priceDA priceRT pDA pRT : ℝ) : ℝ :=
  pDA * (priceDA - g.cost) + (pRT - pDA) * (priceRT - g.cost)

lemma generatorTwoSettlementProfit_def (g : Generator) (priceDA priceRT pDA pRT : ℝ) :
    generatorTwoSettlementProfit g priceDA priceRT pDA pRT =
      pDA * (priceDA - g.cost) + (pRT - pDA) * (priceRT - g.cost) := by rfl

/-! ### SOC-limited single-period energy storage -/

/-- A grid-scale energy storage resource with charging limit $\overline{P}^{ch}_k$, discharging
limit $\overline{P}^{dis}_k$, state-of-charge energy limit $\overline{V}_k$, round-trip efficiency
$\eta_k \in (0, 1]$, and nonnegative degradation cost $C^{\mathrm{deg}}_k$. -/
@[ext]
structure StorageUnit where
  /-- Maximum charging power $\overline{P}^{ch}_k$. -/
  chargeCap : ℝ
  /-- Maximum discharging power $\overline{P}^{dis}_k$. -/
  dischargeCap : ℝ
  /-- Maximum state of charge $\overline{V}_k$. -/
  socCap : ℝ
  /-- Single-direction efficiency parameter $\eta_k \in (0, 1]$. -/
  efficiency : ℝ
  /-- Marginal degradation cost $C^{\mathrm{deg}}_k$. -/
  degCost : ℝ
  /-- Charging limit is nonnegative. -/
  chargeCap_nonneg : 0 ≤ chargeCap
  /-- Discharging limit is nonnegative. -/
  dischargeCap_nonneg : 0 ≤ dischargeCap
  /-- State-of-charge capacity is nonnegative. -/
  socCap_nonneg : 0 ≤ socCap
  /-- Efficiency is strictly positive. -/
  efficiency_pos : 0 < efficiency
  /-- Efficiency does not exceed unity. -/
  efficiency_le_one : efficiency ≤ 1
  /-- Degradation cost is nonnegative. -/
  degCost_nonneg : 0 ≤ degCost

/-- Single-period decision variables $(p^{dis}_k, p^{ch}_k, v_k)$ of a storage resource. -/
@[ext]
structure StorageSchedule where
  /-- Discharging output $p^{dis}_k$. -/
  discharge : ℝ
  /-- Charging input $p^{ch}_k$. -/
  charge : ℝ
  /-- Ending state of charge $v_k$. -/
  soc : ℝ

/-- Seven dual multipliers $(\pi^{St,1}_k, \dots, \pi^{St,7}_k)$ for the single-period storage
linear program. -/
@[ext]
structure StorageDual where
  /-- Multiplier $\pi^{St,1}_k$ for the SOC balance equality constraint. -/
  pi1 : ℝ
  /-- Multiplier $\pi^{St,2}_k$ for charging nonnegativity $0 \le p^{ch}_k$. -/
  pi2 : ℝ
  /-- Multiplier $\pi^{St,3}_k$ for charging capacity $p^{ch}_k \le \overline{P}^{ch}_k$. -/
  pi3 : ℝ
  /-- Multiplier $\pi^{St,4}_k$ for discharging nonnegativity $0 \le p^{dis}_k$. -/
  pi4 : ℝ
  /-- Multiplier $\pi^{St,5}_k$ for discharging capacity $p^{dis}_k \le \overline{P}^{dis}_k$. -/
  pi5 : ℝ
  /-- Multiplier $\pi^{St,6}_k$ for ending SOC nonnegativity $0 \le v_k$. -/
  pi6 : ℝ
  /-- Multiplier $\pi^{St,7}_k$ for ending SOC upper bound $v_k \le \overline{V}_k$. -/
  pi7 : ℝ

/-- Single-period primal feasibility for storage unit `s` starting from initial SOC `initSoc`. -/
@[expose] def IsStorageFeasible (s : StorageUnit) (initSoc : ℝ) (d : StorageSchedule) : Prop :=
  d.soc - initSoc = -(d.discharge / s.efficiency) + d.charge * s.efficiency ∧
    0 ≤ d.charge ∧ d.charge ≤ s.chargeCap ∧
    0 ≤ d.discharge ∧ d.discharge ≤ s.dischargeCap ∧
    0 ≤ d.soc ∧ d.soc ≤ s.socCap

lemma isStorageFeasible_def (s : StorageUnit) (initSoc : ℝ) (d : StorageSchedule) :
    IsStorageFeasible s initSoc d =
      (d.soc - initSoc = -(d.discharge / s.efficiency) + d.charge * s.efficiency ∧
        0 ≤ d.charge ∧ d.charge ≤ s.chargeCap ∧
        0 ≤ d.discharge ∧ d.discharge ≤ s.dischargeCap ∧
        0 ≤ d.soc ∧ d.soc ≤ s.socCap) := by rfl

@[grind =] lemma isStorageFeasible_iff {s : StorageUnit} {initSoc : ℝ}
    {d : StorageSchedule} :
    IsStorageFeasible s initSoc d ↔
      d.soc - initSoc = -(d.discharge / s.efficiency) + d.charge * s.efficiency ∧
        0 ≤ d.charge ∧ d.charge ≤ s.chargeCap ∧
        0 ≤ d.discharge ∧ d.discharge ≤ s.dischargeCap ∧
        0 ≤ d.soc ∧ d.soc ≤ s.socCap := by exact .rfl

/-- SOC balance equality for a feasible storage schedule. -/
theorem IsStorageFeasible.soc_eq {s : StorageUnit} {initSoc : ℝ} {d : StorageSchedule}
    (hd : IsStorageFeasible s initSoc d) :
    d.soc - initSoc = -(d.discharge / s.efficiency) + d.charge * s.efficiency := hd.1

/-- Charging power nonnegativity for a feasible storage schedule. -/
theorem IsStorageFeasible.charge_nonneg {s : StorageUnit} {initSoc : ℝ} {d : StorageSchedule}
    (hd : IsStorageFeasible s initSoc d) : 0 ≤ d.charge := hd.2.1

/-- Charging power upper bound for a feasible storage schedule. -/
theorem IsStorageFeasible.charge_le {s : StorageUnit} {initSoc : ℝ} {d : StorageSchedule}
    (hd : IsStorageFeasible s initSoc d) : d.charge ≤ s.chargeCap := hd.2.2.1

/-- Discharging power nonnegativity for a feasible storage schedule. -/
theorem IsStorageFeasible.discharge_nonneg {s : StorageUnit} {initSoc : ℝ} {d : StorageSchedule}
    (hd : IsStorageFeasible s initSoc d) : 0 ≤ d.discharge := hd.2.2.2.1

/-- Discharging power upper bound for a feasible storage schedule. -/
theorem IsStorageFeasible.discharge_le {s : StorageUnit} {initSoc : ℝ} {d : StorageSchedule}
    (hd : IsStorageFeasible s initSoc d) : d.discharge ≤ s.dischargeCap := hd.2.2.2.2.1

/-- Ending SOC nonnegativity for a feasible storage schedule. -/
theorem IsStorageFeasible.soc_nonneg {s : StorageUnit} {initSoc : ℝ} {d : StorageSchedule}
    (hd : IsStorageFeasible s initSoc d) : 0 ≤ d.soc := hd.2.2.2.2.2.1

/-- Ending SOC upper bound for a feasible storage schedule. -/
theorem IsStorageFeasible.soc_le {s : StorageUnit} {initSoc : ℝ} {d : StorageSchedule}
    (hd : IsStorageFeasible s initSoc d) : d.soc ≤ s.socCap := hd.2.2.2.2.2.2

/-- Single-period storage profit $(p^{dis}_k - p^{ch}_k)\lambda - (p^{dis}_k + p^{ch}_k)
C^{\mathrm{deg}}_k$ at clearing price `price`. -/
def storageProfit (s : StorageUnit) (price : ℝ) (d : StorageSchedule) : ℝ :=
  (d.discharge - d.charge) * price - (d.discharge + d.charge) * s.degCost

lemma storageProfit_def (s : StorageUnit) (price : ℝ) (d : StorageSchedule) :
    storageProfit s price d =
      (d.discharge - d.charge) * price - (d.discharge + d.charge) * s.degCost := by rfl

/-- Negative profit objective minimized in the single-period storage LP. -/
def storageNegProfit (s : StorageUnit) (price : ℝ) (d : StorageSchedule) : ℝ :=
  -storageProfit s price d

lemma storageNegProfit_def (s : StorageUnit) (price : ℝ) (d : StorageSchedule) :
    storageNegProfit s price d = -storageProfit s price d := by rfl

/-- Primal optimality for the single-period storage LP: `d` is feasible from `initSoc` and
minimizes `storageNegProfit s price`. -/
@[expose] def IsStorageOptimal (s : StorageUnit) (initSoc price : ℝ) (d : StorageSchedule) : Prop :=
  IsStorageFeasible s initSoc d ∧
    ∀ d', IsStorageFeasible s initSoc d' →
      storageNegProfit s price d ≤ storageNegProfit s price d'

lemma isStorageOptimal_def (s : StorageUnit) (initSoc price : ℝ) (d : StorageSchedule) :
    IsStorageOptimal s initSoc price d =
      (IsStorageFeasible s initSoc d ∧
        ∀ d', IsStorageFeasible s initSoc d' →
          storageNegProfit s price d ≤ storageNegProfit s price d') := by rfl

@[grind =] lemma isStorageOptimal_iff {s : StorageUnit} {initSoc price : ℝ}
    {d : StorageSchedule} :
    IsStorageOptimal s initSoc price d ↔
      IsStorageFeasible s initSoc d ∧
        ∀ d', IsStorageFeasible s initSoc d' →
          storageNegProfit s price d ≤ storageNegProfit s price d' := by exact .rfl

/-- An optimal single-period storage schedule is primal feasible. -/
theorem IsStorageOptimal.isStorageFeasible {s : StorageUnit} {initSoc price : ℝ}
    {d : StorageSchedule} (hd : IsStorageOptimal s initSoc price d) :
    IsStorageFeasible s initSoc d := hd.1

/-- An optimal single-period storage schedule maximizes profit among feasible schedules. -/
theorem IsStorageOptimal.le_profit {s : StorageUnit} {initSoc price : ℝ}
    {d d' : StorageSchedule} (hd : IsStorageOptimal s initSoc price d)
    (hd' : IsStorageFeasible s initSoc d') :
    storageProfit s price d' ≤ storageProfit s price d := by
  have h := hd.2 d' hd'
  rw [storageNegProfit_def, storageNegProfit_def] at h
  exact neg_le_neg_iff.mp h

/-- Lagrangian for the single-period storage LP. -/
noncomputable def storageLagrangian (s : StorageUnit) (initSoc price : ℝ) (d : StorageSchedule)
    (μ : StorageDual) : ℝ :=
  storageNegProfit s price d +
    μ.pi1 * (d.soc - initSoc + d.discharge / s.efficiency - d.charge * s.efficiency) -
    μ.pi2 * d.charge + μ.pi3 * (d.charge - s.chargeCap) -
    μ.pi4 * d.discharge + μ.pi5 * (d.discharge - s.dischargeCap) -
    μ.pi6 * d.soc + μ.pi7 * (d.soc - s.socCap)

lemma storageLagrangian_def (s : StorageUnit) (initSoc price : ℝ) (d : StorageSchedule)
    (μ : StorageDual) :
    storageLagrangian s initSoc price d μ =
      storageNegProfit s price d +
        μ.pi1 * (d.soc - initSoc + d.discharge / s.efficiency - d.charge * s.efficiency) -
        μ.pi2 * d.charge + μ.pi3 * (d.charge - s.chargeCap) -
        μ.pi4 * d.discharge + μ.pi5 * (d.discharge - s.dischargeCap) -
        μ.pi6 * d.soc + μ.pi7 * (d.soc - s.socCap) := by rfl

/-- Dual profit expression $\pi^{St,1}_k v_0 + \pi^{St,3}_k \overline{P}^{ch}_k +
\pi^{St,5}_k \overline{P}^{dis}_k + \pi^{St,7}_k \overline{V}_k$ appearing in the storage
strong duality identity. -/
def storageDualProfit (s : StorageUnit) (initSoc : ℝ) (μ : StorageDual) : ℝ :=
  μ.pi1 * initSoc + μ.pi3 * s.chargeCap + μ.pi5 * s.dischargeCap + μ.pi7 * s.socCap

lemma storageDualProfit_def (s : StorageUnit) (initSoc : ℝ) (μ : StorageDual) :
    storageDualProfit s initSoc μ =
      μ.pi1 * initSoc + μ.pi3 * s.chargeCap + μ.pi5 * s.dischargeCap + μ.pi7 * s.socCap := by rfl

/-- Dual feasibility for the single-period storage LP: nonnegativity of the inequality multipliers
`pi2`–`pi7` together with the three Lagrangian stationarity equations. -/
@[expose] def IsStorageDualFeasible (s : StorageUnit) (price : ℝ) (μ : StorageDual) : Prop :=
  0 ≤ μ.pi2 ∧ 0 ≤ μ.pi3 ∧ 0 ≤ μ.pi4 ∧ 0 ≤ μ.pi5 ∧ 0 ≤ μ.pi6 ∧ 0 ≤ μ.pi7 ∧
    μ.pi4 = μ.pi1 / s.efficiency + μ.pi5 - (price - s.degCost) ∧
    μ.pi2 = -s.efficiency * μ.pi1 + μ.pi3 + price + s.degCost ∧
    μ.pi6 = μ.pi1 + μ.pi7

lemma isStorageDualFeasible_def (s : StorageUnit) (price : ℝ) (μ : StorageDual) :
    IsStorageDualFeasible s price μ =
      (0 ≤ μ.pi2 ∧ 0 ≤ μ.pi3 ∧ 0 ≤ μ.pi4 ∧ 0 ≤ μ.pi5 ∧ 0 ≤ μ.pi6 ∧ 0 ≤ μ.pi7 ∧
        μ.pi4 = μ.pi1 / s.efficiency + μ.pi5 - (price - s.degCost) ∧
        μ.pi2 = -s.efficiency * μ.pi1 + μ.pi3 + price + s.degCost ∧
        μ.pi6 = μ.pi1 + μ.pi7) := by rfl

@[grind =] lemma isStorageDualFeasible_iff {s : StorageUnit} {price : ℝ}
    {μ : StorageDual} :
    IsStorageDualFeasible s price μ ↔
      0 ≤ μ.pi2 ∧ 0 ≤ μ.pi3 ∧ 0 ≤ μ.pi4 ∧ 0 ≤ μ.pi5 ∧ 0 ≤ μ.pi6 ∧ 0 ≤ μ.pi7 ∧
        μ.pi4 = μ.pi1 / s.efficiency + μ.pi5 - (price - s.degCost) ∧
        μ.pi2 = -s.efficiency * μ.pi1 + μ.pi3 + price + s.degCost ∧
        μ.pi6 = μ.pi1 + μ.pi7 := by exact .rfl

/-- Dual optimality for the single-period storage LP: `μ` is dual feasible and minimizes
`storageDualProfit s initSoc` (equivalently maximizes `-storageDualProfit s initSoc`). -/
@[expose] def IsStorageDualOptimal (s : StorageUnit) (initSoc price : ℝ) (μ : StorageDual) : Prop :=
  IsStorageDualFeasible s price μ ∧
    ∀ μ', IsStorageDualFeasible s price μ' →
      storageDualProfit s initSoc μ ≤ storageDualProfit s initSoc μ'

lemma isStorageDualOptimal_def (s : StorageUnit) (initSoc price : ℝ) (μ : StorageDual) :
    IsStorageDualOptimal s initSoc price μ =
      (IsStorageDualFeasible s price μ ∧
        ∀ μ', IsStorageDualFeasible s price μ' →
          storageDualProfit s initSoc μ ≤ storageDualProfit s initSoc μ') := by rfl

@[grind =] lemma isStorageDualOptimal_iff {s : StorageUnit} {initSoc price : ℝ}
    {μ : StorageDual} :
    IsStorageDualOptimal s initSoc price μ ↔
      IsStorageDualFeasible s price μ ∧
        ∀ μ', IsStorageDualFeasible s price μ' →
          storageDualProfit s initSoc μ ≤ storageDualProfit s initSoc μ' := by exact .rfl

/-- SOC gap $\Delta v_{k,0} = v^{DA,\dagger}_{k,0} - v^{RT,\dagger}_{k,0}$. -/
def socGap (vDA vRT : ℝ) : ℝ := vDA - vRT

lemma socGap_def (vDA vRT : ℝ) : socGap vDA vRT = vDA - vRT := by rfl

/-- Incremental real-time storage profit from deviating between DA schedule `dDA` and RT
schedule `dRT` at RT clearing price `priceRT`. -/
def storageIncrementalRTProfit (s : StorageUnit) (priceRT : ℝ)
    (dDA dRT : StorageSchedule) : ℝ :=
  ((dRT.discharge - dDA.discharge) - (dRT.charge - dDA.charge)) * priceRT -
    ((dRT.discharge - dDA.discharge) + (dRT.charge - dDA.charge)) * s.degCost

lemma storageIncrementalRTProfit_def (s : StorageUnit) (priceRT : ℝ)
    (dDA dRT : StorageSchedule) :
    storageIncrementalRTProfit s priceRT dDA dRT =
      ((dRT.discharge - dDA.discharge) - (dRT.charge - dDA.charge)) * priceRT -
        ((dRT.discharge - dDA.discharge) + (dRT.charge - dDA.charge)) * s.degCost := by rfl

/-- Standard two-settlement storage profit $TP^{St}_k = \Pi^{DA}_k + \Pi^{RT,incr}_k$. -/
def storageTwoSettlementProfit (s : StorageUnit) (priceDA priceRT : ℝ)
    (dDA dRT : StorageSchedule) : ℝ :=
  storageProfit s priceDA dDA + storageIncrementalRTProfit s priceRT dDA dRT

lemma storageTwoSettlementProfit_def (s : StorageUnit) (priceDA priceRT : ℝ)
    (dDA dRT : StorageSchedule) :
    storageTwoSettlementProfit s priceDA priceRT dDA dRT =
      storageProfit s priceDA dDA + storageIncrementalRTProfit s priceRT dDA dRT := by rfl

/-- Proposed max-rule total settlement profit $\max(\Pi^{DA}_k + \Pi^{RT,incr}_k,
\Pi^{RT\text{-only}}_k)$. -/
def maxRuleProfit (daProfit rtIncrProfit rtOnlyProfit : ℝ) : ℝ :=
  max (daProfit + rtIncrProfit) rtOnlyProfit

lemma maxRuleProfit_def (daProfit rtIncrProfit rtOnlyProfit : ℝ) :
    maxRuleProfit daProfit rtIncrProfit rtOnlyProfit =
      max (daProfit + rtIncrProfit) rtOnlyProfit := by rfl

/-! ### Multi-period storage dispatch and two-settlement accounting -/

/-- A multi-period storage schedule over `T` dispatch intervals, recording charging `charge`,
discharging `discharge`, and `T + 1` state-of-charge levels `soc` (with `soc 0` the initial SOC). -/
@[ext]
structure MultiPeriodStorageSchedule (T : ℕ) where
  /-- Charging output $p^{ch}_{k,t}$ in each period $t \in \mathrm{Fin}\ T$. -/
  charge : Fin T → ℝ
  /-- Discharging output $p^{dis}_{k,t}$ in each period $t \in \mathrm{Fin}\ T$. -/
  discharge : Fin T → ℝ
  /-- State of charge $v_{k,t}$ at step boundaries $t \in \mathrm{Fin}\ (T + 1)$. -/
  soc : Fin (T + 1) → ℝ

/-- Feasibility of a multi-period storage schedule over `T` intervals starting from `initSoc`. -/
@[expose] def IsMultiPeriodStorageFeasible (s : StorageUnit) (T : ℕ) (initSoc : ℝ)
    (sched : MultiPeriodStorageSchedule T) : Prop :=
  sched.soc 0 = initSoc ∧
    (∀ t : Fin T,
      sched.soc t.succ =
        sched.soc t.castSucc - sched.discharge t / s.efficiency + sched.charge t * s.efficiency) ∧
    (∀ t : Fin T, 0 ≤ sched.charge t ∧ sched.charge t ≤ s.chargeCap) ∧
    (∀ t : Fin T, 0 ≤ sched.discharge t ∧ sched.discharge t ≤ s.dischargeCap) ∧
    (∀ i : Fin (T + 1), 0 ≤ sched.soc i ∧ sched.soc i ≤ s.socCap)

lemma isMultiPeriodStorageFeasible_def (s : StorageUnit) (T : ℕ) (initSoc : ℝ)
    (sched : MultiPeriodStorageSchedule T) :
    IsMultiPeriodStorageFeasible s T initSoc sched =
      (sched.soc 0 = initSoc ∧
        (∀ t : Fin T,
          sched.soc t.succ =
            sched.soc t.castSucc - sched.discharge t / s.efficiency +
              sched.charge t * s.efficiency) ∧
        (∀ t : Fin T, 0 ≤ sched.charge t ∧ sched.charge t ≤ s.chargeCap) ∧
        (∀ t : Fin T, 0 ≤ sched.discharge t ∧ sched.discharge t ≤ s.dischargeCap) ∧
        (∀ i : Fin (T + 1), 0 ≤ sched.soc i ∧ sched.soc i ≤ s.socCap)) := by rfl

@[grind =] lemma isMultiPeriodStorageFeasible_iff {s : StorageUnit} {T : ℕ}
    {initSoc : ℝ} {sched : MultiPeriodStorageSchedule T} :
    IsMultiPeriodStorageFeasible s T initSoc sched ↔
      sched.soc 0 = initSoc ∧
        (∀ t : Fin T,
          sched.soc t.succ =
            sched.soc t.castSucc - sched.discharge t / s.efficiency +
              sched.charge t * s.efficiency) ∧
        (∀ t : Fin T, 0 ≤ sched.charge t ∧ sched.charge t ≤ s.chargeCap) ∧
        (∀ t : Fin T, 0 ≤ sched.discharge t ∧ sched.discharge t ≤ s.dischargeCap) ∧
        (∀ i : Fin (T + 1), 0 ≤ sched.soc i ∧ sched.soc i ≤ s.socCap) := by exact .rfl

/-- Total single-settlement profit across `T` intervals for a multi-period storage schedule. -/
def multiPeriodProfit (s : StorageUnit) {T : ℕ} (prices : Fin T → ℝ)
    (sched : MultiPeriodStorageSchedule T) : ℝ :=
  ∑ t : Fin T,
    ((sched.discharge t - sched.charge t) * prices t -
      (sched.discharge t + sched.charge t) * s.degCost)

lemma multiPeriodProfit_def (s : StorageUnit) {T : ℕ} (prices : Fin T → ℝ)
    (sched : MultiPeriodStorageSchedule T) :
    multiPeriodProfit s prices sched =
      ∑ t : Fin T,
        ((sched.discharge t - sched.charge t) * prices t -
          (sched.discharge t + sched.charge t) * s.degCost) := by rfl

/-- Multi-period optimality: `sched` is feasible and maximizes `multiPeriodProfit` among feasible
schedules. -/
@[expose] def IsMultiPeriodStorageOptimal (s : StorageUnit) (T : ℕ) (initSoc : ℝ)
    (prices : Fin T → ℝ) (sched : MultiPeriodStorageSchedule T) : Prop :=
  IsMultiPeriodStorageFeasible s T initSoc sched ∧
    ∀ sched', IsMultiPeriodStorageFeasible s T initSoc sched' →
      multiPeriodProfit s prices sched' ≤ multiPeriodProfit s prices sched

lemma isMultiPeriodStorageOptimal_def (s : StorageUnit) (T : ℕ) (initSoc : ℝ)
    (prices : Fin T → ℝ) (sched : MultiPeriodStorageSchedule T) :
    IsMultiPeriodStorageOptimal s T initSoc prices sched =
      (IsMultiPeriodStorageFeasible s T initSoc sched ∧
        ∀ sched', IsMultiPeriodStorageFeasible s T initSoc sched' →
          multiPeriodProfit s prices sched' ≤ multiPeriodProfit s prices sched) := by rfl

@[grind =] lemma isMultiPeriodStorageOptimal_iff {s : StorageUnit} {T : ℕ} {initSoc : ℝ}
    {prices : Fin T → ℝ} {sched : MultiPeriodStorageSchedule T} :
    IsMultiPeriodStorageOptimal s T initSoc prices sched ↔
      IsMultiPeriodStorageFeasible s T initSoc sched ∧
        ∀ sched', IsMultiPeriodStorageFeasible s T initSoc sched' →
          multiPeriodProfit s prices sched' ≤ multiPeriodProfit s prices sched := by exact .rfl

/-- Multi-period incremental real-time profit from schedule deviations `schedRT - schedDA`. -/
def multiPeriodIncrementalRTProfit (s : StorageUnit) {T : ℕ} (pricesRT : Fin T → ℝ)
    (schedDA schedRT : MultiPeriodStorageSchedule T) : ℝ :=
  ∑ t : Fin T,
    (((schedRT.discharge t - schedDA.discharge t) -
        (schedRT.charge t - schedDA.charge t)) * pricesRT t -
      ((schedRT.discharge t - schedDA.discharge t) +
        (schedRT.charge t - schedDA.charge t)) * s.degCost)

lemma multiPeriodIncrementalRTProfit_def (s : StorageUnit) {T : ℕ} (pricesRT : Fin T → ℝ)
    (schedDA schedRT : MultiPeriodStorageSchedule T) :
    multiPeriodIncrementalRTProfit s pricesRT schedDA schedRT =
      ∑ t : Fin T,
        (((schedRT.discharge t - schedDA.discharge t) -
            (schedRT.charge t - schedDA.charge t)) * pricesRT t -
          ((schedRT.discharge t - schedDA.discharge t) +
            (schedRT.charge t - schedDA.charge t)) * s.degCost) := by rfl

/-- Multi-period standard two-settlement storage profit $\Pi^{DA}_k + \Pi^{RT,incr}_k$. -/
def multiPeriodTwoSettlementProfit (s : StorageUnit) {T : ℕ}
    (pricesDA pricesRT : Fin T → ℝ) (schedDA schedRT : MultiPeriodStorageSchedule T) : ℝ :=
  multiPeriodProfit s pricesDA schedDA + multiPeriodIncrementalRTProfit s pricesRT schedDA schedRT

lemma multiPeriodTwoSettlementProfit_def (s : StorageUnit) {T : ℕ}
    (pricesDA pricesRT : Fin T → ℝ) (schedDA schedRT : MultiPeriodStorageSchedule T) :
    multiPeriodTwoSettlementProfit s pricesDA pricesRT schedDA schedRT =
      multiPeriodProfit s pricesDA schedDA +
        multiPeriodIncrementalRTProfit s pricesRT schedDA schedRT := by rfl

/-- Multi-period max-rule settlement profit $\max(\Pi^{DA}_k + \Pi^{RT,incr}_k,
\Pi^{RT\text{-only}}_k)$. -/
def multiPeriodMaxRuleProfit (s : StorageUnit) {T : ℕ}
    (pricesDA pricesRT : Fin T → ℝ) (schedDA schedRT : MultiPeriodStorageSchedule T) : ℝ :=
  maxRuleProfit (multiPeriodProfit s pricesDA schedDA)
    (multiPeriodIncrementalRTProfit s pricesRT schedDA schedRT)
    (multiPeriodProfit s pricesRT schedRT)

lemma multiPeriodMaxRuleProfit_def (s : StorageUnit) {T : ℕ}
    (pricesDA pricesRT : Fin T → ℝ) (schedDA schedRT : MultiPeriodStorageSchedule T) :
    multiPeriodMaxRuleProfit s pricesDA pricesRT schedDA schedRT =
      maxRuleProfit (multiPeriodProfit s pricesDA schedDA)
        (multiPeriodIncrementalRTProfit s pricesRT schedDA schedRT)
        (multiPeriodProfit s pricesRT schedRT) := by rfl

end Papers.arxiv_2610_39313

end
