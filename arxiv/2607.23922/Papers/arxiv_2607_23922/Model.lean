module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunbin Cho, Junki Cho, Hakjin Lee, Jaehoon
   Sim, Junghoon Seo, "Scalable No-Stockout Charging Scheduling for Battery Swapping Under
   Time-of-Use Prices", arXiv:2607.23922 (v2), https://arxiv.org/abs/2607.23922. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# System Model, Accounting Quantities, and MILP Formulations F and R

This module formalizes the finite-horizon battery-swapping charging scheduling model of
Cho, Cho, Lee, Sim, and Seo (`arXiv:2607.23922v2`, Sections 3 and 4.1--4.2).

## Main declarations

- `StationInstance`: finite-horizon battery-swapping station parameters, compatibility relations,
  arrival/return epochs, charging durations, and time-of-use prices.
- `sameEpochService`, `chargingOcc`, `chargingComp`, `cumReturns`, `cumStarts`,
  `preServiceCount`, `throughServiceCount`, `cumCompletions`, `netPresence`: derived slot- and
  epoch-indexed accounting quantities.
- `xHat`, `wHat`, `gHat`: reconstructed occupancy, waiting, and active-charging quantities from
  service assignments `y` and charging starts `sigma`.
- `IsFeasibleF`, `objF`: feasibility predicate and time-of-use charging objective of the full
  five-family mixed-integer linear program (Model F).
- `IsFeasibleR`, `objR`: feasibility predicate and objective of the reduced formulation (Model R).
- `dimF`, `dimR`, `dimR_le_dimF`: explicit binary dimension formulas comparing Models F and R.

## Source correspondence

- Sets and parameters (`sec:background`, `sec:variables`, Table `tab:notation`):
  `StationInstance`, `stateEpochs`, `opSlots`, `compatBatteries`, `compatChargers`,
  `feasiblePairs`, `returnJobs`, `feasibleStarts`.
- Derived accounting quantities (`eq:D-def-paper`--`eq:Iplus-def-paper`,
  `eq:cumulative-proof-paper`): `sameEpochService`, `chargingOcc`, `chargingComp`, `cumReturns`,
  `cumStarts`, `netPresence`, `preServiceCount`, `throughServiceCount`, `cumCompletions`.
- Full five-family MILP (`prob:compact-milp-paper`, `eq:compact-obj-paper`--
  `eq:compact-binary-paper`): `IsFeasibleF`, `objF`.
- Reduced MILP (`fig:reduced-milp-box`, `eq:reduced-obj-paper`, `sec:reduced`):
  `xHat`, `wHat`, `gHat`, `IsFeasibleR`, `objR`, `dimF`, `dimR`, `dimR_le_dimF`.
-/

public section

namespace Papers.arxiv_2607_23922

open Finset

/-- A finite-horizon battery-swapping charging scheduling instance with heterogeneous demand
pools, charger compatibility classes, positive return delays and charging durations, and
nonnegative time-of-use electricity prices (`arXiv:2607.23922v2`, Section 3.2). -/
structure StationInstance (B C K Pool Class : Type*)
    [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq Pool] [DecidableEq Class] where
  /-- Planning horizon length `Tmax >= 1`. -/
  Tmax : ℕ
  /-- Positivity of the planning horizon `Tmax > 0`. -/
  hTmax : 0 < Tmax
  /-- Finite set of physical batteries. -/
  batteries : Finset B
  /-- Finite set of chargers. -/
  chargers : Finset C
  /-- Finite set of customer swap events. -/
  events : Finset K
  /-- Arrival epoch `a_k in {0, ..., Tmax - 1}` of swap event `k`. -/
  arrival : K → ℕ
  /-- Every modeled event arrives within the operation slots `{0, ..., Tmax - 1}`. -/
  hArrival : ∀ k ∈ events, arrival k < Tmax
  /-- Trip return delay `l_k >= 1` of swap event `k`. -/
  delay : K → ℕ
  /-- Every swap event has positive return delay `l_k > 0`. -/
  hDelay : ∀ k ∈ events, 0 < delay k
  /-- Time-of-use electricity price `lambda_t >= 0` in slot `t`. -/
  price : ℕ → ℝ
  /-- Nonnegativity of slot electricity prices. -/
  hPrice : ∀ t < Tmax, 0 ≤ price t
  /-- Energy `e_c > 0` drawn by charger `c` in one occupied slot. -/
  energy : C → ℝ
  /-- Positivity of charger slot energy consumption. -/
  hEnergy : ∀ c ∈ chargers, 0 < energy c
  /-- Horizon-initial ready indicator `A_b^0 in {0, 1}` of battery `b`. -/
  initReady : B → ℕ
  /-- Every battery initial indicator is binary (`0` or `1`). -/
  hInitReady : ∀ b ∈ batteries, initReady b ≤ 1
  /-- Demand pool `pool_b` of battery `b`. -/
  batteryPool : B → Pool
  /-- Required demand pool `pool_k` of event `k`. -/
  eventPool : K → Pool
  /-- Compatibility class `class_b` of battery `b`. -/
  batteryClass : B → Class
  /-- Compatibility class `class_c` of charger `c`. -/
  chargerClass : C → Class
  /-- Reserved charging duration `tau_{kbc} >= 1` when event `k` uses battery `b` on charger `c`. -/
  duration : K → B → C → ℕ
  /-- Positivity of every charging duration `tau_{kbc} > 0`. -/
  hDuration : ∀ k ∈ events, ∀ b ∈ batteries, ∀ c ∈ chargers, 0 < duration k b c
  /-- Standing admissibility assumption: every event returning within the horizon admits at
  least one compatible battery-charger pair with a nonempty feasible start set. -/
  hAdmissibleReturn : ∀ k ∈ events, arrival k + delay k ≤ Tmax →
    ∃ b ∈ batteries.filter (fun b ↦ batteryPool b = eventPool k),
      ∃ c ∈ chargers.filter (fun c ↦ chargerClass c = batteryClass b),
        ((Finset.Ico 0 Tmax).filter
          (fun s ↦ arrival k + delay k ≤ s ∧ s + duration k b c ≤ Tmax)).Nonempty

section Definitions

variable {B C K Pool Class : Type*}
  [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq Pool] [DecidableEq Class]

namespace StationInstance

/-- Return epoch `r_k = a_k + l_k` of swap event `k`. -/
@[expose] def returnEpoch (inst : StationInstance B C K Pool Class) (k : K) : ℕ :=
  inst.arrival k + inst.delay k

lemma returnEpoch_def (inst : StationInstance B C K Pool Class) (k : K) :
    inst.returnEpoch k = inst.arrival k + inst.delay k := rfl

lemma arrival_lt_returnEpoch (inst : StationInstance B C K Pool Class) {k : K}
    (hk : k ∈ inst.events) : inst.arrival k < inst.returnEpoch k :=
  Nat.lt_add_of_pos_right (inst.hDelay k hk)

/-- State epochs `T^E = {0, 1, ..., Tmax}`. -/
@[expose] def stateEpochs (inst : StationInstance B C K Pool Class) : Finset ℕ :=
  Finset.Icc 0 inst.Tmax

lemma stateEpochs_def (inst : StationInstance B C K Pool Class) :
    inst.stateEpochs = Finset.Icc 0 inst.Tmax := rfl

@[simp]
lemma mem_stateEpochs (inst : StationInstance B C K Pool Class) {t : ℕ} :
    t ∈ inst.stateEpochs ↔ t ≤ inst.Tmax := by
  simp [stateEpochs]

/-- Operation slots `T^S = {0, 1, ..., Tmax - 1}`. -/
@[expose] def opSlots (inst : StationInstance B C K Pool Class) : Finset ℕ :=
  Finset.Ico 0 inst.Tmax

lemma opSlots_def (inst : StationInstance B C K Pool Class) :
    inst.opSlots = Finset.Ico 0 inst.Tmax := rfl

@[simp]
lemma mem_opSlots (inst : StationInstance B C K Pool Class) {t : ℕ} :
    t ∈ inst.opSlots ↔ t < inst.Tmax := by
  simp [opSlots]

lemma opSlots_subset_stateEpochs (inst : StationInstance B C K Pool Class) :
    inst.opSlots ⊆ inst.stateEpochs := by
  intro t ht
  rw [mem_opSlots] at ht
  rw [mem_stateEpochs]
  exact Nat.le_of_lt ht

lemma succ_mem_stateEpochs (inst : StationInstance B C K Pool Class) {t : ℕ}
    (ht : t ∈ inst.opSlots) : t + 1 ∈ inst.stateEpochs := by
  rw [mem_opSlots] at ht
  rw [mem_stateEpochs]
  exact ht

/-- Demand pool `B_k = {b in B : pool_b = pool_k}` of batteries compatible with event `k`. -/
@[expose] def compatBatteries (inst : StationInstance B C K Pool Class) (k : K) : Finset B :=
  inst.batteries.filter (fun b ↦ inst.batteryPool b = inst.eventPool k)

lemma compatBatteries_def (inst : StationInstance B C K Pool Class) (k : K) :
    inst.compatBatteries k =
      inst.batteries.filter (fun b ↦ inst.batteryPool b = inst.eventPool k) := rfl

@[simp]
lemma mem_compatBatteries (inst : StationInstance B C K Pool Class) {k : K} {b : B} :
    b ∈ inst.compatBatteries k ↔ b ∈ inst.batteries ∧ inst.batteryPool b = inst.eventPool k := by
  simp [compatBatteries]

/-- Compatibility class `C_b = {c in C : class_c = class_b}` of chargers compatible with `b`. -/
@[expose] def compatChargers (inst : StationInstance B C K Pool Class) (b : B) : Finset C :=
  inst.chargers.filter (fun c ↦ inst.chargerClass c = inst.batteryClass b)

lemma compatChargers_def (inst : StationInstance B C K Pool Class) (b : B) :
    inst.compatChargers b =
      inst.chargers.filter (fun c ↦ inst.chargerClass c = inst.batteryClass b) := rfl

@[simp]
lemma mem_compatChargers (inst : StationInstance B C K Pool Class) {b : B} {c : C} :
    c ∈ inst.compatChargers b ↔ c ∈ inst.chargers ∧ inst.chargerClass c = inst.batteryClass b := by
  simp [compatChargers]

/-- Feasible event-battery assignment pairs `Y = {(k, b) : k in K, b in B_k}`. -/
@[expose] def feasiblePairs (inst : StationInstance B C K Pool Class) : Finset (K × B) :=
  (inst.events ×ˢ inst.batteries).filter (fun kb ↦ kb.2 ∈ inst.compatBatteries kb.1)

lemma feasiblePairs_def (inst : StationInstance B C K Pool Class) :
    inst.feasiblePairs =
      (inst.events ×ˢ inst.batteries).filter (fun kb ↦ kb.2 ∈ inst.compatBatteries kb.1) := rfl

@[simp]
lemma mem_feasiblePairs (inst : StationInstance B C K Pool Class) {kb : K × B} :
    kb ∈ inst.feasiblePairs ↔ kb.1 ∈ inst.events ∧ kb.2 ∈ inst.compatBatteries kb.1 := by
  simp only [feasiblePairs, mem_filter, mem_product, mem_compatBatteries]
  tauto

/-- In-horizon return jobs `J = {(k, b) in Y : r_k <= Tmax}`. -/
@[expose] def returnJobs (inst : StationInstance B C K Pool Class) : Finset (K × B) :=
  inst.feasiblePairs.filter (fun kb ↦ inst.returnEpoch kb.1 ≤ inst.Tmax)

lemma returnJobs_def (inst : StationInstance B C K Pool Class) :
    inst.returnJobs =
      inst.feasiblePairs.filter (fun kb ↦ inst.returnEpoch kb.1 ≤ inst.Tmax) := rfl

@[simp]
lemma mem_returnJobs (inst : StationInstance B C K Pool Class) {kb : K × B} :
    kb ∈ inst.returnJobs ↔ kb ∈ inst.feasiblePairs ∧ inst.returnEpoch kb.1 ≤ inst.Tmax := by
  simp [returnJobs]

/-- Feasible charging-start slots `S_{kbc} = {s in T^S : r_k <= s, s + tau_{kbc} <= Tmax}`. -/
@[expose] def feasibleStarts (inst : StationInstance B C K Pool Class) (k : K) (b : B) (c : C) :
    Finset ℕ :=
  inst.opSlots.filter (fun s ↦ inst.returnEpoch k ≤ s ∧ s + inst.duration k b c ≤ inst.Tmax)

lemma feasibleStarts_def (inst : StationInstance B C K Pool Class) (k : K) (b : B) (c : C) :
    inst.feasibleStarts k b c =
      inst.opSlots.filter (fun s ↦ inst.returnEpoch k ≤ s ∧ s + inst.duration k b c ≤ inst.Tmax) :=
  rfl

@[simp]
lemma mem_feasibleStarts (inst : StationInstance B C K Pool Class) {k : K} {b : B} {c : C} {s : ℕ} :
    s ∈ inst.feasibleStarts k b c ↔
      s < inst.Tmax ∧ inst.returnEpoch k ≤ s ∧ s + inst.duration k b c ≤ inst.Tmax := by
  simp [feasibleStarts]

/-- Same-epoch service count `D_{bt}(y)` of battery `b` at epoch `t` (`eq:D-def-paper`). -/
def sameEpochService (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) : ℕ :=
  ∑ k ∈ inst.events.filter (fun k ↦ inst.arrival k = t ∧ b ∈ inst.compatBatteries k), y k b

lemma sameEpochService_def (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) :
    inst.sameEpochService b t y =
      ∑ k ∈ inst.events.filter (fun k ↦ inst.arrival k = t ∧ b ∈ inst.compatBatteries k),
        y k b := by
  unfold sameEpochService; rfl

lemma sameEpochService_Tmax (inst : StationInstance B C K Pool Class) (b : B)
    (y : K → B → ℕ) : inst.sameEpochService b inst.Tmax y = 0 := by
  unfold sameEpochService
  have hempty : inst.events.filter (fun k ↦ inst.arrival k = inst.Tmax ∧
      b ∈ inst.compatBatteries k) = ∅ := by
    ext k
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro hk ha
    exact absurd ha (Nat.ne_of_lt (inst.hArrival k hk))
  rw [hempty, sum_empty]

/-- Charging-occupancy count `G_{bt}(x)` of battery `b` at epoch `t` (`eq:G-def-paper`). -/
def chargingOcc (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (x : K → B → C → ℕ → ℕ) : ℕ :=
  if t < inst.Tmax then
    ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
      ∑ c ∈ inst.compatChargers b, x kb.1 b c t
  else 0

lemma chargingOcc_def (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (x : K → B → C → ℕ → ℕ) :
    inst.chargingOcc b t x =
      if t < inst.Tmax then
        ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
          ∑ c ∈ inst.compatChargers b, x kb.1 b c t
      else 0 := by
  unfold chargingOcc; rfl

lemma chargingOcc_Tmax (inst : StationInstance B C K Pool Class) (b : B)
    (x : K → B → C → ℕ → ℕ) : inst.chargingOcc b inst.Tmax x = 0 := by
  simp [chargingOcc]

/-- Charging completions `Gamma_{bu}(sigma)` of battery `b` at epoch `u`
(`eq:Gamma-def-paper`). -/
def chargingComp (inst : StationInstance B C K Pool Class) (b : B) (u : ℕ)
    (sigma : K → B → C → ℕ → ℕ) : ℕ :=
  ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
    ∑ c ∈ inst.compatChargers b,
      ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter
        (fun s ↦ s + inst.duration kb.1 b c = u), sigma kb.1 b c s

lemma chargingComp_def (inst : StationInstance B C K Pool Class) (b : B) (u : ℕ)
    (sigma : K → B → C → ℕ → ℕ) :
    inst.chargingComp b u sigma =
      ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
        ∑ c ∈ inst.compatChargers b,
          ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter
            (fun s ↦ s + inst.duration kb.1 b c = u), sigma kb.1 b c s := by
  unfold chargingComp; rfl

/-- Cumulative in-horizon returns `rho_{bt}(y)` of battery `b` up to epoch `t`
(`eq:R-def-paper`). -/
def cumReturns (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) : ℕ :=
  ∑ kb ∈ inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.returnEpoch kb.1 ≤ t), y kb.1 b

lemma cumReturns_def (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) :
    inst.cumReturns b t y =
      ∑ kb ∈ inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.returnEpoch kb.1 ≤ t),
        y kb.1 b := by
  unfold cumReturns; rfl

/-- Cumulative charging starts `varsigma_{bt}(sigma)` of battery `b` up to `t`
(`eq:S-def-paper`). -/
def cumStarts (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (sigma : K → B → C → ℕ → ℕ) : ℕ :=
  ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
    ∑ c ∈ inst.compatChargers b,
      ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter (fun s ↦ s ≤ t), sigma kb.1 b c s

lemma cumStarts_def (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (sigma : K → B → C → ℕ → ℕ) :
    inst.cumStarts b t sigma =
      ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
        ∑ c ∈ inst.compatChargers b,
          ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter (fun s ↦ s ≤ t), sigma kb.1 b c s := by
  unfold cumStarts; rfl

/-- Pre-service issue count `n^-_{bt}(y)` strictly before epoch `t`
(`eq:cumulative-proof-paper`). -/
def preServiceCount (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) : ℕ :=
  ∑ kb ∈ inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 < t), y kb.1 b

lemma preServiceCount_def (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) :
    inst.preServiceCount b t y =
      ∑ kb ∈ inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 < t),
        y kb.1 b := by
  unfold preServiceCount; rfl

/-- Through-service issue count `n_{bt}(y)` up to and including epoch `t`
(`eq:cumulative-proof-paper`). -/
def throughServiceCount (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) : ℕ :=
  ∑ kb ∈ inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 ≤ t), y kb.1 b

lemma throughServiceCount_def (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) :
    inst.throughServiceCount b t y =
      ∑ kb ∈ inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 ≤ t),
        y kb.1 b := by
  unfold throughServiceCount; rfl

/-- Cumulative charging completions `H_{bt}(sigma) = sum_{u=1}^t Gamma_{bu}(sigma)`
(`eq:cumulative-proof-paper`). -/
def cumCompletions (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (sigma : K → B → C → ℕ → ℕ) : ℕ :=
  ∑ u ∈ Finset.Icc 1 t, inst.chargingComp b u sigma

lemma cumCompletions_def (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (sigma : K → B → C → ℕ → ℕ) :
    inst.cumCompletions b t sigma = ∑ u ∈ Finset.Icc 1 t, inst.chargingComp b u sigma := by
  unfold cumCompletions; rfl

/-- Net post-service station presence `I^+_{bt}(y) = A_b^0 + rho_{bt}(y) - n_{bt}(y)`
(`eq:Iplus-def-paper`). -/
def netPresence (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) : ℤ :=
  (inst.initReady b : ℤ) + (inst.cumReturns b t y : ℤ) - (inst.throughServiceCount b t y : ℤ)

lemma netPresence_def (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) :
    inst.netPresence b t y =
      (inst.initReady b : ℤ) + (inst.cumReturns b t y : ℤ) -
        (inst.throughServiceCount b t y : ℤ) := by
  unfold netPresence; rfl

/-- Reconstructed charger occupancy `xHat_{kbct}(sigma)` (`eq:compact-duration-paper`). -/
def xHat (inst : StationInstance B C K Pool Class) (sigma : K → B → C → ℕ → ℕ)
    (k : K) (b : B) (c : C) (t : ℕ) : ℕ :=
  ∑ s ∈ (inst.feasibleStarts k b c).filter
    (fun s ↦ s ≤ t ∧ t < s + inst.duration k b c), sigma k b c s

lemma xHat_def (inst : StationInstance B C K Pool Class) (sigma : K → B → C → ℕ → ℕ)
    (k : K) (b : B) (c : C) (t : ℕ) :
    inst.xHat sigma k b c t =
      ∑ s ∈ (inst.feasibleStarts k b c).filter
        (fun s ↦ s ≤ t ∧ t < s + inst.duration k b c), sigma k b c s := by
  unfold xHat; rfl

/-- Reconstructed waiting indicator `wHat_{bt}(y, sigma) = rho_{bt}(y) - varsigma_{bt}(sigma)`
(`eq:compact-W-paper`). -/
def wHat (inst : StationInstance B C K Pool Class) (y : K → B → ℕ)
    (sigma : K → B → C → ℕ → ℕ) (b : B) (t : ℕ) : ℕ :=
  inst.cumReturns b t y - inst.cumStarts b t sigma

lemma wHat_def (inst : StationInstance B C K Pool Class) (y : K → B → ℕ)
    (sigma : K → B → C → ℕ → ℕ) (b : B) (t : ℕ) :
    inst.wHat y sigma b t = inst.cumReturns b t y - inst.cumStarts b t sigma := by
  unfold wHat; rfl

/-- Reconstructed charging-occupancy count `gHat_{bt}(sigma) = G_{bt}(xHat(sigma))`. -/
def gHat (inst : StationInstance B C K Pool Class) (sigma : K → B → C → ℕ → ℕ)
    (b : B) (t : ℕ) : ℕ :=
  inst.chargingOcc b t (inst.xHat sigma)

lemma gHat_def (inst : StationInstance B C K Pool Class) (sigma : K → B → C → ℕ → ℕ)
    (b : B) (t : ℕ) :
    inst.gHat sigma b t = inst.chargingOcc b t (inst.xHat sigma) := by
  unfold gHat; rfl

/-- Time-of-use charging objective of the full Model F (`eq:compact-obj-paper`). -/
def objF (inst : StationInstance B C K Pool Class) (x : K → B → C → ℕ → ℕ) : ℝ :=
  ∑ t ∈ inst.opSlots, ∑ c ∈ inst.chargers,
    inst.price t * inst.energy c *
      ((∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
        x kb.1 kb.2 c t : ℕ) : ℝ)

lemma objF_def (inst : StationInstance B C K Pool Class) (x : K → B → C → ℕ → ℕ) :
    inst.objF x =
      ∑ t ∈ inst.opSlots, ∑ c ∈ inst.chargers,
        inst.price t * inst.energy c *
          ((∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
            x kb.1 kb.2 c t : ℕ) : ℝ) := by
  unfold objF; rfl

/-- Time-of-use charging objective of the reduced Model R (`eq:reduced-obj-paper`). -/
def objR (inst : StationInstance B C K Pool Class) (sigma : K → B → C → ℕ → ℕ) : ℝ :=
  ∑ kb ∈ inst.returnJobs, ∑ c ∈ inst.compatChargers kb.2, ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c,
    inst.energy c * (∑ t ∈ Finset.Ico s (s + inst.duration kb.1 kb.2 c), inst.price t) *
      (sigma kb.1 kb.2 c s : ℝ)

lemma objR_def (inst : StationInstance B C K Pool Class) (sigma : K → B → C → ℕ → ℕ) :
    inst.objR sigma =
      ∑ kb ∈ inst.returnJobs, ∑ c ∈ inst.compatChargers kb.2,
        ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c,
          inst.energy c * (∑ t ∈ Finset.Ico s (s + inst.duration kb.1 kb.2 c), inst.price t) *
            (sigma kb.1 kb.2 c s : ℝ) := by
  unfold objR; rfl

/-- Feasibility predicate for the full five-family MILP Model F (`prob:compact-milp-paper`). -/
structure IsFeasibleF (inst : StationInstance B C K Pool Class)
    (y : K → B → ℕ) (A : B → ℕ → ℝ) (W : B → ℕ → ℕ)
    (sigma : K → B → C → ℕ → ℕ) (x : K → B → C → ℕ → ℕ) : Prop where
  /-- Exact compatible battery assignment for every event (`eq:compact-assign-paper`). -/
  assign : ∀ k ∈ inst.events, ∑ b ∈ inst.compatBatteries k, y k b = 1
  /-- Pre-service ready stock requirement (`eq:compact-serve-paper`). -/
  serve : ∀ b ∈ inst.batteries, ∀ t ∈ inst.opSlots, (inst.sameEpochService b t y : ℝ) ≤ A b t
  /-- Initial availability (`eq:compact-init-paper`). -/
  init : ∀ b ∈ inst.batteries, A b 0 = (inst.initReady b : ℝ)
  /-- Availability state transition (`eq:compact-Adyn-paper`). -/
  availDyn : ∀ b ∈ inst.batteries, ∀ t ∈ inst.opSlots,
    A b (t + 1) = A b t - (inst.sameEpochService b t y : ℝ) +
      (inst.chargingComp b (t + 1) sigma : ℝ)
  /-- Endogenous recharge job start (`eq:compact-start-paper`). -/
  start : ∀ kb ∈ inst.returnJobs,
    ∑ c ∈ inst.compatChargers kb.2, ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c,
      sigma kb.1 kb.2 c s = y kb.1 kb.2
  /-- Waiting state balance (`eq:compact-W-paper`). -/
  waitEq : ∀ b ∈ inst.batteries, ∀ t ∈ inst.stateEpochs,
    (W b t : ℤ) = (inst.cumReturns b t y : ℤ) - (inst.cumStarts b t sigma : ℤ)
  /-- Start-to-occupancy expansion (`eq:compact-duration-paper`). -/
  durationEq : ∀ kb ∈ inst.returnJobs, ∀ c ∈ inst.compatChargers kb.2, ∀ t ∈ inst.opSlots,
    x kb.1 kb.2 c t = inst.xHat sigma kb.1 kb.2 c t
  /-- Slotwise charger capacity (`eq:compact-charger-paper`). -/
  chargerCap : ∀ c ∈ inst.chargers, ∀ t ∈ inst.opSlots,
    ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2), x kb.1 kb.2 c t ≤ 1
  /-- Station-side state partition (`eq:compact-partition-paper`). -/
  partition : ∀ b ∈ inst.batteries, ∀ t ∈ inst.stateEpochs,
    A b t - (inst.sameEpochService b t y : ℝ) + (W b t : ℝ) + (inst.chargingOcc b t x : ℝ) =
      (inst.netPresence b t y : ℝ)
  /-- Binary domain of service assignments `y`. -/
  yBinary : ∀ kb ∈ inst.feasiblePairs, y kb.1 kb.2 ≤ 1
  /-- Binary domain of availability `A`. -/
  availBinary : ∀ b ∈ inst.batteries, ∀ t ∈ inst.stateEpochs, A b t = 0 ∨ A b t = 1
  /-- Binary domain of waiting indicators `W`. -/
  waitBinary : ∀ b ∈ inst.batteries, ∀ t ∈ inst.stateEpochs, W b t ≤ 1
  /-- Binary domain of charging starts `sigma`. -/
  sigmaBinary : ∀ kb ∈ inst.returnJobs, ∀ c ∈ inst.compatChargers kb.2,
    ∀ s ∈ inst.feasibleStarts kb.1 kb.2 c, sigma kb.1 kb.2 c s ≤ 1
  /-- Binary domain of charger occupancies `x`. -/
  xBinary : ∀ kb ∈ inst.returnJobs, ∀ c ∈ inst.compatChargers kb.2, ∀ t ∈ inst.opSlots,
    x kb.1 kb.2 c t ≤ 1

/-- Feasibility predicate for the reduced MILP Model R (`fig:reduced-milp-box`). -/
structure IsFeasibleR (inst : StationInstance B C K Pool Class)
    (y : K → B → ℕ) (A : B → ℕ → ℝ) (sigma : K → B → C → ℕ → ℕ) : Prop where
  /-- Exact compatible battery assignment for every event (`eq:compact-assign-paper`). -/
  assign : ∀ k ∈ inst.events, ∑ b ∈ inst.compatBatteries k, y k b = 1
  /-- Pre-service ready stock requirement (`eq:compact-serve-paper`). -/
  serve : ∀ b ∈ inst.batteries, ∀ t ∈ inst.opSlots, (inst.sameEpochService b t y : ℝ) ≤ A b t
  /-- Initial availability (`eq:compact-init-paper`). -/
  init : ∀ b ∈ inst.batteries, A b 0 = (inst.initReady b : ℝ)
  /-- Availability state transition (`eq:compact-Adyn-paper`). -/
  availDyn : ∀ b ∈ inst.batteries, ∀ t ∈ inst.opSlots,
    A b (t + 1) = A b t - (inst.sameEpochService b t y : ℝ) +
      (inst.chargingComp b (t + 1) sigma : ℝ)
  /-- Endogenous recharge job start (`eq:compact-start-paper`). -/
  start : ∀ kb ∈ inst.returnJobs,
    ∑ c ∈ inst.compatChargers kb.2, ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c,
      sigma kb.1 kb.2 c s = y kb.1 kb.2
  /-- Slotwise charger capacity under reconstructed occupancy `xHat(sigma)`. -/
  chargerCap : ∀ c ∈ inst.chargers, ∀ t ∈ inst.opSlots,
    ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
      inst.xHat sigma kb.1 kb.2 c t ≤ 1
  /-- Binary domain of service assignments `y`. -/
  yBinary : ∀ kb ∈ inst.feasiblePairs, y kb.1 kb.2 ≤ 1
  /-- Binary domain of charging starts `sigma`. -/
  sigmaBinary : ∀ kb ∈ inst.returnJobs, ∀ c ∈ inst.compatChargers kb.2,
    ∀ s ∈ inst.feasibleStarts kb.1 kb.2 c, sigma kb.1 kb.2 c s ≤ 1
  /-- Continuous `[0, 1]` relaxation domain of availability `A`. -/
  availBounds : ∀ b ∈ inst.batteries, ∀ t ∈ inst.stateEpochs, 0 ≤ A b t ∧ A b t ≤ 1

/-- Number of explicit binary variables in the reduced Model R: `|y| + |sigma|`. -/
def dimR (inst : StationInstance B C K Pool Class) : ℕ :=
  inst.feasiblePairs.card +
    ∑ kb ∈ inst.returnJobs, ∑ c ∈ inst.compatChargers kb.2, (inst.feasibleStarts kb.1 kb.2 c).card

lemma dimR_def (inst : StationInstance B C K Pool Class) :
    inst.dimR = inst.feasiblePairs.card +
      ∑ kb ∈ inst.returnJobs, ∑ c ∈ inst.compatChargers kb.2,
        (inst.feasibleStarts kb.1 kb.2 c).card := by
  unfold dimR; rfl

/-- Number of explicit binary variables in the full Model F: `|y| + |sigma| + |x| + |W| + |A|`. -/
def dimF (inst : StationInstance B C K Pool Class) : ℕ :=
  inst.dimR +
    inst.opSlots.card * (∑ kb ∈ inst.returnJobs, (inst.compatChargers kb.2).card) +
    2 * (inst.batteries.card * inst.stateEpochs.card)

lemma dimF_def (inst : StationInstance B C K Pool Class) :
    inst.dimF = inst.dimR +
      inst.opSlots.card * (∑ kb ∈ inst.returnJobs, (inst.compatChargers kb.2).card) +
      2 * (inst.batteries.card * inst.stateEpochs.card) := by
  unfold dimF; rfl

lemma card_feasibleStarts_le_opSlots (inst : StationInstance B C K Pool Class)
    (k : K) (b : B) (c : C) :
    (inst.feasibleStarts k b c).card ≤ inst.opSlots.card :=
  Finset.card_filter_le _ _

lemma card_sigma_le_card_x (inst : StationInstance B C K Pool Class) :
    (∑ kb ∈ inst.returnJobs, ∑ c ∈ inst.compatChargers kb.2,
      (inst.feasibleStarts kb.1 kb.2 c).card) ≤
    inst.opSlots.card * (∑ kb ∈ inst.returnJobs, (inst.compatChargers kb.2).card) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun kb _ ↦ ?_
  rw [mul_comm, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun c _ ↦
    inst.card_feasibleStarts_le_opSlots kb.1 kb.2 c

lemma dimR_le_dimF (inst : StationInstance B C K Pool Class) :
    inst.dimR ≤ inst.dimF := by
  unfold dimF
  omega

end StationInstance

end Definitions

end Papers.arxiv_2607_23922
