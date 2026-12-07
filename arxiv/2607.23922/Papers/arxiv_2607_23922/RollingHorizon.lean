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

public import Papers.arxiv_2607_23922.Reduction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rolling-Horizon Carry-In Augmentation and Equivalence

This module formalizes the rolling-horizon source-job and ongoing-charge carry-in augmentation of
Cho, Cho, Lee, Sim, and Seo (`arXiv:2607.23922v2`, Section 5.6, `sec:controllers`), proving that
Models F and R retain identical feasible projections and optimal objective values on every
carry-in augmented look-ahead window.

## Main declarations

- `CarryInState`: carry-in state of a physical battery at a re-plan epoch (`ready`,
  `inTripOrWaiting`, or `ongoingCharge`).
- `RollingWindowModel`: rolling-horizon window model combining a base `StationInstance` with
  per-battery `CarryInState` specifications.
- `RollingWindowModel.IsFeasibleF`, `RollingWindowModel.IsFeasibleR`: feasibility predicates for
  carry-in augmented Models F and R.
- `RollingWindowModel.feasibleR_to_feasibleF`, `RollingWindowModel.feasibleF_to_feasibleR`,
  `RollingWindowModel.rolling_window_equivalence`: extension of Proposition 1 (`prop:equivalence`)
  to rolling-horizon re-plans (`sec:controllers`).

## Source correspondence

- Online controllers and carry-in source-job augmentation (`sec:controllers`):
  `CarryInState`, `RollingWindowModel`, `RollingWindowModel.IsFeasibleF`,
  `RollingWindowModel.IsFeasibleR`, `RollingWindowModel.feasibleR_to_feasibleF`,
  `RollingWindowModel.feasibleF_to_feasibleR`, `RollingWindowModel.rolling_window_equivalence`.
-/

public section

namespace Papers.arxiv_2607_23922

open Finset

section RollingHorizon

/-- Carry-in state of a physical battery at a rolling-horizon re-plan epoch
(`arXiv:2607.23922v2`, Section 5.6): ready at epoch `0`, in-trip/waiting with known release epoch
`r_src` and charger-dependent duration `tau_src`, or ongoing charge occupying `c_src` for
`t_rem` remaining slots. -/
inductive CarryInState (C : Type*) where
  | ready
  | inTripOrWaiting (releaseEpoch : ℕ) (duration : C → ℕ)
  | ongoingCharge (charger : C) (remainingSlots : ℕ)

namespace CarryInState

/-- Horizon-initial ready indicator `A_b^0 in {0, 1}` induced by a carry-in state
(`sec:controllers`): `1` when ready at the re-plan epoch, and `0` when in-trip, waiting, or
ongoing-charging. -/
def initReady {C : Type*} : CarryInState C → ℕ
  | .ready => 1
  | .inTripOrWaiting _ _ => 0
  | .ongoingCharge _ _ => 0

lemma initReady_le_one {C : Type*} (s : CarryInState C) : s.initReady ≤ 1 := by
  cases s <;> simp [initReady]

/-- Fixed slot occupancy `x^{ong}_{bct} in {0, 1}` of an ongoing carry-in charge. -/
def ongoingOcc {C : Type*} [DecidableEq C] (s : CarryInState C) (c : C) (t : ℕ) : ℕ :=
  match s with
  | .ongoingCharge cSrc rem => if c = cSrc ∧ t < rem then 1 else 0
  | _ => 0

/-- Fixed completion indicator `Gamma^{ong}_{bu} in {0, 1}` of an ongoing carry-in charge at epoch
`u >= 1`. -/
def ongoingComp {C : Type*} (s : CarryInState C) (u : ℕ) : ℕ :=
  match s with
  | .ongoingCharge _ rem => if 0 < rem ∧ u = rem then 1 else 0
  | _ => 0

/-- Cumulative completions `H^{ong}_{bt}` of an ongoing carry-in charge up to epoch `t`. -/
def cumOngoingComp {C : Type*} (s : CarryInState C) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.Icc 1 t, s.ongoingComp u

lemma cumOngoingComp_zero {C : Type*} (s : CarryInState C) : s.cumOngoingComp 0 = 0 := by
  simp [cumOngoingComp]

lemma cumOngoingComp_succ {C : Type*} (s : CarryInState C) (t : ℕ) :
    s.cumOngoingComp (t + 1) = s.cumOngoingComp t + s.ongoingComp (t + 1) := by
  unfold cumOngoingComp
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

lemma cumOngoingComp_le_one {C : Type*} (s : CarryInState C) (t : ℕ) : s.cumOngoingComp t ≤ 1 := by
  unfold cumOngoingComp ongoingComp
  cases s with
  | ready => simp
  | inTripOrWaiting _ _ => simp
  | ongoingCharge _ rem =>
    by_cases hrem : 0 < rem ∧ rem ≤ t
    · rw [Finset.sum_eq_single rem]
      · simp [hrem.1]
      · intro u _ hne
        simp [hne]
      · intro hnot
        simp only [Finset.mem_Icc] at hnot
        omega
    · refine le_trans (Nat.le_zero.mpr (Finset.sum_eq_zero fun u hu ↦ ?_)) (Nat.zero_le 1)
      simp only [Finset.mem_Icc] at hu
      simp only [ite_eq_right_iff]
      omega

/-- Cumulative exogenous return indicator `rho^{src}_{bt}` for an in-trip or waiting carry-in
battery. -/
def cumSourceReturns {C : Type*} (s : CarryInState C) (t : ℕ) : ℕ :=
  match s with
  | .inTripOrWaiting r _ => if r ≤ t then 1 else 0
  | _ => 0

lemma initReady_add_cumOngoingComp_add_cumSourceReturns_le_one {C : Type*}
    (s : CarryInState C) (t : ℕ) :
    s.initReady + s.cumOngoingComp t + s.cumSourceReturns t ≤ 1 := by
  have hcomp := s.cumOngoingComp_le_one t
  cases s with
  | ready =>
    have hc0 : (CarryInState.ready (C := C)).cumOngoingComp t = 0 := by
      simp [cumOngoingComp, ongoingComp]
    simp [initReady, hc0, cumSourceReturns]
  | inTripOrWaiting r dur =>
    have hc0 : (CarryInState.inTripOrWaiting (C := C) r dur).cumOngoingComp t = 0 := by
      simp [cumOngoingComp, ongoingComp]
    simp only [initReady, hc0, cumSourceReturns]
    split_ifs <;> omega
  | ongoingCharge cSrc rem =>
    simp only [initReady, cumSourceReturns]
    omega

section StationCarryIn

variable {B C K Pool Class : Type*}
  [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq Pool] [DecidableEq Class]

/-- Feasible start slots `S^{src}_{bc}` for an in-horizon exogenous source job (`r_src <= Tmax`). -/
def sourceStarts (inst : StationInstance B C K Pool Class) (s : CarryInState C) (c : C) :
    Finset ℕ :=
  match s with
  | .inTripOrWaiting r dur =>
    if r ≤ inst.Tmax then
      inst.opSlots.filter (fun slot ↦ r ≤ slot ∧ slot + dur c ≤ inst.Tmax)
    else ∅
  | _ => ∅

/-- Exogenous source-job charging completions `Gamma^{src}_{bu}(sigmaSrc)` at epoch `u`. -/
def sourceComp (inst : StationInstance B C K Pool Class) (b : B) (s : CarryInState C) (u : ℕ)
    (sigmaSrc : B → C → ℕ → ℕ) : ℕ :=
  match s with
  | .inTripOrWaiting _ dur =>
    ∑ c ∈ inst.compatChargers b,
      ∑ slot ∈ (s.sourceStarts inst c).filter (fun slot ↦ slot + dur c = u), sigmaSrc b c slot
  | _ => 0

/-- Cumulative exogenous source-job completions `H^{src}_{bt}(sigmaSrc)` up to epoch `t`. -/
def cumSourceComp (inst : StationInstance B C K Pool Class) (b : B) (s : CarryInState C) (t : ℕ)
    (sigmaSrc : B → C → ℕ → ℕ) : ℕ :=
  ∑ u ∈ Finset.Icc 1 t, s.sourceComp inst b u sigmaSrc

lemma cumSourceComp_zero (inst : StationInstance B C K Pool Class) (b : B) (s : CarryInState C)
    (sigmaSrc : B → C → ℕ → ℕ) : s.cumSourceComp inst b 0 sigmaSrc = 0 := by
  simp [cumSourceComp]

lemma cumSourceComp_succ (inst : StationInstance B C K Pool Class) (b : B) (s : CarryInState C)
    (t : ℕ) (sigmaSrc : B → C → ℕ → ℕ) :
    s.cumSourceComp inst b (t + 1) sigmaSrc =
      s.cumSourceComp inst b t sigmaSrc + s.sourceComp inst b (t + 1) sigmaSrc := by
  unfold cumSourceComp
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Cumulative exogenous source-job starts `varsigma^{src}_{bt}(sigmaSrc)` up to epoch `t`. -/
def cumSourceStarts (inst : StationInstance B C K Pool Class) (b : B) (s : CarryInState C)
    (t : ℕ) (sigmaSrc : B → C → ℕ → ℕ) : ℕ :=
  match s with
  | .inTripOrWaiting _ _ =>
    ∑ c ∈ inst.compatChargers b,
      ∑ slot ∈ (s.sourceStarts inst c).filter (fun slot ↦ slot ≤ t), sigmaSrc b c slot
  | _ => 0

/-- Reconstructed exogenous source-job charger occupancy `xHat^{src}_{bct}(sigmaSrc)`. -/
def xHatSource (inst : StationInstance B C K Pool Class) (s : CarryInState C)
    (sigmaSrc : B → C → ℕ → ℕ) (b : B) (c : C) (t : ℕ) : ℕ :=
  match s with
  | .inTripOrWaiting _ dur =>
    ∑ slot ∈ (s.sourceStarts inst c).filter (fun slot ↦ slot ≤ t ∧ t < slot + dur c),
      sigmaSrc b c slot
  | _ => 0

/-- Reconstructed exogenous source-job active charging count `gHat^{src}_{bt}(sigmaSrc)`. -/
def gHatSource (inst : StationInstance B C K Pool Class) (s : CarryInState C)
    (sigmaSrc : B → C → ℕ → ℕ) (b : B) (t : ℕ) : ℕ :=
  if t < inst.Tmax then ∑ c ∈ inst.compatChargers b, s.xHatSource inst sigmaSrc b c t else 0

end StationCarryIn

end CarryInState

section WindowModel

/-- A rolling-horizon window model combining a base station instance with per-battery carry-in
states (`sec:controllers`). -/
structure RollingWindowModel (B C K Pool Class : Type*)
    [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq Pool] [DecidableEq Class] where
  /-- Base finite-horizon station instance for the look-ahead window. -/
  base : StationInstance B C K Pool Class
  /-- Carry-in state of each battery at the re-plan epoch `0`. -/
  carryIn : B → CarryInState C
  /-- Every in-trip or waiting carry-in battery has positive charging duration `tau_src > 0`
  on compatible chargers. -/
  hCarryDur : ∀ b ∈ base.batteries, ∀ r dur, carryIn b = .inTripOrWaiting r dur →
    ∀ c ∈ base.compatChargers b, 0 < dur c
  /-- Every ongoing carry-in charge uses a compatible charger and finishes within `Tmax`. -/
  hOngoingValid : ∀ b ∈ base.batteries, ∀ cSrc rem, carryIn b = .ongoingCharge cSrc rem →
    cSrc ∈ base.compatChargers b ∧ rem ≤ base.Tmax

namespace RollingWindowModel

variable {B C K Pool Class : Type*}
  [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq Pool] [DecidableEq Class]

/-- Fixed energy cost contributed by ongoing initial charges over the look-ahead window. -/
def carryInFixedCost (win : RollingWindowModel B C K Pool Class) : ℝ :=
  ∑ b ∈ win.base.batteries, ∑ c ∈ win.base.chargers, ∑ t ∈ win.base.opSlots,
    win.base.price t * win.base.energy c * ((win.carryIn b).ongoingOcc c t : ℝ)

/-- Total rolling-window charging cost in Model F (endogenous + exogenous source + ongoing). -/
def totalObjF (win : RollingWindowModel B C K Pool Class)
    (x : K → B → C → ℕ → ℕ) (sigmaSrc : B → C → ℕ → ℕ) : ℝ :=
  win.base.objF x +
    (∑ b ∈ win.base.batteries, ∑ c ∈ win.base.compatChargers b,
      ∑ slot ∈ (win.carryIn b).sourceStarts win.base c,
        win.base.energy c *
          (∑ t ∈ Finset.Ico slot (slot + match win.carryIn b with
            | .inTripOrWaiting _ dur => dur c
            | _ => 0), win.base.price t) *
          (sigmaSrc b c slot : ℝ)) +
    win.carryInFixedCost

/-- Total rolling-window charging cost in Model R (endogenous + exogenous source + ongoing). -/
def totalObjR (win : RollingWindowModel B C K Pool Class)
    (sigma : K → B → C → ℕ → ℕ) (sigmaSrc : B → C → ℕ → ℕ) : ℝ :=
  win.base.objR sigma +
    (∑ b ∈ win.base.batteries, ∑ c ∈ win.base.compatChargers b,
      ∑ slot ∈ (win.carryIn b).sourceStarts win.base c,
        win.base.energy c *
          (∑ t ∈ Finset.Ico slot (slot + match win.carryIn b with
            | .inTripOrWaiting _ dur => dur c
            | _ => 0), win.base.price t) *
          (sigmaSrc b c slot : ℝ)) +
    win.carryInFixedCost

/-- Feasibility predicate for the carry-in augmented Model F (`sec:controllers`). -/
structure IsFeasibleF (win : RollingWindowModel B C K Pool Class)
    (y : K → B → ℕ) (A : B → ℕ → ℝ) (W : B → ℕ → ℕ)
    (sigma : K → B → C → ℕ → ℕ) (x : K → B → C → ℕ → ℕ)
    (sigmaSrc : B → C → ℕ → ℕ) : Prop where
  /-- Exact compatible battery assignment for every event. -/
  assign : ∀ k ∈ win.base.events, ∑ b ∈ win.base.compatBatteries k, y k b = 1
  /-- Pre-service ready stock requirement. -/
  serve : ∀ b ∈ win.base.batteries, ∀ t ∈ win.base.opSlots,
    (win.base.sameEpochService b t y : ℝ) ≤ A b t
  /-- Initial availability determined by carry-in state `A_b^0 = initReady(carryIn b)`. -/
  init : ∀ b ∈ win.base.batteries, A b 0 = ((win.carryIn b).initReady : ℝ)
  /-- Availability state transition including endogenous, exogenous source, and ongoing
  completions. -/
  availDyn : ∀ b ∈ win.base.batteries, ∀ t ∈ win.base.opSlots,
    A b (t + 1) = A b t - (win.base.sameEpochService b t y : ℝ) +
      (win.base.chargingComp b (t + 1) sigma : ℝ) +
      ((win.carryIn b).sourceComp win.base b (t + 1) sigmaSrc : ℝ) +
      ((win.carryIn b).ongoingComp (t + 1) : ℝ)
  /-- Endogenous recharge job start. -/
  start : ∀ kb ∈ win.base.returnJobs,
    ∑ c ∈ win.base.compatChargers kb.2, ∑ s ∈ win.base.feasibleStarts kb.1 kb.2 c,
      sigma kb.1 kb.2 c s = y kb.1 kb.2
  /-- Exogenous source-job start for in-horizon in-trip/waiting carry-in batteries. -/
  sourceStart : ∀ b ∈ win.base.batteries, ∀ r dur,
    win.carryIn b = .inTripOrWaiting r dur → r ≤ win.base.Tmax →
    ∑ c ∈ win.base.compatChargers b,
      ∑ slot ∈ (win.carryIn b).sourceStarts win.base c, sigmaSrc b c slot = 1
  /-- Waiting state balance including exogenous carry-in returns and source starts. -/
  waitEq : ∀ b ∈ win.base.batteries, ∀ t ∈ win.base.stateEpochs,
    (W b t : ℤ) =
      (win.base.cumReturns b t y : ℤ) + ((win.carryIn b).cumSourceReturns t : ℤ) -
      (win.base.cumStarts b t sigma : ℤ) -
      ((win.carryIn b).cumSourceStarts win.base b t sigmaSrc : ℤ)
  /-- Start-to-occupancy expansion for endogenous jobs. -/
  durationEq : ∀ kb ∈ win.base.returnJobs, ∀ c ∈ win.base.compatChargers kb.2,
    ∀ t ∈ win.base.opSlots,
    x kb.1 kb.2 c t = win.base.xHat sigma kb.1 kb.2 c t
  /-- Slotwise charger capacity across endogenous, source, and ongoing charges. -/
  chargerCap : ∀ c ∈ win.base.chargers, ∀ t ∈ win.base.opSlots,
    (∑ kb ∈ win.base.returnJobs.filter (fun kb ↦ c ∈ win.base.compatChargers kb.2),
      x kb.1 kb.2 c t) +
    (∑ b ∈ win.base.batteries.filter (fun b ↦ c ∈ win.base.compatChargers b),
      (win.carryIn b).xHatSource win.base sigmaSrc b c t) +
    (∑ b ∈ win.base.batteries, (win.carryIn b).ongoingOcc c t) ≤ 1
  /-- Station-side state partition including carry-in terms. -/
  partition : ∀ b ∈ win.base.batteries, ∀ t ∈ win.base.stateEpochs,
    A b t - (win.base.sameEpochService b t y : ℝ) + (W b t : ℝ) +
      (win.base.chargingOcc b t x : ℝ) +
      ((win.carryIn b).gHatSource win.base sigmaSrc b t : ℝ) =
    ((win.carryIn b).initReady : ℝ) + ((win.carryIn b).cumOngoingComp t : ℝ) +
      (win.base.cumReturns b t y : ℝ) + ((win.carryIn b).cumSourceReturns t : ℝ) -
      (win.base.throughServiceCount b t y : ℝ)
  /-- Binary domain of `y`. -/
  yBinary : ∀ kb ∈ win.base.feasiblePairs, y kb.1 kb.2 ≤ 1
  /-- Binary domain of `A`. -/
  availBinary : ∀ b ∈ win.base.batteries, ∀ t ∈ win.base.stateEpochs, A b t = 0 ∨ A b t = 1
  /-- Binary domain of `W`. -/
  waitBinary : ∀ b ∈ win.base.batteries, ∀ t ∈ win.base.stateEpochs, W b t ≤ 1
  /-- Binary domain of `sigma`. -/
  sigmaBinary : ∀ kb ∈ win.base.returnJobs, ∀ c ∈ win.base.compatChargers kb.2,
    ∀ s ∈ win.base.feasibleStarts kb.1 kb.2 c, sigma kb.1 kb.2 c s ≤ 1
  /-- Binary domain of `sigmaSrc`. -/
  sourceSigmaBinary : ∀ b ∈ win.base.batteries, ∀ c ∈ win.base.compatChargers b,
    ∀ slot ∈ (win.carryIn b).sourceStarts win.base c, sigmaSrc b c slot ≤ 1
  /-- Binary domain of `x`. -/
  xBinary : ∀ kb ∈ win.base.returnJobs, ∀ c ∈ win.base.compatChargers kb.2,
    ∀ t ∈ win.base.opSlots, x kb.1 kb.2 c t ≤ 1

/-- Feasibility predicate for the carry-in augmented Model R (`sec:controllers`). -/
structure IsFeasibleR (win : RollingWindowModel B C K Pool Class)
    (y : K → B → ℕ) (A : B → ℕ → ℝ)
    (sigma : K → B → C → ℕ → ℕ) (sigmaSrc : B → C → ℕ → ℕ) : Prop where
  /-- Exact compatible battery assignment for every event. -/
  assign : ∀ k ∈ win.base.events, ∑ b ∈ win.base.compatBatteries k, y k b = 1
  /-- Pre-service ready stock requirement. -/
  serve : ∀ b ∈ win.base.batteries, ∀ t ∈ win.base.opSlots,
    (win.base.sameEpochService b t y : ℝ) ≤ A b t
  /-- Initial availability determined by carry-in state `A_b^0 = initReady(carryIn b)`. -/
  init : ∀ b ∈ win.base.batteries, A b 0 = ((win.carryIn b).initReady : ℝ)
  /-- Availability state transition. -/
  availDyn : ∀ b ∈ win.base.batteries, ∀ t ∈ win.base.opSlots,
    A b (t + 1) = A b t - (win.base.sameEpochService b t y : ℝ) +
      (win.base.chargingComp b (t + 1) sigma : ℝ) +
      ((win.carryIn b).sourceComp win.base b (t + 1) sigmaSrc : ℝ) +
      ((win.carryIn b).ongoingComp (t + 1) : ℝ)
  /-- Endogenous recharge job start. -/
  start : ∀ kb ∈ win.base.returnJobs,
    ∑ c ∈ win.base.compatChargers kb.2, ∑ s ∈ win.base.feasibleStarts kb.1 kb.2 c,
      sigma kb.1 kb.2 c s = y kb.1 kb.2
  /-- Exogenous source-job start for in-horizon in-trip/waiting carry-in batteries. -/
  sourceStart : ∀ b ∈ win.base.batteries, ∀ r dur,
    win.carryIn b = .inTripOrWaiting r dur → r ≤ win.base.Tmax →
    ∑ c ∈ win.base.compatChargers b,
      ∑ slot ∈ (win.carryIn b).sourceStarts win.base c, sigmaSrc b c slot = 1
  /-- Slotwise charger capacity across endogenous, source, and ongoing charges. -/
  chargerCap : ∀ c ∈ win.base.chargers, ∀ t ∈ win.base.opSlots,
    (∑ kb ∈ win.base.returnJobs.filter (fun kb ↦ c ∈ win.base.compatChargers kb.2),
      win.base.xHat sigma kb.1 kb.2 c t) +
    (∑ b ∈ win.base.batteries.filter (fun b ↦ c ∈ win.base.compatChargers b),
      (win.carryIn b).xHatSource win.base sigmaSrc b c t) +
    (∑ b ∈ win.base.batteries, (win.carryIn b).ongoingOcc c t) ≤ 1
  /-- Binary domain of `y`. -/
  yBinary : ∀ kb ∈ win.base.feasiblePairs, y kb.1 kb.2 ≤ 1
  /-- Binary domain of `sigma`. -/
  sigmaBinary : ∀ kb ∈ win.base.returnJobs, ∀ c ∈ win.base.compatChargers kb.2,
    ∀ s ∈ win.base.feasibleStarts kb.1 kb.2 c, sigma kb.1 kb.2 c s ≤ 1
  /-- Binary domain of `sigmaSrc`. -/
  sourceSigmaBinary : ∀ b ∈ win.base.batteries, ∀ c ∈ win.base.compatChargers b,
    ∀ slot ∈ (win.carryIn b).sourceStarts win.base c, sigmaSrc b c slot ≤ 1
  /-- Continuous `[0, 1]` relaxation domain of `A`. -/
  availBounds : ∀ b ∈ win.base.batteries, ∀ t ∈ win.base.stateEpochs, 0 ≤ A b t ∧ A b t ≤ 1

private lemma avail_eq_closed_form_rolling (win : RollingWindowModel B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ}
    {sigma : K → B → C → ℕ → ℕ} {sigmaSrc : B → C → ℕ → ℕ}
    (hInit : ∀ b ∈ win.base.batteries, A b 0 = ((win.carryIn b).initReady : ℝ))
    (hDyn : ∀ b ∈ win.base.batteries, ∀ t ∈ win.base.opSlots,
      A b (t + 1) = A b t - (win.base.sameEpochService b t y : ℝ) +
        (win.base.chargingComp b (t + 1) sigma : ℝ) +
        ((win.carryIn b).sourceComp win.base b (t + 1) sigmaSrc : ℝ) +
        ((win.carryIn b).ongoingComp (t + 1) : ℝ))
    {b : B} (hb : b ∈ win.base.batteries) {t : ℕ} (ht : t ∈ win.base.stateEpochs) :
    A b t = ((win.carryIn b).initReady : ℝ) +
      (win.base.cumCompletions b t sigma : ℝ) +
      ((win.carryIn b).cumSourceComp win.base b t sigmaSrc : ℝ) +
      ((win.carryIn b).cumOngoingComp t : ℝ) -
      (win.base.preServiceCount b t y : ℝ) := by
  rw [StationInstance.mem_stateEpochs] at ht
  induction t with
  | zero =>
    rw [hInit b hb, win.base.cumCompletions_zero, (win.carryIn b).cumSourceComp_zero,
      (win.carryIn b).cumOngoingComp_zero, win.base.preServiceCount_zero]
    simp
  | succ t ih =>
    have ht_le : t ≤ win.base.Tmax := Nat.le_of_succ_le ht
    have ht_lt : t < win.base.Tmax := Nat.lt_of_succ_le ht
    have ht_slot : t ∈ win.base.opSlots := (win.base.mem_opSlots).mpr ht_lt
    rw [hDyn b hb t ht_slot, ih ht_le, win.base.cumCompletions_succ,
      (win.carryIn b).cumSourceComp_succ, (win.carryIn b).cumOngoingComp_succ,
      win.base.preServiceCount_succ,
      win.base.throughServiceCount_eq_preServiceCount_add_sameEpochService]
    push_cast
    ring

private lemma gHatSource_add_cumSourceComp_eq_cumSourceStarts
    (win : RollingWindowModel B C K Pool Class)
    (sigmaSrc : B → C → ℕ → ℕ) {b : B} (hb : b ∈ win.base.batteries)
    {t : ℕ} (ht : t ∈ win.base.stateEpochs) :
    (win.carryIn b).gHatSource win.base sigmaSrc b t +
      (win.carryIn b).cumSourceComp win.base b t sigmaSrc =
    (win.carryIn b).cumSourceStarts win.base b t sigmaSrc := by
  rw [StationInstance.mem_stateEpochs] at ht
  unfold CarryInState.gHatSource CarryInState.xHatSource CarryInState.cumSourceComp
    CarryInState.sourceComp CarryInState.cumSourceStarts
  cases hci : win.carryIn b with
  | ready => simp
  | ongoingCharge _ _ => simp
  | inTripOrWaiting r dur =>
    have hcomm :
        (∑ u ∈ Finset.Icc 1 t, ∑ c ∈ win.base.compatChargers b,
          ∑ slot ∈ ((CarryInState.inTripOrWaiting r dur).sourceStarts win.base c).filter
            (fun slot ↦ slot + dur c = u), sigmaSrc b c slot) =
        ∑ c ∈ win.base.compatChargers b, ∑ u ∈ Finset.Icc 1 t,
          ∑ slot ∈ ((CarryInState.inTripOrWaiting r dur).sourceStarts win.base c).filter
            (fun slot ↦ slot + dur c = u), sigmaSrc b c slot := Finset.sum_comm
    rw [hcomm]
    by_cases hlt : t < win.base.Tmax
    · simp only [hlt, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hdur : 0 < dur c := win.hCarryDur b hb r dur hci c hc
      have hinner :
          (∑ u ∈ Finset.Icc 1 t,
            ∑ slot ∈ ((CarryInState.inTripOrWaiting r dur).sourceStarts win.base c).filter
              (fun slot ↦ slot + dur c = u), sigmaSrc b c slot) =
          ∑ slot ∈ ((CarryInState.inTripOrWaiting r dur).sourceStarts win.base c).filter
            (fun slot ↦ slot + dur c ≤ t), sigmaSrc b c slot := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext slot
          simp only [mem_biUnion, mem_Icc, mem_filter]
          constructor
          · rintro ⟨u, ⟨_, hut⟩, hs, rfl⟩; exact ⟨hs, hut⟩
          · rintro ⟨hs, hst⟩; exact ⟨slot + dur c, ⟨by omega, hst⟩, hs, rfl⟩
        · intro u1 _ u2 _ hne
          simp only [Function.onFun, Finset.disjoint_filter]
          intro slot _ h1 h2
          exact hne (h1.symm.trans h2)
      rw [hinner, ← Finset.sum_union]
      · congr 1
        ext slot
        simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨hs, hst, _⟩ | ⟨hs, hle⟩)
          · exact ⟨hs, hst⟩
          · exact ⟨hs, by omega⟩
        · rintro ⟨hs, hst⟩
          by_cases hcmp : t < slot + dur c
          · exact Or.inl ⟨hs, hst, hcmp⟩
          · exact Or.inr ⟨hs, Nat.le_of_not_gt hcmp⟩
      · rw [Finset.disjoint_filter]
        intro slot _ h1 h2
        omega
    · have heq : t = win.base.Tmax := Nat.le_antisymm ht (Nat.le_of_not_gt hlt)
      subst heq
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hdur : 0 < dur c := win.hCarryDur b hb r dur hci c hc
      rw [← Finset.sum_biUnion]
      · congr 1
        ext slot
        simp only [mem_biUnion, mem_Icc, mem_filter, CarryInState.sourceStarts]
        by_cases hr : r ≤ win.base.Tmax
        · simp only [hr, ↓reduceIte, mem_filter, StationInstance.mem_opSlots]
          constructor
          · rintro ⟨u, ⟨_, hut⟩, ⟨hs1, hs2, hs3⟩, rfl⟩
            exact ⟨⟨hs1, hs2, hs3⟩, by omega⟩
          · rintro ⟨⟨hs1, hs2, hs3⟩, _⟩
            exact ⟨slot + dur c, ⟨by omega, hs3⟩, ⟨hs1, hs2, hs3⟩, rfl⟩
        · simp [hr]
      · intro u1 _ u2 _ hne
        simp only [Function.onFun, Finset.disjoint_filter]
        intro slot _ h1 h2
        exact hne (h1.symm.trans h2)

private lemma cumSourceStarts_le_cumSourceReturns (win : RollingWindowModel B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ}
    {sigma : K → B → C → ℕ → ℕ} {sigmaSrc : B → C → ℕ → ℕ}
    (hR : win.IsFeasibleR y A sigma sigmaSrc) {b : B} (hb : b ∈ win.base.batteries) (t : ℕ) :
    (win.carryIn b).cumSourceStarts win.base b t sigmaSrc ≤
      (win.carryIn b).cumSourceReturns t := by
  unfold CarryInState.cumSourceStarts CarryInState.cumSourceReturns
  cases hci : win.carryIn b with
  | ready => simp
  | ongoingCharge _ _ => simp
  | inTripOrWaiting r dur =>
    dsimp only
    by_cases hr_le_t : r ≤ t
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hr_le_t hnot)]
      by_cases hr_le_T : r ≤ win.base.Tmax
      · calc
          (∑ c ∈ win.base.compatChargers b,
            ∑ slot ∈ ((CarryInState.inTripOrWaiting r dur).sourceStarts win.base c).filter
              (fun slot ↦ slot ≤ t), sigmaSrc b c slot)
            ≤ ∑ c ∈ win.base.compatChargers b,
                ∑ slot ∈ (CarryInState.inTripOrWaiting r dur).sourceStarts win.base c,
                  sigmaSrc b c slot :=
              Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = 1 := by
              have hs := hR.sourceStart b hb r dur hci hr_le_T
              rw [hci] at hs
              exact hs
      · refine le_trans (Nat.le_zero.mpr (Finset.sum_eq_zero fun c _ ↦ ?_)) (Nat.zero_le 1)
        simp [CarryInState.sourceStarts, hr_le_T]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_le_t)]
      refine Nat.le_zero.mpr (Finset.sum_eq_zero fun c _ ↦ ?_)
      have hempty :
          ((CarryInState.inTripOrWaiting r dur).sourceStarts win.base c).filter
            (fun slot ↦ slot ≤ t) = ∅ := by
        ext slot
        simp only [mem_filter, CarryInState.sourceStarts, notMem_empty, iff_false]
        split_ifs with hrT
        · simp only [mem_filter]
          omega
        · simp
      rw [hempty, sum_empty]

private lemma cumSourceComp_le_cumSourceStarts (win : RollingWindowModel B C K Pool Class)
    (sigmaSrc : B → C → ℕ → ℕ) {b : B} (hb : b ∈ win.base.batteries)
    {t : ℕ} (ht : t ∈ win.base.stateEpochs) :
    (win.carryIn b).cumSourceComp win.base b t sigmaSrc ≤
      (win.carryIn b).cumSourceStarts win.base b t sigmaSrc := by
  have h := gHatSource_add_cumSourceComp_eq_cumSourceStarts win sigmaSrc hb ht
  omega

private lemma throughService_le_rolling_supply (win : RollingWindowModel B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ}
    {sigma : K → B → C → ℕ → ℕ} {sigmaSrc : B → C → ℕ → ℕ}
    (hR : win.IsFeasibleR y A sigma sigmaSrc)
    {b : B} (hb : b ∈ win.base.batteries) {t : ℕ} (ht : t ∈ win.base.stateEpochs) :
    win.base.throughServiceCount b t y ≤
      (win.carryIn b).initReady + win.base.cumCompletions b t sigma +
      (win.carryIn b).cumSourceComp win.base b t sigmaSrc +
      (win.carryIn b).cumOngoingComp t := by
  have hA := avail_eq_closed_form_rolling win hR.init hR.availDyn hb ht
  rw [StationInstance.mem_stateEpochs] at ht
  by_cases hlt : t < win.base.Tmax
  · have ht_slot : t ∈ win.base.opSlots := (win.base.mem_opSlots).mpr hlt
    have h1 := hR.serve b hb t ht_slot
    have h2 := win.base.throughServiceCount_eq_preServiceCount_add_sameEpochService b t y
    have hreal : (win.base.throughServiceCount b t y : ℝ) ≤
        (((win.carryIn b).initReady + win.base.cumCompletions b t sigma +
          (win.carryIn b).cumSourceComp win.base b t sigmaSrc +
          (win.carryIn b).cumOngoingComp t : ℕ) : ℝ) := by
      have h2r : (win.base.throughServiceCount b t y : ℝ) =
          (win.base.preServiceCount b t y : ℝ) +
            (win.base.sameEpochService b t y : ℝ) := by exact_mod_cast h2
      push_cast
      linarith
    exact Nat.cast_le.mp hreal
  · have heq : t = win.base.Tmax := Nat.le_antisymm ht (Nat.le_of_not_gt hlt)
    subst heq
    have h0 : 0 ≤ A b win.base.Tmax :=
      (hR.availBounds b hb win.base.Tmax ((win.base.mem_stateEpochs).mpr le_rfl)).1
    have hD0 : win.base.sameEpochService b win.base.Tmax y = 0 :=
      win.base.sameEpochService_Tmax b y
    have h2 :=
      win.base.throughServiceCount_eq_preServiceCount_add_sameEpochService b win.base.Tmax y
    rw [hD0, add_zero] at h2
    have hreal : (win.base.throughServiceCount b win.base.Tmax y : ℝ) ≤
        (((win.carryIn b).initReady + win.base.cumCompletions b win.base.Tmax sigma +
          (win.carryIn b).cumSourceComp win.base b win.base.Tmax sigmaSrc +
          (win.carryIn b).cumOngoingComp win.base.Tmax : ℕ) : ℝ) := by
      have h2r : (win.base.throughServiceCount b win.base.Tmax y : ℝ) =
          (win.base.preServiceCount b win.base.Tmax y : ℝ) := by exact_mod_cast h2
      push_cast
      linarith
    exact Nat.cast_le.mp hreal

/-- Reconstructed rolling-window waiting indicator `wHat^{roll}_{bt}`. -/
def wHatRolling (win : RollingWindowModel B C K Pool Class)
    (y : K → B → ℕ) (sigma : K → B → C → ℕ → ℕ) (sigmaSrc : B → C → ℕ → ℕ)
    (b : B) (t : ℕ) : ℕ :=
  win.base.cumReturns b t y + (win.carryIn b).cumSourceReturns t -
    win.base.cumStarts b t sigma - (win.carryIn b).cumSourceStarts win.base b t sigmaSrc

private lemma wHatRolling_le_one (win : RollingWindowModel B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ}
    {sigma : K → B → C → ℕ → ℕ} {sigmaSrc : B → C → ℕ → ℕ}
    (hR : win.IsFeasibleR y A sigma sigmaSrc)
    {b : B} (hb : b ∈ win.base.batteries) {t : ℕ} (ht : t ∈ win.base.stateEpochs) :
    win.wHatRolling y sigma sigmaSrc b t ≤ 1 := by
  have h1 := win.base.cumReturns_le_throughService y b t
  have h2 := throughService_le_rolling_supply win hR hb ht
  have h3 := win.base.cumCompletions_le_cumStarts sigma hb ht
  have h4 := cumSourceComp_le_cumSourceStarts win sigmaSrc hb ht
  have h5 := (win.carryIn b).initReady_add_cumOngoingComp_add_cumSourceReturns_le_one t
  unfold wHatRolling
  omega

private lemma avail_binary_rolling (win : RollingWindowModel B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ}
    {sigma : K → B → C → ℕ → ℕ} {sigmaSrc : B → C → ℕ → ℕ}
    (hR : win.IsFeasibleR y A sigma sigmaSrc)
    {b : B} (hb : b ∈ win.base.batteries) {t : ℕ} (ht : t ∈ win.base.stateEpochs) :
    A b t = 0 ∨ A b t = 1 := by
  have hA := avail_eq_closed_form_rolling win hR.init hR.availDyn hb ht
  have hB := hR.availBounds b hb t ht
  let z : ℤ := ((win.carryIn b).initReady : ℤ) +
    (win.base.cumCompletions b t sigma : ℤ) +
    ((win.carryIn b).cumSourceComp win.base b t sigmaSrc : ℤ) +
    ((win.carryIn b).cumOngoingComp t : ℤ) -
    (win.base.preServiceCount b t y : ℤ)
  have hz_eq : A b t = (z : ℝ) := by
    dsimp [z]
    push_cast
    exact hA
  have hz_lo : (0 : ℤ) ≤ z := by
    have h1 : ((0 : ℤ) : ℝ) ≤ (z : ℝ) := by simpa [hz_eq] using hB.1
    exact Int.cast_le.mp h1
  have hz_hi : z ≤ (1 : ℤ) := by
    have h1 : (z : ℝ) ≤ ((1 : ℤ) : ℝ) := by simpa [hz_eq] using hB.2
    exact Int.cast_le.mp h1
  have hz_cases : z = 0 ∨ z = 1 := by omega
  rcases hz_cases with h0 | h1
  · left; rw [hz_eq, h0]; norm_num
  · right; rw [hz_eq, h1]; norm_num

/-- Lifting a rolling-window Model R feasible solution to Model F (`sec:controllers`). -/
theorem feasibleR_to_feasibleF (win : RollingWindowModel B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ}
    {sigma : K → B → C → ℕ → ℕ} {sigmaSrc : B → C → ℕ → ℕ}
    (hR : win.IsFeasibleR y A sigma sigmaSrc) :
    win.IsFeasibleF y A (win.wHatRolling y sigma sigmaSrc) sigma
      (win.base.xHat sigma) sigmaSrc where
  assign := hR.assign
  serve := hR.serve
  init := hR.init
  availDyn := hR.availDyn
  start := hR.start
  sourceStart := hR.sourceStart
  waitEq := by
    intro b hb t ht
    have h1 := win.base.cumReturns_le_throughService y b t
    have h2 := throughService_le_rolling_supply win hR hb ht
    have h3 := win.base.cumCompletions_le_cumStarts sigma hb ht
    have h4 := cumSourceComp_le_cumSourceStarts win sigmaSrc hb ht
    have h5 := (win.carryIn b).initReady_add_cumOngoingComp_add_cumSourceReturns_le_one t
    have hS_end := win.base.cumStarts_le_cumReturns hR.start b t
    have hS_src := cumSourceStarts_le_cumSourceReturns win hR hb t
    unfold wHatRolling
    omega
  durationEq := fun _ _ _ _ _ _ ↦ rfl
  chargerCap := hR.chargerCap
  partition := by
    intro b hb t ht
    have hA := avail_eq_closed_form_rolling win hR.init hR.availDyn hb ht
    have hD := win.base.throughServiceCount_eq_preServiceCount_add_sameEpochService b t y
    have hG := win.base.gHat_add_cumCompletions_eq_cumStarts sigma hb ht
    have hG_src := gHatSource_add_cumSourceComp_eq_cumSourceStarts win sigmaSrc hb ht
    have hS_end := win.base.cumStarts_le_cumReturns hR.start b t
    have hS_src := cumSourceStarts_le_cumSourceReturns win hR hb t
    have hW :
        win.wHatRolling y sigma sigmaSrc b t + win.base.cumStarts b t sigma +
          (win.carryIn b).cumSourceStarts win.base b t sigmaSrc =
        win.base.cumReturns b t y + (win.carryIn b).cumSourceReturns t := by
      unfold wHatRolling
      omega
    rw [← win.base.gHat_def sigma b t]
    have hD_r : (win.base.throughServiceCount b t y : ℝ) =
        (win.base.preServiceCount b t y : ℝ) + (win.base.sameEpochService b t y : ℝ) := by
      exact_mod_cast hD
    have hG_r : (win.base.gHat sigma b t : ℝ) + (win.base.cumCompletions b t sigma : ℝ) =
        (win.base.cumStarts b t sigma : ℝ) := by exact_mod_cast hG
    have hGsrc_r :
        ((win.carryIn b).gHatSource win.base sigmaSrc b t : ℝ) +
          ((win.carryIn b).cumSourceComp win.base b t sigmaSrc : ℝ) =
        ((win.carryIn b).cumSourceStarts win.base b t sigmaSrc : ℝ) := by exact_mod_cast hG_src
    have hW_r :
        (win.wHatRolling y sigma sigmaSrc b t : ℝ) + (win.base.cumStarts b t sigma : ℝ) +
          ((win.carryIn b).cumSourceStarts win.base b t sigmaSrc : ℝ) =
        (win.base.cumReturns b t y : ℝ) + ((win.carryIn b).cumSourceReturns t : ℝ) := by
      exact_mod_cast hW
    linarith
  yBinary := hR.yBinary
  availBinary := fun b hb t ht ↦ avail_binary_rolling win hR hb ht
  waitBinary := fun b hb t ht ↦ wHatRolling_le_one win hR hb ht
  sigmaBinary := hR.sigmaBinary
  sourceSigmaBinary := hR.sourceSigmaBinary
  xBinary := fun kb hkb c hc t _ ↦ win.base.xHat_le_one hR.start hR.yBinary hkb hc t

/-- Projecting a rolling-window Model F feasible solution onto Model R (`sec:controllers`). -/
theorem feasibleF_to_feasibleR (win : RollingWindowModel B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {W : B → ℕ → ℕ}
    {sigma : K → B → C → ℕ → ℕ} {x : K → B → C → ℕ → ℕ}
    {sigmaSrc : B → C → ℕ → ℕ}
    (hF : win.IsFeasibleF y A W sigma x sigmaSrc) :
    win.IsFeasibleR y A sigma sigmaSrc where
  assign := hF.assign
  serve := hF.serve
  init := hF.init
  availDyn := hF.availDyn
  start := hF.start
  sourceStart := hF.sourceStart
  chargerCap := by
    intro c hc t ht
    have hcap := hF.chargerCap c hc t ht
    have heq :
        (∑ kb ∈ win.base.returnJobs.filter (fun kb ↦ c ∈ win.base.compatChargers kb.2),
          win.base.xHat sigma kb.1 kb.2 c t) =
        ∑ kb ∈ win.base.returnJobs.filter (fun kb ↦ c ∈ win.base.compatChargers kb.2),
          x kb.1 kb.2 c t := by
      refine Finset.sum_congr rfl fun kb hkb ↦ ?_
      simp only [mem_filter] at hkb
      exact (hF.durationEq kb hkb.1 c hkb.2 t ht).symm
    omega
  yBinary := hF.yBinary
  sigmaBinary := hF.sigmaBinary
  sourceSigmaBinary := hF.sourceSigmaBinary
  availBounds := by
    intro b hb t ht
    rcases hF.availBinary b hb t ht with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩

/-- Objective equivalence between carry-in augmented Models F and R (`sec:controllers`). -/
theorem totalObjF_eq_totalObjR_of_isFeasibleF (win : RollingWindowModel B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {W : B → ℕ → ℕ}
    {sigma : K → B → C → ℕ → ℕ} {x : K → B → C → ℕ → ℕ}
    {sigmaSrc : B → C → ℕ → ℕ}
    (hF : win.IsFeasibleF y A W sigma x sigmaSrc) :
    win.totalObjF x sigmaSrc = win.totalObjR sigma sigmaSrc := by
  unfold totalObjF totalObjR
  congr 2
  rw [← win.base.objF_xHat_eq_objR sigma, StationInstance.objF_def, StationInstance.objF_def]
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun kb hkb ↦ ?_
  simp only [mem_filter] at hkb
  exact hF.durationEq kb hkb.1 c hkb.2 t ht

/-- Rolling-horizon extension of Proposition 1 (`sec:controllers`): for any station instance with
per-battery carry-in states (`ready`, `inTripOrWaiting`, `ongoingCharge`), the source-job and
ongoing-charge augmented Models F and R share the exact same feasible projection onto
`(y, sigma, sigmaSrc)` and identical optimal objective values. -/
theorem rolling_window_equivalence (win : RollingWindowModel B C K Pool Class) :
    (∀ y sigma sigmaSrc,
      (∃ A W x, win.IsFeasibleF y A W sigma x sigmaSrc) ↔
      (∃ A, win.IsFeasibleR y A sigma sigmaSrc)) ∧
    (sInf {v : ℝ | ∃ y A W sigma x sigmaSrc,
      win.IsFeasibleF y A W sigma x sigmaSrc ∧ win.totalObjF x sigmaSrc = v} =
     sInf {v : ℝ | ∃ y A sigma sigmaSrc,
      win.IsFeasibleR y A sigma sigmaSrc ∧ win.totalObjR sigma sigmaSrc = v}) := by
  refine ⟨fun y sigma sigmaSrc ↦ ⟨fun ⟨A, W, x, hF⟩ ↦ ⟨A, win.feasibleF_to_feasibleR hF⟩,
    fun ⟨A, hR⟩ ↦ ⟨A, win.wHatRolling y sigma sigmaSrc, win.base.xHat sigma,
      win.feasibleR_to_feasibleF hR⟩⟩, ?_⟩
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, A, W, sigma, x, sigmaSrc, hF, rfl⟩
    exact ⟨y, A, sigma, sigmaSrc, win.feasibleF_to_feasibleR hF,
      (win.totalObjF_eq_totalObjR_of_isFeasibleF hF).symm⟩
  · rintro ⟨y, A, sigma, sigmaSrc, hR, rfl⟩
    exact ⟨y, A, win.wHatRolling y sigma sigmaSrc, sigma, win.base.xHat sigma, sigmaSrc,
      win.feasibleR_to_feasibleF hR,
      win.totalObjF_eq_totalObjR_of_isFeasibleF (win.feasibleR_to_feasibleF hR)⟩

end RollingWindowModel

end WindowModel

end RollingHorizon

end Papers.arxiv_2607_23922
