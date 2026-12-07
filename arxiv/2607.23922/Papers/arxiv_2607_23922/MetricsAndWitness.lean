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

public import Papers.arxiv_2607_23922.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Evaluation Metrics, Optimality-Gap Bound, and Joint Non-Vacuity Witness

This module formalizes the service and cost evaluation metrics, the ex post optimality-gap upper
bound, and a concrete intended-domain joint non-vacuity witness for
Cho, Cho, Lee, Sim, and Seo (`arXiv:2607.23922v2`, Sections 3, 4, and 6).

## Main declarations

- `dayReliability`, `swapServiceRate`: day-level reliability `R_{day}` (`eq:day-reliability`) and
  swap-level service rate `S` (`eq:swap-service`), together with `[0, 1]` bounds and the
  full-service equivalence `dayReliability_eq_one_iff_swapServiceRate_eq_one`.
- `costPremium`, `costReduction`, `ex_post_optimality_gap_bound`: relative cost ratios
  (`Section 6.2`) and the certified ex post relative optimality-gap upper bound
  `(H - OPT) / OPT <= (H - L) / L` (`Section 6.3.3`).
- `exampleStation`, `exampleY`, `exampleA`, `exampleW`, `exampleSigma`, `exampleX`,
  `exampleSolF_isFeasibleF`, `exampleSolR_isFeasibleR`, `exampleStation_objF_eq_objR`:
  a non-degenerate multi-pool, multi-class, non-constant time-of-use station instance (`Tmax = 6`,
  2 batteries, 2 chargers, 3 swap events) jointly witnessing feasibility of Models F and R and
  matching objective value `1045`.

## Source correspondence

- Evaluation metrics (`sec:metrics-protocol`, `eq:day-reliability`, `eq:swap-service`):
  `dayReliability`, `swapServiceRate`, `dayReliability_nonneg`, `dayReliability_le_one`,
  `swapServiceRate_nonneg`, `swapServiceRate_le_one`,
  `dayReliability_eq_one_iff_swapServiceRate_eq_one`.
- Cost ratios and dual-bound optimality gap (`sec:metrics-protocol`, `sec:frontier`):
  `costPremium`, `costReduction`, `ex_post_optimality_gap_bound`.
- Concrete feasible schedule witness (`sec:variables`, `prob:compact-milp-paper`,
  `fig:reduced-milp-box`):
  `exampleStation`, `exampleY`, `exampleA`, `exampleW`, `exampleSigma`, `exampleX`,
  `exampleSolF_isFeasibleF`, `exampleSolR_isFeasibleR`, `exampleStation_objF_eq`,
  `exampleStation_objR_eq`, `exampleStation_objF_eq_objR`.
-/

@[expose] public section

namespace Papers.arxiv_2607_23922

open Finset

section ServiceMetrics

/-- Day reliability `R_{day}` (`arXiv:2607.23922v2`, Equation `eq:day-reliability`): the fraction of
evaluated days `d in {1, ..., N}` served with no stockout. -/
noncomputable def dayReliability (N : ℕ) (dayNoStockout : ℕ → Prop)
    [DecidablePred dayNoStockout] : ℝ :=
  (∑ d ∈ Finset.Icc 1 N, if dayNoStockout d then (1 : ℝ) else 0) / (N : ℝ)

/-- Swap service rate `S` (`arXiv:2607.23922v2`, Equation `eq:swap-service`): the fraction of
evaluated customer swaps `k in {1, ..., K}` served from full stock. -/
noncomputable def swapServiceRate (K : ℕ) (swapServed : ℕ → Prop)
    [DecidablePred swapServed] : ℝ :=
  (∑ k ∈ Finset.Icc 1 K, if swapServed k then (1 : ℝ) else 0) / (K : ℝ)

private lemma indicator_avg_nonneg (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    0 ≤ (∑ i ∈ Finset.Icc 1 n, if P i then (1 : ℝ) else 0) / (n : ℝ) := by
  refine div_nonneg ?_ (Nat.cast_nonneg n)
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

private lemma indicator_avg_le_one {n : ℕ} (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ Finset.Icc 1 n, if P i then (1 : ℝ) else 0) / (n : ℝ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_one hn_pos]
  calc
    (∑ i ∈ Finset.Icc 1 n, if P i then (1 : ℝ) else 0)
      ≤ ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs <;> norm_num
    _ = (n : ℝ) := by
          simp [Nat.card_Icc]

private lemma indicator_avg_eq_one_iff {n : ℕ} (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ Finset.Icc 1 n, if P i then (1 : ℝ) else 0) / (n : ℝ) = 1 ↔
      ∀ i ∈ Finset.Icc 1 n, P i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [div_eq_one_iff_eq hn_ne]
  have hsum_one : (∑ _i ∈ Finset.Icc 1 n, (1 : ℝ)) = (n : ℝ) := by
    simp [Nat.card_Icc]
  rw [← hsum_one, Finset.sum_eq_sum_iff_of_le (fun i _ ↦ by split_ifs <;> norm_num)]
  refine forall₂_congr fun i _ ↦ ?_
  split_ifs <;> simp [*]

/-- Day reliability `R_{day}` is always nonnegative. -/
theorem dayReliability_nonneg (N : ℕ) (dayNoStockout : ℕ → Prop) [DecidablePred dayNoStockout] :
    0 ≤ dayReliability N dayNoStockout :=
  indicator_avg_nonneg N dayNoStockout

/-- Day reliability `R_{day}` is at most `1` whenever `N > 0`. -/
theorem dayReliability_le_one {N : ℕ} (hN : 0 < N)
    (dayNoStockout : ℕ → Prop) [DecidablePred dayNoStockout] :
    dayReliability N dayNoStockout ≤ 1 :=
  indicator_avg_le_one hN dayNoStockout

/-- Swap service rate `S` is always nonnegative. -/
theorem swapServiceRate_nonneg (K : ℕ) (swapServed : ℕ → Prop) [DecidablePred swapServed] :
    0 ≤ swapServiceRate K swapServed :=
  indicator_avg_nonneg K swapServed

/-- Swap service rate `S` is at most `1` whenever `K > 0`. -/
theorem swapServiceRate_le_one {K : ℕ} (hK : 0 < K)
    (swapServed : ℕ → Prop) [DecidablePred swapServed] :
    swapServiceRate K swapServed ≤ 1 :=
  indicator_avg_le_one hK swapServed

/-- Characterization of full day reliability (`R_{day} = 1`): every evaluated day is served without
a stockout. -/
theorem dayReliability_eq_one_iff {N : ℕ} (hN : 0 < N)
    (dayNoStockout : ℕ → Prop) [DecidablePred dayNoStockout] :
    dayReliability N dayNoStockout = 1 ↔ ∀ d ∈ Finset.Icc 1 N, dayNoStockout d :=
  indicator_avg_eq_one_iff hN dayNoStockout

/-- Characterization of full swap service (`S = 1`): every evaluated swap is served from full
stock. -/
theorem swapServiceRate_eq_one_iff {K : ℕ} (hK : 0 < K)
    (swapServed : ℕ → Prop) [DecidablePred swapServed] :
    swapServiceRate K swapServed = 1 ↔ ∀ k ∈ Finset.Icc 1 K, swapServed k :=
  indicator_avg_eq_one_iff hK swapServed

/-- Partition decomposition of the swap service rate across daily swap sets `daySwaps d`. -/
theorem swapServiceRate_eq_partition_sum {N K : ℕ}
    (swapServed : ℕ → Prop) [DecidablePred swapServed]
    (daySwaps : ℕ → Finset ℕ)
    (hCover : (Finset.Icc 1 N).biUnion daySwaps = Finset.Icc 1 K)
    (hDisj : ∀ d₁ ∈ Finset.Icc 1 N, ∀ d₂ ∈ Finset.Icc 1 N, d₁ ≠ d₂ →
      Disjoint (daySwaps d₁) (daySwaps d₂)) :
    swapServiceRate K swapServed =
      (∑ d ∈ Finset.Icc 1 N, ∑ k ∈ daySwaps d, if swapServed k then (1 : ℝ) else 0) / (K : ℝ) := by
  unfold swapServiceRate
  rw [← hCover, Finset.sum_biUnion hDisj]

/-- Full-service equivalence (`arXiv:2607.23922v2`, Section 6.2): when swaps `{1, ..., K}` are
partitioned into nonempty daily subsets `daySwaps d` (`d in {1, ..., N}`) and day `d` has no
stockout if and only if every swap in `daySwaps d` is served, `R_{day} = 1` holds if and only if
`S = 1`. -/
theorem dayReliability_eq_one_iff_swapServiceRate_eq_one {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K)
    (dayNoStockout : ℕ → Prop) [DecidablePred dayNoStockout]
    (swapServed : ℕ → Prop) [DecidablePred swapServed]
    (daySwaps : ℕ → Finset ℕ)
    (hCover : (Finset.Icc 1 N).biUnion daySwaps = Finset.Icc 1 K)
    (hDisj : ∀ d₁ ∈ Finset.Icc 1 N, ∀ d₂ ∈ Finset.Icc 1 N, d₁ ≠ d₂ →
      Disjoint (daySwaps d₁) (daySwaps d₂))
    (hNonempty : ∀ d ∈ Finset.Icc 1 N, (daySwaps d).Nonempty)
    (hRel : ∀ d ∈ Finset.Icc 1 N, dayNoStockout d ↔ ∀ k ∈ daySwaps d, swapServed k) :
    dayReliability N dayNoStockout = 1 ↔ swapServiceRate K swapServed = 1 := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hcard : (K : ℝ) = ∑ d ∈ Finset.Icc 1 N, ((daySwaps d).card : ℝ) := by
    have hnat : K = ∑ d ∈ Finset.Icc 1 N, (daySwaps d).card := by
      have h1 : (Finset.Icc 1 K).card = K := by simp
      rw [← h1, ← hCover, Finset.card_biUnion hDisj]
    exact_mod_cast hnat
  rw [dayReliability_eq_one_iff hN,
    swapServiceRate_eq_partition_sum swapServed daySwaps hCover hDisj,
    div_eq_one_iff_eq hK_ne, hcard,
    Finset.sum_eq_sum_iff_of_le (fun d _ ↦ by
      calc
        (∑ k ∈ daySwaps d, if swapServed k then (1 : ℝ) else 0)
          ≤ ∑ _k ∈ daySwaps d, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
        _ = ((daySwaps d).card : ℝ) := by simp)]
  refine forall₂_congr fun d hd ↦ ?_
  have hpos : 0 < (daySwaps d).card := Finset.card_pos.mpr (hNonempty d hd)
  have hday_ne : ((daySwaps d).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hsum_one : (∑ _k ∈ daySwaps d, (1 : ℝ)) = ((daySwaps d).card : ℝ) := by simp
  have hdaily :
      (∑ k ∈ daySwaps d, if swapServed k then (1 : ℝ) else 0) / ((daySwaps d).card : ℝ) = 1 ↔
        ∀ k ∈ daySwaps d, swapServed k := by
    rw [div_eq_one_iff_eq hday_ne, ← hsum_one,
      Finset.sum_eq_sum_iff_of_le (fun k _ ↦ by split_ifs <;> norm_num)]
    refine forall₂_congr fun k _ ↦ ?_
    split_ifs <;> simp [*]
  rw [← div_eq_one_iff_eq hday_ne, hdaily, hRel d hd]

end ServiceMetrics

section CostMetrics

/-- Relative cost premium `(cost - ref) / ref` over a positive reference cost
(`arXiv:2607.23922v2`, Section 6.2). -/
noncomputable def costPremium (cost ref : ℝ) : ℝ :=
  (cost - ref) / ref

/-- Relative cost reduction `(baseline - cost) / baseline` against a positive baseline cost
(`arXiv:2607.23922v2`, Section 6.2). -/
noncomputable def costReduction (baseline cost : ℝ) : ℝ :=
  (baseline - cost) / baseline

/-- Nonnegativity of `costPremium` when `0 < ref` and `ref <= cost`. -/
theorem costPremium_nonneg {cost ref : ℝ} (href : 0 < ref) (hle : ref ≤ cost) :
    0 ≤ costPremium cost ref := by
  unfold costPremium
  exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt href)

/-- Nonnegativity of `costReduction` when `0 < baseline` and `cost <= baseline`. -/
theorem costReduction_nonneg {baseline cost : ℝ} (hbase : 0 < baseline) (hle : cost ≤ baseline) :
    0 ≤ costReduction baseline cost := by
  unfold costReduction
  exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt hbase)

/-- Upper bound `costReduction baseline cost <= 1` when `0 < baseline` and `0 <= cost`. -/
theorem costReduction_le_one {baseline cost : ℝ} (hbase : 0 < baseline) (hcost : 0 ≤ cost) :
    costReduction baseline cost ≤ 1 := by
  unfold costReduction
  rw [div_le_one hbase]
  linarith

/-- Certified ex post relative optimality-gap upper bound (`arXiv:2607.23922v2`, Section 6.3.3):
given a positive exact-solver dual bound `0 < L <= OPT <= H`, the relative optimality gap
`(H - OPT) / OPT` is bounded above by `(H - L) / L`. -/
theorem ex_post_optimality_gap_bound {L opt H : ℝ}
    (hL : 0 < L) (hL_opt : L ≤ opt) (hopt_H : opt ≤ H) :
    costPremium H opt ≤ costPremium H L := by
  unfold costPremium
  have hopt : 0 < opt := lt_of_lt_of_le hL hL_opt
  rw [div_le_div_iff₀ hopt hL]
  nlinarith

end CostMetrics

section NonVacuityWitness

/-- Integer time-of-use tariff profile taking the three distinct values `83`, `140`, and `271`
across the six operation slots `{0, 1, 2, 3, 4, 5}`. -/
def examplePriceNat : ℕ → ℕ
  | 0 => 83
  | 1 => 83
  | 2 => 140
  | 3 => 271
  | 4 => 140
  | _ => 83

/-- Real-valued time-of-use tariff `lambda_t` (`83`, `140`, `271`) for the concrete witness. -/
def examplePrice (t : ℕ) : ℝ :=
  (examplePriceNat t : ℝ)

/-- Integer per-slot charger energy profile (`1` for charger `0`, `2` for charger `1`). -/
def exampleEnergyNat (c : Fin 2) : ℕ :=
  if c = 0 then 1 else 2

/-- Real-valued per-slot charger energy `e_c` (`1.0` for charger `0`, `2.0` for charger `1`). -/
def exampleEnergy (c : Fin 2) : ℝ :=
  (exampleEnergyNat c : ℝ)

/-- Non-degenerate concrete `StationInstance` (`Tmax = 6`, 2 batteries in 2 distinct pools/classes
with `initReady = 1`, 2 chargers with distinct energies `1.0` and `2.0`, non-constant TOU prices
`83`/`140`/`271`, and 3 swap events). -/
def exampleStation : StationInstance (Fin 2) (Fin 2) (Fin 3) (Fin 2) (Fin 2) where
  Tmax := 6
  hTmax := by decide
  batteries := Finset.univ
  chargers := Finset.univ
  events := Finset.univ
  arrival
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 4
  hArrival := by decide
  delay
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 3
  hDelay := by decide
  price := examplePrice
  hPrice := fun t _ ↦ Nat.cast_nonneg (examplePriceNat t)
  energy := exampleEnergy
  hEnergy := by
    intro c _
    fin_cases c <;> simp [exampleEnergy, exampleEnergyNat]
  initReady := fun _ ↦ 1
  hInitReady := by decide
  batteryPool := fun b ↦ b
  eventPool
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 0
  batteryClass := fun b ↦ b
  chargerClass := fun c ↦ c
  duration := fun _ _ _ ↦ 2
  hDuration := by decide
  hAdmissibleReturn := by decide

/-- The witness station has strictly non-constant time-of-use prices (`83`, `140`, `271`). -/
theorem exampleStation_prices_nonconst :
    exampleStation.price 0 ≠ exampleStation.price 2 ∧
      exampleStation.price 2 ≠ exampleStation.price 3 := by
  simp [exampleStation, examplePrice, examplePriceNat]

/-- The witness station has distinct charger slot energies (`1` and `2`). -/
theorem exampleStation_energies_distinct :
    exampleStation.energy 0 ≠ exampleStation.energy 1 := by
  simp [exampleStation, exampleEnergy, exampleEnergyNat]

/-- The witness station has two distinct battery demand pools and compatibility classes. -/
theorem exampleStation_pools_distinct :
    exampleStation.batteryPool 0 ≠ exampleStation.batteryPool 1 := by
  decide

/-- Event-to-battery assignment `y_{kb}`: battery `0` serves events `0` and `2`, while battery `1`
serves event `1`. -/
def exampleY (k : Fin 3) (b : Fin 2) : ℕ :=
  if (k = 0 ∧ b = 0) ∨ (k = 1 ∧ b = 1) ∨ (k = 2 ∧ b = 0) then 1 else 0

/-- Integer availability trajectory `A_{bt}` across epochs `0..6`. -/
def exampleANat (b : Fin 2) (t : ℕ) : ℕ :=
  if b = 0 then
    if t = 0 ∨ t = 3 ∨ t = 4 then 1 else 0
  else
    if t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 6 then 1 else 0

/-- Real-valued availability trajectory `A_{bt}` across epochs `0..6`. -/
def exampleA (b : Fin 2) (t : ℕ) : ℝ :=
  (exampleANat b t : ℝ)

/-- Waiting state trajectory `W_{bt}` (identically `0`, as each returned battery charges
immediately upon return). -/
def exampleW (_b : Fin 2) (_t : ℕ) : ℕ := 0

/-- Charging-start schedule `sigma_{kbcs}`: event `0` starts battery `0` on charger `0` at `s = 1`,
and event `1` starts battery `1` on charger `1` at `s = 2`. -/
def exampleSigma (k : Fin 3) (b : Fin 2) (c : Fin 2) (s : ℕ) : ℕ :=
  if (k = 0 ∧ b = 0 ∧ c = 0 ∧ s = 1) ∨ (k = 1 ∧ b = 1 ∧ c = 1 ∧ s = 2) then 1 else 0

/-- Slot-level charger occupancy `x_{kbct}`: battery `0` occupies charger `0` during `[1, 3)` and
battery `1` occupies charger `1` during `[2, 4)`. -/
def exampleX (k : Fin 3) (b : Fin 2) (c : Fin 2) (t : ℕ) : ℕ :=
  if (k = 0 ∧ b = 0 ∧ c = 0 ∧ (t = 1 ∨ t = 2)) ∨
      (k = 1 ∧ b = 1 ∧ c = 1 ∧ (t = 2 ∨ t = 3)) then 1 else 0

private lemma sum_fin_two {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma sum_Ico_six_nat (f : ℕ → ℕ) :
    ∑ t ∈ Finset.Ico 0 6, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have hIco : Finset.Ico 0 6 = {0, 1, 2, 3, 4, 5} := by decide
  rw [hIco]
  simp [Finset.sum_insert, add_assoc]

private lemma sum_Ico_add_two_nat (s : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.Ico s (s + 2), f t = f s + f (s + 1) := by
  have hIco : Finset.Ico s (s + 2) = {s, s + 1} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIco, Finset.sum_pair (by omega)]

private lemma example_opSlots_eq : exampleStation.opSlots = {0, 1, 2, 3, 4, 5} := by
  decide

private lemma example_compatBatteries_0 : exampleStation.compatBatteries 0 = {0} := by
  decide

private lemma example_compatBatteries_1 : exampleStation.compatBatteries 1 = {1} := by
  decide

private lemma example_compatBatteries_2 : exampleStation.compatBatteries 2 = {0} := by
  decide

private lemma example_compatChargers_0 : exampleStation.compatChargers 0 = {0} := by
  decide

private lemma example_compatChargers_1 : exampleStation.compatChargers 1 = {1} := by
  decide

private lemma example_feasiblePairs_eq :
    exampleStation.feasiblePairs = {(0, 0), (1, 1), (2, 0)} := by
  decide

private lemma example_returnJobs_eq :
    exampleStation.returnJobs = {(0, 0), (1, 1)} := by
  decide

private lemma example_feasibleStarts_000 :
    exampleStation.feasibleStarts 0 0 0 = {1, 2, 3, 4} := by
  decide

private lemma example_feasibleStarts_111 :
    exampleStation.feasibleStarts 1 1 1 = {2, 3, 4} := by
  decide

private lemma example_sameEpochService_val (b : Fin 2) (t : ℕ) (ht : t < 6) :
    exampleStation.sameEpochService b t exampleY =
      if (b = 0 ∧ (t = 0 ∨ t = 4)) ∨ (b = 1 ∧ t = 1) then 1 else 0 := by
  rw [StationInstance.sameEpochService_def]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;> decide

private lemma example_chargingComp_val (b : Fin 2) (u : ℕ) (hu : 1 ≤ u ∧ u ≤ 6) :
    exampleStation.chargingComp b u exampleSigma =
      if (b = 0 ∧ u = 3) ∨ (b = 1 ∧ u = 4) then 1 else 0 := by
  rw [StationInstance.chargingComp_def, example_returnJobs_eq]
  have hcases : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
  fin_cases b
  · dsimp only; simp only [Fin.zero_eta]
    rw [example_compatChargers_0]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · dsimp only; simp only [Fin.mk_one]
    rw [example_compatChargers_1]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma example_cumReturns_val (b : Fin 2) (t : ℕ) (ht : t ≤ 6) :
    exampleStation.cumReturns b t exampleY =
      if (b = 0 ∧ 1 ≤ t) ∨ (b = 1 ∧ 2 ≤ t) then 1 else 0 := by
  rw [StationInstance.cumReturns_def, example_feasiblePairs_eq]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;> decide

private lemma example_cumStarts_val (b : Fin 2) (t : ℕ) (ht : t ≤ 6) :
    exampleStation.cumStarts b t exampleSigma =
      if (b = 0 ∧ 1 ≤ t) ∨ (b = 1 ∧ 2 ≤ t) then 1 else 0 := by
  rw [StationInstance.cumStarts_def, example_returnJobs_eq]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  fin_cases b
  · dsimp only; simp only [Fin.zero_eta]
    rw [example_compatChargers_0]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · dsimp only; simp only [Fin.mk_one]
    rw [example_compatChargers_1]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma example_throughServiceCount_val (b : Fin 2) (t : ℕ) (ht : t ≤ 6) :
    exampleStation.throughServiceCount b t exampleY =
      if b = 0 then (if 4 ≤ t then 2 else 1) else (if 1 ≤ t then 1 else 0) := by
  rw [StationInstance.throughServiceCount_def, example_feasiblePairs_eq]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;> decide

private lemma example_chargingOcc_val (b : Fin 2) (t : ℕ) (ht : t ≤ 6) :
    exampleStation.chargingOcc b t exampleX =
      if (b = 0 ∧ (t = 1 ∨ t = 2)) ∨ (b = 1 ∧ (t = 2 ∨ t = 3)) then 1 else 0 := by
  rw [StationInstance.chargingOcc_def, example_returnJobs_eq]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  fin_cases b
  · dsimp only; simp only [Fin.zero_eta]
    rw [example_compatChargers_0]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · dsimp only; simp only [Fin.mk_one]
    rw [example_compatChargers_1]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem example_assign (k : Fin 3) :
    ∑ b ∈ exampleStation.compatBatteries k, exampleY k b = 1 := by
  fin_cases k
  · dsimp only; simp only [Fin.zero_eta]; rw [example_compatBatteries_0]; decide
  · dsimp only; simp only [Fin.mk_one]; rw [example_compatBatteries_1]; decide
  · dsimp only
    have hk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [hk2, example_compatBatteries_2]; decide

private theorem example_sameEpochService_le_A (b : Fin 2) (t : ℕ) (ht : t < 6) :
    exampleStation.sameEpochService b t exampleY ≤ exampleANat b t := by
  rw [example_sameEpochService_val b t ht]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;> decide

private theorem example_availDyn_nat (b : Fin 2) (t : ℕ) (ht : t < 6) :
    exampleANat b (t + 1) + exampleStation.sameEpochService b t exampleY =
      exampleANat b t + exampleStation.chargingComp b (t + 1) exampleSigma := by
  rw [example_sameEpochService_val b t ht,
    example_chargingComp_val b (t + 1) ⟨by omega, by omega⟩]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;> decide

private theorem example_start (kb : Fin 3 × Fin 2) (hkb : kb ∈ exampleStation.returnJobs) :
    ∑ c ∈ exampleStation.compatChargers kb.2,
      ∑ s ∈ exampleStation.feasibleStarts kb.1 kb.2 c, exampleSigma kb.1 kb.2 c s =
    exampleY kb.1 kb.2 := by
  rw [example_returnJobs_eq] at hkb
  rcases kb with ⟨k, b⟩
  fin_cases k <;> fin_cases b <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [example_compatChargers_0, Finset.sum_singleton, example_feasibleStarts_000]; decide
  · exact absurd hkb (by decide)
  · exact absurd hkb (by decide)
  · rw [example_compatChargers_1, Finset.sum_singleton, example_feasibleStarts_111]; decide
  · exact absurd hkb (by decide)
  · exact absurd hkb (by decide)

private theorem example_waitEq (b : Fin 2) (t : ℕ) (ht : t ≤ 6) :
    (exampleW b t : ℤ) =
      (exampleStation.cumReturns b t exampleY : ℤ) -
        (exampleStation.cumStarts b t exampleSigma : ℤ) := by
  rw [example_cumReturns_val b t ht, example_cumStarts_val b t ht]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;> decide

private theorem example_durationEq (kb : Fin 3 × Fin 2) (hkb : kb ∈ exampleStation.returnJobs)
    (c : Fin 2) (hc : c ∈ exampleStation.compatChargers kb.2) (t : ℕ) :
    exampleX kb.1 kb.2 c t = exampleStation.xHat exampleSigma kb.1 kb.2 c t := by
  rw [example_returnJobs_eq] at hkb
  rw [StationInstance.xHat_def]
  rcases kb with ⟨k, b⟩
  fin_cases k <;> fin_cases b <;> dsimp only at hkb hc ⊢ <;>
    simp only [Fin.zero_eta, Fin.mk_one] at hkb hc ⊢
  · rw [example_compatChargers_0] at hc
    fin_cases c <;> dsimp only at hc ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one] at hc ⊢
    · have hdur : exampleStation.duration 0 0 0 = 2 := rfl
      rw [example_feasibleStarts_000, hdur]
      unfold exampleX exampleSigma
      simp
      split_ifs <;> omega
    · exact absurd hc (by decide)
  · exact absurd hkb (by decide)
  · exact absurd hkb (by decide)
  · rw [example_compatChargers_1] at hc
    fin_cases c <;> dsimp only at hc ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one] at hc ⊢
    · exact absurd hc (by decide)
    · have hdur : exampleStation.duration 1 1 1 = 2 := rfl
      rw [example_feasibleStarts_111, hdur]
      unfold exampleX exampleSigma
      simp
      split_ifs <;> omega
  · exact absurd hkb (by decide)
  · exact absurd hkb (by decide)

private theorem example_chargerCap (c : Fin 2) (t : ℕ) :
    ∑ kb ∈ exampleStation.returnJobs.filter (fun kb ↦ c ∈ exampleStation.compatChargers kb.2),
      exampleX kb.1 kb.2 c t ≤ 1 := by
  rw [example_returnJobs_eq]
  fin_cases c <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [Finset.filter_insert, Finset.filter_singleton,
      example_compatChargers_0, example_compatChargers_1]
    unfold exampleX
    simp only [Finset.sum_boole, Nat.cast_id]
    exact le_trans (Finset.card_filter_le _ _) (by decide)
  · rw [Finset.filter_insert, Finset.filter_singleton,
      example_compatChargers_0, example_compatChargers_1]
    unfold exampleX
    simp only [Finset.sum_boole, Nat.cast_id]
    exact le_trans (Finset.card_filter_le _ _) (by decide)

private theorem example_partition_int (b : Fin 2) (t : ℕ) (ht : t ≤ 6) :
    (exampleANat b t : ℤ) - (exampleStation.sameEpochService b t exampleY : ℤ) +
      (exampleW b t : ℤ) + (exampleStation.chargingOcc b t exampleX : ℤ) =
    exampleStation.netPresence b t exampleY := by
  have ht6 : t < 6 ∨ t = 6 := by omega
  have hsame : exampleStation.sameEpochService b t exampleY =
      if (b = 0 ∧ (t = 0 ∨ t = 4)) ∨ (b = 1 ∧ t = 1) then 1 else 0 := by
    rcases ht6 with hlt | rfl
    · exact example_sameEpochService_val b t hlt
    · have hT : exampleStation.sameEpochService b 6 exampleY = 0 :=
        exampleStation.sameEpochService_Tmax b exampleY
      rw [hT]
      fin_cases b <;> decide
  rw [StationInstance.netPresence_def, hsame, example_chargingOcc_val b t ht,
    example_cumReturns_val b t ht, example_throughServiceCount_val b t ht]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;> decide

/-- Joint non-vacuity witness for Model F: `(exampleY, exampleA, exampleW, exampleSigma, exampleX)`
satisfies every constraint of `StationInstance.IsFeasibleF` on `exampleStation`. -/
theorem exampleSolF_isFeasibleF :
    exampleStation.IsFeasibleF exampleY exampleA exampleW exampleSigma exampleX where
  assign k _ := example_assign k
  serve b _ t ht := by
    rw [StationInstance.mem_opSlots] at ht
    exact Nat.cast_le.mpr (example_sameEpochService_le_A b t ht)
  init b _ := by
    change (exampleANat b 0 : ℝ) = (exampleStation.initReady b : ℝ)
    fin_cases b <;> simp [exampleANat, exampleStation]
  availDyn b _ t ht := by
    rw [StationInstance.mem_opSlots] at ht
    have hcast :
        ((exampleANat b (t + 1) + exampleStation.sameEpochService b t exampleY : ℕ) : ℝ) =
        ((exampleANat b t + exampleStation.chargingComp b (t + 1) exampleSigma : ℕ) : ℝ) :=
      congrArg Nat.cast (example_availDyn_nat b t ht)
    push_cast at hcast
    change (exampleANat b (t + 1) : ℝ) =
      (exampleANat b t : ℝ) - ((exampleStation.sameEpochService b t exampleY : ℕ) : ℝ) +
        ((exampleStation.chargingComp b (t + 1) exampleSigma : ℕ) : ℝ)
    linarith
  start kb hkb := example_start kb hkb
  waitEq b _ t ht := by
    rw [StationInstance.mem_stateEpochs] at ht
    exact example_waitEq b t ht
  durationEq kb hkb c hc t _ := example_durationEq kb hkb c hc t
  chargerCap c _ t _ := example_chargerCap c t
  partition b _ t ht := by
    rw [StationInstance.mem_stateEpochs] at ht
    have hcast :
        (((exampleANat b t : ℤ) - (exampleStation.sameEpochService b t exampleY : ℤ) +
          (exampleW b t : ℤ) + (exampleStation.chargingOcc b t exampleX : ℤ) : ℤ) : ℝ) =
        (exampleStation.netPresence b t exampleY : ℝ) :=
      congrArg Int.cast (example_partition_int b t ht)
    push_cast at hcast
    exact hcast
  yBinary kb _ := by
    rcases kb with ⟨k, b⟩
    fin_cases k <;> fin_cases b <;> decide
  availBinary b _ t _ := by
    change (exampleANat b t : ℝ) = 0 ∨ (exampleANat b t : ℝ) = 1
    have hnat : exampleANat b t = 0 ∨ exampleANat b t = 1 := by
      unfold exampleANat
      split_ifs <;> decide
    rcases hnat with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  waitBinary _ _ _ _ := by
    change 0 ≤ 1
    decide
  sigmaBinary kb _ c _ s _ := by
    unfold exampleSigma
    split_ifs <;> decide
  xBinary kb _ c _ t _ := by
    unfold exampleX
    split_ifs <;> decide

/-- Joint non-vacuity witness for Model R: `(exampleY, exampleA, exampleSigma)` satisfies every
constraint of `StationInstance.IsFeasibleR` on `exampleStation`. -/
theorem exampleSolR_isFeasibleR :
    exampleStation.IsFeasibleR exampleY exampleA exampleSigma where
  assign := exampleSolF_isFeasibleF.assign
  serve := exampleSolF_isFeasibleF.serve
  init := exampleSolF_isFeasibleF.init
  availDyn := exampleSolF_isFeasibleF.availDyn
  start := exampleSolF_isFeasibleF.start
  chargerCap c _ t _ := by
    have hcap := example_chargerCap c t
    have heq :
        ∑ kb ∈ exampleStation.returnJobs.filter
            (fun kb ↦ c ∈ exampleStation.compatChargers kb.2),
          exampleStation.xHat exampleSigma kb.1 kb.2 c t =
        ∑ kb ∈ exampleStation.returnJobs.filter
            (fun kb ↦ c ∈ exampleStation.compatChargers kb.2),
          exampleX kb.1 kb.2 c t := by
      refine Finset.sum_congr rfl fun kb hkb ↦ ?_
      rw [Finset.mem_filter] at hkb
      exact (example_durationEq kb hkb.1 c hkb.2 t).symm
    change ∑ kb ∈ exampleStation.returnJobs.filter
        (fun kb ↦ c ∈ exampleStation.compatChargers kb.2),
      exampleStation.xHat exampleSigma kb.1 kb.2 c t ≤ 1
    rw [heq]
    exact hcap
  yBinary := exampleSolF_isFeasibleF.yBinary
  sigmaBinary := exampleSolF_isFeasibleF.sigmaBinary
  availBounds b _ t ht := by
    have hbin := exampleSolF_isFeasibleF.availBinary b (Finset.mem_univ b) t ht
    change (exampleANat b t : ℝ) = 0 ∨ (exampleANat b t : ℝ) = 1 at hbin
    change 0 ≤ (exampleANat b t : ℝ) ∧ (exampleANat b t : ℝ) ≤ 1
    rcases hbin with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num

/-- Explicit numerical evaluation of the Model F charging objective on `exampleX`:
`1 * (83 + 140) + 2 * (140 + 271) = 1045`. -/
theorem exampleStation_objF_eq :
    exampleStation.objF exampleX = 1045 := by
  have hnat :
      (∑ t ∈ exampleStation.opSlots, ∑ c ∈ exampleStation.chargers,
        examplePriceNat t * exampleEnergyNat c *
          (∑ kb ∈ exampleStation.returnJobs.filter
            (fun kb ↦ c ∈ exampleStation.compatChargers kb.2),
            exampleX kb.1 kb.2 c t)) = 1045 := by
    rw [example_opSlots_eq, example_returnJobs_eq]
    decide
  rw [StationInstance.objF_def]
  have hEq :
      (∑ t ∈ exampleStation.opSlots, ∑ c ∈ exampleStation.chargers,
        exampleStation.price t * exampleStation.energy c *
          ((∑ kb ∈ exampleStation.returnJobs.filter
            (fun kb ↦ c ∈ exampleStation.compatChargers kb.2),
            exampleX kb.1 kb.2 c t : ℕ) : ℝ)) =
      ((∑ t ∈ exampleStation.opSlots, ∑ c ∈ exampleStation.chargers,
        examplePriceNat t * exampleEnergyNat c *
          (∑ kb ∈ exampleStation.returnJobs.filter
            (fun kb ↦ c ∈ exampleStation.compatChargers kb.2),
            exampleX kb.1 kb.2 c t) : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hEq, hnat]
  norm_num

/-- Explicit numerical evaluation of the Model R charging objective on `exampleSigma`:
`1 * (83 + 140) + 2 * (140 + 271) = 1045`. -/
theorem exampleStation_objR_eq :
    exampleStation.objR exampleSigma = 1045 := by
  have hnat :
      (∑ kb ∈ exampleStation.returnJobs, ∑ c ∈ exampleStation.compatChargers kb.2,
        ∑ s ∈ exampleStation.feasibleStarts kb.1 kb.2 c,
          exampleEnergyNat c *
            (∑ t ∈ Finset.Ico s (s + exampleStation.duration kb.1 kb.2 c),
              examplePriceNat t) *
            exampleSigma kb.1 kb.2 c s) = 1045 := by
    rw [example_returnJobs_eq, Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only
    rw [example_compatChargers_0, example_compatChargers_1, Finset.sum_singleton,
      Finset.sum_singleton, example_feasibleStarts_000, example_feasibleStarts_111]
    dsimp only [exampleStation]
    simp only [sum_Ico_add_two_nat]
    decide
  rw [StationInstance.objR_def]
  have hEq :
      (∑ kb ∈ exampleStation.returnJobs, ∑ c ∈ exampleStation.compatChargers kb.2,
        ∑ s ∈ exampleStation.feasibleStarts kb.1 kb.2 c,
          exampleStation.energy c *
            (∑ t ∈ Finset.Ico s (s + exampleStation.duration kb.1 kb.2 c),
              exampleStation.price t) *
            ((exampleSigma kb.1 kb.2 c s : ℕ) : ℝ)) =
      ((∑ kb ∈ exampleStation.returnJobs, ∑ c ∈ exampleStation.compatChargers kb.2,
        ∑ s ∈ exampleStation.feasibleStarts kb.1 kb.2 c,
          exampleEnergyNat c *
            (∑ t ∈ Finset.Ico s (s + exampleStation.duration kb.1 kb.2 c),
              examplePriceNat t) *
            exampleSigma kb.1 kb.2 c s : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hEq, hnat]
  norm_num

/-- Equality of the Model F and Model R charging objectives on the joint witness. -/
theorem exampleStation_objF_eq_objR :
    exampleStation.objF exampleX = exampleStation.objR exampleSigma := by
  rw [exampleStation_objF_eq, exampleStation_objR_eq]

end NonVacuityWitness

end Papers.arxiv_2607_23922
