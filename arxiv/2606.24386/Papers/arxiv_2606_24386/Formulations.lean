module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf van Lieshout, Bart van Rossum, "Line
   Planning at Scale: Models, Methods, and Insights", arXiv:2606.24386,
   https://arxiv.org/abs/2606.24386v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24386.Network
public import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks

import PaperLib.Optimization.Benders.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Tactic.Positivity

/-!
# Line Planning Formulations: CGN, PTN, PTN-BDC, PTN-FDC, and DPTN

Unified mathematical programming formulations for passenger-oriented transit line planning from
*Line Planning at Scale: Models, Methods, and Insights* (`arXiv:2606.24386`, Sections 3 and 4):

## Main declarations

- **Shared line-plan constraints (`eq:frequency`, `eq:linking`, `eq:budget`)**:
  `IsLinePlanFeasible`, `isLinePlanFeasible_zero`.
- **Change-and-Go Network (`CGN`)**: `CGNRoute`, `cgnRouteFinset`, `cgnObj`, `IsCGNCapacity`,
  `IsCGNRoutingFeasible`, `IsCGNFeasible`, `cgnOptVal`, `cgnEvalOptVal`, and `isCGNFeasible_zero`.
- **PTN model (`PTN`)**: `PTNRoute`, `ptnRouteFinset`, `ptnRouteUsesEdge`, `ptnObj`,
  `IsPTNFeasible`, `ptnOptVal`.
- **Direct connection models (`PTN-BDC` and `PTN-FDC`)**: `SupportsDirectRoute`,
  `directSupportingLines`, `IsDirectRoute`, `directLineSetsAtEdge`, `IsBasicDirectCapacity`,
  `ptnDCObj`, `IsPTNBDCFeasible`, `ptnBDCOptVal`, `IsDirectRealizable`, `IsPTNFDCFeasible`,
  `ptnFDCOptVal`, and equivalence between unaggregated and aggregated basic direct connection
  constraints (`isBasicDirectCapacity_iff_unaggregated`).
- **Direction-Expanded PTN (`DPTN`)**: `dptnRouteFinset`, `dptnObj`, `IsDPTNFeasible`,
  `dptnOptVal`.
- **Universal feasibility, boundedness, and restricted route-set monotonicity**: nonnegativity and
  `BddBelow` lemmas for all five models plus monotonicity under restricting candidate route sets
  (`le_optVal_of_subset` results for `PTN`, `PTN-BDC`, `DPTN`, and `CGN`).

## Source correspondence

- `Sections/3Formulation.tex` (`eq:demand`–`eq:budget`): `IsLinePlanFeasible`, `IsCGNFeasible`,
  `cgnObj`, `cgnOptVal`.
- `Sections/4Models.tex` (Section 4): `cgnEvalOptVal`, `IsPTNFeasible`, `ptnOptVal`,
  `SupportsDirectRoute`, `directSupportingLines`, `IsDirectRoute`, `directLineSetsAtEdge`,
  `isBasicDirectCapacity_iff_unaggregated`, `IsPTNBDCFeasible`, `ptnBDCOptVal`,
  `IsDirectRealizable`, `IsPTNFDCFeasible`, `ptnFDCOptVal`, `IsDPTNFeasible`, `dptnOptVal`, and
  restricted route-set monotonicity (Section 4.3).

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### Shared line-plan constraints (`eq:frequency`–`eq:budget`) -/

section LinePlan

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Real-valued `{0, 1}` activation indicator for a Boolean line activation choice. -/
def boolIndicator (b : Bool) : ℝ := if b then 1 else 0

lemma boolIndicator_def (b : Bool) : boolIndicator b = if b then 1 else 0 := rfl

@[simp, grind =] lemma boolIndicator_true : boolIndicator true = 1 := rfl

@[simp, grind =] lemma boolIndicator_false : boolIndicator false = 0 := rfl

theorem boolIndicator_nonneg (b : Bool) : 0 ≤ boolIndicator b := by
  cases b <;> norm_num

theorem boolIndicator_le_one (b : Bool) : boolIndicator b ≤ 1 := by
  cases b <;> norm_num

/-- Shared line-plan feasibility (`eq:frequency`, `eq:linking`, `eq:budget`) for integer line
frequencies `y : L → ℕ` and binary line activations `z : L → Bool`. -/
def IsLinePlanFeasible [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (y : L → ℕ) (z : L → Bool) : Prop :=
  (∀ c : inst.ptn.edgeSet, ∑ ℓ ∈ inst.linesOnEdge c, (y ℓ : ℝ) ≤ inst.maxFreq c) ∧
  (∀ ℓ : L, (y ℓ : ℝ) ≤ inst.maxLineFreq ℓ * boolIndicator (z ℓ)) ∧
  (∑ ℓ : L, (inst.varCost ℓ * (y ℓ : ℝ) + inst.fixCost ℓ * boolIndicator (z ℓ)) ≤ inst.budget)

lemma isLinePlanFeasible_def [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (y : L → ℕ) (z : L → Bool) :
    IsLinePlanFeasible inst y z =
      ((∀ c : inst.ptn.edgeSet, ∑ ℓ ∈ inst.linesOnEdge c, (y ℓ : ℝ) ≤ inst.maxFreq c) ∧
      (∀ ℓ : L, (y ℓ : ℝ) ≤ inst.maxLineFreq ℓ * boolIndicator (z ℓ)) ∧
      (∑ ℓ : L, (inst.varCost ℓ * (y ℓ : ℝ) + inst.fixCost ℓ * boolIndicator (z ℓ)) ≤
        inst.budget)) := rfl

@[simp, grind =]
lemma isLinePlanFeasible_iff [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (y : L → ℕ) (z : L → Bool) :
    IsLinePlanFeasible inst y z ↔
      (∀ c : inst.ptn.edgeSet, ∑ ℓ ∈ inst.linesOnEdge c, (y ℓ : ℝ) ≤ inst.maxFreq c) ∧
      (∀ ℓ : L, (y ℓ : ℝ) ≤ inst.maxLineFreq ℓ * boolIndicator (z ℓ)) ∧
      (∑ ℓ : L, (inst.varCost ℓ * (y ℓ : ℝ) + inst.fixCost ℓ * boolIndicator (z ℓ)) ≤
        inst.budget) := Iff.rfl

end LinePlan

section LinePlanProj

variable {S : Type u} {L : Type v} {OD : Type w} {inst : LinePlanningInstance S L OD}

/-- Connection frequency cap (`eq:frequency`) implied by `IsLinePlanFeasible`. -/
theorem IsLinePlanFeasible.freq_le [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    {y : L → ℕ} {z : L → Bool} (h : IsLinePlanFeasible inst y z) (c : inst.ptn.edgeSet) :
    ∑ ℓ ∈ inst.linesOnEdge c, (y ℓ : ℝ) ≤ inst.maxFreq c := h.1 c

/-- Frequency–activation linking constraint (`eq:linking`) implied by `IsLinePlanFeasible`. -/
theorem IsLinePlanFeasible.link_le [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    {y : L → ℕ} {z : L → Bool} (h : IsLinePlanFeasible inst y z) (ℓ : L) :
    (y ℓ : ℝ) ≤ inst.maxLineFreq ℓ * boolIndicator (z ℓ) := h.2.1 ℓ

/-- Operating budget constraint (`eq:budget`) implied by `IsLinePlanFeasible`. -/
theorem IsLinePlanFeasible.budget_le [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    {y : L → ℕ} {z : L → Bool} (h : IsLinePlanFeasible inst y z) :
    ∑ ℓ : L, (inst.varCost ℓ * (y ℓ : ℝ) + inst.fixCost ℓ * boolIndicator (z ℓ)) ≤
      inst.budget := h.2.2

/-- If line `ℓ` is not activated (`z ℓ = false`), then `IsLinePlanFeasible` forces `y ℓ = 0`. -/
theorem IsLinePlanFeasible.eq_zero_of_false [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    {y : L → ℕ} {z : L → Bool} (h : IsLinePlanFeasible inst y z) {ℓ : L} (hz : z ℓ = false) :
    y ℓ = 0 := by
  have hlink := h.link_le ℓ
  rw [hz, boolIndicator_false, mul_zero] at hlink
  exact Nat.cast_eq_zero.mp (le_antisymm hlink (Nat.cast_nonneg _))

end LinePlanProj

section LinePlanZero

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Operating no lines (`y = 0`, `z = false`) is always line-plan feasible. -/
theorem isLinePlanFeasible_zero [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet] :
    IsLinePlanFeasible inst (fun _ ↦ 0) (fun _ ↦ false) := by
  refine ⟨fun c ↦ ?_, fun ℓ ↦ ?_, ?_⟩
  · simpa using inst.maxFreq_nonneg c
  · simp
  · simpa using inst.budget_nonneg

end LinePlanZero

/-! ### Change-and-Go Network (`CGN`) formulation (`eq:demand`–`eq:budget`) -/

section CGNModel

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Type of feasible CGN passenger routes `p ∈ \mathcal{P}_k` for OD pair `k`. -/
abbrev CGNRoute (k : OD) : Type (max u v) :=
  TauCeti.SimplePath (CGNHom inst) (.station (inst.origin k)) (.station (inst.dest k))

/-- Canonical running arrow in the CGN associated with line `ℓ` and dart `d ∈ (inst.line ℓ).darts`.
-/
def cgnRunArrow (ℓ : L) (d : inst.ptn.Dart) (hd : d ∈ (inst.line ℓ).darts) :
    Σ a b : CGNVertex inst, CGNHom inst a b :=
  ⟨.travel ℓ d.fst (DirectedLine.fst_mem_support_of_mem_darts hd),
   .travel ℓ d.snd (DirectedLine.snd_mem_support_of_mem_darts hd),
   CGNHom.run ℓ d hd⟩

lemma cgnRunArrow_def (ℓ : L) (d : inst.ptn.Dart) (hd : d ∈ (inst.line ℓ).darts) :
    cgnRunArrow inst ℓ d hd =
      ⟨.travel ℓ d.fst (DirectedLine.fst_mem_support_of_mem_darts hd),
       .travel ℓ d.snd (DirectedLine.snd_mem_support_of_mem_darts hd),
       CGNHom.run ℓ d hd⟩ := rfl

/-- Finite set of all CGN simple routes `\mathcal{P}_k` for OD pair `k`. -/
noncomputable def cgnRouteFinset [Finite S] [Finite L] (k : OD) : Finset (CGNRoute inst k) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype L := Fintype.ofFinite L
  exact TauCeti.simplePathFinset (CGNHom inst) (.station (inst.origin k)) (.station (inst.dest k))

lemma mem_cgnRouteFinset [Finite S] [Finite L] {k : OD} (p : CGNRoute inst k) :
    p ∈ cgnRouteFinset inst k := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype L := Fintype.ofFinite L
  exact TauCeti.mem_simplePathFinset p

/-- Total passenger travel time and unserved demand penalty objective of the `CGN` model. -/
noncomputable def cgnObj [Finite S] [Finite L] [Fintype OD]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) : ℝ :=
  ∑ k : OD, ∑ p ∈ cgnRouteFinset inst k, cgnRouteTime inst p * x k p +
    ∑ k : OD, inst.penalty k * u k

lemma cgnObj_def [Finite S] [Finite L] [Fintype OD]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) :
    cgnObj inst x u =
      ∑ k : OD, ∑ p ∈ cgnRouteFinset inst k, cgnRouteTime inst p * x k p +
        ∑ k : OD, inst.penalty k * u k := rfl

/-- Per-arc capacity constraints (`eq:capacity`) on all CGN running arcs `\mathcal{A}^R`. -/
def IsCGNCapacity [Finite S] [Finite L] [Fintype OD]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (y : L → ℕ) : Prop := by
  classical
  exact ∀ (a : Σ u v : CGNVertex inst, CGNHom inst u v), CGNHom.isRunning a.2.2 →
    ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
      ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
        inst.lineCap ℓ * (y ℓ : ℝ)

lemma isCGNCapacity_def [Finite S] [Finite L] [Fintype OD]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (y : L → ℕ) :
    IsCGNCapacity inst x y =
      (by classical
        exact ∀ (a : Σ u v : CGNVertex inst, CGNHom inst u v), CGNHom.isRunning a.2.2 →
          ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
            ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
              inst.lineCap ℓ * (y ℓ : ℝ)) := rfl

/-- Equivalent characterization of `IsCGNCapacity` indexed explicitly by lines `ℓ` and their
darts `d ∈ (inst.line ℓ).darts`. -/
theorem isCGNCapacity_iff_forall_run [Finite S] [Finite L] [Fintype OD]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (y : L → ℕ) :
    IsCGNCapacity inst x y ↔
      by classical
      exact ∀ (ℓ : L) (d : inst.ptn.Dart) (hd : d ∈ (inst.line ℓ).darts),
        ∑ k : OD,
          ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ cgnRunArrow inst ℓ d hd ∈ p.1.arrows),
            x k p ≤
          inst.lineCap ℓ * (y ℓ : ℝ) := by
  classical
  constructor
  · intro h ℓ d hd
    have h' := h (cgnRunArrow inst ℓ d hd) (CGNHom.isRunning_run ℓ d hd) ℓ
      (CGNHom.arcLine_run ℓ d hd)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl)) h'
    exact Finset.filter_congr_decidable _ _ _
  · intro h a ha ℓ hline
    rcases a with ⟨u, v, e⟩
    obtain ⟨ℓ', d, hd, rfl, rfl, hline', -⟩ := CGNHom.exists_run_of_isRunning e ha
    have hℓ : ℓ' = ℓ := Option.some.inj (hline'.symm.trans hline)
    subst hℓ
    have heq :
        (⟨CGNVertex.travel ℓ' d.fst (DirectedLine.fst_mem_support_of_mem_darts hd),
          CGNVertex.travel ℓ' d.snd (DirectedLine.snd_mem_support_of_mem_darts hd),
          e⟩ : Σ u v : CGNVertex inst, CGNHom inst u v) =
          cgnRunArrow inst ℓ' d hd := by
      rw [cgnRunArrow_def]
      congr 1
    have h' := h ℓ' d hd
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) h'
    simp only [heq]

/-- Passenger routing feasibility on the CGN for a fixed line frequency vector `y`
(`eq:demand`–`eq:capacity` and nonnegativity). -/
def IsCGNRoutingFeasible [Finite S] [Finite L] [Fintype OD]
    (y : L → ℕ) (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) : Prop :=
  (∀ k p, 0 ≤ x k p) ∧
  (∀ k, 0 ≤ u k) ∧
  (∀ k : OD, inst.demand k ≤ ∑ p ∈ cgnRouteFinset inst k, x k p + u k) ∧
  IsCGNCapacity inst x y

lemma isCGNRoutingFeasible_def [Finite S] [Finite L] [Fintype OD]
    (y : L → ℕ) (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) :
    IsCGNRoutingFeasible inst y x u =
      ((∀ k p, 0 ≤ x k p) ∧
      (∀ k, 0 ≤ u k) ∧
      (∀ k : OD, inst.demand k ≤ ∑ p ∈ cgnRouteFinset inst k, x k p + u k) ∧
      IsCGNCapacity inst x y) := rfl

@[simp, grind =]
lemma isCGNRoutingFeasible_iff [Finite S] [Finite L] [Fintype OD]
    (y : L → ℕ) (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) :
    IsCGNRoutingFeasible inst y x u ↔
      (∀ k p, 0 ≤ x k p) ∧
      (∀ k, 0 ≤ u k) ∧
      (∀ k : OD, inst.demand k ≤ ∑ p ∈ cgnRouteFinset inst k, x k p + u k) ∧
      IsCGNCapacity inst x y := Iff.rfl

/-- Full feasibility of `(x, u, y, z)` in the `CGN` model (`eq:demand`–`eq:budget`). -/
def IsCGNFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) : Prop :=
  IsCGNRoutingFeasible inst y x u ∧ IsLinePlanFeasible inst y z

lemma isCGNFeasible_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) :
    IsCGNFeasible inst x u y z =
      (IsCGNRoutingFeasible inst y x u ∧ IsLinePlanFeasible inst y z) := rfl

@[simp, grind =]
lemma isCGNFeasible_iff [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) :
    IsCGNFeasible inst x u y z ↔
      IsCGNRoutingFeasible inst y x u ∧ IsLinePlanFeasible inst y z := Iff.rfl

/-- Restricted `CGN` routing feasibility using only a subset `Pbar k ⊆ cgnRouteFinset inst k` of
passenger routes (for restricted route-set comparison and column generation). -/
def IsRestrictedCGNFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (Pbar : ∀ k : OD, Finset (CGNRoute inst k))
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) : Prop :=
  IsCGNFeasible inst x u y z ∧ ∀ k p, p ∉ Pbar k → x k p = 0

lemma isRestrictedCGNFeasible_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (Pbar : ∀ k : OD, Finset (CGNRoute inst k))
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) :
    IsRestrictedCGNFeasible inst Pbar x u y z =
      (IsCGNFeasible inst x u y z ∧ ∀ k p, p ∉ Pbar k → x k p = 0) := rfl

/-- Optimal objective value `z(\texttt{CGN})` of the `CGN` model. -/
noncomputable def cgnOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : ℝ :=
  sInf { obj | ∃ x u y z, IsCGNFeasible inst x u y z ∧ obj = cgnObj inst x u }

lemma cgnOptVal_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    cgnOptVal inst =
      sInf { obj | ∃ x u y z, IsCGNFeasible inst x u y z ∧ obj = cgnObj inst x u } := rfl

/-- Optimal objective value of `CGN` over a restricted route set `Pbar`. -/
noncomputable def cgnRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) : ℝ :=
  sInf { obj | ∃ x u y z, IsRestrictedCGNFeasible inst Pbar x u y z ∧ obj = cgnObj inst x u }

lemma cgnRestrictedOptVal_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) :
    cgnRestrictedOptVal inst Pbar =
      sInf { obj | ∃ x u y z,
        IsRestrictedCGNFeasible inst Pbar x u y z ∧ obj = cgnObj inst x u } := rfl

/-- Standard CGN evaluation objective for a fixed line plan frequency vector `y`
(Section 4, line 15). -/
noncomputable def cgnEvalOptVal [Finite S] [Finite L] [Fintype OD] (y : L → ℕ) : ℝ :=
  sInf { obj | ∃ x u, IsCGNRoutingFeasible inst y x u ∧ obj = cgnObj inst x u }

lemma cgnEvalOptVal_def [Finite S] [Finite L] [Fintype OD] (y : L → ℕ) :
    cgnEvalOptVal inst y =
      sInf { obj | ∃ x u, IsCGNRoutingFeasible inst y x u ∧ obj = cgnObj inst x u } := rfl

/-- Zero flow with all demand unserved is always feasible for CGN routing at any `y`. -/
theorem isCGNRoutingFeasible_zero [Finite S] [Finite L] [Fintype OD] (y : L → ℕ) :
    IsCGNRoutingFeasible inst y (fun _ _ ↦ 0) inst.demand := by
  classical
  refine ⟨fun _ _ ↦ le_rfl, inst.demand_nonneg, fun k ↦ ?_, fun a _ ℓ _ ↦ ?_⟩
  · simp
  · simpa using mul_nonneg (inst.lineCap_nonneg ℓ) (Nat.cast_nonneg _)

/-- Zero flow, zero line frequencies, and full unserved demand is always `CGN`-feasible. -/
theorem isCGNFeasible_zero [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    IsCGNFeasible inst (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ false) :=
  ⟨isCGNRoutingFeasible_zero inst _, isLinePlanFeasible_zero inst⟩

/-- Zero flow, zero line frequencies, and full unserved demand is feasible in any restricted `CGN`
model. -/
theorem isRestrictedCGNFeasible_zero [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) :
    IsRestrictedCGNFeasible inst Pbar (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ false) :=
  ⟨isCGNFeasible_zero inst, fun _ _ _ ↦ rfl⟩

/-- Any nonnegative CGN passenger flow and unserved demand has nonnegative `cgnObj`. -/
theorem cgnObj_nonneg [Finite S] [Finite L] [Fintype OD]
    {x : ∀ k : OD, CGNRoute inst k → ℝ} {u : OD → ℝ}
    (hx : ∀ k p, 0 ≤ x k p) (hu : ∀ k, 0 ≤ u k) :
    0 ≤ cgnObj inst x u := by
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun p _ ↦ ?_)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inst.penalty_nonneg k) (hu k))
  exact mul_nonneg (cgnRouteTime_nonneg inst p) (hx k p)

theorem bddBelow_cgnObj [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    BddBelow { obj | ∃ x u y z, IsCGNFeasible inst x u y z ∧ obj = cgnObj inst x u } := by
  refine ⟨0, ?_⟩
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact cgnObj_nonneg inst h.1.1 h.1.2.1

theorem bddBelow_cgnEvalObj [Finite S] [Finite L] [Fintype OD] (y : L → ℕ) :
    BddBelow { obj | ∃ x u, IsCGNRoutingFeasible inst y x u ∧ obj = cgnObj inst x u } := by
  refine ⟨0, ?_⟩
  rintro obj ⟨x, u, h, rfl⟩
  exact cgnObj_nonneg inst h.1 h.2.1

theorem cgnOptVal_nonneg [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : 0 ≤ cgnOptVal inst := by
  refine le_csInf ⟨_, _, _, _, _, isCGNFeasible_zero inst, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact cgnObj_nonneg inst h.1.1 h.1.2.1

theorem cgnOptVal_le_of_feasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {x : ∀ k : OD, CGNRoute inst k → ℝ} {u : OD → ℝ}
    {y : L → ℕ} {z : L → Bool} (h : IsCGNFeasible inst x u y z) :
    cgnOptVal inst ≤ cgnObj inst x u :=
  csInf_le (bddBelow_cgnObj inst) ⟨x, u, y, z, h, rfl⟩

theorem cgnOptVal_le_cgnEvalOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {y : L → ℕ} {z : L → Bool} (hz : IsLinePlanFeasible inst y z) :
    cgnOptVal inst ≤ cgnEvalOptVal inst y := by
  refine le_csInf ⟨_, _, _, isCGNRoutingFeasible_zero inst y, rfl⟩ ?_
  rintro obj ⟨x, u, h, rfl⟩
  exact cgnOptVal_le_of_feasible inst ⟨h, hz⟩

/-- Restricting the CGN route set never decreases the optimal objective value. -/
theorem cgnOptVal_le_cgnRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) :
    cgnOptVal inst ≤ cgnRestrictedOptVal inst Pbar := by
  refine le_csInf ⟨_, _, _, _, _, isRestrictedCGNFeasible_zero inst Pbar, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact cgnOptVal_le_of_feasible inst h.1

/-- Monotonicity of `cgnRestrictedOptVal` under route-set inclusion (`Pbar₁ ⊆ Pbar₂`). -/
theorem cgnRestrictedOptVal_antitone [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {Pbar₁ Pbar₂ : ∀ k : OD, Finset (CGNRoute inst k)}
    (hsub : ∀ k, Pbar₁ k ⊆ Pbar₂ k) :
    cgnRestrictedOptVal inst Pbar₂ ≤ cgnRestrictedOptVal inst Pbar₁ := by
  refine le_csInf ⟨_, _, _, _, _, isRestrictedCGNFeasible_zero inst Pbar₁, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, ⟨hfeas, hsupp⟩, rfl⟩
  refine csInf_le ⟨0, ?_⟩ ⟨x, u, y, z, ⟨hfeas, fun k p hp ↦ hsupp k p fun h1 ↦ hp (hsub k h1)⟩, rfl⟩
  rintro _ ⟨x', u', _, _, ⟨h', _⟩, rfl⟩
  exact cgnObj_nonneg inst h'.1.1 h'.1.2.1

end CGNModel

/-! ### PTN formulation (`PTN`, Section 4.1) -/

section PTNModel

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Type of feasible PTN passenger routes `r ∈ \mathcal{R}_k` for OD pair `k`. -/
abbrev PTNRoute (k : OD) : Type u :=
  inst.ptn.Path (inst.origin k) (inst.dest k)

/-- Every `PTNRoute inst k` is finite whenever the station set `S` is finite. -/
theorem finite_ptnRoute [Finite S] (k : OD) : Finite (PTNRoute inst k) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : DecidableRel inst.ptn.Adj := Classical.decRel _
  infer_instance

/-- Finite set of all PTN simple routes `\mathcal{R}_k` for OD pair `k`. -/
noncomputable def ptnRouteFinset [Finite S] (k : OD) : Finset (PTNRoute inst k) := by
  classical
  let _ := finite_ptnRoute inst k
  exact @Finset.univ (PTNRoute inst k) (Fintype.ofFinite (PTNRoute inst k))

lemma mem_ptnRouteFinset [Finite S] {k : OD} (r : PTNRoute inst k) :
    r ∈ ptnRouteFinset inst k := by
  classical
  let _ := finite_ptnRoute inst k
  exact @Finset.mem_univ (PTNRoute inst k) (Fintype.ofFinite (PTNRoute inst k)) r

/-- Predicate expressing that PTN route `r` traverses connection `c`. -/
def ptnRouteUsesEdge {k : OD} (r : PTNRoute inst k) (c : inst.ptn.edgeSet) : Prop :=
  c.1 ∈ (r : inst.ptn.Walk (inst.origin k) (inst.dest k)).edges

lemma ptnRouteUsesEdge_def {k : OD} (r : PTNRoute inst k) (c : inst.ptn.edgeSet) :
    ptnRouteUsesEdge inst r c =
      (c.1 ∈ (r : inst.ptn.Walk (inst.origin k) (inst.dest k)).edges) := rfl

instance instDecidablePtnRouteUsesEdge [DecidableEq S] {k : OD} (r : PTNRoute inst k) :
    DecidablePred (ptnRouteUsesEdge inst r) :=
  fun c ↦ inferInstanceAs
    (Decidable (c.1 ∈ (r : inst.ptn.Walk (inst.origin k) (inst.dest k)).edges))

/-- Total passenger travel time and unserved demand penalty objective of the `PTN` model. -/
noncomputable def ptnObj [Finite S] [Fintype OD]
    (x : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) : ℝ :=
  ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k, inst.ptnPathTime r * x k r +
    ∑ k : OD, inst.penalty k * u k

lemma ptnObj_def [Finite S] [Fintype OD] (x : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) :
    ptnObj inst x u =
      ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k, inst.ptnPathTime r * x k r +
        ∑ k : OD, inst.penalty k * u k := rfl

/-- Full feasibility of `(x, u, y, z)` in the `PTN` model (Section 4.1). -/
def IsPTNFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) : Prop :=
  (∀ k r, 0 ≤ x k r) ∧
  (∀ k, 0 ≤ u k) ∧
  (∀ k : OD, inst.demand k ≤ ∑ r ∈ ptnRouteFinset inst k, x k r + u k) ∧
  (∀ c : inst.ptn.edgeSet,
    ∑ k : OD, ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x k r ≤
      ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ)) ∧
  IsLinePlanFeasible inst y z

lemma isPTNFeasible_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) :
    IsPTNFeasible inst x u y z =
      ((∀ k r, 0 ≤ x k r) ∧
      (∀ k, 0 ≤ u k) ∧
      (∀ k : OD, inst.demand k ≤ ∑ r ∈ ptnRouteFinset inst k, x k r + u k) ∧
      (∀ c : inst.ptn.edgeSet,
        ∑ k : OD, ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
          x k r ≤ ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ)) ∧
      IsLinePlanFeasible inst y z) := rfl

@[simp, grind =]
lemma isPTNFeasible_iff [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) :
    IsPTNFeasible inst x u y z ↔
      (∀ k r, 0 ≤ x k r) ∧
      (∀ k, 0 ≤ u k) ∧
      (∀ k : OD, inst.demand k ≤ ∑ r ∈ ptnRouteFinset inst k, x k r + u k) ∧
      (∀ c : inst.ptn.edgeSet,
        ∑ k : OD, ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
          x k r ≤ ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ)) ∧
      IsLinePlanFeasible inst y z := Iff.rfl

/-- Restricted `PTN` feasibility over a subset `Rbar k ⊆ ptnRouteFinset inst k` of candidate
routes. -/
def IsRestrictedPTNFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k))
    (x : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) : Prop :=
  IsPTNFeasible inst x u y z ∧ ∀ k r, r ∉ Rbar k → x k r = 0

lemma isRestrictedPTNFeasible_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k))
    (x : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) :
    IsRestrictedPTNFeasible inst Rbar x u y z =
      (IsPTNFeasible inst x u y z ∧ ∀ k r, r ∉ Rbar k → x k r = 0) := rfl

/-- Optimal objective value `z(\texttt{PTN})` of the `PTN` model. -/
noncomputable def ptnOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : ℝ :=
  sInf { obj | ∃ x u y z, IsPTNFeasible inst x u y z ∧ obj = ptnObj inst x u }

lemma ptnOptVal_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    ptnOptVal inst =
      sInf { obj | ∃ x u y z, IsPTNFeasible inst x u y z ∧ obj = ptnObj inst x u } := rfl

/-- Optimal objective value of `PTN` over a restricted route set `Rbar`. -/
noncomputable def ptnRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k)) : ℝ :=
  sInf { obj | ∃ x u y z, IsRestrictedPTNFeasible inst Rbar x u y z ∧ obj = ptnObj inst x u }

lemma ptnRestrictedOptVal_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k)) :
    ptnRestrictedOptVal inst Rbar =
      sInf { obj | ∃ x u y z,
        IsRestrictedPTNFeasible inst Rbar x u y z ∧ obj = ptnObj inst x u } := rfl

theorem isPTNFeasible_zero [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    IsPTNFeasible inst (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ false) := by
  refine ⟨fun _ _ ↦ le_rfl, inst.demand_nonneg, fun k ↦ ?_, fun c ↦ ?_,
    isLinePlanFeasible_zero inst⟩
  · simp
  · simp

theorem isRestrictedPTNFeasible_zero [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k)) :
    IsRestrictedPTNFeasible inst Rbar (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ false) :=
  ⟨isPTNFeasible_zero inst, fun _ _ _ ↦ rfl⟩

theorem ptnObj_nonneg [Finite S] [Fintype OD] {x : ∀ k : OD, PTNRoute inst k → ℝ} {u : OD → ℝ}
    (hx : ∀ k r, 0 ≤ x k r) (hu : ∀ k, 0 ≤ u k) : 0 ≤ ptnObj inst x u := by
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦ ?_)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inst.penalty_nonneg k) (hu k))
  exact mul_nonneg (inst.ptnPathTime_nonneg r) (hx k r)

theorem bddBelow_ptnObj [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    BddBelow { obj | ∃ x u y z, IsPTNFeasible inst x u y z ∧ obj = ptnObj inst x u } := by
  refine ⟨0, ?_⟩
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact ptnObj_nonneg inst h.1 h.2.1

theorem ptnOptVal_nonneg [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : 0 ≤ ptnOptVal inst := by
  refine le_csInf ⟨_, _, _, _, _, isPTNFeasible_zero inst, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact ptnObj_nonneg inst h.1 h.2.1

theorem ptnOptVal_le_of_feasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {x : ∀ k : OD, PTNRoute inst k → ℝ} {u : OD → ℝ}
    {y : L → ℕ} {z : L → Bool} (h : IsPTNFeasible inst x u y z) :
    ptnOptVal inst ≤ ptnObj inst x u :=
  csInf_le (bddBelow_ptnObj inst) ⟨x, u, y, z, h, rfl⟩

theorem ptnOptVal_le_ptnRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k)) :
    ptnOptVal inst ≤ ptnRestrictedOptVal inst Rbar := by
  refine le_csInf ⟨_, _, _, _, _, isRestrictedPTNFeasible_zero inst Rbar, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact ptnOptVal_le_of_feasible inst h.1

theorem ptnRestrictedOptVal_antitone [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {Rbar₁ Rbar₂ : ∀ k : OD, Finset (PTNRoute inst k)}
    (hsub : ∀ k, Rbar₁ k ⊆ Rbar₂ k) :
    ptnRestrictedOptVal inst Rbar₂ ≤ ptnRestrictedOptVal inst Rbar₁ := by
  refine le_csInf ⟨_, _, _, _, _, isRestrictedPTNFeasible_zero inst Rbar₁, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, ⟨hfeas, hsupp⟩, rfl⟩
  refine csInf_le ⟨0, ?_⟩ ⟨x, u, y, z, ⟨hfeas, fun k r hr ↦ hsupp k r fun h1 ↦ hr (hsub k h1)⟩, rfl⟩
  rintro _ ⟨x', u', _, _, ⟨h', _⟩, rfl⟩
  exact ptnObj_nonneg inst h'.1 h'.2.1

end PTNModel

/-! ### Direct Connection Models (`PTN-BDC` and `PTN-FDC`, Section 4.1.1) -/

section PTNDCModel

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Line `ℓ` supports PTN route `r` as a direct connection without transfer (`r ∈ \mathcal{R}^0`
with `ℓ ∈ \mathcal{L}_r`) iff `r` is a contiguous subwalk of `(inst.line ℓ).walk`. -/
def SupportsDirectRoute {k : OD} (ℓ : L) (r : PTNRoute inst k) : Prop :=
  (r : inst.ptn.Walk (inst.origin k) (inst.dest k)).IsSubwalk (inst.line ℓ).walk

lemma supportsDirectRoute_def {k : OD} (ℓ : L) (r : PTNRoute inst k) :
    SupportsDirectRoute inst ℓ r =
      (r : inst.ptn.Walk (inst.origin k) (inst.dest k)).IsSubwalk (inst.line ℓ).walk := rfl

@[simp, grind =]
lemma supportsDirectRoute_iff {k : OD} (ℓ : L) (r : PTNRoute inst k) :
    SupportsDirectRoute inst ℓ r ↔
      (r : inst.ptn.Walk (inst.origin k) (inst.dest k)).IsSubwalk (inst.line ℓ).walk := Iff.rfl

theorem SupportsDirectRoute.usesEdge {inst : LinePlanningInstance S L OD} {k : OD} {ℓ : L}
    {r : PTNRoute inst k} (h : SupportsDirectRoute inst ℓ r) {c : inst.ptn.edgeSet}
    (hc : ptnRouteUsesEdge inst r c) :
    (inst.line ℓ).usesEdge c :=
  h.edges_subset hc

/-- Finite set `\mathcal{L}_r` of candidate lines supporting direct route `r`. -/
noncomputable def directSupportingLines [Fintype L] {k : OD} (r : PTNRoute inst k) : Finset L := by
  classical
  exact Finset.univ.filter fun ℓ ↦ SupportsDirectRoute inst ℓ r

lemma mem_directSupportingLines_iff [Fintype L] {k : OD} {r : PTNRoute inst k} {ℓ : L} :
    ℓ ∈ directSupportingLines inst r ↔ SupportsDirectRoute inst ℓ r := by
  classical
  simp [directSupportingLines]

/-- Predicate expressing that PTN route `r` is a direct connection route (`r ∈ \mathcal{R}^0_k`),
i.e., supported by at least one candidate line without transfers. -/
def IsDirectRoute {k : OD} (r : PTNRoute inst k) : Prop :=
  ∃ ℓ : L, SupportsDirectRoute inst ℓ r

lemma isDirectRoute_def {k : OD} (r : PTNRoute inst k) :
    IsDirectRoute inst r = (∃ ℓ : L, SupportsDirectRoute inst ℓ r) := rfl

theorem isDirectRoute_iff_nonempty [Fintype L] {k : OD} (r : PTNRoute inst k) :
    IsDirectRoute inst r ↔ (directSupportingLines inst r).Nonempty := by
  simp [IsDirectRoute, Finset.Nonempty, mem_directSupportingLines_iff]

/-- Finite set `\mathcal{R}^0_k` of all direct connection routes for OD pair `k`. -/
noncomputable def ptnDirectRouteFinset [Finite S] (k : OD) : Finset (PTNRoute inst k) := by
  classical
  exact (ptnRouteFinset inst k).filter fun r ↦ IsDirectRoute inst r

@[simp]
lemma mem_ptnDirectRouteFinset_iff [Finite S] {k : OD} {r : PTNRoute inst k} :
    r ∈ ptnDirectRouteFinset inst k ↔ IsDirectRoute inst r := by
  classical
  simp [ptnDirectRouteFinset, mem_ptnRouteFinset]

/-- Collection `\mathbf{L}(c) = \{\mathcal{L}_r : r \in \mathcal{R}^0(c)\}` of distinct
supporting line sets for direct routes traversing connection `c`. -/
noncomputable def directLineSetsAtEdge [Finite S] [Fintype L] [Fintype OD]
    (c : inst.ptn.edgeSet) : Finset (Finset L) := by
  classical
  exact Finset.univ.biUnion fun k : OD ↦
    ((ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c)).image
      (fun r ↦ directSupportingLines inst r)

lemma mem_directLineSetsAtEdge_iff [Finite S] [Fintype L] [Fintype OD]
    (c : inst.ptn.edgeSet) (Lset : Finset L) :
    Lset ∈ directLineSetsAtEdge inst c ↔
      ∃ (k : OD) (r : PTNRoute inst k),
        IsDirectRoute inst r ∧ ptnRouteUsesEdge inst r c ∧
          directSupportingLines inst r = Lset := by
  classical
  simp [directLineSetsAtEdge, and_assoc]

/-- Aggregate connection capacity plus aggregated basic direct connection constraints (`eq:direct`)
for `(x0, x1, y)`. -/
def IsBasicDirectCapacity [DecidableEq S] [Finite S] [Fintype L] [Fintype OD]
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (y : L → ℕ) : Prop := by
  classical
  exact
    (∀ c : inst.ptn.edgeSet,
      ∑ k : OD,
        ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x0 k r +
      ∑ k : OD,
        ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x1 k r ≤
        ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ)) ∧
    (∀ (c : inst.ptn.edgeSet) (Lset : Finset L), Lset ∈ directLineSetsAtEdge inst c →
      ∑ k : OD,
        ∑ r ∈ (ptnDirectRouteFinset inst k).filter
          (fun r ↦ ptnRouteUsesEdge inst r c ∧ directSupportingLines inst r ⊆ Lset), x0 k r ≤
        ∑ ℓ ∈ Lset, inst.lineCap ℓ * (y ℓ : ℝ))

lemma isBasicDirectCapacity_def [DecidableEq S] [Finite S] [Fintype L] [Fintype OD]
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (y : L → ℕ) :
    IsBasicDirectCapacity inst x0 x1 y =
      (by classical
        exact
          (∀ c : inst.ptn.edgeSet,
            ∑ k : OD,
              ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
                x0 k r +
            ∑ k : OD,
              ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
                x1 k r ≤
              ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ)) ∧
          (∀ (c : inst.ptn.edgeSet) (Lset : Finset L), Lset ∈ directLineSetsAtEdge inst c →
            ∑ k : OD,
              ∑ r ∈ (ptnDirectRouteFinset inst k).filter
                (fun r ↦ ptnRouteUsesEdge inst r c ∧ directSupportingLines inst r ⊆ Lset),
                x0 k r ≤
              ∑ ℓ ∈ Lset, inst.lineCap ℓ * (y ℓ : ℝ))) := rfl

/-- Equivalence between the aggregated basic direct connection constraints (`eq:direct`) over
`Lset ∈ \mathbf{L}(c)` and the unaggregated constraints over all `r ∈ \mathcal{R}^0` and
`c ∈ r` (Section 4.1.1). -/
theorem isBasicDirectCapacity_iff_unaggregated [DecidableEq S] [Finite S] [Fintype L] [Fintype OD]
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (y : L → ℕ) :
    IsBasicDirectCapacity inst x0 x1 y ↔
      by classical
      exact
        (∀ c : inst.ptn.edgeSet,
          ∑ k : OD,
            ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
              x0 k r +
          ∑ k : OD,
            ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
              x1 k r ≤
            ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ)) ∧
        (∀ (k : OD) (r : PTNRoute inst k), IsDirectRoute inst r →
          ∀ c : inst.ptn.edgeSet, ptnRouteUsesEdge inst r c →
            ∑ k' : OD,
              ∑ r' ∈ (ptnDirectRouteFinset inst k').filter
                (fun r' ↦ ptnRouteUsesEdge inst r' c ∧
                  directSupportingLines inst r' ⊆ directSupportingLines inst r),
                x0 k' r' ≤
              ∑ ℓ ∈ directSupportingLines inst r, inst.lineCap ℓ * (y ℓ : ℝ)) := by
  classical
  rw [isBasicDirectCapacity_def]
  refine and_congr ?_ ?_
  · exact forall_congr' fun c ↦ by convert Iff.rfl
  · constructor
    · intro h k r hr c hc
      have hmem : directSupportingLines inst r ∈ directLineSetsAtEdge inst c :=
        (mem_directLineSetsAtEdge_iff inst c _).mpr ⟨k, r, hr, hc, rfl⟩
      have h' := h c (directSupportingLines inst r) hmem
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl))
        h'
      exact Finset.filter_congr_decidable _ _ _
    · intro h c Lset hLset
      obtain ⟨k, r, hr, hc, rfl⟩ := (mem_directLineSetsAtEdge_iff inst c Lset).mp hLset
      have h' := h k r hr c hc
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl))
        h'
      exact Finset.filter_congr_decidable _ _ _

/-- Total passenger travel time and unserved demand penalty objective of `PTN-BDC` and `PTN-FDC`. -/
noncomputable def ptnDCObj [Finite S] [Fintype OD]
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) : ℝ :=
  ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, inst.ptnPathTime r * x0 k r +
    ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k,
      (inst.transferPenalty + inst.ptnPathTime r) * x1 k r +
    ∑ k : OD, inst.penalty k * u k

lemma ptnDCObj_def [Finite S] [Fintype OD]
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) :
    ptnDCObj inst x0 x1 u =
      ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, inst.ptnPathTime r * x0 k r +
        ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k,
          (inst.transferPenalty + inst.ptnPathTime r) * x1 k r +
        ∑ k : OD, inst.penalty k * u k := rfl

/-- Full feasibility of `(x0, x1, u, y, z)` in the basic direct connection model `PTN-BDC`. -/
def IsPTNBDCFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) : Prop :=
  (∀ k r, 0 ≤ x0 k r) ∧
  (∀ k r, 0 ≤ x1 k r) ∧
  (∀ k, 0 ≤ u k) ∧
  (∀ k : OD,
    inst.demand k ≤
      ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r + ∑ r ∈ ptnRouteFinset inst k, x1 k r + u k) ∧
  IsBasicDirectCapacity inst x0 x1 y ∧
  IsLinePlanFeasible inst y z

lemma isPTNBDCFeasible_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) :
    IsPTNBDCFeasible inst x0 x1 u y z =
      ((∀ k r, 0 ≤ x0 k r) ∧
      (∀ k r, 0 ≤ x1 k r) ∧
      (∀ k, 0 ≤ u k) ∧
      (∀ k : OD,
        inst.demand k ≤
          ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r + ∑ r ∈ ptnRouteFinset inst k, x1 k r + u k) ∧
      IsBasicDirectCapacity inst x0 x1 y ∧
      IsLinePlanFeasible inst y z) := rfl

/-- Restricted `PTN-BDC` feasibility over a subset `Rbar k ⊆ ptnRouteFinset inst k` of candidate
routes. -/
def IsRestrictedPTNBDCFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k))
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) : Prop :=
  IsPTNBDCFeasible inst x0 x1 u y z ∧ ∀ k r, r ∉ Rbar k → x0 k r = 0 ∧ x1 k r = 0

/-- Optimal objective value `z(\texttt{PTN-BDC})` of the basic direct connection model. -/
noncomputable def ptnBDCOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : ℝ :=
  sInf { obj | ∃ x0 x1 u y z, IsPTNBDCFeasible inst x0 x1 u y z ∧ obj = ptnDCObj inst x0 x1 u }

/-- Optimal objective value of `PTN-BDC` over a restricted route set `Rbar`. -/
noncomputable def ptnBDCRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k)) : ℝ :=
  sInf { obj | ∃ x0 x1 u y z,
    IsRestrictedPTNBDCFeasible inst Rbar x0 x1 u y z ∧ obj = ptnDCObj inst x0 x1 u }

/-- Exact disaggregation realizability of direct flows `x0` over line frequencies `y`
(Section 4.1.1 / Section 5.1 `DS`): there exists a nonnegative line-assignment `w k r ℓ`
disaggregating `x0 k r` across `ℓ ∈ \mathcal{L}_r` within capacity `\kappa_\ell y_\ell` on every
connection `c ∈ \ell`. -/
def IsDirectRealizable [DecidableEq S] [Finite S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x0 : ∀ k : OD, PTNRoute inst k → ℝ) (y : L → ℕ) : Prop := by
  classical
  exact ∃ w : ∀ k : OD, PTNRoute inst k → L → ℝ,
    (∀ k r ℓ, 0 ≤ w k r ℓ) ∧
    (∀ k : OD, ∀ r ∈ ptnDirectRouteFinset inst k,
      ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ = x0 k r) ∧
    (∀ (ℓ : L) (c : inst.ptn.edgeSet), c ∈ inst.lineEdgeFinset ℓ →
      ∑ k : OD, ∑ r ∈ (ptnDirectRouteFinset inst k).filter
        (fun r ↦ ptnRouteUsesEdge inst r c ∧ SupportsDirectRoute inst ℓ r), w k r ℓ ≤
        inst.lineCap ℓ * (y ℓ : ℝ))

lemma isDirectRealizable_def [DecidableEq S] [Finite S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x0 : ∀ k : OD, PTNRoute inst k → ℝ) (y : L → ℕ) :
    IsDirectRealizable inst x0 y =
      (by classical
        exact ∃ w : ∀ k : OD, PTNRoute inst k → L → ℝ,
          (∀ k r ℓ, 0 ≤ w k r ℓ) ∧
          (∀ k : OD, ∀ r ∈ ptnDirectRouteFinset inst k,
            ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ = x0 k r) ∧
          (∀ (ℓ : L) (c : inst.ptn.edgeSet), c ∈ inst.lineEdgeFinset ℓ →
            ∑ k : OD, ∑ r ∈ (ptnDirectRouteFinset inst k).filter
              (fun r ↦ ptnRouteUsesEdge inst r c ∧ SupportsDirectRoute inst ℓ r), w k r ℓ ≤
              inst.lineCap ℓ * (y ℓ : ℝ))) := rfl

/-- Any direct flow `x0` that is line-disaggregatable (`IsDirectRealizable`) together with
aggregate edge capacity automatically satisfies `IsBasicDirectCapacity` (`eq:direct`). -/
theorem IsDirectRealizable.basicDirectCapacity [DecidableEq S] [Finite S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    {x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ} {y : L → ℕ}
    (hcap : by classical
      exact ∀ c : inst.ptn.edgeSet,
        ∑ k : OD,
          ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
            x0 k r +
        ∑ k : OD,
          ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x1 k r ≤
          ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ))
    (hreal : IsDirectRealizable inst x0 y) :
    IsBasicDirectCapacity inst x0 x1 y := by
  classical
  refine ⟨fun c ↦ ?_, fun c Lset _ ↦ ?_⟩
  · refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) (hcap c)
    · exact Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl
    · exact Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl
  · obtain ⟨w, hw0, hsum, hwcap⟩ := hreal
    have hsplit :
        ∀ k : OD,
          ∑ r ∈ (ptnDirectRouteFinset inst k).filter
            (fun r ↦ ptnRouteUsesEdge inst r c ∧ directSupportingLines inst r ⊆ Lset),
            x0 k r =
          ∑ r ∈ (ptnDirectRouteFinset inst k).filter
            (fun r ↦ ptnRouteUsesEdge inst r c ∧ directSupportingLines inst r ⊆ Lset),
            ∑ ℓ ∈ Lset, if SupportsDirectRoute inst ℓ r then w k r ℓ else 0 := by
      intro k
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨hr0, _, hsub⟩ := Finset.mem_filter.mp hr
      rw [← hsum k r hr0, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ℓ
      simp only [Finset.mem_filter, mem_directSupportingLines_iff]
      exact ⟨fun hℓ ↦ ⟨hsub ((mem_directSupportingLines_iff inst).mpr hℓ), hℓ⟩, fun hℓ ↦ hℓ.2⟩
    simp_rw [hsplit]
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm, Finset.sum_comm]
    calc
      ∑ ℓ ∈ Lset, ∑ k : OD,
          ∑ r ∈ (ptnDirectRouteFinset inst k).filter
            (fun r ↦ ptnRouteUsesEdge inst r c ∧ directSupportingLines inst r ⊆ Lset),
            (if SupportsDirectRoute inst ℓ r then w k r ℓ else 0)
        ≤ ∑ ℓ ∈ Lset, inst.lineCap ℓ * (y ℓ : ℝ) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          by_cases hcℓ : c ∈ inst.lineEdgeFinset ℓ
          · have hle :
                ∑ k : OD,
                  ∑ r ∈ (ptnDirectRouteFinset inst k).filter
                    (fun r ↦ ptnRouteUsesEdge inst r c ∧ directSupportingLines inst r ⊆ Lset),
                    (if SupportsDirectRoute inst ℓ r then w k r ℓ else 0) ≤
                  ∑ k : OD, ∑ r ∈ (ptnDirectRouteFinset inst k).filter
                    (fun r ↦ ptnRouteUsesEdge inst r c ∧ SupportsDirectRoute inst ℓ r),
                    w k r ℓ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [← Finset.sum_filter, Finset.filter_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ ↦ hw0 k r ℓ)
              intro r hr
              simp only [Finset.mem_filter] at hr ⊢
              exact ⟨hr.1, hr.2.1.1, hr.2.2⟩
            exact hle.trans (hwcap ℓ c hcℓ)
          · have hzero :
                ∑ k : OD,
                  ∑ r ∈ (ptnDirectRouteFinset inst k).filter
                    (fun r ↦ ptnRouteUsesEdge inst r c ∧ directSupportingLines inst r ⊆ Lset),
                    (if SupportsDirectRoute inst ℓ r then w k r ℓ else 0) = 0 := by
              refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
              obtain ⟨_, hrc, _⟩ := Finset.mem_filter.mp hr
              split_ifs with hsup
              · exact absurd ((inst.mem_lineEdgeFinset_iff ℓ c).mpr (hsup.usesEdge hrc)) hcℓ
              · rfl
            rw [hzero]
            exact mul_nonneg (inst.lineCap_nonneg ℓ) (Nat.cast_nonneg _)

/-- Full feasibility of `(x0, x1, u, y, z)` in the full direct connection model `PTN-FDC`. -/
def IsPTNFDCFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) : Prop :=
  IsPTNBDCFeasible inst x0 x1 u y z ∧ IsDirectRealizable inst x0 y

lemma isPTNFDCFeasible_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) :
    IsPTNFDCFeasible inst x0 x1 u y z =
      (IsPTNBDCFeasible inst x0 x1 u y z ∧ IsDirectRealizable inst x0 y) := rfl

/-- Restricted `PTN-FDC` feasibility over a subset `Rbar k ⊆ ptnRouteFinset inst k` of candidate
routes. -/
def IsRestrictedPTNFDCFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k))
    (x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) : Prop :=
  IsPTNFDCFeasible inst x0 x1 u y z ∧ ∀ k r, r ∉ Rbar k → x0 k r = 0 ∧ x1 k r = 0

/-- Optimal objective value `z(\texttt{PTN-FDC})` of the full direct connection model. -/
noncomputable def ptnFDCOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : ℝ :=
  sInf { obj | ∃ x0 x1 u y z, IsPTNFDCFeasible inst x0 x1 u y z ∧ obj = ptnDCObj inst x0 x1 u }

/-- Optimal objective value of `PTN-FDC` over a restricted route set `Rbar`. -/
noncomputable def ptnFDCRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k)) : ℝ :=
  sInf { obj | ∃ x0 x1 u y z,
    IsRestrictedPTNFDCFeasible inst Rbar x0 x1 u y z ∧ obj = ptnDCObj inst x0 x1 u }

theorem isPTNBDCFeasible_zero [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    IsPTNBDCFeasible inst (fun _ _ ↦ 0) (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ false) := by
  classical
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, inst.demand_nonneg, fun k ↦ ?_, ?_,
    isLinePlanFeasible_zero inst⟩
  · simp
  · refine ⟨fun c ↦ ?_, fun c Lset _ ↦ ?_⟩ <;> simp

theorem isDirectRealizable_zero [DecidableEq S] [Finite S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (y : L → ℕ) :
    IsDirectRealizable inst (fun _ _ ↦ 0) y := by
  classical
  refine ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ by simp, fun ℓ _ _ ↦ ?_⟩
  simpa using mul_nonneg (inst.lineCap_nonneg ℓ) (Nat.cast_nonneg _)

theorem isPTNFDCFeasible_zero [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    IsPTNFDCFeasible inst (fun _ _ ↦ 0) (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ false) :=
  ⟨isPTNBDCFeasible_zero inst, isDirectRealizable_zero inst _⟩

theorem ptnDCObj_nonneg [Finite S] [Fintype OD]
    {x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ} {u : OD → ℝ}
    (hx0 : ∀ k r, 0 ≤ x0 k r) (hx1 : ∀ k r, 0 ≤ x1 k r) (hu : ∀ k, 0 ≤ u k) :
    0 ≤ ptnDCObj inst x0 x1 u := by
  refine add_nonneg (add_nonneg
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (inst.ptnPathTime_nonneg r) (hx0 k r))
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (add_nonneg inst.transferPenalty_nonneg (inst.ptnPathTime_nonneg r)) (hx1 k r)))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inst.penalty_nonneg k) (hu k))

theorem bddBelow_ptnBDCObj [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    BddBelow
      { obj | ∃ x0 x1 u y z, IsPTNBDCFeasible inst x0 x1 u y z ∧ obj = ptnDCObj inst x0 x1 u } := by
  refine ⟨0, ?_⟩
  rintro obj ⟨x0, x1, u, y, z, h, rfl⟩
  exact ptnDCObj_nonneg inst h.1 h.2.1 h.2.2.1

theorem bddBelow_ptnFDCObj [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    BddBelow
      { obj | ∃ x0 x1 u y z, IsPTNFDCFeasible inst x0 x1 u y z ∧ obj = ptnDCObj inst x0 x1 u } := by
  refine ⟨0, ?_⟩
  rintro obj ⟨x0, x1, u, y, z, h, rfl⟩
  exact ptnDCObj_nonneg inst h.1.1 h.1.2.1 h.1.2.2.1

theorem ptnBDCOptVal_nonneg [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : 0 ≤ ptnBDCOptVal inst := by
  refine le_csInf ⟨_, _, _, _, _, _, isPTNBDCFeasible_zero inst, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, h, rfl⟩
  exact ptnDCObj_nonneg inst h.1 h.2.1 h.2.2.1

theorem ptnFDCOptVal_nonneg [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : 0 ≤ ptnFDCOptVal inst := by
  refine le_csInf ⟨_, _, _, _, _, _, isPTNFDCFeasible_zero inst, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, h, rfl⟩
  exact ptnDCObj_nonneg inst h.1.1 h.1.2.1 h.1.2.2.1

theorem ptnBDCOptVal_le_of_feasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    {x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (h : IsPTNBDCFeasible inst x0 x1 u y z) :
    ptnBDCOptVal inst ≤ ptnDCObj inst x0 x1 u :=
  csInf_le (bddBelow_ptnBDCObj inst) ⟨x0, x1, u, y, z, h, rfl⟩

theorem ptnFDCOptVal_le_of_feasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    {x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (h : IsPTNFDCFeasible inst x0 x1 u y z) :
    ptnFDCOptVal inst ≤ ptnDCObj inst x0 x1 u :=
  csInf_le (bddBelow_ptnFDCObj inst) ⟨x0, x1, u, y, z, h, rfl⟩

theorem ptnBDCOptVal_le_ptnBDCRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k)) :
    ptnBDCOptVal inst ≤ ptnBDCRestrictedOptVal inst Rbar := by
  refine le_csInf
    ⟨_, _, _, _, _, _, ⟨isPTNBDCFeasible_zero inst, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, h, rfl⟩
  exact ptnBDCOptVal_le_of_feasible inst h.1

theorem ptnFDCOptVal_le_ptnFDCRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k)) :
    ptnFDCOptVal inst ≤ ptnFDCRestrictedOptVal inst Rbar := by
  refine le_csInf
    ⟨_, _, _, _, _, _, ⟨isPTNFDCFeasible_zero inst, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, h, rfl⟩
  exact ptnFDCOptVal_le_of_feasible inst h.1

theorem ptnBDCRestrictedOptVal_antitone [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {Rbar₁ Rbar₂ : ∀ k : OD, Finset (PTNRoute inst k)}
    (hsub : ∀ k, Rbar₁ k ⊆ Rbar₂ k) :
    ptnBDCRestrictedOptVal inst Rbar₂ ≤ ptnBDCRestrictedOptVal inst Rbar₁ := by
  refine le_csInf
    ⟨_, _, _, _, _, _, ⟨isPTNBDCFeasible_zero inst, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, ⟨hfeas, hsupp⟩, rfl⟩
  refine csInf_le ⟨0, ?_⟩
    ⟨x0, x1, u, y, z, ⟨hfeas, fun k r hr ↦ hsupp k r fun h1 ↦ hr (hsub k h1)⟩, rfl⟩
  rintro _ ⟨x0', x1', u', _, _, ⟨h', _⟩, rfl⟩
  exact ptnDCObj_nonneg inst h'.1 h'.2.1 h'.2.2.1

theorem ptnFDCRestrictedOptVal_antitone [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {Rbar₁ Rbar₂ : ∀ k : OD, Finset (PTNRoute inst k)}
    (hsub : ∀ k, Rbar₁ k ⊆ Rbar₂ k) :
    ptnFDCRestrictedOptVal inst Rbar₂ ≤ ptnFDCRestrictedOptVal inst Rbar₁ := by
  refine le_csInf
    ⟨_, _, _, _, _, _, ⟨isPTNFDCFeasible_zero inst, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, ⟨hfeas, hsupp⟩, rfl⟩
  refine csInf_le ⟨0, ?_⟩
    ⟨x0, x1, u, y, z, ⟨hfeas, fun k r hr ↦ hsupp k r fun h1 ↦ hr (hsub k h1)⟩, rfl⟩
  rintro _ ⟨x0', x1', u', _, _, ⟨h', _⟩, rfl⟩
  exact ptnDCObj_nonneg inst h'.1.1 h'.1.2.1 h'.1.2.2.1

end PTNDCModel

/-! ### Direction-Expanded PTN formulation (`DPTN`, Section 4.2) -/

section DPTNModel

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Type of candidate simple DPTN paths for OD pair `k` (`q` is a feasible route if
`IsDPTNRoute inst q`). -/
abbrev DPTNRoute (k : OD) : Type u :=
  TauCeti.SimplePath (DPTNHom inst) (.od (inst.origin k)) (.od (inst.dest k))

/-- Finite set `\mathcal{Q}_k` of all feasible DPTN passenger routes for OD pair `k`. -/
noncomputable def dptnRouteFinset [Finite S] (k : OD) : Finset (DPTNRoute inst k) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  exact (TauCeti.simplePathFinset (DPTNHom inst) (.od (inst.origin k)) (.od (inst.dest k))).filter
    fun q ↦ IsDPTNRoute inst q

@[simp]
lemma mem_dptnRouteFinset_iff [Finite S] {k : OD} {q : DPTNRoute inst k} :
    q ∈ dptnRouteFinset inst k ↔ IsDPTNRoute inst q := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  simp [dptnRouteFinset]

/-- Total passenger travel time and unserved demand penalty objective of the `DPTN` model. -/
noncomputable def dptnObj [Finite S] [Fintype OD]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) : ℝ :=
  ∑ k : OD, ∑ q ∈ dptnRouteFinset inst k, dptnRouteTime inst q * x k q +
    ∑ k : OD, inst.penalty k * u k

lemma dptnObj_def [Finite S] [Fintype OD]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) :
    dptnObj inst x u =
      ∑ k : OD, ∑ q ∈ dptnRouteFinset inst k, dptnRouteTime inst q * x k q +
        ∑ k : OD, inst.penalty k * u k := rfl

/-- Per-arc capacity constraints on running and dwelling DPTN arcs `\mathcal{E}^{\text{RD}}`. -/
def IsDPTNCapacity [Finite S] [Fintype L] [Fintype OD]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (y : L → ℕ) : Prop := by
  classical
  exact ∀ (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
    ∑ k : OD, ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows), x k q ≤
      ∑ ℓ ∈ dptnLines inst a.2.2, inst.lineCap ℓ * (y ℓ : ℝ)

lemma isDPTNCapacity_def [Finite S] [Fintype L] [Fintype OD]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (y : L → ℕ) :
    IsDPTNCapacity inst x y =
      (by classical
        exact ∀ (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
          ∑ k : OD, ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows), x k q ≤
            ∑ ℓ ∈ dptnLines inst a.2.2, inst.lineCap ℓ * (y ℓ : ℝ)) := rfl

/-- Full feasibility of `(x, u, y, z)` in the `DPTN` model (Section 4.2). -/
def IsDPTNFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) : Prop :=
  (∀ k q, 0 ≤ x k q) ∧
  (∀ k, 0 ≤ u k) ∧
  (∀ k : OD, inst.demand k ≤ ∑ q ∈ dptnRouteFinset inst k, x k q + u k) ∧
  IsDPTNCapacity inst x y ∧
  IsLinePlanFeasible inst y z

lemma isDPTNFeasible_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) :
    IsDPTNFeasible inst x u y z =
      ((∀ k q, 0 ≤ x k q) ∧
      (∀ k, 0 ≤ u k) ∧
      (∀ k : OD, inst.demand k ≤ ∑ q ∈ dptnRouteFinset inst k, x k q + u k) ∧
      IsDPTNCapacity inst x y ∧
      IsLinePlanFeasible inst y z) := rfl

/-- Restricted `DPTN` feasibility over a subset `Qbar k ⊆ dptnRouteFinset inst k` of candidate
routes. -/
def IsRestrictedDPTNFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Qbar : ∀ k : OD, Finset (DPTNRoute inst k))
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) (y : L → ℕ) (z : L → Bool) : Prop :=
  IsDPTNFeasible inst x u y z ∧ ∀ k q, q ∉ Qbar k → x k q = 0

/-- Optimal objective value `z(\texttt{DPTN})` of the `DPTN` model. -/
noncomputable def dptnOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : ℝ :=
  sInf { obj | ∃ x u y z, IsDPTNFeasible inst x u y z ∧ obj = dptnObj inst x u }

/-- Optimal objective value of `DPTN` over a restricted route set `Qbar`. -/
noncomputable def dptnRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) : ℝ :=
  sInf { obj | ∃ x u y z, IsRestrictedDPTNFeasible inst Qbar x u y z ∧ obj = dptnObj inst x u }

theorem isDPTNFeasible_zero [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    IsDPTNFeasible inst (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ false) := by
  classical
  refine ⟨fun _ _ ↦ le_rfl, inst.demand_nonneg, fun k ↦ ?_, fun a _ ↦ ?_,
    isLinePlanFeasible_zero inst⟩
  · simp
  · simp

theorem isRestrictedDPTNFeasible_zero [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) :
    IsRestrictedDPTNFeasible inst Qbar (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ false) :=
  ⟨isDPTNFeasible_zero inst, fun _ _ _ ↦ rfl⟩

theorem dptnObj_nonneg [Finite S] [Fintype OD] {x : ∀ k : OD, DPTNRoute inst k → ℝ} {u : OD → ℝ}
    (hx : ∀ k q, 0 ≤ x k q) (hu : ∀ k, 0 ≤ u k) : 0 ≤ dptnObj inst x u := by
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun q _ ↦ ?_)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inst.penalty_nonneg k) (hu k))
  exact mul_nonneg (dptnRouteTime_nonneg inst q) (hx k q)

theorem bddBelow_dptnObj [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    BddBelow { obj | ∃ x u y z, IsDPTNFeasible inst x u y z ∧ obj = dptnObj inst x u } := by
  refine ⟨0, ?_⟩
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact dptnObj_nonneg inst h.1 h.2.1

theorem dptnOptVal_nonneg [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : 0 ≤ dptnOptVal inst := by
  refine le_csInf ⟨_, _, _, _, _, isDPTNFeasible_zero inst, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact dptnObj_nonneg inst h.1 h.2.1

theorem dptnOptVal_le_of_feasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {x : ∀ k : OD, DPTNRoute inst k → ℝ} {u : OD → ℝ}
    {y : L → ℕ} {z : L → Bool} (h : IsDPTNFeasible inst x u y z) :
    dptnOptVal inst ≤ dptnObj inst x u :=
  csInf_le (bddBelow_dptnObj inst) ⟨x, u, y, z, h, rfl⟩

theorem dptnOptVal_le_dptnRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) :
    dptnOptVal inst ≤ dptnRestrictedOptVal inst Qbar := by
  refine le_csInf ⟨_, _, _, _, _, isRestrictedDPTNFeasible_zero inst Qbar, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact dptnOptVal_le_of_feasible inst h.1

theorem dptnRestrictedOptVal_antitone [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {Qbar₁ Qbar₂ : ∀ k : OD, Finset (DPTNRoute inst k)}
    (hsub : ∀ k, Qbar₁ k ⊆ Qbar₂ k) :
    dptnRestrictedOptVal inst Qbar₂ ≤ dptnRestrictedOptVal inst Qbar₁ := by
  refine le_csInf ⟨_, _, _, _, _, isRestrictedDPTNFeasible_zero inst Qbar₁, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, ⟨hfeas, hsupp⟩, rfl⟩
  refine csInf_le ⟨0, ?_⟩ ⟨x, u, y, z, ⟨hfeas, fun k q hq ↦ hsupp k q fun h1 ↦ hq (hsub k h1)⟩, rfl⟩
  rintro _ ⟨x', u', _, _, ⟨h', _⟩, rfl⟩
  exact dptnObj_nonneg inst h'.1 h'.2.1

end DPTNModel

end Papers.arxiv_2606_24386
