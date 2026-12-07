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

public import Papers.arxiv_2606_24386.Formulations

import Mathlib.Tactic.Positivity

/-!
# Branch-and-Price Formulations and Pricing for `CGN` and `DPTN`

Formalizes Section 5.2 of *Line Planning at Scale: Models, Methods, and Insights*
(`arXiv:2606.24386`): the restricted master LP `RMP(Pbar)`, shortest-path pricing subproblems on
both the CGN and DPTN, and three-level branching completeness (column-generation LP optimality
certificates live in `ColumnGenOptimality.lean`, the root diving heuristic lives in
`RootDiving.lean`, and Section 5.2.1 lives in `StrongInequalities.lean`).

## Main declarations

- **Restricted master LP (`eq:rmp-demand`–`eq:rmp-capacity`)**: `IsLinePlanLPFeasible`,
  `isLinePlanLPFeasible_clamp_one`, `IsLinePlanLPFeasible.floor_isLinePlanFeasible_of_binary`,
  `IsCGNCapacityReal`, `IsCGNRoutingFeasibleReal`, `IsRestrictedCGNRMPFeasible`, `cgnRMPOptVal`,
  `cgnRMPOptVal_le_cgnRestrictedOptVal`, `cgnRMPOptVal_antitone`, `IsDPTNCapacityReal`,
  `IsDPTNRoutingFeasibleReal`, `IsRestrictedDPTNRMPFeasible`, `dptnRMPOptVal`,
  `dptnRMPOptVal_le_dptnRestrictedOptVal`, `dptnRMPOptVal_antitone`.
- **Shortest-path pricing (`eq:reduced-cost`)**: `cgnReducedCost`, `cgnPricingArcWeight`,
  `cgnPricingArcWeight_nonneg`, `cgnReducedCost_eq_walkCost_sub`,
  `exists_neg_cgnReducedCost_iff_shortestPathCompletion_lt`, `dptnReducedCost`,
  `dptnPricingArcWeight`, `dptnReducedCost_eq_walkCost_sub`, `DPTNPricingHom`,
  `exists_neg_dptnReducedCost_iff_shortestPathCompletion_lt`.
- **Three-level branching completeness**: `IsLinePlanLPFeasible.branching_completeness`.

## Source correspondence

- `Sections/5Solution.tex` (Section 5.2, `eq:rmp-demand`–`eq:reduced-cost` and three-level
  branching): `IsLinePlanLPFeasible`–`exists_neg_dptnReducedCost_iff_shortestPathCompletion_lt`.
- `Sections/5Solution.tex` (Section 5.2 LP optimality & root diving, Section 5.2.1): formalized in
  `ColumnGenOptimality.lean`, `RootDiving.lean`, and `StrongInequalities.lean`.

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### Section 5.2: Branch-and-Price for `CGN` and `DPTN` -/

section CGNRMP

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Continuous LP relaxation of the shared line-plan constraints (`y ≥ 0`, `0 ≤ z ≤ 1`,
connection frequency limits, linking constraints, and operating budget). -/
def IsLinePlanLPFeasible [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (y z : L → ℝ) : Prop :=
  (∀ ℓ : L, 0 ≤ y ℓ) ∧ (∀ ℓ : L, 0 ≤ z ℓ ∧ z ℓ ≤ 1) ∧
  (∀ c : inst.ptn.edgeSet, ∑ ℓ ∈ inst.linesOnEdge c, y ℓ ≤ inst.maxFreq c) ∧
  (∀ ℓ : L, y ℓ ≤ inst.maxLineFreq ℓ * z ℓ) ∧
  (∑ ℓ : L, (inst.varCost ℓ * y ℓ + inst.fixCost ℓ * z ℓ) ≤ inst.budget)

lemma isLinePlanLPFeasible_def [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (y z : L → ℝ) : IsLinePlanLPFeasible inst y z = ((∀ ℓ : L, 0 ≤ y ℓ) ∧
      (∀ ℓ : L, 0 ≤ z ℓ ∧ z ℓ ≤ 1) ∧
      (∀ c : inst.ptn.edgeSet, ∑ ℓ ∈ inst.linesOnEdge c, y ℓ ≤ inst.maxFreq c) ∧
      (∀ ℓ : L, y ℓ ≤ inst.maxLineFreq ℓ * z ℓ) ∧
      (∑ ℓ : L, (inst.varCost ℓ * y ℓ + inst.fixCost ℓ * z ℓ) ≤ inst.budget)) := rfl

@[simp, grind =]
lemma isLinePlanLPFeasible_iff [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (y z : L → ℝ) : IsLinePlanLPFeasible inst y z ↔ (∀ ℓ : L, 0 ≤ y ℓ) ∧
      (∀ ℓ : L, 0 ≤ z ℓ ∧ z ℓ ≤ 1) ∧
      (∀ c : inst.ptn.edgeSet, ∑ ℓ ∈ inst.linesOnEdge c, y ℓ ≤ inst.maxFreq c) ∧
      (∀ ℓ : L, y ℓ ≤ inst.maxLineFreq ℓ * z ℓ) ∧
      (∑ ℓ : L, (inst.varCost ℓ * y ℓ + inst.fixCost ℓ * z ℓ) ≤ inst.budget) := Iff.rfl

theorem isLinePlanLPFeasible_zero [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet] :
    IsLinePlanLPFeasible inst (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun c ↦ by simpa using inst.maxFreq_nonneg c,
    fun _ ↦ by simp, by simpa using inst.budget_nonneg⟩

theorem IsLinePlanFeasible.to_isLinePlanLPFeasible {inst : LinePlanningInstance S L OD}
    [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    {y : L → ℕ} {z : L → Bool} (h : IsLinePlanFeasible inst y z) :
    IsLinePlanLPFeasible inst (fun ℓ ↦ (y ℓ : ℝ)) (fun ℓ ↦ boolIndicator (z ℓ)) :=
  ⟨fun ℓ ↦ Nat.cast_nonneg (y ℓ),
   fun ℓ ↦ ⟨boolIndicator_nonneg (z ℓ), boolIndicator_le_one (z ℓ)⟩,
   h.freq_le, h.link_le, h.budget_le⟩

/-- Clamping `z ℓ` to `min (z ℓ) 1` preserves LP line-plan feasibility under `z ≥ 0` (since
connection frequency caps force `y ℓ ≤ maxLineFreq ℓ`), confirming equivalence between `z_ℓ ≥ 0`
in `RMP` (`Sections/5Solution.tex`) and `0 ≤ z_ℓ ≤ 1`. -/
theorem isLinePlanLPFeasible_clamp_one [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    {y z : L → ℝ} (hy : ∀ ℓ, 0 ≤ y ℓ) (hz : ∀ ℓ, 0 ≤ z ℓ)
    (hfreq : ∀ c : inst.ptn.edgeSet, ∑ ℓ ∈ inst.linesOnEdge c, y ℓ ≤ inst.maxFreq c)
    (hlink : ∀ ℓ : L, y ℓ ≤ inst.maxLineFreq ℓ * z ℓ)
    (hbud : ∑ ℓ : L, (inst.varCost ℓ * y ℓ + inst.fixCost ℓ * z ℓ) ≤ inst.budget) :
    IsLinePlanLPFeasible inst y (fun ℓ ↦ min (z ℓ) 1) := by
  refine ⟨hy, fun ℓ ↦ ⟨le_min (hz ℓ) zero_le_one, min_le_right _ _⟩, hfreq, fun ℓ ↦ ?_, ?_⟩
  · dsimp only
    rcases le_total (z ℓ) 1 with hz1 | hz1
    · rw [min_eq_left hz1]; exact hlink ℓ
    · rw [min_eq_right hz1, mul_one, inst.le_maxLineFreq_iff]
      intro c hc
      have hmem : ℓ ∈ inst.linesOnEdge c :=
        (inst.mem_linesOnEdge_iff c ℓ).mpr ((inst.mem_lineEdgeFinset_iff ℓ c).mp hc)
      exact (Finset.single_le_sum (fun ℓ' _ ↦ hy ℓ') hmem).trans (hfreq c)
  · refine (Finset.sum_le_sum fun ℓ _ ↦ add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (inst.fixCost_nonneg ℓ))).trans hbud

/-- Flooring continuous frequencies `y ℓ` preserves integer line-plan feasibility once all
activation variables `z ℓ` are binary (`0` or `1`). -/
theorem IsLinePlanLPFeasible.floor_isLinePlanFeasible_of_binary
    {inst : LinePlanningInstance S L OD} [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet]
    {y z : L → ℝ} (h : IsLinePlanLPFeasible inst y z) (hbin : ∀ ℓ : L, z ℓ = 0 ∨ z ℓ = 1) :
    IsLinePlanFeasible inst (fun ℓ ↦ Nat.floor (y ℓ)) (fun ℓ ↦ decide (z ℓ = 1)) := by
  have hfl : ∀ ℓ : L, ((Nat.floor (y ℓ) : ℕ) : ℝ) ≤ y ℓ := fun ℓ ↦ Nat.floor_le (h.1 ℓ)
  have hbi : ∀ ℓ : L, boolIndicator (decide (z ℓ = 1)) = z ℓ := fun ℓ ↦ by
    rcases hbin ℓ with hz0 | hz1
    · rw [hz0]; norm_num
    · rw [hz1]; simp
  refine ⟨fun c ↦ (Finset.sum_le_sum fun ℓ _ ↦ hfl ℓ).trans (h.2.2.1 c),
    fun ℓ ↦ (hfl ℓ).trans (by rw [hbi ℓ]; exact h.2.2.2.1 ℓ), ?_⟩
  refine (Finset.sum_le_sum fun ℓ _ ↦ ?_).trans h.2.2.2.2
  rw [hbi ℓ]
  exact add_le_add (mul_le_mul_of_nonneg_left (hfl ℓ) (inst.varCost_nonneg ℓ)) le_rfl

/-- Three-level branching completeness (`Sections/5Solution.tex`): for any LP-feasible line plan
`(y, z)`, either (1) some connection `c` has fractional total frequency, (2) all connection
frequencies are integer and some line `ℓ` has fractional activation `0 < z ℓ < 1`, (3) all
connection frequencies and activations are integer/binary and some line `ℓ` has fractional
frequency, or (4) `(y, z)` represents an exact integer `IsLinePlanFeasible` line plan. -/
theorem IsLinePlanLPFeasible.branching_completeness {inst : LinePlanningInstance S L OD}
    [DecidableEq S] [Fintype L] [Fintype inst.ptn.edgeSet] {y z : L → ℝ}
    (h : IsLinePlanLPFeasible inst y z) :
    (∃ c : inst.ptn.edgeSet, ∀ n : ℕ, ∑ ℓ ∈ inst.linesOnEdge c, y ℓ ≠ (n : ℝ)) ∨
    ((∀ c : inst.ptn.edgeSet, ∃ n : ℕ, ∑ ℓ ∈ inst.linesOnEdge c, y ℓ = (n : ℝ)) ∧
      ∃ ℓ : L, 0 < z ℓ ∧ z ℓ < 1) ∨
    ((∀ c : inst.ptn.edgeSet, ∃ n : ℕ, ∑ ℓ ∈ inst.linesOnEdge c, y ℓ = (n : ℝ)) ∧
      (∀ ℓ : L, z ℓ = 0 ∨ z ℓ = 1) ∧ ∃ ℓ : L, ∀ n : ℕ, y ℓ ≠ (n : ℝ)) ∨
    (∃ (yNat : L → ℕ) (zBool : L → Bool),
      (∀ ℓ : L, y ℓ = (yNat ℓ : ℝ)) ∧ (∀ ℓ : L, z ℓ = boolIndicator (zBool ℓ)) ∧
      IsLinePlanFeasible inst yNat zBool) := by
  by_cases hc : ∃ c : inst.ptn.edgeSet, ∀ n : ℕ, ∑ ℓ ∈ inst.linesOnEdge c, y ℓ ≠ (n : ℝ)
  · exact Or.inl hc
  · push Not at hc
    by_cases hz : ∃ ℓ : L, 0 < z ℓ ∧ z ℓ < 1
    · exact Or.inr (Or.inl ⟨hc, hz⟩)
    · have hbin : ∀ ℓ : L, z ℓ = 0 ∨ z ℓ = 1 := fun ℓ ↦ by
        rcases eq_or_lt_of_le (h.2.1 ℓ).1 with hz0 | hz0
        · exact Or.inl hz0.symm
        · rcases eq_or_lt_of_le (h.2.1 ℓ).2 with hz1 | hz1
          · exact Or.inr hz1
          · exact False.elim (hz ⟨ℓ, hz0, hz1⟩)
      by_cases hy : ∃ ℓ : L, ∀ n : ℕ, y ℓ ≠ (n : ℝ)
      · exact Or.inr (Or.inr (Or.inl ⟨hc, hbin, hy⟩))
      · push Not at hy; choose yNat hyNat using hy
        let zBool : L → Bool := fun ℓ ↦ decide (z ℓ = 1)
        have hzBool : ∀ ℓ : L, z ℓ = boolIndicator (zBool ℓ) := fun ℓ ↦ by
          rcases hbin ℓ with h0 | h1
          · simp [zBool, h0]
          · simp [zBool, h1]
        have hy_floor : (fun ℓ ↦ Nat.floor (y ℓ)) = yNat :=
          funext fun ℓ ↦ by rw [hyNat ℓ, Nat.floor_natCast]
        exact Or.inr (Or.inr (Or.inr
          ⟨yNat, zBool, hyNat, hzBool, hy_floor ▸ h.floor_isLinePlanFeasible_of_binary hbin⟩))

section CGNRealCap

variable [Finite S] [Finite L] [Fintype OD]

/-- Continuous-frequency CGN running-arc capacity constraints for real line frequencies `y`. -/
def IsCGNCapacityReal (x : ∀ k : OD, CGNRoute inst k → ℝ) (y : L → ℝ) : Prop := by
  classical
  exact ∀ (a : Σ u v : CGNVertex inst, CGNHom inst u v), CGNHom.isRunning a.2.2 →
    ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
      ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
        inst.lineCap ℓ * y ℓ

lemma isCGNCapacityReal_def (x : ∀ k : OD, CGNRoute inst k → ℝ) (y : L → ℝ) :
    IsCGNCapacityReal inst x y = (by
      classical
      exact ∀ (a : Σ u v : CGNVertex inst, CGNHom inst u v), CGNHom.isRunning a.2.2 →
        ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
          ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
            inst.lineCap ℓ * y ℓ) := rfl

@[simp, grind =]
lemma isCGNCapacityReal_iff (x : ∀ k : OD, CGNRoute inst k → ℝ) (y : L → ℝ) :
    IsCGNCapacityReal inst x y ↔ (by
      classical
      exact ∀ (a : Σ u v : CGNVertex inst, CGNHom inst u v), CGNHom.isRunning a.2.2 →
        ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
          ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
            inst.lineCap ℓ * y ℓ) := Iff.rfl

/-- Continuous-frequency CGN passenger routing feasibility for real line frequencies `y`. -/
def IsCGNRoutingFeasibleReal (y : L → ℝ) (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) :
    Prop := (∀ k p, 0 ≤ x k p) ∧ (∀ k, 0 ≤ u k) ∧
  (∀ k : OD, inst.demand k ≤ ∑ p ∈ cgnRouteFinset inst k, x k p + u k) ∧
  IsCGNCapacityReal inst x y

lemma isCGNRoutingFeasibleReal_def (y : L → ℝ) (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) :
    IsCGNRoutingFeasibleReal inst y x u = ((∀ k p, 0 ≤ x k p) ∧ (∀ k, 0 ≤ u k) ∧
      (∀ k : OD, inst.demand k ≤ ∑ p ∈ cgnRouteFinset inst k, x k p + u k) ∧
      IsCGNCapacityReal inst x y) := rfl

@[simp, grind =]
lemma isCGNRoutingFeasibleReal_iff (y : L → ℝ) (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) :
    IsCGNRoutingFeasibleReal inst y x u ↔ (∀ k p, 0 ≤ x k p) ∧ (∀ k, 0 ≤ u k) ∧
      (∀ k : OD, inst.demand k ≤ ∑ p ∈ cgnRouteFinset inst k, x k p + u k) ∧
      IsCGNCapacityReal inst x y := Iff.rfl

theorem isCGNRoutingFeasibleReal_zero {y : L → ℝ} (hy : ∀ ℓ, 0 ≤ y ℓ) :
    IsCGNRoutingFeasibleReal inst y (fun _ _ ↦ 0) inst.demand := by
  classical
  exact ⟨fun _ _ ↦ le_rfl, inst.demand_nonneg, fun k ↦ by simp,
    fun a _ ℓ _ ↦ by simpa using mul_nonneg (inst.lineCap_nonneg ℓ) (hy ℓ)⟩

theorem IsCGNRoutingFeasible.to_isCGNRoutingFeasibleReal {y : L → ℕ}
    {x : ∀ k : OD, CGNRoute inst k → ℝ} {u : OD → ℝ} (h : IsCGNRoutingFeasible inst y x u) :
    IsCGNRoutingFeasibleReal inst (fun ℓ ↦ (y ℓ : ℝ)) x u := h

end CGNRealCap

section CGNRMPMain

variable [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]

/-- Feasibility of `(x, u, y, z)` in the restricted master LP `RMP(Pbar)` of the CGN model. -/
def IsRestrictedCGNRMPFeasible (Pbar : ∀ k : OD, Finset (CGNRoute inst k))
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) (y z : L → ℝ) : Prop :=
  IsCGNRoutingFeasibleReal inst y x u ∧ IsLinePlanLPFeasible inst y z ∧
  (∀ k p, p ∉ Pbar k → x k p = 0)

lemma isRestrictedCGNRMPFeasible_def (Pbar : ∀ k : OD, Finset (CGNRoute inst k))
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) (y z : L → ℝ) :
    IsRestrictedCGNRMPFeasible inst Pbar x u y z = (IsCGNRoutingFeasibleReal inst y x u ∧
      IsLinePlanLPFeasible inst y z ∧ (∀ k p, p ∉ Pbar k → x k p = 0)) := rfl

@[simp, grind =]
lemma isRestrictedCGNRMPFeasible_iff (Pbar : ∀ k : OD, Finset (CGNRoute inst k))
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (u : OD → ℝ) (y z : L → ℝ) :
    IsRestrictedCGNRMPFeasible inst Pbar x u y z ↔ IsCGNRoutingFeasibleReal inst y x u ∧
      IsLinePlanLPFeasible inst y z ∧ (∀ k p, p ∉ Pbar k → x k p = 0) := Iff.rfl

theorem isRestrictedCGNRMPFeasible_zero (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) :
    IsRestrictedCGNRMPFeasible inst Pbar (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨isCGNRoutingFeasibleReal_zero inst (fun _ ↦ le_rfl),
   isLinePlanLPFeasible_zero inst, fun _ _ _ ↦ rfl⟩

theorem IsRestrictedCGNFeasible.to_isRestrictedCGNRMPFeasible
    {Pbar : ∀ k : OD, Finset (CGNRoute inst k)}
    {x : ∀ k : OD, CGNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (h : IsRestrictedCGNFeasible inst Pbar x u y z) :
    IsRestrictedCGNRMPFeasible inst Pbar x u (fun ℓ ↦ (y ℓ : ℝ))
      (fun ℓ ↦ boolIndicator (z ℓ)) :=
  ⟨h.1.1.to_isCGNRoutingFeasibleReal, h.1.2.to_isLinePlanLPFeasible, h.2⟩

/-- Optimal objective value of the restricted master LP `RMP(Pbar)`. -/
noncomputable def cgnRMPOptVal (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) : ℝ :=
  sInf { obj | ∃ x u y z, IsRestrictedCGNRMPFeasible inst Pbar x u y z ∧ obj = cgnObj inst x u }

lemma cgnRMPOptVal_def (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) :
    cgnRMPOptVal inst Pbar = sInf { obj | ∃ x u y z,
      IsRestrictedCGNRMPFeasible inst Pbar x u y z ∧ obj = cgnObj inst x u } := rfl

theorem bddBelow_cgnRMPObj (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) :
    BddBelow { obj | ∃ x u y z,
      IsRestrictedCGNRMPFeasible inst Pbar x u y z ∧ obj = cgnObj inst x u } :=
  ⟨0, by rintro obj ⟨x, u, y, z, h, rfl⟩; exact cgnObj_nonneg inst h.1.1 h.1.2.1⟩

theorem cgnRMPOptVal_nonneg (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) :
    0 ≤ cgnRMPOptVal inst Pbar :=
  le_csInf ⟨_, _, _, _, _, isRestrictedCGNRMPFeasible_zero inst Pbar, rfl⟩
    (by rintro obj ⟨x, u, y, z, h, rfl⟩; exact cgnObj_nonneg inst h.1.1 h.1.2.1)

/-- The LP relaxation value of `RMP(Pbar)` lower-bounds the integer restricted `CGN` optimum. -/
theorem cgnRMPOptVal_le_cgnRestrictedOptVal (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) :
    cgnRMPOptVal inst Pbar ≤ cgnRestrictedOptVal inst Pbar := by
  refine le_csInf ⟨_, _, _, _, _, isRestrictedCGNFeasible_zero inst Pbar, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact csInf_le (bddBelow_cgnRMPObj inst Pbar)
    ⟨x, u, fun ℓ ↦ (y ℓ : ℝ), fun ℓ ↦ boolIndicator (z ℓ), h.to_isRestrictedCGNRMPFeasible, rfl⟩

/-- Monotonicity of `cgnRMPOptVal` under enlarging the restricted route pool (`Pbar₁ ⊆ Pbar₂`). -/
theorem cgnRMPOptVal_antitone {Pbar₁ Pbar₂ : ∀ k : OD, Finset (CGNRoute inst k)}
    (hsub : ∀ k, Pbar₁ k ⊆ Pbar₂ k) : cgnRMPOptVal inst Pbar₂ ≤ cgnRMPOptVal inst Pbar₁ := by
  refine le_csInf ⟨_, _, _, _, _, isRestrictedCGNRMPFeasible_zero inst Pbar₁, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, ⟨hr, hl, hsupp⟩, rfl⟩
  exact csInf_le (bddBelow_cgnRMPObj inst Pbar₂)
    ⟨x, u, y, z, ⟨hr, hl, fun k p hp ↦ hsupp k p fun h1 ↦ hp (hsub k h1)⟩, rfl⟩

end CGNRMPMain

section DPTNRealCap

variable [Finite S] [Fintype L] [Fintype OD]

/-- Continuous-frequency DPTN capacity constraints on running and dwelling arcs
`\mathcal{E}^{\text{RD}}` for real line frequencies `y`. -/
def IsDPTNCapacityReal (x : ∀ k : OD, DPTNRoute inst k → ℝ) (y : L → ℝ) : Prop := by
  classical
  exact ∀ (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
    ∑ k : OD, ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows), x k q ≤
      ∑ ℓ ∈ dptnLines inst a.2.2, inst.lineCap ℓ * y ℓ

lemma isDPTNCapacityReal_def (x : ∀ k : OD, DPTNRoute inst k → ℝ) (y : L → ℝ) :
    IsDPTNCapacityReal inst x y = (by
      classical
      exact ∀ (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
        ∑ k : OD, ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows), x k q ≤
          ∑ ℓ ∈ dptnLines inst a.2.2, inst.lineCap ℓ * y ℓ) := rfl

@[simp, grind =]
lemma isDPTNCapacityReal_iff (x : ∀ k : OD, DPTNRoute inst k → ℝ) (y : L → ℝ) :
    IsDPTNCapacityReal inst x y ↔ (by
      classical
      exact ∀ (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
        ∑ k : OD, ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows), x k q ≤
          ∑ ℓ ∈ dptnLines inst a.2.2, inst.lineCap ℓ * y ℓ) := Iff.rfl

/-- Continuous-frequency DPTN passenger routing feasibility for real line frequencies `y`. -/
def IsDPTNRoutingFeasibleReal (y : L → ℝ) (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) :
    Prop := (∀ k q, 0 ≤ x k q) ∧ (∀ k, 0 ≤ u k) ∧
  (∀ k : OD, inst.demand k ≤ ∑ q ∈ dptnRouteFinset inst k, x k q + u k) ∧
  IsDPTNCapacityReal inst x y

lemma isDPTNRoutingFeasibleReal_def (y : L → ℝ) (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) :
    IsDPTNRoutingFeasibleReal inst y x u = ((∀ k q, 0 ≤ x k q) ∧ (∀ k, 0 ≤ u k) ∧
      (∀ k : OD, inst.demand k ≤ ∑ q ∈ dptnRouteFinset inst k, x k q + u k) ∧
      IsDPTNCapacityReal inst x y) := rfl

@[simp, grind =]
lemma isDPTNRoutingFeasibleReal_iff (y : L → ℝ) (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) :
    IsDPTNRoutingFeasibleReal inst y x u ↔ (∀ k q, 0 ≤ x k q) ∧ (∀ k, 0 ≤ u k) ∧
      (∀ k : OD, inst.demand k ≤ ∑ q ∈ dptnRouteFinset inst k, x k q + u k) ∧
      IsDPTNCapacityReal inst x y := Iff.rfl

theorem isDPTNRoutingFeasibleReal_zero {y : L → ℝ} (hy : ∀ ℓ, 0 ≤ y ℓ) :
    IsDPTNRoutingFeasibleReal inst y (fun _ _ ↦ 0) inst.demand := by
  classical
  exact ⟨fun _ _ ↦ le_rfl, inst.demand_nonneg, fun k ↦ by simp,
    fun a _ ↦ by
      simp only [Finset.sum_const_zero]
      exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (inst.lineCap_nonneg ℓ) (hy ℓ)⟩

end DPTNRealCap

section DPTNRMPMain

variable [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]

/-- Feasibility of `(x, u, y, z)` in the restricted master LP `RMP(Qbar)` of the DPTN model. -/
def IsRestrictedDPTNRMPFeasible (Qbar : ∀ k : OD, Finset (DPTNRoute inst k))
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) (y z : L → ℝ) : Prop :=
  IsDPTNRoutingFeasibleReal inst y x u ∧ IsLinePlanLPFeasible inst y z ∧
  (∀ k q, q ∉ Qbar k → x k q = 0)

lemma isRestrictedDPTNRMPFeasible_def (Qbar : ∀ k : OD, Finset (DPTNRoute inst k))
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) (y z : L → ℝ) :
    IsRestrictedDPTNRMPFeasible inst Qbar x u y z = (IsDPTNRoutingFeasibleReal inst y x u ∧
      IsLinePlanLPFeasible inst y z ∧ (∀ k q, q ∉ Qbar k → x k q = 0)) := rfl

@[simp, grind =]
lemma isRestrictedDPTNRMPFeasible_iff (Qbar : ∀ k : OD, Finset (DPTNRoute inst k))
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (u : OD → ℝ) (y z : L → ℝ) :
    IsRestrictedDPTNRMPFeasible inst Qbar x u y z ↔ IsDPTNRoutingFeasibleReal inst y x u ∧
      IsLinePlanLPFeasible inst y z ∧ (∀ k q, q ∉ Qbar k → x k q = 0) := Iff.rfl

theorem isRestrictedDPTNRMPFeasible_zero (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) :
    IsRestrictedDPTNRMPFeasible inst Qbar (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨isDPTNRoutingFeasibleReal_zero inst (fun _ ↦ le_rfl),
   isLinePlanLPFeasible_zero inst, fun _ _ _ ↦ rfl⟩

theorem IsRestrictedDPTNFeasible.to_isRestrictedDPTNRMPFeasible
    {Qbar : ∀ k : OD, Finset (DPTNRoute inst k)}
    {x : ∀ k : OD, DPTNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (h : IsRestrictedDPTNFeasible inst Qbar x u y z) :
    IsRestrictedDPTNRMPFeasible inst Qbar x u (fun ℓ ↦ (y ℓ : ℝ))
      (fun ℓ ↦ boolIndicator (z ℓ)) :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1⟩, h.1.2.2.2.2.to_isLinePlanLPFeasible, h.2⟩

/-- Optimal objective value of the restricted master LP `RMP(Qbar)` for DPTN. -/
noncomputable def dptnRMPOptVal (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) : ℝ :=
  sInf { obj | ∃ x u y z, IsRestrictedDPTNRMPFeasible inst Qbar x u y z ∧ obj = dptnObj inst x u }

lemma dptnRMPOptVal_def (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) :
    dptnRMPOptVal inst Qbar = sInf { obj | ∃ x u y z,
      IsRestrictedDPTNRMPFeasible inst Qbar x u y z ∧ obj = dptnObj inst x u } := rfl

theorem bddBelow_dptnRMPObj (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) :
    BddBelow { obj | ∃ x u y z,
      IsRestrictedDPTNRMPFeasible inst Qbar x u y z ∧ obj = dptnObj inst x u } :=
  ⟨0, by rintro obj ⟨x, u, y, z, h, rfl⟩; exact dptnObj_nonneg inst h.1.1 h.1.2.1⟩

theorem dptnRMPOptVal_nonneg (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) :
    0 ≤ dptnRMPOptVal inst Qbar :=
  le_csInf ⟨_, _, _, _, _, isRestrictedDPTNRMPFeasible_zero inst Qbar, rfl⟩
    (by rintro obj ⟨x, u, y, z, h, rfl⟩; exact dptnObj_nonneg inst h.1.1 h.1.2.1)

/-- The LP relaxation value of `RMP(Qbar)` lower-bounds the integer restricted `DPTN` optimum. -/
theorem dptnRMPOptVal_le_dptnRestrictedOptVal (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) :
    dptnRMPOptVal inst Qbar ≤ dptnRestrictedOptVal inst Qbar := by
  refine le_csInf ⟨_, _, _, _, _, isRestrictedDPTNFeasible_zero inst Qbar, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, h, rfl⟩
  exact csInf_le (bddBelow_dptnRMPObj inst Qbar)
    ⟨x, u, fun ℓ ↦ (y ℓ : ℝ), fun ℓ ↦ boolIndicator (z ℓ), h.to_isRestrictedDPTNRMPFeasible, rfl⟩

/-- Monotonicity of `dptnRMPOptVal` under enlarging the restricted route pool (`Qbar₁ ⊆ Qbar₂`). -/
theorem dptnRMPOptVal_antitone {Qbar₁ Qbar₂ : ∀ k : OD, Finset (DPTNRoute inst k)}
    (hsub : ∀ k, Qbar₁ k ⊆ Qbar₂ k) : dptnRMPOptVal inst Qbar₂ ≤ dptnRMPOptVal inst Qbar₁ := by
  refine le_csInf ⟨_, _, _, _, _, isRestrictedDPTNRMPFeasible_zero inst Qbar₁, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, ⟨hr, hl, hsupp⟩, rfl⟩
  exact csInf_le (bddBelow_dptnRMPObj inst Qbar₂)
    ⟨x, u, y, z, ⟨hr, hl, fun k q hq ↦ hsupp k q fun h1 ↦ hq (hsub k h1)⟩, rfl⟩

end DPTNRMPMain

end CGNRMP

section Pricing

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Reduced cost `\bar{τ}_p = τ_p - μ_k + ∑_{a ∈ p} λ_a` of a CGN route `p` for OD pair `k`
under demand duals `μ` and capacity dual assignment `lam`. -/
noncomputable def cgnReducedCost (μ : OD → ℝ) (lam : TauCeti.Assignment (CGNHom inst) ℝ)
    (k : OD) (p : CGNRoute inst k) : ℝ := cgnRouteTime inst p - μ k + TauCeti.walkCost lam p.1

lemma cgnReducedCost_def (μ : OD → ℝ) (lam : TauCeti.Assignment (CGNHom inst) ℝ)
    (k : OD) (p : CGNRoute inst k) :
    cgnReducedCost inst μ lam k p = cgnRouteTime inst p - μ k + TauCeti.walkCost lam p.1 := rfl

/-- Modified CGN arc weight `τ_a + λ_a` for the shortest-path pricing subproblem. -/
noncomputable def cgnPricingArcWeight (lam : TauCeti.Assignment (CGNHom inst) ℝ) :
    TauCeti.Assignment (CGNHom inst) ℝ := fun _ _ e ↦ cgnArcTime inst e + lam e

lemma cgnPricingArcWeight_def (lam : TauCeti.Assignment (CGNHom inst) ℝ) :
    cgnPricingArcWeight inst lam = fun _ _ e ↦ cgnArcTime inst e + lam e := rfl

@[simp, grind =]
lemma cgnPricingArcWeight_apply (lam : TauCeti.Assignment (CGNHom inst) ℝ)
    {u v : CGNVertex inst} (e : CGNHom inst u v) :
    cgnPricingArcWeight inst lam e = cgnArcTime inst e + lam e := rfl

theorem cgnPricingArcWeight_nonneg {lam : TauCeti.Assignment (CGNHom inst) ℝ} (hlam : 0 ≤ lam) :
    0 ≤ cgnPricingArcWeight inst lam :=
  fun u v e ↦ add_nonneg (cgnArcTime_nonneg inst e) (hlam u v e)

/-- Exact walk-cost representation of CGN reduced cost:
`cgnReducedCost inst μ lam k p = walkCost (cgnPricingArcWeight inst lam) p.1 - (μ k + σ)`. -/
theorem cgnReducedCost_eq_walkCost_sub (μ : OD → ℝ)
    (lam : TauCeti.Assignment (CGNHom inst) ℝ) (k : OD) (p : CGNRoute inst k) :
    cgnReducedCost inst μ lam k p =
      TauCeti.walkCost (cgnPricingArcWeight inst lam) p.1 - (μ k + inst.transferPenalty) := by
  have hadd : cgnPricingArcWeight inst lam = cgnArcTime inst + lam := rfl
  rw [cgnReducedCost_def, cgnRouteTime_eq_walkCost_sub inst (inst.origin_ne_dest k) p,
    hadd, TauCeti.walkCost_add]; ring

/-- Shortest-path characterization of negative-reduced-cost column generation on the CGN:
a negative-reduced-cost route exists for OD pair `k` iff the shortest-path completion under
`cgnPricingArcWeight inst lam` is strictly less than `μ k + inst.transferPenalty`. -/
theorem exists_neg_cgnReducedCost_iff_shortestPathCompletion_lt [Finite S] [Finite L]
    (μ : OD → ℝ) {lam : TauCeti.Assignment (CGNHom inst) ℝ} (hlam : 0 ≤ lam) (k : OD) :
    (∃ p : CGNRoute inst k, cgnReducedCost inst μ lam k p < 0) ↔
      TauCeti.shortestPathCompletion (cgnPricingArcWeight inst lam)
        (.station (inst.origin k)) (.station (inst.dest k)) <
          ((μ k + inst.transferPenalty : ℝ) : WithTop ℝ) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S; let _ : DecidableEq S := Classical.decEq S
  let _ : Fintype L := Fintype.ofFinite L; let _ : DecidableEq L := Classical.decEq L
  have hw := cgnPricingArcWeight_nonneg inst hlam
  constructor
  · rintro ⟨p, hp⟩; rw [cgnReducedCost_eq_walkCost_sub, sub_lt_zero] at hp
    exact (TauCeti.shortestPathCompletion_le_walkCost hw p.1).trans_lt (WithTop.coe_lt_coe.mpr hp)
  · intro hlt
    have hne : TauCeti.shortestPathCompletion (cgnPricingArcWeight inst lam)
        (.station (inst.origin k)) (.station (inst.dest k)) ≠ ⊤ :=
      fun htop ↦ not_lt_of_ge le_top (htop ▸ hlt)
    obtain ⟨p, hp⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion hw
      ((TauCeti.shortestPathCompletion_ne_top_iff hw).mp hne)
    refine ⟨p, ?_⟩; rw [cgnReducedCost_eq_walkCost_sub, sub_lt_zero]
    exact WithTop.coe_lt_coe.mp (hp.symm ▸ hlt)

/-- Reduced cost of a DPTN route `q` for OD pair `k` under demand duals `μ` and capacity dual
assignment `lam`. -/
noncomputable def dptnReducedCost (μ : OD → ℝ) (lam : TauCeti.Assignment (DPTNHom inst) ℝ)
    (k : OD) (q : DPTNRoute inst k) : ℝ := dptnRouteTime inst q - μ k + TauCeti.walkCost lam q.1

lemma dptnReducedCost_def (μ : OD → ℝ) (lam : TauCeti.Assignment (DPTNHom inst) ℝ)
    (k : OD) (q : DPTNRoute inst k) :
    dptnReducedCost inst μ lam k q = dptnRouteTime inst q - μ k + TauCeti.walkCost lam q.1 := rfl

/-- Modified DPTN arc weight `τ_b + λ_b` for the shortest-path pricing subproblem. -/
noncomputable def dptnPricingArcWeight (lam : TauCeti.Assignment (DPTNHom inst) ℝ) :
    TauCeti.Assignment (DPTNHom inst) ℝ := fun _ _ e ↦ dptnArcTime inst e + lam e

lemma dptnPricingArcWeight_def (lam : TauCeti.Assignment (DPTNHom inst) ℝ) :
    dptnPricingArcWeight inst lam = fun _ _ e ↦ dptnArcTime inst e + lam e := rfl

@[simp, grind =]
lemma dptnPricingArcWeight_apply (lam : TauCeti.Assignment (DPTNHom inst) ℝ)
    {u v : DPTNVertex inst} (e : DPTNHom inst u v) :
    dptnPricingArcWeight inst lam e = dptnArcTime inst e + lam e := rfl

theorem dptnPricingArcWeight_nonneg {lam : TauCeti.Assignment (DPTNHom inst) ℝ} (hlam : 0 ≤ lam) :
    0 ≤ dptnPricingArcWeight inst lam :=
  fun u v e ↦ add_nonneg (dptnArcTime_nonneg inst e) (hlam u v e)

/-- Exact walk-cost representation of DPTN reduced cost:
`dptnReducedCost inst μ lam k q = walkCost (dptnPricingArcWeight inst lam) q.1 - μ k`. -/
theorem dptnReducedCost_eq_walkCost_sub (μ : OD → ℝ)
    (lam : TauCeti.Assignment (DPTNHom inst) ℝ) (k : OD) (q : DPTNRoute inst k) :
    dptnReducedCost inst μ lam k q =
      TauCeti.walkCost (dptnPricingArcWeight inst lam) q.1 - μ k := by
  have hadd : dptnPricingArcWeight inst lam = dptnArcTime inst + lam := rfl
  rw [dptnReducedCost_def, dptnRouteTime_def, hadd, TauCeti.walkCost_add]; ring

/-- Restricted DPTN arrow family for OD pair `k`, preventing any walk from leaving an intermediate
OD-node other than `origin k` or entering an intermediate OD-node other than `dest k`. -/
def DPTNPricingHom (k : OD) (u v : DPTNVertex inst) : Type :=
  match u, v with
  | .od s, _ => PLift (s = inst.origin k) × DPTNHom inst u v
  | .trv _ _ _ _, .od s => PLift (s = inst.dest k) × DPTNHom inst u v
  | .trv _ _ _ _, .trv _ _ _ _ => DPTNHom inst u v

noncomputable instance instFintypeDPTNPricingHom [DecidableEq S] (k : OD)
    (u v : DPTNVertex inst) : Fintype (DPTNPricingHom inst k u v) := by
  cases u with
  | od _ => dsimp [DPTNPricingHom]; infer_instance
  | trv _ _ _ _ => cases v <;> dsimp [DPTNPricingHom] <;> infer_instance

/-- Forgetful projection from `DPTNPricingHom inst k` to `DPTNHom inst`. -/
def dptnPricingForgetArrow (k : OD) :
    ∀ {u v : DPTNVertex inst}, DPTNPricingHom inst k u v → DPTNHom inst u v
  | .od _, _, (_, e) => e
  | .trv _ _ _ _, .od _, (_, e) => e
  | .trv _ _ _ _, .trv _ _ _ _, e => e

/-- Pricing arc weight on `DPTNPricingHom inst k` pulled back from `dptnPricingArcWeight`. -/
noncomputable def dptnPricingHomArcWeight (lam : TauCeti.Assignment (DPTNHom inst) ℝ) (k : OD) :
    TauCeti.Assignment (DPTNPricingHom inst k) ℝ :=
  fun _ _ e ↦ dptnPricingArcWeight inst lam (dptnPricingForgetArrow inst k e)

theorem dptnPricingHomArcWeight_nonneg {lam : TauCeti.Assignment (DPTNHom inst) ℝ}
    (hlam : 0 ≤ lam) (k : OD) : 0 ≤ dptnPricingHomArcWeight inst lam k :=
  fun _ _ e ↦ dptnPricingArcWeight_nonneg inst hlam _ _ (dptnPricingForgetArrow inst k e)

private def dptnPricingWalkForget (k : OD) {u : DPTNVertex inst} : ∀ {v : DPTNVertex inst},
    TauCeti.ArrowWalk (DPTNPricingHom inst k) u v → TauCeti.ArrowWalk (DPTNHom inst) u v
  | _, .nil _ => .nil u
  | _, .cons p e => .cons (dptnPricingWalkForget k p) (dptnPricingForgetArrow inst k e)

private lemma dptnPricingWalkForget_vertices (k : OD) {u : DPTNVertex inst} :
    ∀ {v : DPTNVertex inst} (p : TauCeti.ArrowWalk (DPTNPricingHom inst k) u v),
      (dptnPricingWalkForget inst k p).vertices = p.vertices := by
  intro v p; induction p with
  | nil => simp [dptnPricingWalkForget]
  | cons p e ih =>
    change (TauCeti.ArrowWalk.cons (dptnPricingWalkForget inst k p)
      (dptnPricingForgetArrow inst k e)).vertices = (TauCeti.ArrowWalk.cons p e).vertices
    simp [ih]

private lemma dptnPricingWalkForget_walkCost (lam : TauCeti.Assignment (DPTNHom inst) ℝ)
    (k : OD) {u : DPTNVertex inst} :
    ∀ {v : DPTNVertex inst} (p : TauCeti.ArrowWalk (DPTNPricingHom inst k) u v),
      TauCeti.walkCost (dptnPricingHomArcWeight inst lam k) p =
        TauCeti.walkCost (dptnPricingArcWeight inst lam) (dptnPricingWalkForget inst k p) := by
  intro v p; induction p with
  | nil => simp [dptnPricingWalkForget]
  | cons p e ih =>
    change TauCeti.walkCost (dptnPricingHomArcWeight inst lam k) (TauCeti.ArrowWalk.cons p e) =
      TauCeti.walkCost (dptnPricingArcWeight inst lam)
        (TauCeti.ArrowWalk.cons (dptnPricingWalkForget inst k p) (dptnPricingForgetArrow inst k e))
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, ih]; rfl

private lemma isDPTNRoute_of_pricingSimplePath (k : OD)
    (q : TauCeti.SimplePath (DPTNPricingHom inst k) (.od (inst.origin k)) (.od (inst.dest k))) :
    IsDPTNRoute inst ⟨dptnPricingWalkForget inst k q.1, by
      rw [TauCeti.ArrowWalk.isPath_def, dptnPricingWalkForget_vertices]
      exact (TauCeti.ArrowWalk.isPath_def q.1).mp q.2⟩ := by
  let _ : Quiver (DPTNVertex inst) := ⟨DPTNPricingHom inst k⟩
  rw [isDPTNRoute_def, dptnPricingWalkForget_vertices]
  have hnodup : q.1.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def q.1).mp q.2
  have hcons : q.1.vertices = DPTNVertex.od (inst.origin k) :: q.1.vertices.tail :=
    List.eq_cons_of_mem_head? (Quiver.Path.vertices_head? q.1)
  have hne : q.1.vertices.tail ≠ [] := fun hemp ↦ by
    have hlen := congrArg List.length hemp
    simp only [List.length_tail, List.length_nil] at hlen
    have hvlen : q.1.vertices.length = q.1.length + 1 := Quiver.Path.vertices_length q.1
    have hq0 : q.1.length = 0 := by omega
    exact inst.origin_ne_dest k (DPTNVertex.od.inj (Quiver.Path.eq_of_length_zero q.1 hq0))
  have htail_opt : q.1.vertices.tail.getLast? = some (DPTNVertex.od (inst.dest k)) := by
    have hlast := TauCeti.ArrowWalk.vertices_getLast? q.1; rw [hcons] at hlast
    cases ht : q.1.vertices.tail with | nil => exact absurd ht hne | cons _ _ =>
      rw [ht] at hlast; simpa using hlast
  have hsplit : q.1.vertices.tail = q.1.vertices.tail.dropLast ++ [DPTNVertex.od (inst.dest k)] :=
    by have hdl := (List.dropLast_append_getLast hne).symm
       rwa [Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans htail_opt)] at hdl
  have hdest_notMem : DPTNVertex.od (inst.dest k) ∉ q.1.vertices.tail.dropLast := by
    have hnd : (q.1.vertices.tail.dropLast ++ [DPTNVertex.od (inst.dest k)]).Nodup :=
      hsplit ▸ (List.nodup_cons.mp (hcons ▸ hnodup)).2
    exact fun hmem ↦ (List.nodup_append.mp hnd).2.2 _ hmem _ (List.mem_singleton_self _) rfl
  have hall : ∀ {v : DPTNVertex inst}
      (p : TauCeti.ArrowWalk (DPTNPricingHom inst k) (.od (inst.origin k)) v),
      ∀ w ∈ p.vertices.tail, ∀ s : S, w = .od s → s = inst.dest k := by
    intro v p; induction p with
    | nil => simp
    | @cons x y p e ih =>
      intro w hw s hwo; change w ∈ (TauCeti.ArrowWalk.cons p e).vertices.tail at hw
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.tail_append_of_ne_nil (Quiver.Path.vertices_ne_nil p),
        List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact ih w hw s hwo
      · subst hwo; cases x with | od _ => exact PEmpty.elim e.2 | trv _ _ _ _ => exact e.1.down
  intro w hw s hwo
  have hs := hall q.1 w (List.mem_of_mem_dropLast hw) s hwo; subst hs; exact hdest_notMem (hwo ▸ hw)

private lemma exists_dptnPricingWalkLift (k : OD) :
    ∀ {v : DPTNVertex inst} (p : TauCeti.ArrowWalk (DPTNHom inst) (.od (inst.origin k)) v),
      (∀ w ∈ p.vertices.tail.dropLast, ∀ s : S, w ≠ .od s) →
      (∀ s : S, v = .od s →
        (p.length = 0 ∧ s = inst.origin k) ∨ (0 < p.length ∧ s = inst.dest k)) →
      ∃ p' : TauCeti.ArrowWalk (DPTNPricingHom inst k) (.od (inst.origin k)) v,
        dptnPricingWalkForget inst k p' = p := by
  let _ : Quiver (DPTNVertex inst) := ⟨DPTNHom inst⟩
  intro v p hinner hend; induction p with
  | nil => exact ⟨.nil _, rfl⟩
  | @cons x y p e ih =>
    have hp_inner : ∀ w ∈ p.vertices.tail.dropLast, ∀ s : S, w ≠ .od s := fun w hw ↦ by
      refine hinner w ?_; change w ∈ (TauCeti.ArrowWalk.cons p e).vertices.tail.dropLast
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.tail_append_of_ne_nil (Quiver.Path.vertices_ne_nil p), List.dropLast_concat]
      exact List.mem_of_mem_dropLast hw
    have hx_o_or_absurd : ∀ s : S, x = .od s → p.length = 0 ∧ s = inst.origin k := by
      intro s hxs; cases p with
      | nil => exact ⟨rfl, (DPTNVertex.od.inj hxs).symm⟩
      | cons q' e' =>
        exfalso; refine hinner _ ?_ s hxs
        simp [List.concat_eq_append, List.tail_append_of_ne_nil (Quiver.Path.vertices_ne_nil _)]
    obtain ⟨p', hp'⟩ := ih hp_inner (fun s hxs ↦ Or.inl (hx_o_or_absurd s hxs))
    have hy_d : ∀ s : S, y = .od s → s = inst.dest k := fun s hys ↦ by
      rcases hend s hys with ⟨hlen0, _⟩ | ⟨_, hs⟩
      · simp at hlen0
      · exact hs
    have he' : ∃ e' : DPTNPricingHom inst k x y, dptnPricingForgetArrow inst k e' = e := by
      cases x with
      | od s => exact ⟨(⟨(hx_o_or_absurd s rfl).2⟩, e), rfl⟩
      | trv _ _ _ _ => cases y with
        | od s' => exact ⟨(⟨hy_d s' rfl⟩, e), rfl⟩
        | trv _ _ _ _ => exact ⟨e, rfl⟩
    obtain ⟨e', rfl⟩ := he'; exact ⟨.cons p' e', by simp [dptnPricingWalkForget, hp']⟩

/-- Shortest-path characterization of negative-reduced-cost column generation on the DPTN
(excluding intermediate OD-node shortcuts via `DPTNPricingHom`): a feasible DPTN route with
negative reduced cost exists for OD pair `k` iff the shortest-path completion under
`dptnPricingHomArcWeight inst lam k` is strictly less than `μ k`. -/
theorem exists_neg_dptnReducedCost_iff_shortestPathCompletion_lt [Finite S]
    (μ : OD → ℝ) {lam : TauCeti.Assignment (DPTNHom inst) ℝ} (hlam : 0 ≤ lam) (k : OD) :
    (∃ q ∈ dptnRouteFinset inst k, dptnReducedCost inst μ lam k q < 0) ↔
      TauCeti.shortestPathCompletion (dptnPricingHomArcWeight inst lam k)
        (.od (inst.origin k)) (.od (inst.dest k)) < ((μ k : ℝ) : WithTop ℝ) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S; let _ : DecidableEq S := Classical.decEq S
  have hw := dptnPricingHomArcWeight_nonneg inst hlam k
  constructor
  · rintro ⟨q, hq, hred⟩
    have hend : ∀ s : S, DPTNVertex.od (inst := inst) (inst.dest k) = .od s →
        (q.1.length = 0 ∧ s = inst.origin k) ∨ (0 < q.1.length ∧ s = inst.dest k) :=
      fun s hs ↦ Or.inr ⟨by
        by_contra h0; have hlen0 : q.1.length = 0 := by omega
        exact inst.origin_ne_dest k (DPTNVertex.od.inj
          (@Quiver.Path.eq_of_length_zero (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ q.1 hlen0)),
        (DPTNVertex.od.inj hs).symm⟩
    obtain ⟨qlift, hforget⟩ :=
      exists_dptnPricingWalkLift inst k q.1 ((mem_dptnRouteFinset_iff inst).mp hq) hend
    rw [dptnReducedCost_eq_walkCost_sub, sub_lt_zero] at hred
    have hcost : TauCeti.walkCost (dptnPricingHomArcWeight inst lam k) qlift =
        TauCeti.walkCost (dptnPricingArcWeight inst lam) q.1 := by
      rw [dptnPricingWalkForget_walkCost, hforget]
    exact (TauCeti.shortestPathCompletion_le_walkCost hw qlift).trans_lt
      (WithTop.coe_lt_coe.mpr (hcost.trans_lt hred))
  · intro hlt
    have hne : TauCeti.shortestPathCompletion (dptnPricingHomArcWeight inst lam k)
        (.od (inst.origin k)) (.od (inst.dest k)) ≠ ⊤ :=
      fun htop ↦ not_lt_of_ge le_top (htop ▸ hlt)
    obtain ⟨p, hp⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion hw
      ((TauCeti.shortestPathCompletion_ne_top_iff hw).mp hne)
    let q : DPTNRoute inst k := ⟨dptnPricingWalkForget inst k p.1, by
      rw [TauCeti.ArrowWalk.isPath_def, dptnPricingWalkForget_vertices]
      exact (TauCeti.ArrowWalk.isPath_def p.1).mp p.2⟩
    refine ⟨q, (mem_dptnRouteFinset_iff inst).mpr (isDPTNRoute_of_pricingSimplePath inst k p), ?_⟩
    rw [dptnReducedCost_eq_walkCost_sub, sub_lt_zero, ← dptnPricingWalkForget_walkCost]
    exact WithTop.coe_lt_coe.mp (hp.symm ▸ hlt)

end Pricing

end Papers.arxiv_2606_24386
