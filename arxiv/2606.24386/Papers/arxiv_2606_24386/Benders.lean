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

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.Positivity

/-!
# Benders Decomposition for the Full Direct Connection Model (`PTN-FDC`)

Formalizes Section 5.1 of *Line Planning at Scale: Models, Methods, and Insights*
(`arXiv:2606.24386`): the disaggregation subproblem `DS(y*, x*_0)`, LP weak and strong duality,
validity and exact separation of dcmetric Benders cuts (`eq:dcmetric`), and the direct-to-indirect
recourse transfer lemma.

## Main declarations

- `IsDSPrimalFeasible`, `dsPrimalObj`, `IsDSDualFeasible`, `dsDualObj`, `IsDCMetricCut`.
- `isDirectRealizable_iff_exists_ds_eq`: master direct flows are realizable iff `DS` attains
  `∑ x0`.
- `ds_weak_duality`, `ds_strong_duality`: LP weak and strong duality for `DS(y, x0)`.
- `IsDCMetricCut.valid_of_isDirectRealizable`: validity of every dual-feasible dcmetric cut.
- `exists_violated_dcmetric_of_not_isDirectRealizable`: exact separation of violated dcmetric cuts.
- `isDirectRealizable_iff_forall_dcmetric`, `ptnFDCOptVal_eq_benders_master`: exact dcmetric-cut
  characterization of realizability and Benders master equivalence to `PTN-FDC`.
- `exists_ptnDC_transfer_of_dsPrimalFeasible`: transferring unrealized direct flow to indirect
  routes yields a feasible `PTN-FDC` routing with exact objective shift `σ * (∑ x0 - dsPrimalObj)`.

## Source correspondence

- `Sections/5Solution.tex` (Section 5.1, `eq:sub-assign`–`eq:dcmetric`):
  `IsDSPrimalFeasible`–`ptnFDCOptVal_eq_benders_master`.

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### Section 5.1: Benders Decomposition for `PTN-FDC` -/

section BendersDS

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Total direct flow assigned in the disaggregation subproblem. -/
noncomputable def dsPrimalObj [Finite S] [Fintype L] [Fintype OD]
    (w : ∀ k : OD, PTNRoute inst k → L → ℝ) : ℝ :=
  ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ

lemma dsPrimalObj_def [Finite S] [Fintype L] [Fintype OD]
    (w : ∀ k : OD, PTNRoute inst k → L → ℝ) : dsPrimalObj inst w =
      ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k,
        ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ := rfl

theorem dsPrimalObj_nonneg [Finite S] [Fintype L] [Fintype OD]
    {w : ∀ k : OD, PTNRoute inst k → L → ℝ} (hw : ∀ k r ℓ, 0 ≤ w k r ℓ) :
    0 ≤ dsPrimalObj inst w :=
  Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun ℓ _ ↦ hw k r ℓ

/-- Dual feasibility of multipliers `(α, β)` in the disaggregation subproblem. -/
def IsDSDualFeasible [DecidableEq S] [Finite S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ) : Prop := by
  classical
  exact (∀ k r, 0 ≤ α k r) ∧ (∀ ℓ c, 0 ≤ β ℓ c) ∧
    (∀ (k : OD), ∀ r ∈ ptnDirectRouteFinset inst k, ∀ ℓ ∈ directSupportingLines inst r,
      1 ≤ α k r + ∑ c ∈ Finset.univ.filter
        (fun c : inst.ptn.edgeSet ↦ ptnRouteUsesEdge inst r c), β ℓ c)

lemma isDSDualFeasible_def [DecidableEq S] [Finite S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ) :
    IsDSDualFeasible inst α β = (by
      classical
      exact (∀ k r, 0 ≤ α k r) ∧ (∀ ℓ c, 0 ≤ β ℓ c) ∧
        (∀ (k : OD), ∀ r ∈ ptnDirectRouteFinset inst k, ∀ ℓ ∈ directSupportingLines inst r,
          1 ≤ α k r + ∑ c ∈ Finset.univ.filter
            (fun c : inst.ptn.edgeSet ↦ ptnRouteUsesEdge inst r c), β ℓ c)) := rfl

@[simp, grind =]
lemma isDSDualFeasible_iff [DecidableEq S] [Finite S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ) :
    IsDSDualFeasible inst α β ↔ (by
      classical
      exact (∀ k r, 0 ≤ α k r) ∧ (∀ ℓ c, 0 ≤ β ℓ c) ∧
        (∀ (k : OD), ∀ r ∈ ptnDirectRouteFinset inst k, ∀ ℓ ∈ directSupportingLines inst r,
          1 ≤ α k r + ∑ c ∈ Finset.univ.filter
            (fun c : inst.ptn.edgeSet ↦ ptnRouteUsesEdge inst r c), β ℓ c)) := Iff.rfl

private lemma filter_ptnRouteUsesEdge_eq_lineEdgeFinset [DecidableEq S] [Fintype inst.ptn.edgeSet]
    {k : OD} {r : PTNRoute inst k} {ℓ : L} (hsup : SupportsDirectRoute inst ℓ r) :
    (by
      classical
      exact Finset.univ.filter (fun c : inst.ptn.edgeSet ↦ ptnRouteUsesEdge inst r c)) = (by
      classical
      exact (inst.lineEdgeFinset ℓ).filter (fun c ↦ ptnRouteUsesEdge inst r c)) := by
  classical
  ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    LinePlanningInstance.mem_lineEdgeFinset_iff]
  exact ⟨fun hc ↦ ⟨hsup.usesEdge hc, hc⟩, And.right⟩

section BendersDSCore

variable [DecidableEq S] [Finite S] [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]

/-- Primal feasibility of line-assignment flow `w` in the disaggregation subproblem for line
frequencies `y` and prescribed direct flows `x0`. -/
def IsDSPrimalFeasible (y : L → ℕ) (x0 : ∀ k : OD, PTNRoute inst k → ℝ)
    (w : ∀ k : OD, PTNRoute inst k → L → ℝ) : Prop := by
  classical
  exact (∀ k r ℓ, 0 ≤ w k r ℓ) ∧ (∀ k : OD, ∀ r ∈ ptnDirectRouteFinset inst k,
    ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ ≤ x0 k r) ∧
    (∀ (ℓ : L) (c : inst.ptn.edgeSet), c ∈ inst.lineEdgeFinset ℓ →
      ∑ k : OD, ∑ r ∈ (ptnDirectRouteFinset inst k).filter
        (fun r ↦ ptnRouteUsesEdge inst r c ∧ SupportsDirectRoute inst ℓ r), w k r ℓ ≤
        inst.lineCap ℓ * (y ℓ : ℝ))

lemma isDSPrimalFeasible_def (y : L → ℕ) (x0 : ∀ k : OD, PTNRoute inst k → ℝ)
    (w : ∀ k : OD, PTNRoute inst k → L → ℝ) : IsDSPrimalFeasible inst y x0 w = (by
      classical
      exact (∀ k r ℓ, 0 ≤ w k r ℓ) ∧ (∀ k : OD, ∀ r ∈ ptnDirectRouteFinset inst k,
        ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ ≤ x0 k r) ∧
        (∀ (ℓ : L) (c : inst.ptn.edgeSet), c ∈ inst.lineEdgeFinset ℓ →
          ∑ k : OD, ∑ r ∈ (ptnDirectRouteFinset inst k).filter
            (fun r ↦ ptnRouteUsesEdge inst r c ∧ SupportsDirectRoute inst ℓ r), w k r ℓ ≤
            inst.lineCap ℓ * (y ℓ : ℝ))) := rfl

@[simp, grind =]
lemma isDSPrimalFeasible_iff (y : L → ℕ) (x0 : ∀ k : OD, PTNRoute inst k → ℝ)
    (w : ∀ k : OD, PTNRoute inst k → L → ℝ) : IsDSPrimalFeasible inst y x0 w ↔ (by
      classical
      exact (∀ k r ℓ, 0 ≤ w k r ℓ) ∧ (∀ k : OD, ∀ r ∈ ptnDirectRouteFinset inst k,
        ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ ≤ x0 k r) ∧
        (∀ (ℓ : L) (c : inst.ptn.edgeSet), c ∈ inst.lineEdgeFinset ℓ →
          ∑ k : OD, ∑ r ∈ (ptnDirectRouteFinset inst k).filter
            (fun r ↦ ptnRouteUsesEdge inst r c ∧ SupportsDirectRoute inst ℓ r), w k r ℓ ≤
            inst.lineCap ℓ * (y ℓ : ℝ))) := Iff.rfl

/-- Dual objective of the disaggregation subproblem at `(y, x0)` and multipliers `(α, β)`. -/
noncomputable def dsDualObj (y : L → ℕ) (x0 : ∀ k : OD, PTNRoute inst k → ℝ)
    (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ) : ℝ :=
  ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, α k r * x0 k r +
    ∑ ℓ : L, ∑ c ∈ inst.lineEdgeFinset ℓ, β ℓ c * (inst.lineCap ℓ * (y ℓ : ℝ))

lemma dsDualObj_def (y : L → ℕ) (x0 : ∀ k : OD, PTNRoute inst k → ℝ)
    (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ) :
    dsDualObj inst y x0 α β = ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, α k r * x0 k r +
      ∑ ℓ : L, ∑ c ∈ inst.lineEdgeFinset ℓ, β ℓ c * (inst.lineCap ℓ * (y ℓ : ℝ)) := rfl

/-- The dcmetric Benders cut associated with dual multipliers `(α, β)` evaluated at `(x0, y)`. -/
def IsDCMetricCut (α : ∀ k : OD, PTNRoute inst k → ℝ)
    (β : L → inst.ptn.edgeSet → ℝ) (x0 : ∀ k : OD, PTNRoute inst k → ℝ) (y : L → ℕ) : Prop :=
  ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, (1 - α k r) * x0 k r ≤
    ∑ ℓ : L, ∑ c ∈ inst.lineEdgeFinset ℓ, β ℓ c * (inst.lineCap ℓ * (y ℓ : ℝ))

lemma isDCMetricCut_def (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ)
    (x0 : ∀ k : OD, PTNRoute inst k → ℝ) (y : L → ℕ) : IsDCMetricCut inst α β x0 y =
      (∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, (1 - α k r) * x0 k r ≤
        ∑ ℓ : L, ∑ c ∈ inst.lineEdgeFinset ℓ, β ℓ c * (inst.lineCap ℓ * (y ℓ : ℝ))) := rfl

@[simp, grind =]
lemma isDCMetricCut_iff (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ)
    (x0 : ∀ k : OD, PTNRoute inst k → ℝ) (y : L → ℕ) : IsDCMetricCut inst α β x0 y ↔
      ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, (1 - α k r) * x0 k r ≤
        ∑ ℓ : L, ∑ c ∈ inst.lineEdgeFinset ℓ, β ℓ c * (inst.lineCap ℓ * (y ℓ : ℝ)) := Iff.rfl

private lemma isDCMetricCut_iff_sum_le_dsDualObj (α : ∀ k : OD, PTNRoute inst k → ℝ)
    (β : L → inst.ptn.edgeSet → ℝ) (x0 : ∀ k : OD, PTNRoute inst k → ℝ) (y : L → ℕ) :
    IsDCMetricCut inst α β x0 y ↔
      ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r ≤ dsDualObj inst y x0 α β := by
  rw [isDCMetricCut_iff, dsDualObj_def]
  have hrew : ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, (1 - α k r) * x0 k r =
      (∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r) -
        ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, α k r * x0 k r := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [hrew, sub_le_iff_le_add']

/-- Direct passenger flows `x0` are realizable over `y` if and only if some feasible
disaggregation flow attains total assigned flow `∑ x0` on direct routes. -/
theorem isDirectRealizable_iff_exists_ds_eq (x0 : ∀ k : OD, PTNRoute inst k → ℝ) (y : L → ℕ) :
    IsDirectRealizable inst x0 y ↔
      ∃ w : ∀ k : OD, PTNRoute inst k → L → ℝ, IsDSPrimalFeasible inst y x0 w ∧
        dsPrimalObj inst w = ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r := by
  classical
  constructor
  · rintro ⟨w, hw0, hsum, hwcap⟩
    exact ⟨w, ⟨hw0, fun k r hr ↦ (hsum k r hr).le, hwcap⟩,
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r hr ↦ hsum k r hr⟩
  · rintro ⟨w, hw, heq⟩; refine ⟨w, hw.1, fun k r hr ↦ ?_, hw.2.2⟩
    have hd : ∀ k : OD, ∀ r ∈ ptnDirectRouteFinset inst k,
        0 ≤ x0 k r - ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ :=
      fun k r hr ↦ sub_nonneg.mpr (hw.2.1 k r hr)
    have hsum0 : ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k,
        (x0 k r - ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ) = 0 := by
      simp only [Finset.sum_sub_distrib]; rw [← dsPrimalObj_def, heq, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun r hr ↦ hd k r hr]
      at hsum0
    have hk := hsum0 k (Finset.mem_univ k)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦ hd k r hr] at hk
    exact (sub_eq_zero.mp (hk r hr)).symm

/-- Weak duality for the disaggregation subproblem: every primal feasible disaggregation flow
`w` has objective at most the dual objective of any dual feasible `(α, β)`. -/
theorem ds_weak_duality {y : L → ℕ} {x0 : ∀ k : OD, PTNRoute inst k → ℝ}
    {w : ∀ k : OD, PTNRoute inst k → L → ℝ}
    {α : ∀ k : OD, PTNRoute inst k → ℝ} {β : L → inst.ptn.edgeSet → ℝ}
    (hw : IsDSPrimalFeasible inst y x0 w) (hdual : IsDSDualFeasible inst α β) :
    dsPrimalObj inst w ≤ dsDualObj inst y x0 α β := by
  classical
  have hstep1 : dsPrimalObj inst w ≤ ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k,
      ∑ ℓ ∈ directSupportingLines inst r, (α k r + ∑ c ∈ (inst.lineEdgeFinset ℓ).filter
        (fun c ↦ ptnRouteUsesEdge inst r c), β ℓ c) * w k r ℓ := by
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun r hr ↦
      Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    have hd := hdual.2.2 k r hr ℓ hℓ
    rw [filter_ptnRouteUsesEdge_eq_lineEdgeFinset inst ((mem_directSupportingLines_iff inst).mp hℓ)]
      at hd
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (hw.1 k r ℓ)
  have hsplit : (∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, ∑ ℓ ∈ directSupportingLines inst r,
        (α k r + ∑ c ∈ (inst.lineEdgeFinset ℓ).filter (fun c ↦ ptnRouteUsesEdge inst r c),
          β ℓ c) * w k r ℓ) =
      (∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, α k r *
        ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ) +
      (∑ ℓ : L, ∑ c ∈ inst.lineEdgeFinset ℓ, β ℓ c * ∑ k : OD, ∑ r ∈
        (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c ∧
          SupportsDirectRoute inst ℓ r), w k r ℓ) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
    have hinner : ∀ k : OD, (∑ r ∈ ptnDirectRouteFinset inst k, ∑ ℓ ∈ directSupportingLines inst r,
        (∑ c ∈ (inst.lineEdgeFinset ℓ).filter (fun c ↦ ptnRouteUsesEdge inst r c),
          β ℓ c) * w k r ℓ) = ∑ ℓ : L, ∑ c ∈ inst.lineEdgeFinset ℓ, β ℓ c *
          ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c ∧
            SupportsDirectRoute inst ℓ r), w k r ℓ := fun k ↦ by
      calc
        _ = ∑ r ∈ ptnDirectRouteFinset inst k, ∑ ℓ : L, if SupportsDirectRoute inst ℓ r then
              ∑ c ∈ inst.lineEdgeFinset ℓ, if ptnRouteUsesEdge inst r c then β ℓ c * w k r ℓ else 0
            else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext ℓ; simp [mem_directSupportingLines_iff]) fun ℓ _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_filter]
        _ = ∑ ℓ : L, ∑ r ∈ ptnDirectRouteFinset inst k, ∑ c ∈ inst.lineEdgeFinset ℓ,
              if ptnRouteUsesEdge inst r c ∧ SupportsDirectRoute inst ℓ r then
                β ℓ c * w k r ℓ else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hsup : SupportsDirectRoute inst ℓ r
          · simp [(supportsDirectRoute_iff inst ℓ r).mp hsup]
          · simp [(supportsDirectRoute_iff inst ℓ r).not.mp hsup]
        _ = _ := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum, Finset.sum_filter]
    simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
  exact hstep1.trans (hsplit.trans_le (add_le_add
    (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun r hr ↦
      mul_le_mul_of_nonneg_left (hw.2.1 k r hr) (hdual.1 k r))
    (Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun c hc ↦
      mul_le_mul_of_nonneg_left (hw.2.2 ℓ c hc) (hdual.2.1 ℓ c))))

end BendersDSCore

section DSStrongDuality

open scoped Matrix

private abbrev DSRowAssign {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) [Fintype S] :=
  Σ k : OD, { r : PTNRoute inst k // r ∈ ptnDirectRouteFinset inst k }

private abbrev DSRowCap {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) [DecidableEq S] [Fintype inst.ptn.edgeSet] :=
  Σ ℓ : L, { c : inst.ptn.edgeSet // c ∈ inst.lineEdgeFinset ℓ }

private abbrev DSColVar {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) [Fintype S] [Fintype L] :=
  Σ kr : DSRowAssign inst, { ℓ : L // ℓ ∈ directSupportingLines inst kr.2.1 }

section DSMatrixLemmas

variable [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]

private noncomputable def dsMatrix : Matrix (DSRowAssign inst ⊕ DSRowCap inst) (DSColVar inst) ℝ :=
  by
    classical
    exact Matrix.of fun i j ↦ match i with
      | .inl kr => if kr = j.1 then (-1 : ℝ) else 0
      | .inr ℓc => if ℓc.1 = j.2.1 ∧ ptnRouteUsesEdge inst j.1.2.1 ℓc.2.1 then (-1 : ℝ) else 0

private lemma dsMatrix_mulVec_inl (wVec : DSColVar inst → ℝ) (w : ∀ k : OD, PTNRoute inst k → L → ℝ)
    (hw : ∀ j : DSColVar inst, wVec j = w j.1.1 j.1.2.1 j.2.1) (kr : DSRowAssign inst) :
    (dsMatrix inst *ᵥ wVec) (.inl kr) =
      -∑ ℓ ∈ directSupportingLines inst kr.2.1, w kr.1 kr.2.1 ℓ := by
  classical
  simp only [Matrix.mulVec, dotProduct, dsMatrix, Matrix.of_apply]; rw [Fintype.sum_sigma]
  have hterm : ∀ kr' : DSRowAssign inst,
      (∑ ℓ : { ℓ : L // ℓ ∈ directSupportingLines inst kr'.2.1 },
        (if kr = kr' then (-1 : ℝ) else 0) * wVec ⟨kr', ℓ⟩) =
      if kr' = kr then -∑ ℓ ∈ directSupportingLines inst kr.2.1, w kr.1 kr.2.1 ℓ else 0 := by
    intro kr'; by_cases h : kr' = kr
    · subst h; simp only [ite_true, neg_mul, one_mul, Finset.sum_neg_distrib, hw]; congr 1
      exact Finset.sum_coe_sort (directSupportingLines inst kr'.2.1) (fun ℓ ↦ w kr'.1 kr'.2.1 ℓ)
    · simp [h, Ne.symm h]
  simp_rw [hterm]; simp

private lemma dsMatrix_mulVec_inr (wVec : DSColVar inst → ℝ) (w : ∀ k : OD, PTNRoute inst k → L → ℝ)
    (hw : ∀ j : DSColVar inst, wVec j = w j.1.1 j.1.2.1 j.2.1) (ℓc : DSRowCap inst) :
    (dsMatrix inst *ᵥ wVec) (.inr ℓc) = -∑ k : OD, ∑ r ∈ @Finset.filter _
        (fun r ↦ ptnRouteUsesEdge inst r ℓc.2.1 ∧ SupportsDirectRoute inst ℓc.1 r)
        (Classical.decPred _) (ptnDirectRouteFinset inst k), w k r ℓc.1 := by
  classical
  simp only [Matrix.mulVec, dotProduct, dsMatrix, Matrix.of_apply]
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∀ r : { r : PTNRoute inst k // r ∈ ptnDirectRouteFinset inst k },
      (∑ ℓ : { ℓ : L // ℓ ∈ directSupportingLines inst r.1 },
        (if ℓc.1 = ℓ.1 ∧ ptnRouteUsesEdge inst r.1 ℓc.2.1 then (-1 : ℝ) else 0) *
          wVec ⟨⟨k, r⟩, ℓ⟩) = -(if ptnRouteUsesEdge inst r.1 ℓc.2.1 ∧
        SupportsDirectRoute inst ℓc.1 r.1 then w k r.1 ℓc.1 else 0) := by
    intro r; by_cases hc : ptnRouteUsesEdge inst r.1 ℓc.2.1 ∧ SupportsDirectRoute inst ℓc.1 r.1
    · have hm : ℓc.1 ∈ directSupportingLines inst r.1 :=
        (mem_directSupportingLines_iff inst).mpr hc.2
      simp only [hc, and_true, hw]; rw [Finset.sum_eq_single ⟨ℓc.1, hm⟩] <;>
        [simp; (intro ℓ' _ hne; simp [show ℓc.1 ≠ ℓ'.1 from fun h ↦ hne (Subtype.ext h.symm)]);
          (intro hb; exact False.elim (hb (Finset.mem_univ _)))]
    · simp only [hc, ite_false, neg_zero]; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_; split_ifs with hm
      · exact False.elim (hc ⟨hm.2, (mem_directSupportingLines_iff inst).mp (hm.1 ▸ ℓ.2)⟩)
      · exact zero_mul _
  simp_rw [hinner, Finset.sum_neg_distrib]; congr 1
  rw [Finset.sum_coe_sort (ptnDirectRouteFinset inst k) (fun r ↦ if ptnRouteUsesEdge inst r ℓc.2.1
    ∧ SupportsDirectRoute inst ℓc.1 r then w k r ℓc.1 else 0), ← Finset.sum_filter]
  exact Finset.sum_congr (congrArg (fun d ↦ @Finset.filter _ _ d _) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl

private lemma dsMatrix_transpose_mulVec (uVec : DSRowAssign inst ⊕ DSRowCap inst → ℝ)
    (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ)
    (hα : ∀ kr : DSRowAssign inst, uVec (.inl kr) = α kr.1 kr.2.1)
    (hβ : ∀ ℓc : DSRowCap inst, uVec (.inr ℓc) = β ℓc.1 ℓc.2.1) (j : DSColVar inst) :
    ((dsMatrix inst)ᵀ *ᵥ uVec) j = -α j.1.1 j.1.2.1 - ∑ c ∈ @Finset.filter _
      (fun c : inst.ptn.edgeSet ↦ ptnRouteUsesEdge inst j.1.2.1 c)
      (Classical.decPred _) Finset.univ, β j.2.1 c := by
  classical
  rcases j with ⟨⟨k, r, hr⟩, ⟨ℓ, hℓ⟩⟩
  have hsup : SupportsDirectRoute inst ℓ r := (mem_directSupportingLines_iff inst).mp hℓ
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dsMatrix, Matrix.of_apply,
    Fintype.sum_sum_type]
  have h1 : (∑ kr' : DSRowAssign inst,
      (if kr' = ⟨k, r, hr⟩ then (-1 : ℝ) else 0) * uVec (.inl kr')) = -α k r := by simp [hα]
  have h2 : (∑ ℓc : DSRowCap inst,
        (if ℓc.1 = ℓ ∧ ptnRouteUsesEdge inst r ℓc.2.1 then (-1 : ℝ) else 0) * uVec (.inr ℓc)) =
      -∑ e ∈ (inst.lineEdgeFinset ℓ).filter (fun e ↦ ptnRouteUsesEdge inst r e), β ℓ e := by
    rw [Fintype.sum_sigma]
    have hterm : ∀ ℓ' : L, (∑ e : { e : inst.ptn.edgeSet // e ∈ inst.lineEdgeFinset ℓ' },
          (if ℓ' = ℓ ∧ ptnRouteUsesEdge inst r e.1 then (-1 : ℝ) else 0) * uVec (.inr ⟨ℓ', e⟩)) =
        if ℓ' = ℓ then
          -∑ e ∈ (inst.lineEdgeFinset ℓ).filter (fun e ↦ ptnRouteUsesEdge inst r e), β ℓ e
        else 0 := fun ℓ' ↦ by
      by_cases h : ℓ' = ℓ
      · subst h; simp only [true_and, ite_true, ← Finset.sum_neg_distrib]
        have hin : ∀ e : { e : inst.ptn.edgeSet // e ∈ inst.lineEdgeFinset ℓ' },
            (if ptnRouteUsesEdge inst r e.1 then (-1 : ℝ) else 0) * uVec (.inr ⟨ℓ', e⟩) =
            if ptnRouteUsesEdge inst r e.1 then -β ℓ' e.1 else 0 :=
          fun e ↦ by split_ifs <;> simp [hβ]
        simp_rw [hin]
        rw [Finset.sum_coe_sort (inst.lineEdgeFinset ℓ')
          (fun e ↦ if ptnRouteUsesEdge inst r e then -β ℓ' e else 0), ← Finset.sum_filter]
      · simp [h]
    simp_rw [hterm]; simp
  rw [h1, h2]
  have hfilt : (inst.lineEdgeFinset ℓ).filter (fun e ↦ ptnRouteUsesEdge inst r e) =
      @Finset.filter _ (fun c : inst.ptn.edgeSet ↦ ptnRouteUsesEdge inst r c)
        (Classical.decPred _) Finset.univ := by
    convert (filter_ptnRouteUsesEdge_eq_lineEdgeFinset inst hsup).symm
  rw [hfilt]; congr 1; congr 1
  exact Finset.sum_congr (congrArg (fun d ↦ @Finset.filter _ _ d _) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl

end DSMatrixLemmas

/-- Strong duality for the disaggregation subproblem whenever `0 ≤ x0`: there exist optimal
primal flow `w` and optimal dual multipliers `(α, β)` attaining equal objective values. -/
theorem ds_strong_duality [DecidableEq S] [Finite S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet]
    (y : L → ℕ) (x0 : ∀ k : OD, PTNRoute inst k → ℝ) (hx0 : ∀ k r, 0 ≤ x0 k r) :
    ∃ (w : ∀ k : OD, PTNRoute inst k → L → ℝ)
      (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ),
      IsDSPrimalFeasible inst y x0 w ∧
      (∀ w', IsDSPrimalFeasible inst y x0 w' → dsPrimalObj inst w' ≤ dsPrimalObj inst w) ∧
      IsDSDualFeasible inst α β ∧
      (∀ α' β', IsDSDualFeasible inst α' β' →
        dsDualObj inst y x0 α β ≤ dsDualObj inst y x0 α' β') ∧
      dsPrimalObj inst w = dsDualObj inst y x0 α β := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let b : DSRowAssign inst ⊕ DSRowCap inst → ℝ :=
    Sum.elim (fun kr ↦ -x0 kr.1 kr.2.1) (fun ℓc ↦ -(inst.lineCap ℓc.1 * (y ℓc.1 : ℝ)))
  let c : DSColVar inst → ℝ := fun _ ↦ -1
  have hP_to_ineq : ∀ w : ∀ k : OD, PTNRoute inst k → L → ℝ, IsDSPrimalFeasible inst y x0 w →
      LinearProgramming.IsIneqPrimalFeasible (dsMatrix inst) b
        (fun j : DSColVar inst ↦ w j.1.1 j.1.2.1 j.2.1) := by
    intro w hw; refine ⟨fun i ↦ ?_, fun j ↦ hw.1 j.1.1 j.1.2.1 j.2.1⟩
    rcases i with kr | ℓc
    · rw [dsMatrix_mulVec_inl inst _ w (fun _ ↦ rfl) kr]; simpa [b] using hw.2.1 kr.1 kr.2.1 kr.2.2
    · rw [dsMatrix_mulVec_inr inst _ w (fun _ ↦ rfl) ℓc]
      have hcap := hw.2.2 ℓc.1 ℓc.2.1 ℓc.2.2
      have hc : (∑ k : OD, ∑ r ∈ @Finset.filter _
          (fun r ↦ ptnRouteUsesEdge inst r ℓc.2.1 ∧ SupportsDirectRoute inst ℓc.1 r)
          (Classical.decPred _) (ptnDirectRouteFinset inst k), w k r ℓc.1) = _ :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (Finset.filter_congr_decidable _ _ _)
          fun _ _ ↦ rfl
      dsimp only [b, Sum.elim_inr]; linarith [hcap, hc]
  have hD_to_ineq : ∀ α β, IsDSDualFeasible inst α β →
      LinearProgramming.IsIneqDualFeasible (dsMatrix inst) c (Sum.elim
        (fun kr : DSRowAssign inst ↦ α kr.1 kr.2.1) (fun ℓc : DSRowCap inst ↦ β ℓc.1 ℓc.2.1)) := by
    intro α β hdual
    refine ⟨fun j ↦ ?_, Sum.rec (fun kr ↦ hdual.1 kr.1 kr.2.1) (fun ℓc ↦ hdual.2.1 ℓc.1 ℓc.2.1)⟩
    let uV := Sum.elim (fun kr : DSRowAssign inst ↦ α kr.1 kr.2.1)
      (fun ℓc : DSRowCap inst ↦ β ℓc.1 ℓc.2.1)
    rw [dsMatrix_transpose_mulVec inst uV α β (fun _ ↦ rfl) (fun _ ↦ rfl) j]
    have hd := hdual.2.2 j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2
    have hc : (∑ e ∈ @Finset.filter _ (fun e : inst.ptn.edgeSet ↦ ptnRouteUsesEdge inst j.1.2.1 e)
        (Classical.decPred _) Finset.univ, β j.2.1 e) = _ :=
      Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl
    dsimp only [c]; linarith [hd, hc]
  obtain ⟨wVec, uVec, hwOpt, huOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      ⟨_, hP_to_ineq (fun _ _ _ ↦ 0) ⟨fun _ _ _ ↦ le_rfl, fun k r _ ↦ by simpa using hx0 k r,
        fun ℓ _ _ ↦ by simpa using mul_nonneg (inst.lineCap_nonneg ℓ) (Nat.cast_nonneg _)⟩⟩
      ⟨_, hD_to_ineq (fun _ _ ↦ 1) (fun _ _ ↦ 0)
        ⟨fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ by simp⟩⟩
  let w : ∀ k : OD, PTNRoute inst k → L → ℝ := fun k r ℓ ↦
    if hr : r ∈ ptnDirectRouteFinset inst k then
      if hℓ : ℓ ∈ directSupportingLines inst r then wVec ⟨⟨k, r, hr⟩, ⟨ℓ, hℓ⟩⟩ else 0 else 0
  let α : ∀ k : OD, PTNRoute inst k → ℝ := fun k r ↦
    if hr : r ∈ ptnDirectRouteFinset inst k then uVec (.inl ⟨k, r, hr⟩) else 0
  let β : L → inst.ptn.edgeSet → ℝ := fun ℓ e ↦
    if he : e ∈ inst.lineEdgeFinset ℓ then uVec (.inr ⟨ℓ, e, he⟩) else 0
  have hwVec_at : ∀ j : DSColVar inst, w j.1.1 j.1.2.1 j.2.1 = wVec j := fun j ↦ by
    dsimp only [w]; split_ifs with h1 h2 <;> [rfl; exact absurd j.2.2 h2; exact absurd j.1.2.2 h1]
  have huVec_inl : ∀ kr : DSRowAssign inst, α kr.1 kr.2.1 = uVec (.inl kr) :=
    fun kr ↦ by dsimp only [α]; split_ifs with h <;> [rfl; exact absurd kr.2.2 h]
  have huVec_inr : ∀ ℓc : DSRowCap inst, β ℓc.1 ℓc.2.1 = uVec (.inr ℓc) :=
    fun ℓc ↦ by dsimp only [β]; split_ifs with h <;> [rfl; exact absurd ℓc.2.2 h]
  have hdsP_obj : ∀ w' : ∀ k : OD, PTNRoute inst k → L → ℝ,
      c ⬝ᵥ (fun j : DSColVar inst ↦ w' j.1.1 j.1.2.1 j.2.1) = -dsPrimalObj inst w' := by
    intro w'; rw [dotProduct, Fintype.sum_sigma, Fintype.sum_sigma, dsPrimalObj_def,
      ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_coe_sort (ptnDirectRouteFinset inst k)
      (fun r ↦ -∑ ℓ ∈ directSupportingLines inst r, w' k r ℓ)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_coe_sort (directSupportingLines inst r.1)
      (fun ℓ ↦ -w' k r.1 ℓ)]; simp [c]
  have hdsD_obj : ∀ α' β', b ⬝ᵥ Sum.elim (fun kr : DSRowAssign inst ↦ α' kr.1 kr.2.1)
        (fun ℓc : DSRowCap inst ↦ β' ℓc.1 ℓc.2.1) = -dsDualObj inst y x0 α' β' := by
    intro α' β'; rw [dotProduct, Fintype.sum_sum_type, dsDualObj_def, neg_add]; congr 1
    · simp only [Fintype.sum_sigma, Sum.elim_inl, b, neg_mul, Finset.sum_neg_distrib]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simpa [mul_comm] using
        Finset.sum_coe_sort (ptnDirectRouteFinset inst k) (fun r ↦ α' k r * x0 k r)
    · simp only [Fintype.sum_sigma, Sum.elim_inr, b, neg_mul, Finset.sum_neg_distrib]; congr 1
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simpa [mul_comm] using Finset.sum_coe_sort (inst.lineEdgeFinset ℓ)
        (fun e ↦ β' ℓ e * (inst.lineCap ℓ * (y ℓ : ℝ)))
  have hw_feas : IsDSPrimalFeasible inst y x0 w := by
    have hP := hwOpt.isIneqPrimalFeasible
    refine ⟨fun k r ℓ ↦ ?_, fun k r hr ↦ ?_, fun ℓ e he ↦ ?_⟩
    · dsimp only [w]; split_ifs with hr hℓ <;>
        [exact hP.nonneg ⟨⟨k, r, hr⟩, ⟨ℓ, hℓ⟩⟩; exact le_rfl; exact le_rfl]
    · have hi := hP.le_mulVec (.inl ⟨k, r, hr⟩)
      rw [dsMatrix_mulVec_inl inst wVec w (fun j ↦ (hwVec_at j).symm) ⟨k, r, hr⟩] at hi
      dsimp only [b, Sum.elim_inl] at hi; linarith
    · have hi := hP.le_mulVec (.inr ⟨ℓ, e, he⟩)
      rw [dsMatrix_mulVec_inr inst wVec w (fun j ↦ (hwVec_at j).symm) ⟨ℓ, e, he⟩] at hi
      have hc : (∑ k : OD, ∑ r ∈ @Finset.filter _
          (fun r ↦ ptnRouteUsesEdge inst r e ∧ SupportsDirectRoute inst ℓ r)
          (Classical.decPred _) (ptnDirectRouteFinset inst k), w k r ℓ) = _ :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (Finset.filter_congr_decidable _ _ _)
          fun _ _ ↦ rfl
      dsimp only [b, Sum.elim_inr] at hi; linarith [hi, hc]
  have hdual_feas : IsDSDualFeasible inst α β := by
    have hD := huOpt.isIneqDualFeasible
    refine ⟨fun k r ↦ ?_, fun ℓ e ↦ ?_, fun k r hr ℓ hℓ ↦ ?_⟩
    · dsimp only [α]; split_ifs with hr <;> [exact hD.nonneg (.inl ⟨k, r, hr⟩); exact le_rfl]
    · dsimp only [β]; split_ifs with he <;> [exact hD.nonneg (.inr ⟨ℓ, e, he⟩); exact le_rfl]
    · have hj := hD.le ⟨⟨k, r, hr⟩, ⟨ℓ, hℓ⟩⟩
      rw [dsMatrix_transpose_mulVec inst uVec α β (fun kr ↦ (huVec_inl kr).symm)
        (fun ℓc ↦ (huVec_inr ℓc).symm) ⟨⟨k, r, hr⟩, ⟨ℓ, hℓ⟩⟩] at hj
      have hc : (∑ c ∈ @Finset.filter _ (fun c : inst.ptn.edgeSet ↦ ptnRouteUsesEdge inst r c)
          (Classical.decPred _) Finset.univ, β ℓ c) = _ :=
        Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl
      dsimp only [c] at hj; linarith [hj, hc]
  have hwVec_eq : (fun j : DSColVar inst ↦ w j.1.1 j.1.2.1 j.2.1) = wVec := funext hwVec_at
  have huVec_eq : Sum.elim (fun kr : DSRowAssign inst ↦ α kr.1 kr.2.1)
      (fun ℓc : DSRowCap inst ↦ β ℓc.1 ℓc.2.1) = uVec := by
    ext i; rcases i with kr | ℓc <;> [exact huVec_inl kr; exact huVec_inr ℓc]
  refine ⟨w, α, β, hw_feas, fun w' hw' ↦ ?_, hdual_feas, fun α' β' hdual' ↦ ?_, ?_⟩
  · have hle := hwOpt.le_dotProduct (hP_to_ineq w' hw')
    rw [← hwVec_eq, hdsP_obj w, hdsP_obj w'] at hle; linarith
  · have hle := huOpt.dotProduct_le (hD_to_ineq α' β' hdual')
    rw [← huVec_eq, hdsD_obj α β, hdsD_obj α' β'] at hle; linarith
  · rw [← hwVec_eq, ← huVec_eq, hdsP_obj w, hdsD_obj α β] at hEq; linarith

end DSStrongDuality

section BendersDSCuts

variable [DecidableEq S] [Finite S] [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]

/-- Validity of the dcmetric Benders cut: whenever `(x0, y)` is directly realizable and `(α, β)`
is dual feasible for the disaggregation subproblem, the dcmetric inequality holds. -/
theorem IsDCMetricCut.valid_of_isDirectRealizable
    {α : ∀ k : OD, PTNRoute inst k → ℝ} {β : L → inst.ptn.edgeSet → ℝ}
    {x0 : ∀ k : OD, PTNRoute inst k → ℝ} {y : L → ℕ}
    (hdual : IsDSDualFeasible inst α β) (hreal : IsDirectRealizable inst x0 y) :
    IsDCMetricCut inst α β x0 y := by
  obtain ⟨w, hw, heq⟩ := (isDirectRealizable_iff_exists_ds_eq inst x0 y).mp hreal
  rw [isDCMetricCut_iff_sum_le_dsDualObj, ← heq]; exact ds_weak_duality inst hw hdual

/-- Separation via strong duality: if `0 ≤ x0` and `(x0, y)` is not directly realizable, then
there exist optimal dual multipliers `(α*, β*)` for `DS(y, x0)` strictly violating the dcmetric
cut. -/
theorem exists_violated_dcmetric_of_not_isDirectRealizable
    {x0 : ∀ k : OD, PTNRoute inst k → ℝ} {y : L → ℕ}
    (hx0 : ∀ k r, 0 ≤ x0 k r) (hnot : ¬ IsDirectRealizable inst x0 y) :
    ∃ (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ),
      IsDSDualFeasible inst α β ∧
      (∀ α' β', IsDSDualFeasible inst α' β' →
        dsDualObj inst y x0 α β ≤ dsDualObj inst y x0 α' β') ∧
      ¬ IsDCMetricCut inst α β x0 y := by
  obtain ⟨w, α, β, hw, _, hdual, hopt, heq⟩ := ds_strong_duality inst y x0 hx0
  have hle : dsPrimalObj inst w ≤ ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun r hr ↦ hw.2.1 k r hr
  have hlt : dsPrimalObj inst w < ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r :=
    lt_of_le_of_ne hle fun heq_sum ↦
      hnot ((isDirectRealizable_iff_exists_ds_eq inst x0 y).mpr ⟨w, hw, heq_sum⟩)
  refine ⟨α, β, hdual, hopt, ?_⟩
  rw [isDCMetricCut_iff_sum_le_dsDualObj, ← heq]; exact not_le_of_gt hlt

/-- Recourse transfer lemma: given a primal feasible disaggregation flow `w` for `(y, x0)` and
aggregate edge capacity for `(x0, x1)`, splitting `x0` into direct flow `∑ w` and indirect flow
`x1 + (x0 - ∑ w)` produces a directly realizable routing satisfying `IsBasicDirectCapacity` and
preserving OD demand. -/
theorem exists_ptnDC_transfer_of_dsPrimalFeasible
    {x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ}
    {w : ∀ k : OD, PTNRoute inst k → L → ℝ} (hx1 : ∀ k r, 0 ≤ x1 k r)
    (hdem : ∀ k : OD, inst.demand k ≤
      ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r + ∑ r ∈ ptnRouteFinset inst k, x1 k r + u k)
    (hcap : by
      classical
      exact ∀ c : inst.ptn.edgeSet,
        ∑ k : OD, ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
          x0 k r +
        ∑ k : OD, ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
          x1 k r ≤ ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ))
    (hw : IsDSPrimalFeasible inst y x0 w) :
    ∃ x0' x1' : ∀ k : OD, PTNRoute inst k → ℝ,
      (∀ k r, 0 ≤ x0' k r) ∧ (∀ k r, 0 ≤ x1' k r) ∧
      (∀ k : OD,
        ∑ r ∈ ptnDirectRouteFinset inst k, x0' k r + ∑ r ∈ ptnRouteFinset inst k, x1' k r =
          ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r + ∑ r ∈ ptnRouteFinset inst k, x1 k r) ∧
      (∀ k : OD, inst.demand k ≤
        ∑ r ∈ ptnDirectRouteFinset inst k, x0' k r +
          ∑ r ∈ ptnRouteFinset inst k, x1' k r + u k) ∧
      IsBasicDirectCapacity inst x0' x1' y ∧ IsDirectRealizable inst x0' y ∧
      ptnDCObj inst x0' x1' u = ptnDCObj inst x0 x1 u + inst.transferPenalty *
        (∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r - dsPrimalObj inst w) := by
  classical
  let x0' : ∀ k : OD, PTNRoute inst k → ℝ := fun k r ↦ ∑ ℓ ∈ directSupportingLines inst r, w k r ℓ
  let x1' : ∀ k : OD, PTNRoute inst k → ℝ := fun k r ↦
    x1 k r + if r ∈ ptnDirectRouteFinset inst k then x0 k r - x0' k r else 0
  have hx0' : ∀ k r, 0 ≤ x0' k r := fun k r ↦ Finset.sum_nonneg fun ℓ _ ↦ hw.1 k r ℓ
  have hx1' : ∀ k r, 0 ≤ x1' k r := fun k r ↦ by
    dsimp only [x1']; split_ifs with hr <;>
      [exact add_nonneg (hx1 k r) (sub_nonneg.mpr (hw.2.1 k r hr)); simpa using hx1 k r]
  have hsub_dir : ∀ k : OD, ptnDirectRouteFinset inst k ⊆ ptnRouteFinset inst k :=
    fun k r _ ↦ mem_ptnRouteFinset inst r
  have hsplit_sum : ∀ (k : OD) (g : PTNRoute inst k → ℝ),
      ∑ r ∈ ptnRouteFinset inst k, (if r ∈ ptnDirectRouteFinset inst k then g r else 0) =
        ∑ r ∈ ptnDirectRouteFinset inst k, g r := fun k g ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub_dir k)]
  have hsum_eq : ∀ k : OD,
      ∑ r ∈ ptnDirectRouteFinset inst k, x0' k r + ∑ r ∈ ptnRouteFinset inst k, x1' k r =
        ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r + ∑ r ∈ ptnRouteFinset inst k, x1 k r := by
    intro k; simp only [x1', Finset.sum_add_distrib, hsplit_sum k, Finset.sum_sub_distrib]; ring
  have hcap' : ∀ c : inst.ptn.edgeSet,
      ∑ k : OD, ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
        x0' k r +
      ∑ k : OD, ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
        x1' k r ≤ ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ) := by
    intro c
    have hflow : ∀ k : OD,
        ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x0' k r +
        ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x1' k r =
        ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x0 k r +
        ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x1 k r := by
      intro k; simp only [x1', Finset.sum_add_distrib]
      have hflt : ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
            (if r ∈ ptnDirectRouteFinset inst k then x0 k r - x0' k r else 0) =
          ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
            (x0 k r - x0' k r) := by
        rw [← Finset.sum_filter, Finset.filter_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨hsub_dir k h.1, h.2, h.1⟩⟩
      rw [hflt, Finset.sum_sub_distrib]; ring
    rw [← Finset.sum_add_distrib]; simp_rw [hflow]; rw [Finset.sum_add_distrib]; convert hcap c
  have hreal : IsDirectRealizable inst x0' y := ⟨w, hw.1, fun _ _ _ ↦ rfl, hw.2.2⟩
  have hbasic : IsBasicDirectCapacity inst x0' x1' y :=
    IsDirectRealizable.basicDirectCapacity inst hcap' hreal
  have hobj : ptnDCObj inst x0' x1' u = ptnDCObj inst x0 x1 u + inst.transferPenalty *
      (∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r - dsPrimalObj inst w) := by
    have hk : ∀ k : OD,
        (∑ r ∈ ptnDirectRouteFinset inst k, inst.ptnPathTime r * x0' k r +
          ∑ r ∈ ptnRouteFinset inst k, (inst.transferPenalty + inst.ptnPathTime r) * x1' k r) =
        (∑ r ∈ ptnDirectRouteFinset inst k, inst.ptnPathTime r * x0 k r +
          ∑ r ∈ ptnRouteFinset inst k, (inst.transferPenalty + inst.ptnPathTime r) * x1 k r) +
          inst.transferPenalty * (∑ r ∈ ptnDirectRouteFinset inst k, x0 k r -
            ∑ r ∈ ptnDirectRouteFinset inst k, x0' k r) := by
      intro k
      have hterm : ∀ r, (inst.transferPenalty + inst.ptnPathTime r) * x1' k r =
          (inst.transferPenalty + inst.ptnPathTime r) * x1 k r +
            if r ∈ ptnDirectRouteFinset inst k then
              (inst.transferPenalty + inst.ptnPathTime r) * (x0 k r - x0' k r) else 0 :=
        fun r ↦ by dsimp only [x1']; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, hsplit_sum k]
      have hm : ∑ r ∈ ptnDirectRouteFinset inst k, inst.ptnPathTime r * x0' k r +
          ∑ r ∈ ptnDirectRouteFinset inst k, (inst.transferPenalty + inst.ptnPathTime r) *
            (x0 k r - x0' k r) = ∑ r ∈ ptnDirectRouteFinset inst k, inst.ptnPathTime r * x0 k r +
            inst.transferPenalty * (∑ r ∈ ptnDirectRouteFinset inst k, x0 k r -
              ∑ r ∈ ptnDirectRouteFinset inst k, x0' k r) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      linarith
    simp only [ptnDCObj_def, dsPrimalObj_def]
    have hsum_k :
        (∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, inst.ptnPathTime r * x0' k r +
          ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k,
            (inst.transferPenalty + inst.ptnPathTime r) * x1' k r) =
        (∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, inst.ptnPathTime r * x0 k r +
          ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k,
            (inst.transferPenalty + inst.ptnPathTime r) * x1 k r) +
          inst.transferPenalty * (∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r -
            ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, x0' k r) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
    change _ + ∑ k : OD, inst.penalty k * u k = _ + _ + _
    rw [hsum_k]; ring
  exact ⟨x0', x1', hx0', hx1', hsum_eq, fun k ↦ (hsum_eq k).symm ▸ hdem k, hbasic, hreal, hobj⟩

/-- When `0 ≤ x0`, direct realizability `IsDirectRealizable inst x0 y` holds if and only if
`(x0, y)` satisfies every dual-feasible dcmetric Benders cut (`eq:dcmetric`). -/
theorem isDirectRealizable_iff_forall_dcmetric {x0 : ∀ k : OD, PTNRoute inst k → ℝ}
    {y : L → ℕ} (hx0 : ∀ k r, 0 ≤ x0 k r) :
    IsDirectRealizable inst x0 y ↔
      ∀ (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ),
        IsDSDualFeasible inst α β → IsDCMetricCut inst α β x0 y := by
  refine ⟨fun hreal α β hdual ↦ IsDCMetricCut.valid_of_isDirectRealizable inst hdual hreal,
    fun hcuts ↦ ?_⟩
  by_contra hnot
  obtain ⟨α, β, hdual, _, hviol⟩ :=
    exists_violated_dcmetric_of_not_isDirectRealizable inst hx0 hnot
  exact hviol (hcuts α β hdual)

end BendersDSCuts

section BendersMasterEq

variable [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]

/-- Exact Benders reformulation: augmenting `PTN-BDC` with all dual-feasible dcmetric cuts
recovers the exact optimal objective value `ptnFDCOptVal inst` of `PTN-FDC`. -/
theorem ptnFDCOptVal_eq_benders_master :
    ptnFDCOptVal inst = sInf { obj | ∃ x0 x1 u y z,
      IsPTNBDCFeasible inst x0 x1 u y z ∧
      (∀ (α : ∀ k : OD, PTNRoute inst k → ℝ) (β : L → inst.ptn.edgeSet → ℝ),
        IsDSDualFeasible inst α β → IsDCMetricCut inst α β x0 y) ∧
      obj = ptnDCObj inst x0 x1 u } := by
  refine congrArg sInf (Set.ext fun obj ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x0 ↦ exists_congr fun x1 ↦
    exists_congr fun u ↦ exists_congr fun y ↦ exists_congr fun z ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨hbdc, hreal⟩, rfl⟩
    exact ⟨hbdc, (isDirectRealizable_iff_forall_dcmetric inst hbdc.1).mp hreal, rfl⟩
  · rintro ⟨hbdc, hcuts, rfl⟩
    exact ⟨⟨hbdc, (isDirectRealizable_iff_forall_dcmetric inst hbdc.1).mpr hcuts⟩, rfl⟩

end BendersMasterEq

end BendersDS

end Papers.arxiv_2606_24386
