module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Closure-Preserving
   Rate-Distortion for Reversible Logging", arXiv:2606.16592 (v2),
   https://arxiv.org/abs/2606.16592v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2606_16592.Preliminaries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Closure Fidelity, Single-Symbol Edit Distortion, and Deletion-Scan Core

This module formalizes the closure-theoretic core of Section 3 of Jianfeng Xu's preprint
*"Closure-Preserving Rate--Distortion for Reversible
Logging"* (`arXiv:2606.16592v2`) in Lean with standard Lean axioms:

1. **Admissibility, Jaccard closure fidelity, and single-symbol edit distortion**: admissible
reconstruction alphabets `IsAdmissible`, guarded Jaccard
   closure fidelity `semanticFidelity`, single-fact replacement `editReplace`, single-symbol
   semantic distortion `semanticDist`, `[0, 1]` bounds, and exact zero-distortion characterization
   `semanticDist_basic`.
2. **Deletion-scan irredundant core and redundant remainder**: greedy
   scan `deletionScanStep` / `deletionScanFold`, canonical core `semanticCore` and remainder
   `semanticRemainder`, closure preservation (`closure_semanticCore`), irredundancy
   (`notMem_closure_erase_of_mem_semanticCore`), retention of initially irredundant facts
   (`mem_semanticCore_of_notMem_closure_erase`), ordered prefix-recurrence uniqueness and order
   congruence (`semanticCore_properties`), and strict zero-distortion invisibility of redundant
   facts under admissibility (`semanticDist_redundant_eq_zero`).

## Main declarations

- `Papers.arxiv_2606_16592.IsAdmissible`, `Papers.arxiv_2606_16592.semanticFidelity`,
  `Papers.arxiv_2606_16592.editReplace`, `Papers.arxiv_2606_16592.semanticDist`,
  `Papers.arxiv_2606_16592.semanticDist_basic`, `Papers.arxiv_2606_16592.semanticDist_self`
- `Papers.arxiv_2606_16592.deletionScanStep`, `Papers.arxiv_2606_16592.deletionScanFold`,
  `Papers.arxiv_2606_16592.semanticCore`, `Papers.arxiv_2606_16592.semanticRemainder`,
  `Papers.arxiv_2606_16592.closure_semanticCore`,
  `Papers.arxiv_2606_16592.notMem_closure_erase_of_mem_semanticCore`,
  `Papers.arxiv_2606_16592.mem_semanticCore_of_notMem_closure_erase`,
  `Papers.arxiv_2606_16592.semanticCore_properties`,
  `Papers.arxiv_2606_16592.semanticDist_redundant_eq_zero`

## Source correspondence

Corresponds to `main.tex`, Sections `\label{sec:distortion}` and
`\label{sec:core}` (`arXiv:2606.16592v2`):

- `\label{assm:admissible}`: `IsAdmissible`
- `\label{def:fidelity}`: `semanticFidelity`
- `\label{def:distortion}`: `editReplace`, `semanticDist`
- `\label{lem:dist-basic}`: `semanticDist_basic`, `semanticDist_self`
- `\label{def:core}`, `\label{assm:order}`: `deletionScanStep`, `deletionScanFold`, `semanticCore`,
  `semanticRemainder`
- `\label{thm:core-properties}`: `semanticCore_properties`, `closure_semanticCore`,
  `notMem_closure_erase_of_mem_semanticCore`, `mem_semanticCore_of_notMem_closure_erase`,
  `eq_semanticCore_of_rec`, `semanticCore_congr_linearOrder`
- `\label{prop:redundant-zero}`: `semanticDist_redundant_eq_zero`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16592

/-! ### 1. Admissibility, Closure Jaccard Fidelity, and Edit Distortion -/

section Admissibility

variable {𝕊 : Type*}

/-- Admissibility of a finite reconstruction alphabet `hatS` for a reference log `S₀` and closure
operator `cn`: `hatS` is nonempty and contained in `cn S₀`. -/
def IsAdmissible (cn : ClosureOperator (Finset 𝕊)) (S₀ hatS : Finset 𝕊) : Prop :=
  hatS.Nonempty ∧ hatS ⊆ cn S₀

/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def (cn : ClosureOperator (Finset 𝕊)) (S₀ hatS : Finset 𝕊) :
    IsAdmissible cn S₀ hatS = (hatS.Nonempty ∧ hatS ⊆ cn S₀) := rfl

/-- Logical characterization of `IsAdmissible`. -/
@[simp, grind =]
theorem isAdmissible_iff {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊} :
    IsAdmissible cn S₀ hatS ↔ hatS.Nonempty ∧ hatS ⊆ cn S₀ := Iff.rfl

/-- An admissible reconstruction alphabet is nonempty. -/
theorem IsAdmissible.nonempty {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊}
    (h : IsAdmissible cn S₀ hatS) : hatS.Nonempty := h.1

/-- An admissible reconstruction alphabet is contained in `cn S₀`. -/
theorem IsAdmissible.subset_closure {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊}
    (h : IsAdmissible cn S₀ hatS) : hatS ⊆ cn S₀ := h.2

end Admissibility

section FidelityAndDistortion

variable {𝕊 : Type*} [DecidableEq 𝕊]

/-- Guarded Jaccard closure fidelity between finite fact bases `S` and `T` under closure operator
`cn`, returning `1` when both closures are empty and `|(cn S ∩ cn T)| / |(cn S ∪ cn T)|`
otherwise. -/
noncomputable def semanticFidelity (cn : ClosureOperator (Finset 𝕊)) (S T : Finset 𝕊) : ℝ :=
  if (cn S ∪ cn T).card = 0 then 1
  else ((cn S ∩ cn T).card : ℝ) / (cn S ∪ cn T).card

/-- Definitional unfolding of `semanticFidelity`. -/
theorem semanticFidelity_def (cn : ClosureOperator (Finset 𝕊)) (S T : Finset 𝕊) :
    semanticFidelity cn S T =
      if (cn S ∪ cn T).card = 0 then 1
      else ((cn S ∩ cn T).card : ℝ) / (cn S ∪ cn T).card := rfl

/-- Closure Jaccard fidelity of a log with itself equals `1`. -/
@[simp]
theorem semanticFidelity_self (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) :
    semanticFidelity cn S S = 1 := by
  rw [semanticFidelity_def, Finset.union_self, Finset.inter_self]
  split_ifs with h
  · rfl
  · exact div_self (Nat.cast_ne_zero.mpr h)

/-- Closure Jaccard fidelity is symmetric. -/
theorem semanticFidelity_comm (cn : ClosureOperator (Finset 𝕊)) (S T : Finset 𝕊) :
    semanticFidelity cn S T = semanticFidelity cn T S := by
  simp only [semanticFidelity_def, Finset.union_comm, Finset.inter_comm]

/-- Closure Jaccard fidelity is nonnegative. -/
theorem semanticFidelity_nonneg (cn : ClosureOperator (Finset 𝕊)) (S T : Finset 𝕊) :
    0 ≤ semanticFidelity cn S T := by
  rw [semanticFidelity_def]
  split_ifs
  · norm_num
  · positivity

/-- Closure Jaccard fidelity is bounded above by `1`. -/
theorem semanticFidelity_le_one (cn : ClosureOperator (Finset 𝕊)) (S T : Finset 𝕊) :
    semanticFidelity cn S T ≤ 1 := by
  rw [semanticFidelity_def]
  split_ifs with h
  · exact le_rfl
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_union))

/-- Closure Jaccard fidelity equals `1` iff the closures coincide. -/
theorem semanticFidelity_eq_one_iff {cn : ClosureOperator (Finset 𝕊)} {S T : Finset 𝕊} :
    semanticFidelity cn S T = 1 ↔ cn S = cn T := by
  rw [semanticFidelity_def]
  split_ifs with h
  · have hu := Finset.union_eq_empty.mp (Finset.card_eq_zero.mp h); simp [hu.1, hu.2]
  · have hpos : (0 : ℝ) < (cn S ∪ cn T).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [div_eq_one_iff_eq hpos.ne', Nat.cast_inj]
    refine ⟨fun hcard ↦ ?_, fun hEq ↦ by rw [hEq, Finset.inter_self, Finset.union_self]⟩
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_union hcard.ge
    exact Finset.Subset.antisymm
      (Finset.subset_union_left.trans (heq.symm.subset.trans Finset.inter_subset_right))
      (Finset.subset_union_right.trans (heq.symm.subset.trans Finset.inter_subset_left))

/-- Single-element replacement edit `insert s' (S.erase s)`. -/
def editReplace (S : Finset 𝕊) (s s' : 𝕊) : Finset 𝕊 :=
  insert s' (S.erase s)

/-- Definitional unfolding of `editReplace`. -/
theorem editReplace_def (S : Finset 𝕊) (s s' : 𝕊) :
    editReplace S s s' = insert s' (S.erase s) := rfl

/-- Membership characterization for `editReplace`. -/
@[simp, grind =]
theorem mem_editReplace_iff {S : Finset 𝕊} {s s' x : 𝕊} :
    x ∈ editReplace S s s' ↔ x = s' ∨ (x ≠ s ∧ x ∈ S) := by
  rw [editReplace_def, Finset.mem_insert, Finset.mem_erase]

/-- Single-symbol closure distortion relative to a fixed reference log `S₀`:
`1 - semanticFidelity cn S₀ (editReplace S₀ s.1 s'.1)`. -/
noncomputable def semanticDist (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊)
    {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) : ℝ :=
  1 - semanticFidelity cn S₀ (editReplace S₀ s.1 s'.1)

/-- Definitional unfolding of `semanticDist`. -/
theorem semanticDist_def (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) :
    semanticDist cn S₀ s s' = 1 - semanticFidelity cn S₀ (editReplace S₀ s.1 s'.1) := rfl

/-- Single-symbol closure distortion is nonnegative. -/
theorem semanticDist_nonneg (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) : 0 ≤ semanticDist cn S₀ s s' :=
  sub_nonneg.mpr (semanticFidelity_le_one cn S₀ (editReplace S₀ s.1 s'.1))

/-- Single-symbol closure distortion is bounded above by `1`. -/
theorem semanticDist_le_one (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) : semanticDist cn S₀ s s' ≤ 1 :=
  sub_le_self 1 (semanticFidelity_nonneg cn S₀ (editReplace S₀ s.1 s'.1))

/-- Single-symbol closure distortion vanishes iff replacing `s` by `s'` preserves `cn S₀`. -/
theorem semanticDist_eq_zero_iff {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊}
    {s : ↥S₀} {s' : ↥hatS} :
    semanticDist cn S₀ s s' = 0 ↔ cn S₀ = cn (editReplace S₀ s.1 s'.1) := by
  rw [semanticDist_def, sub_eq_zero, eq_comm, semanticFidelity_eq_one_iff]

/-- Basic properties of single-symbol closure distortion: `0 ≤ d ≤ 1` and `d = 0` iff the
single-symbol edit preserves the closure `cn S₀`. -/
theorem semanticDist_basic (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) :
    0 ≤ semanticDist cn S₀ s s' ∧
      semanticDist cn S₀ s s' ≤ 1 ∧
      (semanticDist cn S₀ s s' = 0 ↔ cn S₀ = cn (editReplace S₀ s.1 s'.1)) :=
  ⟨semanticDist_nonneg cn S₀ s s', semanticDist_le_one cn S₀ s s', semanticDist_eq_zero_iff⟩

/-- Replacing a log element `s ∈ S₀` by itself (when `s.1 ∈ hatS`) has zero distortion. -/
theorem semanticDist_self (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (hs : s.1 ∈ hatS) :
    semanticDist cn S₀ s ⟨s.1, hs⟩ = 0 := by
  rw [semanticDist_eq_zero_iff, editReplace_def, Finset.insert_erase s.2]

end FidelityAndDistortion

/-! ### 2. Closure-Preserving Deletion-Scan Core and Redundant Remainder -/

section DeletionScan

variable {𝕊 : Type*}

section StepAndFold

variable [DecidableEq 𝕊] (cn : ClosureOperator (Finset 𝕊))

/-- Single deletion-scan step testing whether `s` lies in `cn (A.erase s)`: if so, `s` is
deleted from `A`; otherwise `A` is unchanged. -/
def deletionScanStep (A : Finset 𝕊) (s : 𝕊) : Finset 𝕊 :=
  if s ∈ cn (A.erase s) then A.erase s else A

/-- Definitional unfolding of `deletionScanStep`. -/
theorem deletionScanStep_def (A : Finset 𝕊) (s : 𝕊) :
    deletionScanStep cn A s = if s ∈ cn (A.erase s) then A.erase s else A := rfl

/-- Every deletion-scan step shrinks or preserves the current set. -/
theorem deletionScanStep_subset (A : Finset 𝕊) (s : 𝕊) : deletionScanStep cn A s ⊆ A := by
  rw [deletionScanStep_def]; split_ifs; exacts [Finset.erase_subset s A, Finset.Subset.rfl]

/-- Every deletion-scan step preserves the closure: `cn (deletionScanStep cn A s) = cn A`. -/
theorem closure_deletionScanStep (A : Finset 𝕊) (s : 𝕊) :
    cn (deletionScanStep cn A s) = cn A := by
  rw [deletionScanStep_def]
  split_ifs with hs
  · refine Finset.Subset.antisymm (cn.monotone (Finset.erase_subset s A))
      (cn.closure_min (fun x hx ↦ ?_) (cn.isClosed_closure (A.erase s)))
    by_cases hxs : x = s
    · exact hxs ▸ hs
    · exact cn.le_closure (A.erase s) (Finset.mem_erase.mpr ⟨hxs, hx⟩)
  · rfl

/-- If `a ∈ A` and `a ∉ cn (A.erase a)`, then `a` survives `deletionScanStep cn A s`. -/
theorem mem_deletionScanStep_of_notMem_closure_erase {A : Finset 𝕊} {a s : 𝕊}
    (ha : a ∈ A) (haCl : a ∉ cn (A.erase a)) : a ∈ deletionScanStep cn A s := by
  rw [deletionScanStep_def]
  split_ifs with hs
  · by_cases has : a = s
    · exact absurd (has ▸ hs) haCl
    · exact Finset.mem_erase.mpr ⟨has, ha⟩
  · exact ha

/-- Left fold of `deletionScanStep cn` over a candidate list `l : List 𝕊`. -/
def deletionScanFold (A : Finset 𝕊) (l : List 𝕊) : Finset 𝕊 :=
  l.foldl (deletionScanStep cn) A

/-- Definitional unfolding of `deletionScanFold`. -/
theorem deletionScanFold_def (A : Finset 𝕊) (l : List 𝕊) :
    deletionScanFold cn A l = l.foldl (deletionScanStep cn) A := rfl

/-- Folding the deletion scan over the empty list returns `A`. -/
@[simp, grind =]
theorem deletionScanFold_nil (A : Finset 𝕊) : deletionScanFold cn A [] = A := rfl

/-- Folding the deletion scan over `s :: l` applies `deletionScanStep cn A s` then folds `l`. -/
@[simp, grind =]
theorem deletionScanFold_cons (A : Finset 𝕊) (s : 𝕊) (l : List 𝕊) :
    deletionScanFold cn A (s :: l) = deletionScanFold cn (deletionScanStep cn A s) l := rfl

/-- Folding the deletion scan over an appended list `l₁ ++ l₂` factors sequentially. -/
theorem deletionScanFold_append (A : Finset 𝕊) (l₁ l₂ : List 𝕊) :
    deletionScanFold cn A (l₁ ++ l₂) = deletionScanFold cn (deletionScanFold cn A l₁) l₂ :=
  List.foldl_append

/-- Iterated deletion-scan folding always produces a subset of the initial set `A`. -/
theorem deletionScanFold_subset (A : Finset 𝕊) (l : List 𝕊) : deletionScanFold cn A l ⊆ A := by
  induction l generalizing A with
  | nil => exact Finset.Subset.rfl
  | cons s t ih =>
    exact (ih (deletionScanStep cn A s)).trans (deletionScanStep_subset cn A s)

/-- Iterated deletion-scan folding preserves the closure of `A`. -/
theorem closure_deletionScanFold (A : Finset 𝕊) (l : List 𝕊) :
    cn (deletionScanFold cn A l) = cn A := by
  induction l generalizing A with
  | nil => rfl
  | cons s t ih => rw [deletionScanFold_cons, ih, closure_deletionScanStep cn A s]

/-- Any element `a ∈ A` that is already non-redundant (`a ∉ cn (A.erase a)`) survives the entire
deletion-scan fold over any list `l`. -/
theorem mem_deletionScanFold_of_notMem_closure_erase {A : Finset 𝕊} {a : 𝕊} (l : List 𝕊)
    (ha : a ∈ A) (haCl : a ∉ cn (A.erase a)) : a ∈ deletionScanFold cn A l := by
  induction l generalizing A with
  | nil => exact ha
  | cons s t ih =>
    rw [deletionScanFold_cons]
    refine ih (mem_deletionScanStep_of_notMem_closure_erase cn ha haCl) fun hmem ↦
      haCl (cn.monotone (Finset.erase_subset_erase a (deletionScanStep_subset cn A s)) hmem)

/-- Elements not appearing in `l` have unchanged membership after `deletionScanFold cn A l`. -/
theorem mem_deletionScanFold_iff_of_notMem {A : Finset 𝕊} {a : 𝕊} {l : List 𝕊} (ha : a ∉ l) :
    a ∈ deletionScanFold cn A l ↔ a ∈ A := by
  induction l generalizing A with
  | nil => rfl
  | cons s t ih =>
    have hne : a ≠ s := fun h ↦ ha (h ▸ List.mem_cons_self)
    have hat : a ∉ t := fun h ↦ ha (List.mem_cons_of_mem s h)
    rw [deletionScanFold_cons, ih hat, deletionScanStep_def]
    split_ifs
    · exact Finset.mem_erase.trans (and_iff_right hne)
    · rfl

/-- Every element `a ∈ l` surviving `deletionScanFold cn A l` is irredundant in the result. -/
theorem notMem_closure_erase_of_mem_deletionScanFold {A : Finset 𝕊} {a : 𝕊} {l : List 𝕊}
    (hal : a ∈ l) (haMem : a ∈ deletionScanFold cn A l) :
    a ∉ cn ((deletionScanFold cn A l).erase a) := by
  induction l generalizing A with
  | nil => simp at hal
  | cons s t ih =>
    rw [deletionScanFold_cons] at haMem ⊢
    rcases List.mem_cons.mp hal with rfl | hat
    · have hsubStep := deletionScanFold_subset cn (deletionScanStep cn A a) t
      have haStep : a ∈ deletionScanStep cn A a := hsubStep haMem
      have haNotCl : a ∉ cn (A.erase a) := fun hcl ↦ by
        rw [deletionScanStep_def] at haStep; split_ifs at haStep
        exact (Finset.mem_erase.mp haStep).1 rfl
      have hsubA := hsubStep.trans (deletionScanStep_subset cn A a)
      exact fun hmem ↦ haNotCl (cn.monotone (Finset.erase_subset_erase a hsubA) hmem)
    · exact ih hat haMem

/-- Congruence of `deletionScanFold`: closure operators agreeing on all subsets of `A` induce
the same deletion-scan fold. -/
theorem deletionScanFold_congr {c₁ c₂ : ClosureOperator (Finset 𝕊)} {A : Finset 𝕊} (l : List 𝕊)
    (h : ∀ T ⊆ A, c₁ T = c₂ T) : deletionScanFold c₁ A l = deletionScanFold c₂ A l := by
  induction l generalizing A with
  | nil => rfl
  | cons s t ih =>
    have hstep : deletionScanStep c₁ A s = deletionScanStep c₂ A s := by
      rw [deletionScanStep_def, deletionScanStep_def, h (A.erase s) (Finset.erase_subset s A)]
    rw [deletionScanFold_cons, deletionScanFold_cons, hstep]
    exact ih fun T hT ↦ h T (hT.trans (deletionScanStep_subset c₂ A s))

end StepAndFold

section CoreAndRemainder

variable [LinearOrder 𝕊] (cn : ClosureOperator (Finset 𝕊))

/-- Irredundant core `A = Atom_rev(S₀)` computed by greedily removing redundant elements along the
increasing enumeration `S₀.sort (· ≤ ·)`. -/
def semanticCore (S₀ : Finset 𝕊) : Finset 𝕊 :=
  deletionScanFold cn S₀ (S₀.sort (· ≤ ·))

/-- Definitional unfolding of `semanticCore`. -/
theorem semanticCore_def (S₀ : Finset 𝕊) :
    semanticCore cn S₀ = deletionScanFold cn S₀ (S₀.sort (· ≤ ·)) := rfl

/-- Redundant part `J := S₀ \ semanticCore cn S₀`. -/
def semanticRemainder (S₀ : Finset 𝕊) : Finset 𝕊 :=
  S₀ \ semanticCore cn S₀

/-- Definitional unfolding of `semanticRemainder`. -/
theorem semanticRemainder_def (S₀ : Finset 𝕊) :
    semanticRemainder cn S₀ = S₀ \ semanticCore cn S₀ := rfl

/-- Membership characterization for `semanticRemainder`. -/
@[simp, grind =]
theorem mem_semanticRemainder_iff {cn : ClosureOperator (Finset 𝕊)} {S₀ : Finset 𝕊} {s : 𝕊} :
    s ∈ semanticRemainder cn S₀ ↔ s ∈ S₀ ∧ s ∉ semanticCore cn S₀ := Finset.mem_sdiff

/-- `semanticCore cn S₀` is a subset of `S₀`. -/
theorem semanticCore_subset (S₀ : Finset 𝕊) : semanticCore cn S₀ ⊆ S₀ :=
  deletionScanFold_subset cn S₀ (S₀.sort (· ≤ ·))

/-- `semanticRemainder cn S₀` is a subset of `S₀`. -/
theorem semanticRemainder_subset (S₀ : Finset 𝕊) : semanticRemainder cn S₀ ⊆ S₀ :=
  Finset.sdiff_subset

/-- The deletion-scan core preserves closure: `cn (semanticCore cn S₀) = cn S₀`. -/
theorem closure_semanticCore (S₀ : Finset 𝕊) : cn (semanticCore cn S₀) = cn S₀ :=
  closure_deletionScanFold cn S₀ (S₀.sort (· ≤ ·))

/-- Every element of `semanticCore cn S₀` is irredundant inside `semanticCore cn S₀`. -/
theorem notMem_closure_erase_of_mem_semanticCore {S₀ : Finset 𝕊} {a : 𝕊}
    (ha : a ∈ semanticCore cn S₀) : a ∉ cn ((semanticCore cn S₀).erase a) :=
  notMem_closure_erase_of_mem_deletionScanFold cn
    ((S₀.mem_sort (· ≤ ·)).mpr (semanticCore_subset cn S₀ ha)) ha

/-- Any element of `S₀` not implied by `S₀.erase a` belongs to `semanticCore cn S₀`. -/
theorem mem_semanticCore_of_notMem_closure_erase {S₀ : Finset 𝕊} {a : 𝕊}
    (ha : a ∈ S₀) (haCl : a ∉ cn (S₀.erase a)) : a ∈ semanticCore cn S₀ :=
  mem_deletionScanFold_of_notMem_closure_erase cn (S₀.sort (· ≤ ·)) ha haCl

/-- `semanticCore cn S₀` and `semanticRemainder cn S₀` are disjoint. -/
theorem semanticRemainder_disjoint (S₀ : Finset 𝕊) :
    Disjoint (semanticCore cn S₀) (semanticRemainder cn S₀) := disjoint_sdiff_self_right

/-- `semanticCore cn S₀` and `semanticRemainder cn S₀` partition `S₀`. -/
theorem semanticCore_union_remainder (S₀ : Finset 𝕊) :
    semanticCore cn S₀ ∪ semanticRemainder cn S₀ = S₀ :=
  Finset.union_sdiff_of_subset (semanticCore_subset cn S₀)

/-- Prefix-recurrence characterization of `semanticCore cn S₀`. -/
theorem mem_semanticCore_iff_notMem_closure_prefix {S₀ : Finset 𝕊} {x : 𝕊} (hx : x ∈ S₀) :
    x ∈ semanticCore cn S₀ ↔
      x ∉ cn ((S₀.filter fun y ↦ y < x → y ∈ semanticCore cn S₀).erase x) := by
  obtain ⟨l₁, l₂, hEq⟩ := List.mem_iff_append.mp ((S₀.mem_sort (· ≤ ·)).mpr hx)
  have hnodup : (l₁ ++ x :: l₂).Nodup := hEq ▸ S₀.sort_nodup (· ≤ ·)
  have hpw : (l₁ ++ x :: l₂).Pairwise (· ≤ ·) := hEq ▸ S₀.pairwise_sort (· ≤ ·)
  have hdisj := (List.nodup_append.mp hnodup).2.2
  have hxNotL₁ : x ∉ l₁ := fun h ↦ hdisj x h x List.mem_cons_self rfl
  have hxNotL₂ : x ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  let B : Finset 𝕊 := deletionScanFold cn S₀ l₁
  have hCoreEq : semanticCore cn S₀ = deletionScanFold cn (deletionScanStep cn B x) l₂ := by
    rw [semanticCore_def, hEq, deletionScanFold_append, deletionScanFold_cons]
  have hxInB : x ∈ B := (mem_deletionScanFold_iff_of_notMem cn hxNotL₁).mpr hx
  have hPrefixEq : B = S₀.filter (fun y ↦ y < x → y ∈ semanticCore cn S₀) := by
    ext y; rw [Finset.mem_filter]
    refine ⟨fun hyB ↦ ⟨deletionScanFold_subset cn S₀ l₁ hyB, fun hyx ↦ ?_⟩, fun ⟨hyS, hyImp⟩ ↦ ?_⟩
    · rcases List.mem_append.mp
        (hEq ▸ (S₀.mem_sort (· ≤ ·)).mpr (deletionScanFold_subset cn S₀ l₁ hyB)) with hyL₁ | hyTail
      · rw [semanticCore_def, hEq, deletionScanFold_append]
        exact (mem_deletionScanFold_iff_of_notMem cn
          (fun h ↦ hdisj y hyL₁ y h rfl)).mpr hyB
      · refine False.elim (hyx.not_ge ?_)
        rcases List.mem_cons.mp hyTail with rfl | hyL₂
        · exact le_rfl
        · exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 y hyL₂
    · rcases List.mem_append.mp (hEq ▸ (S₀.mem_sort (· ≤ ·)).mpr hyS) with hyL₁ | hyTail
      · have hyNotTail : y ∉ x :: l₂ := fun h ↦ hdisj y hyL₁ y h rfl
        have hyLt : y < x := lt_of_le_of_ne
          ((List.pairwise_append.mp hpw).2.2 y hyL₁ x List.mem_cons_self)
          (fun h ↦ hyNotTail (h ▸ List.mem_cons_self))
        have hyCore := hyImp hyLt
        rw [semanticCore_def, hEq, deletionScanFold_append] at hyCore
        exact (mem_deletionScanFold_iff_of_notMem cn hyNotTail).mp hyCore
      · exact (mem_deletionScanFold_iff_of_notMem cn (fun h ↦ hdisj y h y hyTail rfl)).mpr hyS
  rw [← hPrefixEq, hCoreEq, mem_deletionScanFold_iff_of_notMem cn hxNotL₂, deletionScanStep_def]
  split_ifs with hcl
  · exact ⟨fun h ↦ ((Finset.mem_erase.mp h).1 rfl).elim, fun h ↦ (h hcl).elim⟩
  · exact ⟨fun _ ↦ hcl, fun _ ↦ hxInB⟩

/-- **Uniqueness of the deletion-scan core**: `semanticCore cn S₀` is the unique subset `C ⊆ S₀`
satisfying the ordered prefix-irrelevance recurrence. -/
theorem eq_semanticCore_of_rec {S₀ C : Finset 𝕊} (hCS : C ⊆ S₀)
    (hrec : ∀ x ∈ S₀, x ∈ C ↔ x ∉ cn ((S₀.filter fun y ↦ y < x → y ∈ C).erase x)) :
    C = semanticCore cn S₀ := by
  by_contra hne
  let D : Finset 𝕊 := (C \ semanticCore cn S₀) ∪ (semanticCore cn S₀ \ C)
  have hDne : D.Nonempty := by
    by_cases hsub : C ⊆ semanticCore cn S₀
    · obtain ⟨x, hxK, hxC⟩ := Finset.not_subset.mp fun h' ↦ hne (Finset.Subset.antisymm hsub h')
      exact ⟨x, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxK, hxC⟩)⟩
    · obtain ⟨x, hxC, hxK⟩ := Finset.not_subset.mp hsub
      exact ⟨x, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxC, hxK⟩)⟩
  obtain ⟨x, hxD, hxMin⟩ := D.exists_min_image _root_.id hDne
  have hxS : x ∈ S₀ := Finset.union_subset (Finset.sdiff_subset.trans hCS)
    (Finset.sdiff_subset.trans (semanticCore_subset cn S₀)) hxD
  have hFilterEq : S₀.filter (fun y ↦ y < x → y ∈ C) =
      S₀.filter (fun y ↦ y < x → y ∈ semanticCore cn S₀) := by
    ext y; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    by_cases hyx : y < x
    · have hyNotD : y ∉ D := fun hyD ↦ (hxMin y hyD).not_gt hyx
      simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hyNotD
      exact imp_congr_right fun _ ↦ ⟨hyNotD.1, hyNotD.2⟩
    · simp [hyx]
  have hxIff : x ∈ C ↔ x ∈ semanticCore cn S₀ := by
    rw [hrec x hxS, mem_semanticCore_iff_notMem_closure_prefix cn hxS, hFilterEq]
  simp only [D, Finset.mem_union, Finset.mem_sdiff] at hxD
  rcases hxD with ⟨hxC, hxK⟩ | ⟨hxK, hxC⟩
  · exact hxK (hxIff.mp hxC)
  · exact hxC (hxIff.mpr hxK)

/-- Congruence of `semanticCore`: closure operators agreeing on all subsets of `S₀` induce the
exact same deletion-scan core. -/
theorem semanticCore_congr {c₁ c₂ : ClosureOperator (Finset 𝕊)} {S₀ : Finset 𝕊}
    (h : ∀ T ⊆ S₀, c₁ T = c₂ T) : semanticCore c₁ S₀ = semanticCore c₂ S₀ :=
  deletionScanFold_congr (S₀.sort (· ≤ ·)) h

/-- Any duplicate-free, `(· ≤ ·)`-sorted list `l` with `l.toFinset = S₀` computes
`semanticCore cn S₀`. -/
theorem deletionScanFold_eq_semanticCore_of_nodup_pairwise {S₀ : Finset 𝕊} {l : List 𝕊}
    (hl : l.Nodup) (hlFin : l.toFinset = S₀) (hlPair : l.Pairwise (· ≤ ·)) :
    deletionScanFold cn S₀ l = semanticCore cn S₀ := by
  have hsort : S₀.sort (· ≤ ·) = l := by
    rw [← hlFin]; exact (List.toFinset_sort (· ≤ ·) hl).mpr hlPair
  rw [semanticCore_def, hsort]

end CoreAndRemainder

private lemma deletionScanFold_decidableEq_congr {𝕊 : Type*} (d₁ d₂ : DecidableEq 𝕊)
    (cn : ClosureOperator (Finset 𝕊)) (A : Finset 𝕊) (l : List 𝕊) :
    @deletionScanFold 𝕊 d₁ cn A l = @deletionScanFold 𝕊 d₂ cn A l := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Invariance under changing the ambient `LinearOrder 𝕊` to any linear order agreeing with `≤` on
`S₀`. -/
theorem semanticCore_congr_linearOrder (r₁ r₂ : LinearOrder 𝕊) (cn : ClosureOperator (Finset 𝕊))
    (S₀ : Finset 𝕊) (h : ∀ x ∈ S₀, ∀ y ∈ S₀, r₁.le x y ↔ r₂.le x y) :
    @semanticCore 𝕊 r₁ cn S₀ = @semanticCore 𝕊 r₂ cn S₀ := by
  let l₁ : List 𝕊 := by let _ := r₁; exact S₀.sort (· ≤ ·)
  have hnodup : l₁.Nodup := by let _ := r₁; exact S₀.sort_nodup (· ≤ ·)
  have hlFin₁ : @List.toFinset 𝕊 r₁.toDecidableEq l₁ = S₀ := by
    let _ := r₁; exact S₀.sort_toFinset (· ≤ ·)
  have hlFin₂ : @List.toFinset 𝕊 r₂.toDecidableEq l₁ = S₀ := by convert hlFin₁
  have hpw₁ : l₁.Pairwise r₁.le := by let _ := r₁; exact S₀.pairwise_sort (· ≤ ·)
  have hpw₂ : l₁.Pairwise r₂.le := hpw₁.imp_of_mem fun {x y} hx hy hxy ↦
    (h x (by let _ := r₁; exact (S₀.mem_sort (· ≤ ·)).mp hx)
       y (by let _ := r₁; exact (S₀.mem_sort (· ≤ ·)).mp hy)).mp hxy
  have hcore₂ : @semanticCore 𝕊 r₂ cn S₀ = @deletionScanFold 𝕊 r₂.toDecidableEq cn S₀ l₁ := by
    let _ := r₂
    exact (deletionScanFold_eq_semanticCore_of_nodup_pairwise cn hnodup hlFin₂ hpw₂).symm
  rw [hcore₂, ← deletionScanFold_decidableEq_congr r₁.toDecidableEq r₂.toDecidableEq cn S₀ l₁]
  rfl

/-- **Core properties**: `semanticCore cn S₀` preserves `cn S₀`, every core element is irredundant
inside `semanticCore cn S₀`, `semanticCore cn S₀` is uniquely determined by the ordered
prefix-irrelevance recurrence, and it is invariant under any `LinearOrder` agreeing with `≤` on
`S₀`. -/
theorem semanticCore_properties [r : LinearOrder 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊) :
    cn (semanticCore cn S₀) = cn S₀ ∧
      (∀ a ∈ semanticCore cn S₀, a ∉ cn ((semanticCore cn S₀).erase a)) ∧
      (∀ C ⊆ S₀,
        (∀ x ∈ S₀, x ∈ C ↔ x ∉ cn ((S₀.filter fun y ↦ y < x → y ∈ C).erase x)) →
        C = semanticCore cn S₀) ∧
      (∀ r' : LinearOrder 𝕊, (∀ x ∈ S₀, ∀ y ∈ S₀, r.le x y ↔ r'.le x y) →
        @semanticCore 𝕊 r cn S₀ = @semanticCore 𝕊 r' cn S₀) :=
  ⟨closure_semanticCore cn S₀,
    fun _ ha ↦ notMem_closure_erase_of_mem_semanticCore cn ha,
    fun _ hCS hrec ↦ eq_semanticCore_of_rec cn hCS hrec,
    fun r' hr' ↦ semanticCore_congr_linearOrder r r' cn S₀ hr'⟩

/-- **Redundant facts have zero distortion against any admissible reconstruction**: if
`IsAdmissible cn S₀ hatS`, `j ∈ semanticRemainder cn S₀`, and `s' ∈ hatS`, then
`semanticDist cn S₀ j s' = 0`. -/
theorem semanticDist_redundant_eq_zero [LinearOrder 𝕊] {cn : ClosureOperator (Finset 𝕊)}
    {S₀ hatS : Finset 𝕊} (hAdm : IsAdmissible cn S₀ hatS) (j : ↥S₀)
    (hj : j.1 ∈ semanticRemainder cn S₀) (s' : ↥hatS) :
    semanticDist cn S₀ j s' = 0 := by
  rw [semanticDist_eq_zero_iff]
  have hjNotCore : j.1 ∉ semanticCore cn S₀ := (mem_semanticRemainder_iff.mp hj).2
  have hCoreSub : semanticCore cn S₀ ⊆ S₀.erase j.1 := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxj ↦ hjNotCore (hxj ▸ hx), semanticCore_subset cn S₀ hx⟩
  have hReplaceSub : editReplace S₀ j.1 s'.1 ⊆ cn S₀ :=
    Finset.insert_subset (hAdm.2 s'.2) ((Finset.erase_subset j.1 S₀).trans (cn.le_closure S₀))
  refine Finset.Subset.antisymm ?_ (cn.closure_min hReplaceSub (cn.isClosed_closure S₀))
  calc cn S₀ = cn (semanticCore cn S₀) := (closure_semanticCore cn S₀).symm
    _ ⊆ cn (editReplace S₀ j.1 s'.1) :=
        cn.monotone (hCoreSub.trans (Finset.subset_insert s'.1 (S₀.erase j.1)))

end DeletionScan

end Papers.arxiv_2606_16592
