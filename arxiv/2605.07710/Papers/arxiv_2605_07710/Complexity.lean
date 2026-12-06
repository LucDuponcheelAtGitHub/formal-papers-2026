module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kopystiański, Jan Otop, "Learning
   Tree Automata with Term Rewriting", arXiv:2605.07710, https://arxiv.org/abs/2605.07710.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07710.PolyAlgorithms
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# Complexity Upper Bounds for TRS Consistency Checking

This module defines the decision problems for consistency and positive consistency of finite TRSs
against DFTAs and proves the complexity upper bounds from Sections 4–5 of the paper:

- **Proposition (`main.tex:499-503`, part 1)**: `ConsistencyProblem` belongs to `coNP`.
- **Proposition (`main.tex:661-663`)**: `PosConsistencyProblem` belongs to `coNP`.
- **Proposition (`main.tex:499-503`, part 2)**: For every fixed constant `N : ℕ`, checking
  consistency (and positive consistency) when every rule contains at most `N` distinct variables
  belongs to `P`.

## Main definitions

- `Papers.arxiv_2605_07710.ConsistencyProblem`
- `Papers.arxiv_2605_07710.PosConsistencyProblem`
- `Papers.arxiv_2605_07710.BoundedVarConsistencyProblem`
- `Papers.arxiv_2605_07710.BoundedVarPosConsistencyProblem`
- `Papers.arxiv_2605_07710.SingleGroundConsistencyProblem`
- `Papers.arxiv_2605_07710.SingleLinearPosConsistencyProblem`

## Main results

- `Papers.arxiv_2605_07710.consistencyProblem_mem_coNP` (`main.tex:499-503`)
- `Papers.arxiv_2605_07710.posConsistencyProblem_mem_coNP` (`main.tex:661-663`)
- `Papers.arxiv_2605_07710.boundedVarConsistencyProblem_mem_P` (`main.tex:499-503`)
- `Papers.arxiv_2605_07710.boundedVarPosConsistencyProblem_mem_P`
-/

namespace Papers.arxiv_2605_07710

open Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime (fst snd prod)

public section

/-! ### Decision problems -/

/-- Well-formed pairs `(A, R)` where `R` is consistent with `L(A)` (`main.tex:499-503`). -/
def ConsistencyProblem : Set (EncDFTA × EncTRS) :=
  { p | ∃ (hA : p.1.WellFormed) (hR : EncTRS.WellFormed p.1 p.2),
      Consistent (EncTRS.toTRS p.1 p.2 hR) (p.1.toDFTA hA.accept_pos).lang }

theorem mem_consistencyProblem_iff (p : EncDFTA × EncTRS) :
    p ∈ ConsistencyProblem ↔
      ∃ (hA : p.1.WellFormed) (hR : EncTRS.WellFormed p.1 p.2),
        Consistent (EncTRS.toTRS p.1 p.2 hR) (p.1.toDFTA hA.accept_pos).lang := Iff.rfl

/-- Well-formed pairs `(A, R)` where `R` is positively consistent with `L(A)`
(`main.tex:661-663`). -/
def PosConsistencyProblem : Set (EncDFTA × EncTRS) :=
  { p | ∃ (hA : p.1.WellFormed) (hR : EncTRS.WellFormed p.1 p.2),
      PosConsistent (EncTRS.toTRS p.1 p.2 hR) (p.1.toDFTA hA.accept_pos).lang }

theorem mem_posConsistencyProblem_iff (p : EncDFTA × EncTRS) :
    p ∈ PosConsistencyProblem ↔
      ∃ (hA : p.1.WellFormed) (hR : EncTRS.WellFormed p.1 p.2),
        PosConsistent (EncTRS.toTRS p.1 p.2 hR) (p.1.toDFTA hA.accept_pos).lang := Iff.rfl

/-- Deduplicated variable list of a rewrite rule. -/
@[expose] def EncRule.distinctVars (r : EncRule) : List ℕ :=
  (r.lhs.varList ++ r.rhs.varList).eraseDupsBy fun a b ↦ decide (a = b)

theorem EncRule.distinctVars_length_eq_card (r : EncRule) :
    r.distinctVars.length = (r.lhs.varList ++ r.rhs.varList).toFinset.card := by
  classical
  have hnd : r.distinctVars.Nodup := List.nodup_eraseDupsBy_eq (r.lhs.varList ++ r.rhs.varList)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp only [List.mem_toFinset, EncRule.distinctVars]
  exact List.mem_eraseDupsBy_eq

/-- Consistency problem restricted to TRSs where every rule has at most `N` distinct variables
(`main.tex:501-502`). -/
def BoundedVarConsistencyProblem (N : ℕ) : Set (EncDFTA × EncTRS) :=
  { p | p ∈ ConsistencyProblem ∧ ∀ r ∈ p.2, r.distinctVars.length ≤ N }

/-- Positive consistency problem restricted to TRSs where every rule has at most `N` distinct
variables. -/
def BoundedVarPosConsistencyProblem (N : ℕ) : Set (EncDFTA × EncTRS) :=
  { p | p ∈ PosConsistencyProblem ∧ ∀ r ∈ p.2, r.distinctVars.length ≤ N }

/-- Single-rule consistency with a minimal DFTA and ground right-hand side
(`main.tex:528-532`). -/
def SingleGroundConsistencyProblem : Set (EncDFTA × EncRule) :=
  { p | ∃ (hA : p.1.WellFormed) (hR : EncTRS.WellFormed p.1 [p.2]),
      (p.1.toDFTA hA.accept_pos).IsMinimal (p.1.toDFTA hA.accept_pos).lang ∧
      p.2.rhs.IsGround ∧
      Consistent (EncTRS.toTRS p.1 [p.2] hR) (p.1.toDFTA hA.accept_pos).lang }

theorem mem_singleGroundConsistencyProblem_iff (p : EncDFTA × EncRule) :
    p ∈ SingleGroundConsistencyProblem ↔
      ∃ (hA : p.1.WellFormed) (hR : EncTRS.WellFormed p.1 [p.2]),
        (p.1.toDFTA hA.accept_pos).IsMinimal (p.1.toDFTA hA.accept_pos).lang ∧
        p.2.rhs.IsGround ∧
        Consistent (EncTRS.toTRS p.1 [p.2] hR) (p.1.toDFTA hA.accept_pos).lang := Iff.rfl

/-- Single linear-rule positive consistency with a minimal DFTA (`main.tex:674-677`). -/
def SingleLinearPosConsistencyProblem : Set (EncDFTA × EncRule) :=
  { p | ∃ (hA : p.1.WellFormed) (hR : EncTRS.WellFormed p.1 [p.2]),
      (p.1.toDFTA hA.accept_pos).IsMinimal (p.1.toDFTA hA.accept_pos).lang ∧
      p.2.lhs.IsLinear ∧ p.2.rhs.IsLinear ∧
      PosConsistent (EncTRS.toTRS p.1 [p.2] hR) (p.1.toDFTA hA.accept_pos).lang }

theorem mem_singleLinearPosConsistencyProblem_iff (p : EncDFTA × EncRule) :
    p ∈ SingleLinearPosConsistencyProblem ↔
      ∃ (hA : p.1.WellFormed) (hR : EncTRS.WellFormed p.1 [p.2]),
        (p.1.toDFTA hA.accept_pos).IsMinimal (p.1.toDFTA hA.accept_pos).lang ∧
        p.2.lhs.IsLinear ∧ p.2.rhs.IsLinear ∧
        PosConsistent (EncTRS.toTRS p.1 [p.2] hR) (p.1.toDFTA hA.accept_pos).lang := Iff.rfl

/-! ### Helper lemmas on `evalTerm`, assignments, and witness sizes -/

/-- `evalTerm` depends only on the values of `ρ` on variables occurring in `t.varList`. -/
theorem evalTerm_eq_of_eq_on_varList {S : Signature} {Q X : Type*}
    (A : DFTA S Q) (t : Term S X) {ρ₁ ρ₂ : X → Q}
    (h : ∀ x ∈ t.varList, ρ₁ x = ρ₂ x) :
    A.evalTerm t ρ₁ = A.evalTerm t ρ₂ := by
  induction t with
  | var x =>
    simp only [DFTA.evalTerm_var]
    exact h x (by simp [Term.varList_var])
  | app f args ih =>
    simp only [DFTA.evalTerm_app]
    congr 1; funext i
    apply ih i
    intro x hx
    apply h x
    rw [Term.varList_app, List.mem_flatMap]
    exact ⟨i, List.mem_finRange i, hx⟩

/-- Every well-formed `EncDFTA` has at least one reachable state (via a constant symbol). -/
theorem EncDFTA.exists_reachable_state {A : EncDFTA} (hA : A.WellFormed) :
    ∃ q : Fin A.accept.length, (A.toDFTA hA.accept_pos).Reachable q := by
  rcases (Signature.hasConstant_iff A.toSignature).1 (EncDFTA.hasConstant_toSignature hA) with
    ⟨c, hc⟩
  exact ⟨(A.toDFTA hA.accept_pos).evalTree (Term.constTree c hc),
    (A.toDFTA hA.accept_pos).reachable_evalTree _⟩

private theorem lookupAssign_map_eq (vs : List ℕ) (f : ℕ → ℕ) {x : ℕ} (hx : x ∈ vs) :
    EncDFTA.lookupAssign (vs.map fun v ↦ (v, f v)) x = f x := by
  cases hfind : (vs.map fun v ↦ (v, f v)).find? (fun p ↦ p.1 == x) with
  | none =>
    have hnone := List.find?_eq_none.1 hfind (x, f x) (List.mem_map.2 ⟨x, hx, rfl⟩)
    simp at hnone
  | some p =>
    rw [EncDFTA.lookupAssign_eq_of_find?_eq_some hfind]
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    rcases List.mem_map.1 hmem with ⟨v, _, rfl⟩
    simp only at hpred
    subst hpred
    rfl

private theorem lookupAssign_mem_of_any {assign : List (ℕ × ℕ)} {x : ℕ}
    (h : ∃ p ∈ assign, p.1 = x) :
    (x, EncDFTA.lookupAssign assign x) ∈ assign := by
  cases hfind : assign.find? (fun p ↦ p.1 == x) with
  | none =>
    rcases h with ⟨p, hp, hpx⟩
    have hnone := List.find?_eq_none.1 hfind p hp
    simp [hpx] at hnone
  | some p =>
    rw [EncDFTA.lookupAssign_eq_of_find?_eq_some hfind]
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    rcases p with ⟨a, b⟩
    simp only at hpred
    subst hpred
    exact hmem

private theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ n := by
  have h1 : (encNat n).length = Nat.size n := by
    change n.bits.length = Nat.size n
    exact Nat.size_eq_bits_len n
  rw [h1]
  exact Nat.size_le_self n

private theorem length_encNat_mem_varList_le (t : EncTerm) {x : ℕ} (hx : x ∈ t.varList) :
    (encNat x).length ≤ (EncTerm.enc t).length := by
  rcases (EncTerm.mem_varList_iff_exists_token t x).1 hx with ⟨tok, htok, _, rfl⟩
  have h1 := SizedListEncoding.length_elem_le (encA := encToken)
    (encL := encList encToken) t.toTokens tok htok
  exact (length_encToken_ge_fst tok).trans h1

private theorem length_varList_le_enc (t : EncTerm) :
    t.varList.length ≤ (EncTerm.enc t).length := by
  have h1 := EncTerm.length_varList_le_toTokens t
  have h2 := SizedListEncoding.length_le (encA := encToken)
    (encL := encList encToken) t.toTokens
  exact h1.trans h2

private theorem length_encList_pairNat_le (l : List (ℕ × ℕ)) (M : ℕ)
    (h : ∀ p ∈ l, (encNat p.1).length ≤ M ∧ (encNat p.2).length ≤ M) :
    (encList (encPair encNat encNat) l).length ≤ l.length * (6 * M + 3) := by
  induction l with
  | nil =>
    have h0 : encList (encPair encNat encNat) [] = [] := rfl
    simp [h0]
  | cons a l ih =>
    rcases h a (by simp) with ⟨h1, h2⟩
    have hl := ih fun p hp ↦ h p (List.mem_cons_of_mem a hp)
    simp only [encList_cons, List.length_append, length_frame, length_encPair, List.length_cons]
    nlinarith

/-! ### `coNP` membership for Consistency (`main.tex:499-503`) and Positive Consistency
(`main.tex:661-663`) -/

/-- Witness checker for non-consistency (`useSubsumed = false`) and non-positive-consistency
(`useSubsumed = true`). -/
@[expose] def inconsistencyCheck (useSubsumed : Bool)
    (x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ))) : Bool :=
  let A := x.1.1
  let R := x.1.2
  let idx := x.2.1
  let assign := x.2.2
  if !(A.wellFormedBool && EncTRS.wellFormedBool A R) then
    decide (idx = 0) && decide (assign = [])
  else if !decide (idx < R.length) then
    false
  else
    let r := R.getD idx (EncRule.mk (.var 0) (.var 0))
    let reach := A.computeReach
    let mat := if useSubsumed then A.computeSubsumed else A.computeEquiv
    let vars := r.lhs.varList ++ r.rhs.varList
    (assign.all fun p ↦ decide (p.2 < A.accept.length) && reach.getD p.2 false) &&
    (vars.all fun v ↦ assign.any fun p ↦ p.1 == v) &&
    !((mat.getD (A.evalTermState assign r.lhs) []).getD (A.evalTermState assign r.rhs) false)

private theorem computableInPolyTime_inconsistencyCheck (useSubsumed : Bool) :
    ComputableInPolyTime (inconsistencyCheck useSubsumed)
      (encPair (encPair encEncDFTA encEncTRS) (encPair encNat (encList (encPair encNat encNat))))
      encBool := by
  unfold inconsistencyCheck
  let encInst := encPair encEncDFTA encEncTRS
  let encAs := encList (encPair encNat encNat)
  let encW := encPair encNat encAs
  let encX := encPair encInst encW
  have hA : ComputableInPolyTime (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦ x.1.1)
      encX encEncDFTA := (fst encEncDFTA encEncTRS).comp (fst encInst encW)
  have hR : ComputableInPolyTime (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦ x.1.2)
      encX encEncTRS := (snd encEncDFTA encEncTRS).comp (fst encInst encW)
  have hidx : ComputableInPolyTime (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦ x.2.1)
      encX encNat := (fst encNat encAs).comp (snd encInst encW)
  have hAs : ComputableInPolyTime (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦ x.2.2)
      encX encAs := (snd encNat encAs).comp (snd encInst encW)
  have hwf : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        x.1.1.wellFormedBool && EncTRS.wellFormedBool x.1.1 x.1.2) encX encBool :=
    pt_boolAnd (EncDFTA.computableInPolyTime_wellFormedBool.comp hA)
      (EncTRS.computableInPolyTime_wellFormedBool.comp (fst encInst encW))
  have hbr1 : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        decide (x.2.1 = 0) && decide (x.2.2 = [])) encX encBool :=
    pt_boolAnd (ComputableInPolyTime.decide_eq' hidx (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.decide_eq' hAs (ComputableInPolyTime.const []))
  have hRlen : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦ x.1.2.length) encX encNat :=
    (ComputableInPolyTime.length_list_binary encEncRule).comp hR
  have hidxLt : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦ decide (x.2.1 < x.1.2.length))
      encX encBool :=
    ComputableInPolyTime.binary_lt' hidx hRlen
  have hrule : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))) encX encEncRule :=
    ComputableInPolyTime.listGetD_binary (EncRule.mk (.var 0) (.var 0)) hR hidx
  have hlhs : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        (x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).lhs) encX EncTerm.enc :=
    encEncRule_lhs_deg.computableInPolyTime.comp hrule
  have hrhs : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        (x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).rhs) encX EncTerm.enc :=
    encEncRule_rhs_deg.computableInPolyTime.comp hrule
  have hreach : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦ x.1.1.computeReach)
      encX (encList encBool) :=
    EncDFTA.computableInPolyTime_computeReach.comp hA
  have hmat : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        if useSubsumed then x.1.1.computeSubsumed else x.1.1.computeEquiv)
      encX (encList (encList encBool)) := by
    cases useSubsumed
    · exact EncDFTA.computableInPolyTime_computeEquiv.comp hA
    · exact EncDFTA.computableInPolyTime_computeSubsumed.comp hA
  have hvars : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        (x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).lhs.varList ++
        (x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).rhs.varList) encX (encList encNat) :=
    ComputableInPolyTime.listAppend'
      (EncTerm.computableInPolyTime_varList.comp hlhs)
      (EncTerm.computableInPolyTime_varList.comp hrhs)
  have hAlen : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦ x.1.1.accept.length) encX encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp
        (encEncDFTA_accept_deg.computableInPolyTime.comp hA))
  have hCheckAs : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        x.2.2.all fun p ↦ decide (p.2 < x.1.1.accept.length) && x.1.1.computeReach.getD p.2 false)
      encX encBool := by
    refine ComputableInPolyTime.allWithInput hAs ?_
    let encP := encPair encX (encPair encNat encNat)
    have hp2 : ComputableInPolyTime (fun y ↦ y.2.2) encP encNat :=
      (snd encNat encNat).comp (snd encX (encPair encNat encNat))
    exact pt_boolAnd
      (ComputableInPolyTime.binary_lt' hp2 (hAlen.comp (fst encX (encPair encNat encNat))))
      (ComputableInPolyTime.listGetD_binary false (hreach.comp (fst encX (encPair encNat encNat)))
        hp2)
  have hCheckVars : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        ((x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).lhs.varList ++
         (x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).rhs.varList).all fun v ↦
          x.2.2.any fun p ↦ p.1 == v) encX encBool := by
    refine ComputableInPolyTime.allWithInput hvars ?_
    let encV := encPair encX encNat
    refine ComputableInPolyTime.anyWithInput (hAs.comp (fst encX encNat)) ?_
    exact ComputableInPolyTime.beq
      ((fst encNat encNat).comp (snd encV (encPair encNat encNat)))
      ((snd encX encNat).comp (fst encV (encPair encNat encNat)))
  have hql : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        x.1.1.evalTermState x.2.2 (x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).lhs)
      encX encNat :=
    EncDFTA.computableInPolyTime_evalTermState.comp ((hA.prod hAs).prod hlhs)
  have hqr : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        x.1.1.evalTermState x.2.2 (x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).rhs)
      encX encNat :=
    EncDFTA.computableInPolyTime_evalTermState.comp ((hA.prod hAs).prod hrhs)
  have hrow : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        (if useSubsumed then x.1.1.computeSubsumed else x.1.1.computeEquiv).getD
          (x.1.1.evalTermState x.2.2 (x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).lhs) [])
      encX (encList encBool) :=
    ComputableInPolyTime.listGetD_binary (encA := encList encBool)
      (encL := encList (encList encBool)) [] hmat hql
  have hcell : ComputableInPolyTime
      (fun x : (EncDFTA × EncTRS) × (ℕ × List (ℕ × ℕ)) ↦
        ((if useSubsumed then x.1.1.computeSubsumed else x.1.1.computeEquiv).getD
          (x.1.1.evalTermState x.2.2 (x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).lhs)
          []).getD
          (x.1.1.evalTermState x.2.2 (x.1.2.getD x.2.1 (EncRule.mk (.var 0) (.var 0))).rhs) false)
      encX encBool :=
    ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encList encBool) false hrow hqr
  have hbr2 := ComputableInPolyTime.ite' (pt_boolNot hidxLt) (ComputableInPolyTime.const false)
    (pt_boolAnd (pt_boolAnd hCheckAs hCheckVars) (pt_boolNot hcell))
  exact ComputableInPolyTime.ite' (pt_boolNot hwf) hbr1 hbr2

private theorem witness_bound_of_inconsistency {A : EncDFTA} {R : EncTRS}
    {idx : ℕ} (hidx : idx < R.length)
    (ρ : ℕ → Fin A.accept.length) :
    let r := R[idx]'hidx
    let assign := (r.lhs.varList ++ r.rhs.varList).map fun v ↦ (v, (ρ v).val)
    (encPair encNat (encList (encPair encNat encNat)) (idx, assign)).length ≤
      20 * ((encPair encEncDFTA encEncTRS (A, R)).length + 1) ^ 2 := by
  intro r assign
  let L := (encPair encEncDFTA encEncTRS (A, R)).length
  have hAL : (encEncDFTA A).length ≤ L := by simp only [L, length_encPair]; omega
  have hRL : (encEncTRS R).length ≤ L := by simp only [L, length_encPair]; omega
  have hRlen : R.length ≤ (encEncTRS R).length :=
    SizedListEncoding.length_le (encA := encEncRule) (encL := encEncTRS) R
  have hidx_enc : (encNat idx).length ≤ L :=
    (length_encNat_le idx).trans (by omega)
  have hrmem : r ∈ R := List.getElem_mem hidx
  have hr_enc : (encEncRule r).length ≤ (encEncTRS R).length :=
    SizedListEncoding.length_elem_le (encA := encEncRule) (encL := encEncTRS) R r hrmem
  have hlhs_enc : (EncTerm.enc r.lhs).length ≤ L :=
    (encEncRule_lhs_length_le r).trans (hr_enc.trans hRL)
  have hrhs_enc : (EncTerm.enc r.rhs).length ≤ L :=
    (encEncRule_rhs_length_le r).trans (hr_enc.trans hRL)
  have hAacc : A.accept.length ≤ L := (encEncDFTA_accept_length_le A).trans hAL
  have hAs_len : assign.length ≤ 2 * L := by
    simp only [assign, List.length_map, List.length_append]
    have h1 := length_varList_le_enc r.lhs
    have h2 := length_varList_le_enc r.rhs
    omega
  have hAs_elems : ∀ p ∈ assign, (encNat p.1).length ≤ L ∧ (encNat p.2).length ≤ L := by
    intro p hp
    simp only [assign, List.mem_map, List.mem_append] at hp
    rcases hp with ⟨v, hv | hv, rfl⟩
    · refine ⟨(length_encNat_mem_varList_le r.lhs hv).trans hlhs_enc,
        (length_encNat_le (ρ v).val).trans (by have := (ρ v).isLt; omega)⟩
    · refine ⟨(length_encNat_mem_varList_le r.rhs hv).trans hrhs_enc,
        (length_encNat_le (ρ v).val).trans (by have := (ρ v).isLt; omega)⟩
  have hAs_enc := length_encList_pairNat_le assign L hAs_elems
  have hpair_len : (encPair encNat (encList (encPair encNat encNat)) (idx, assign)).length =
      2 * (encNat idx).length + 1 + (encList (encPair encNat encNat) assign).length :=
    length_encPair (idx, assign)
  rw [hpair_len]
  change 2 * (encNat idx).length + 1 + (encList (encPair encNat encNat) assign).length ≤
    20 * (L + 1) ^ 2
  nlinarith

private theorem inconsistencyCheck_compl_mem_NP (useSubsumed : Bool) :
    (if useSubsumed then PosConsistencyProblem else ConsistencyProblem)ᶜ ∈
      NP (encPair encEncDFTA encEncTRS) := by
  let encInst := encPair encEncDFTA encEncTRS
  let encW := encPair encNat (encList (encPair encNat encNat))
  let D : Decoder encW :=
    Decoder.pair Decoder.nat (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
  let p : Polynomial ℕ := Polynomial.C 20 * (Polynomial.X + 1) ^ 2
  have hNP := mem_NP_of_witness (enc := encInst) (encW := encW) (p := p) D
    (check := inconsistencyCheck useSubsumed)
    (R := fun a w ↦ inconsistencyCheck useSubsumed (a, w) = true)
    (computableInPolyTime_inconsistencyCheck useSubsumed)
    (fun _ _ ↦ Iff.rfl) ?_
  · have hset : {a : EncDFTA × EncTRS | ∃ w, inconsistencyCheck useSubsumed (a, w) = true} =
        (if useSubsumed then PosConsistencyProblem else ConsistencyProblem)ᶜ := by
      ext ⟨A, R⟩
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      by_cases hwf : A.WellFormed ∧ EncTRS.WellFormed A R
      · rcases hwf with ⟨hA, hR⟩
        have hwfB : (A.wellFormedBool && EncTRS.wellFormedBool A R) = true := by
          simp [EncDFTA.wellFormedBool_eq_true_iff, EncTRS.wellFormedBool_eq_true_iff, hA, hR]
        constructor
        · rintro ⟨⟨idx, assign⟩, hchk⟩ hmem
          simp only [inconsistencyCheck, hwfB, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] at hchk
          by_cases hlt : idx < R.length
          · simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
              beq_iff_eq, Bool.not_eq_true'] at hchk
            rcases hchk with ⟨⟨hassign, hcov⟩, hfail⟩
            let r := R[idx]'hlt
            have hr_eq : R.getD idx (EncRule.mk (.var 0) (.var 0)) = r :=
              List.getD_eq_getElem _ _ hlt
            rw [hr_eq] at hcov hfail
            have hr_mem : r ∈ R := List.getElem_mem hlt
            have hassign_lt : ∀ q ∈ assign, q.2 < A.accept.length := fun q hq ↦ (hassign q hq).1
            have hl_eq := EncDFTA.evalTermState_eq_evalTerm hA assign hassign_lt r.lhs
              (hR.mem_lhs hr_mem)
            have hr_eq' := EncDFTA.evalTermState_eq_evalTerm hA assign hassign_lt r.rhs
              (hR.mem_rhs hr_mem)
            rcases EncDFTA.exists_reachable_state hA with ⟨q₀, hq₀⟩
            let ρ : ℕ → Fin A.accept.length := fun v ↦
              if v ∈ r.lhs.varList ++ r.rhs.varList then
                ⟨EncDFTA.lookupAssign assign v % A.accept.length, Nat.mod_lt _ hA.accept_pos⟩
              else q₀
            have hρ_reach : ∀ v, (A.toDFTA hA.accept_pos).Reachable (ρ v) := by
              intro v
              dsimp only [ρ]
              split_ifs with hv
              · have hmemA := lookupAssign_mem_of_any (hcov v hv)
                have hlt_v := (hassign _ hmemA).1
                have hr_v := (hassign _ hmemA).2
                have hmod : EncDFTA.lookupAssign assign v % A.accept.length =
                    EncDFTA.lookupAssign assign v := Nat.mod_eq_of_lt hlt_v
                have hfin : (⟨EncDFTA.lookupAssign assign v % A.accept.length,
                    Nat.mod_lt _ hA.accept_pos⟩ : Fin A.accept.length) =
                    ⟨EncDFTA.lookupAssign assign v, hlt_v⟩ := Fin.ext hmod
                rw [hfin]
                exact (EncDFTA.computeReach_eq_true_iff hA hlt_v).1 hr_v
              · exact hq₀
            have hevalL : (A.toDFTA hA.accept_pos).evalTerm (r.lhs.toTerm A (hR.mem_lhs hr_mem)) ρ =
                ⟨A.evalTermState assign r.lhs,
                  by rw [hl_eq]; exact ((A.toDFTA _).evalTerm _ _).isLt⟩ := by
              apply Fin.ext; dsimp only; rw [hl_eq]; congr 1
              apply evalTerm_eq_of_eq_on_varList
              intro v hv; rw [EncTerm.varList_toTerm] at hv; simp [ρ, hv]
            have hevalR : (A.toDFTA hA.accept_pos).evalTerm (r.rhs.toTerm A (hR.mem_rhs hr_mem)) ρ =
                ⟨A.evalTermState assign r.rhs,
                  by rw [hr_eq']; exact ((A.toDFTA _).evalTerm _ _).isLt⟩ := by
              apply Fin.ext; dsimp only; rw [hr_eq']; congr 1
              apply evalTerm_eq_of_eq_on_varList
              intro v hv; rw [EncTerm.varList_toTerm] at hv; simp [ρ, hv]
            have hl_lt : A.evalTermState assign r.lhs < A.accept.length := by
              rw [hl_eq]; exact ((A.toDFTA _).evalTerm _ _).isLt
            have hr_lt : A.evalTermState assign r.rhs < A.accept.length := by
              rw [hr_eq']; exact ((A.toDFTA _).evalTerm _ _).isLt
            have hrule_in :
                ⟨r.lhs.toTerm A (hR.mem_lhs hr_mem), r.rhs.toTerm A (hR.mem_rhs hr_mem)⟩ ∈
                  EncTRS.toTRS A R hR :=
              (EncTRS.mem_toTRS_iff A R hR _).2 ⟨r, hr_mem, rfl⟩
            cases useSubsumed
            · simp only [Bool.false_eq_true, ↓reduceIte] at hmem hfail
              rcases hmem with ⟨_, _, hcons⟩
              have hse := (consistent_iff_evalTerm_stateEquiv (A.toDFTA hA.accept_pos) _).1 hcons
                _ hrule_in ρ hρ_reach
              rw [hevalL, hevalR] at hse
              have htrue := (EncDFTA.computeEquiv_eq_true_iff hA hl_lt hr_lt).2 hse
              exact Bool.false_ne_true (hfail.symm.trans htrue)
            · simp only [↓reduceIte] at hmem hfail
              rcases hmem with ⟨_, _, hpos⟩
              have hsub := (DFTA.posConsistent_iff_contextSubsumed_reachable
                (A.toDFTA hA.accept_pos) _).1 hpos _ hrule_in ρ hρ_reach
              rw [hevalL, hevalR] at hsub
              have htrue := (EncDFTA.computeSubsumed_eq_true_iff hA hl_lt hr_lt).2 hsub
              exact Bool.false_ne_true (hfail.symm.trans htrue)
          · simp [hlt] at hchk
        · intro hnot
          have hex : ∃ (idx : ℕ) (hidx : idx < R.length) (ρ : ℕ → Fin A.accept.length),
              (∀ v, (A.toDFTA hA.accept_pos).Reachable (ρ v)) ∧
              let r := R[idx]'hidx
              let ql := (A.toDFTA hA.accept_pos).evalTerm
                (r.lhs.toTerm A (hR.mem_lhs (List.getElem_mem hidx))) ρ
              let qr := (A.toDFTA hA.accept_pos).evalTerm
                (r.rhs.toTerm A (hR.mem_rhs (List.getElem_mem hidx))) ρ
              if useSubsumed then ¬ (A.toDFTA hA.accept_pos).ContextSubsumed ql qr
              else ¬ (A.toDFTA hA.accept_pos).StateEquiv ql qr := by
            cases useSubsumed
            · simp only [Bool.false_eq_true, ↓reduceIte] at hnot ⊢
              have hnc : ¬ Consistent (EncTRS.toTRS A R hR) (A.toDFTA hA.accept_pos).lang :=
                fun hc ↦ hnot ⟨hA, hR, hc⟩
              rw [consistent_iff_evalTerm_stateEquiv] at hnc
              push Not at hnc
              rcases hnc with ⟨rwRule, hmemR, ρ, hρ, hnse⟩
              rcases (EncTRS.mem_toTRS_iff A R hR rwRule).1 hmemR with ⟨r, hr, rfl⟩
              rcases List.mem_iff_getElem.1 hr with ⟨idx, hidx, rfl⟩
              exact ⟨idx, hidx, ρ, hρ, hnse⟩
            · simp only [↓reduceIte] at hnot ⊢
              have hnp : ¬ PosConsistent (EncTRS.toTRS A R hR) (A.toDFTA hA.accept_pos).lang :=
                fun hp ↦ hnot ⟨hA, hR, hp⟩
              rw [DFTA.posConsistent_iff_contextSubsumed_reachable] at hnp
              push Not at hnp
              rcases hnp with ⟨rwRule, hmemR, ρ, hρ, hnsub⟩
              rcases (EncTRS.mem_toTRS_iff A R hR rwRule).1 hmemR with ⟨r, hr, rfl⟩
              rcases List.mem_iff_getElem.1 hr with ⟨idx, hidx, rfl⟩
              exact ⟨idx, hidx, ρ, hρ, hnsub⟩
          rcases hex with ⟨idx, hidx, ρ, hρ, hbad⟩
          let r := R[idx]'hidx
          let assign := (r.lhs.varList ++ r.rhs.varList).map fun v ↦ (v, (ρ v).val)
          refine ⟨(idx, assign), ?_⟩
          have hr_eq : R.getD idx (EncRule.mk (.var 0) (.var 0)) = r :=
            List.getD_eq_getElem _ _ hidx
          have hassign_lt : ∀ p ∈ assign, p.2 < A.accept.length := by
            intro p hp
            simp only [assign, List.mem_map] at hp
            rcases hp with ⟨v, _, rfl⟩
            exact (ρ v).isLt
          have hl_eq : A.evalTermState assign r.lhs =
              ((A.toDFTA hA.accept_pos).evalTerm
                (r.lhs.toTerm A (hR.mem_lhs (List.getElem_mem hidx))) ρ).val := by
            rw [EncDFTA.evalTermState_eq_evalTerm hA assign hassign_lt r.lhs
              (hR.mem_lhs (List.getElem_mem hidx))]
            congr 1; apply evalTerm_eq_of_eq_on_varList
            intro v hv; rw [EncTerm.varList_toTerm] at hv
            have hlu := lookupAssign_map_eq (r.lhs.varList ++ r.rhs.varList) (fun v ↦ (ρ v).val)
              (List.mem_append_left _ hv)
            apply Fin.ext; dsimp only [assign]; rw [hlu]; exact Nat.mod_eq_of_lt (ρ v).isLt
          have hr_eq' : A.evalTermState assign r.rhs =
              ((A.toDFTA hA.accept_pos).evalTerm
                (r.rhs.toTerm A (hR.mem_rhs (List.getElem_mem hidx))) ρ).val := by
            rw [EncDFTA.evalTermState_eq_evalTerm hA assign hassign_lt r.rhs
              (hR.mem_rhs (List.getElem_mem hidx))]
            congr 1; apply evalTerm_eq_of_eq_on_varList
            intro v hv; rw [EncTerm.varList_toTerm] at hv
            have hlu := lookupAssign_map_eq (r.lhs.varList ++ r.rhs.varList) (fun v ↦ (ρ v).val)
              (List.mem_append_right _ hv)
            apply Fin.ext; dsimp only [assign]; rw [hlu]; exact Nat.mod_eq_of_lt (ρ v).isLt
          simp only [inconsistencyCheck, hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true hidx, hr_eq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
            List.any_eq_true, beq_iff_eq, Bool.not_eq_true']
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro p hp
            simp only [assign, List.mem_map] at hp
            rcases hp with ⟨v, _, rfl⟩
            exact ⟨(ρ v).isLt, (EncDFTA.computeReach_eq_true_iff hA (ρ v).isLt).2 (hρ v)⟩
          · intro v hv
            exact ⟨(v, (ρ v).val), List.mem_map.2 ⟨v, hv, rfl⟩, rfl⟩
          · rw [hl_eq, hr_eq']
            cases useSubsumed
            · simp only [Bool.false_eq_true, ↓reduceIte] at hbad ⊢
              cases h : (A.computeEquiv.getD _ []).getD _ false
              · rfl
              · exact absurd ((EncDFTA.computeEquiv_eq_true_iff hA _ _).1 h) hbad
            · simp only [↓reduceIte] at hbad ⊢
              cases h : (A.computeSubsumed.getD _ []).getD _ false
              · rfl
              · exact absurd ((EncDFTA.computeSubsumed_eq_true_iff hA _ _).1 h) hbad
      · have hwfF : (A.wellFormedBool && EncTRS.wellFormedBool A R) = false := by
          cases h : A.wellFormedBool && EncTRS.wellFormedBool A R
          · rfl
          · exfalso
            simp only [Bool.and_eq_true, EncDFTA.wellFormedBool_eq_true_iff,
              EncTRS.wellFormedBool_eq_true_iff] at h
            exact hwf h
        constructor
        · intro _ hmem
          cases useSubsumed <;>
            · simp only [Bool.false_eq_true, ↓reduceIte] at hmem
              rcases hmem with ⟨hA, hR, _⟩
              exact hwf ⟨hA, hR⟩
        · intro _
          exact ⟨(0, []), by simp [inconsistencyCheck, hwfF]⟩
    rwa [hset] at hNP
  · rintro ⟨A, R⟩ ⟨idx, assign⟩ hchk
    by_cases hwf : A.WellFormed ∧ EncTRS.WellFormed A R
    · rcases hwf with ⟨hA, hR⟩
      have hwfB : (A.wellFormedBool && EncTRS.wellFormedBool A R) = true := by
        simp [EncDFTA.wellFormedBool_eq_true_iff, EncTRS.wellFormedBool_eq_true_iff, hA, hR]
      simp only [inconsistencyCheck, hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hlt : idx < R.length
      · simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
          beq_iff_eq, Bool.not_eq_true'] at hchk
        rcases hchk with ⟨⟨hassign, hcov⟩, hfail⟩
        let r := R[idx]'hlt
        have hr_eq : R.getD idx (EncRule.mk (.var 0) (.var 0)) = r :=
          List.getD_eq_getElem _ _ hlt
        rw [hr_eq] at hcov hfail
        rcases EncDFTA.exists_reachable_state hA with ⟨q₀, hq₀⟩
        let ρ : ℕ → Fin A.accept.length := fun v ↦
          if v ∈ r.lhs.varList ++ r.rhs.varList then
            ⟨EncDFTA.lookupAssign assign v % A.accept.length, Nat.mod_lt _ hA.accept_pos⟩
          else q₀
        let assign' := (r.lhs.varList ++ r.rhs.varList).map fun v ↦ (v, (ρ v).val)
        refine ⟨(idx, assign'), ?_, ?_⟩
        · have hassign_lt : ∀ q ∈ assign, q.2 < A.accept.length := fun q hq ↦ (hassign q hq).1
          have hassign'_lt : ∀ q ∈ assign', q.2 < A.accept.length := by
            intro q hq
            simp only [assign', List.mem_map] at hq
            rcases hq with ⟨v, _, rfl⟩
            exact (ρ v).isLt
          have hle_l : A.evalTermState assign' r.lhs = A.evalTermState assign r.lhs := by
            rw [EncDFTA.evalTermState_eq_evalTerm hA assign' hassign'_lt r.lhs
                  (hR.mem_lhs (List.getElem_mem hlt)),
                EncDFTA.evalTermState_eq_evalTerm hA assign hassign_lt r.lhs
                  (hR.mem_lhs (List.getElem_mem hlt))]
            congr 1; apply evalTerm_eq_of_eq_on_varList
            intro v hv; rw [EncTerm.varList_toTerm] at hv
            have hlu := lookupAssign_map_eq (r.lhs.varList ++ r.rhs.varList) (fun v ↦ (ρ v).val)
              (List.mem_append_left _ hv)
            apply Fin.ext; dsimp only [assign']; rw [hlu]; dsimp only [ρ]
            split_ifs with hmem
            · exact Nat.mod_eq_of_lt (Nat.mod_lt _ hA.accept_pos)
            · exact absurd (List.mem_append_left _ hv) hmem
          have hle_r : A.evalTermState assign' r.rhs = A.evalTermState assign r.rhs := by
            rw [EncDFTA.evalTermState_eq_evalTerm hA assign' hassign'_lt r.rhs
                  (hR.mem_rhs (List.getElem_mem hlt)),
                EncDFTA.evalTermState_eq_evalTerm hA assign hassign_lt r.rhs
                  (hR.mem_rhs (List.getElem_mem hlt))]
            congr 1; apply evalTerm_eq_of_eq_on_varList
            intro v hv; rw [EncTerm.varList_toTerm] at hv
            have hlu := lookupAssign_map_eq (r.lhs.varList ++ r.rhs.varList) (fun v ↦ (ρ v).val)
              (List.mem_append_right _ hv)
            apply Fin.ext; dsimp only [assign']; rw [hlu]; dsimp only [ρ]
            split_ifs with hmem
            · exact Nat.mod_eq_of_lt (Nat.mod_lt _ hA.accept_pos)
            · exact absurd (List.mem_append_right _ hv) hmem
          simp only [inconsistencyCheck, hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true hlt, hr_eq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
            List.any_eq_true, beq_iff_eq, Bool.not_eq_true', hle_l, hle_r]
          refine ⟨⟨?_, ?_⟩, hfail⟩
          · intro q hq
            simp only [assign', List.mem_map] at hq
            rcases hq with ⟨v, hv, rfl⟩
            have hmemA := lookupAssign_mem_of_any (hcov v hv)
            have hlt_v := (hassign _ hmemA).1
            have hr_v := (hassign _ hmemA).2
            have hval : (ρ v).val = EncDFTA.lookupAssign assign v := by
              dsimp only [ρ]
              split_ifs
              exact Nat.mod_eq_of_lt hlt_v
            rw [hval]
            exact ⟨hlt_v, hr_v⟩
          · intro v hv
            exact ⟨(v, (ρ v).val), List.mem_map.2 ⟨v, hv, rfl⟩, rfl⟩
        · have hb := witness_bound_of_inconsistency hlt ρ
          simpa [p, encInst, encW, r, assign'] using hb
      · simp [hlt] at hchk
    · have hwfF : (A.wellFormedBool && EncTRS.wellFormedBool A R) = false := by
        cases h : A.wellFormedBool && EncTRS.wellFormedBool A R
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, EncDFTA.wellFormedBool_eq_true_iff,
            EncTRS.wellFormedBool_eq_true_iff] at h
          exact hwf h
      refine ⟨(0, []), by simp [inconsistencyCheck, hwfF], ?_⟩
      have h0 : (encW (0, [])).length = 1 := by
        have h1 : encNat 0 = [] := rfl
        have h2 : encList (encPair encNat encNat) [] = [] := rfl
        simp [encW, h1, h2]
      rw [h0]
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have h1 : 1 ≤ ((encInst (A, R)).length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega

/-- **Proposition (`main.tex:499-503`, part 1)**: checking consistency of a TRS with a DFTA is in
`coNP`. -/
theorem consistencyProblem_mem_coNP :
    ConsistencyProblem ∈ Cslib.Complexity.coNP (encPair encEncDFTA encEncTRS) :=
  inconsistencyCheck_compl_mem_NP false

/-- **Proposition (`main.tex:661-663`)**: checking positive consistency of a TRS with a DFTA is in
`coNP`. -/
theorem posConsistencyProblem_mem_coNP :
    PosConsistencyProblem ∈ Cslib.Complexity.coNP (encPair encEncDFTA encEncTRS) :=
  inconsistencyCheck_compl_mem_NP true

/-! ### Polynomial-time algorithm for bounded-variable TRSs (`main.tex:499-503`, part 2) -/

/-- Recursively check a single rule across all reachable state assignments for up to `k` distinct
variables against the relation matrix `mat` (`computeEquiv` or `computeSubsumed`). -/
@[expose] def checkRuleVars (A : EncDFTA) (reach : List Bool) (mat : List (List Bool))
    (r : EncRule) : ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | 0, _, assign =>
    (mat.getD (A.evalTermState assign r.lhs) []).getD (A.evalTermState assign r.rhs) false
  | _ + 1, [], assign =>
    (mat.getD (A.evalTermState assign r.lhs) []).getD (A.evalTermState assign r.rhs) false
  | k + 1, v :: vs, assign =>
    (List.range A.accept.length).all fun q ↦
      !reach.getD q false || checkRuleVars A reach mat r k vs ((v, q) :: assign)

/-- Polynomial-time decider for `BoundedVarConsistencyProblem N` (`useSubsumed = false`) and
`BoundedVarPosConsistencyProblem N` (`useSubsumed = true`). -/
@[expose] def boundedVarDecider (useSubsumed : Bool) (N : ℕ) (p : EncDFTA × EncTRS) : Bool :=
  let A := p.1
  let R := p.2
  if !(A.wellFormedBool && EncTRS.wellFormedBool A R) then
    false
  else
    let reach := A.computeReach
    let mat := if useSubsumed then A.computeSubsumed else A.computeEquiv
    R.all fun r ↦
      let vs := r.distinctVars
      decide (vs.length ≤ N) && checkRuleVars A reach mat r N vs []

private theorem checkRuleVars_eq_true_iff {A : EncDFTA} (hA : A.WellFormed)
    (mat : List (List Bool)) (r : EncRule) (k : ℕ) :
    ∀ (vs : List ℕ) (assign : List (ℕ × ℕ)),
      vs.length ≤ k →
      vs.Nodup →
      (∀ v ∈ vs, ∀ p ∈ assign, p.1 ≠ v) →
      (checkRuleVars A A.computeReach mat r k vs assign = true ↔
        ∀ f : ℕ → Fin A.accept.length,
          (∀ v ∈ vs, (A.toDFTA hA.accept_pos).Reachable (f v)) →
          (mat.getD (A.evalTermState (vs.reverse.map (fun v ↦ (v, (f v).val)) ++ assign) r.lhs)
            []).getD
            (A.evalTermState (vs.reverse.map (fun v ↦ (v, (f v).val)) ++ assign) r.rhs) false =
            true) := by
  induction k with
  | zero =>
    intro vs assign hlen _ _
    have hnil : vs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
    subst hnil
    simp only [checkRuleVars, List.reverse_nil, List.map_nil, List.nil_append, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, forall_const]
    exact ⟨fun h _ ↦ h, fun h ↦ h fun _ ↦ ⟨0, hA.accept_pos⟩⟩
  | succ k ih =>
    intro vs assign hlen hnd hdisj
    cases vs with
    | nil =>
      simp only [checkRuleVars, List.reverse_nil, List.map_nil, List.nil_append, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, forall_const]
      exact ⟨fun h _ ↦ h, fun h ↦ h fun _ ↦ ⟨0, hA.accept_pos⟩⟩
    | cons v vs =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      rw [List.nodup_cons] at hnd
      have hdisj_vs : ∀ w ∈ vs, ∀ q : ℕ, ∀ p ∈ ((v, q) :: assign), p.1 ≠ w := by
        intro w hw q p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · intro heq
          dsimp only at heq
          exact hnd.1 (heq ▸ hw)
        · exact hdisj w (List.mem_cons_of_mem v hw) p hp'
      have hbool_imp : ∀ a b : Bool, (!a || b) = true ↔ (a = true → b = true) := by
        intro a b; cases a <;> cases b <;> simp
      simp only [checkRuleVars, List.all_eq_true, List.mem_range, hbool_imp]
      constructor
      · intro h f hf
        have hq_r : (A.toDFTA hA.accept_pos).Reachable (f v) := hf v (by simp)
        have hq_t : A.computeReach.getD (f v).val false = true :=
          (EncDFTA.computeReach_eq_true_iff hA (f v).isLt).2 hq_r
        have hsub := h (f v).val (f v).isLt hq_t
        have hih := (ih vs ((v, (f v).val) :: assign) hlen hnd.2 (fun w hw ↦ hdisj_vs w hw _)).1
          hsub f (fun w hw ↦ hf w (List.mem_cons_of_mem v hw))
        simpa [List.reverse_cons, List.append_assoc] using hih
      · intro h q hq hreach
        have hqr : (A.toDFTA hA.accept_pos).Reachable ⟨q, hq⟩ :=
          (EncDFTA.computeReach_eq_true_iff hA hq).1 hreach
        refine (ih vs ((v, q) :: assign) hlen hnd.2 (fun w hw ↦ hdisj_vs w hw q)).2 fun f hf ↦ ?_
        let f' : ℕ → Fin A.accept.length := fun w ↦ if w = v then ⟨q, hq⟩ else f w
        have hf' : ∀ w ∈ v :: vs, (A.toDFTA hA.accept_pos).Reachable (f' w) := by
          intro w hw
          rcases List.mem_cons.1 hw with rfl | hw'
          · simp [f', hqr]
          · have hne : w ≠ v := fun he ↦ hnd.1 (he ▸ hw')
            simp [f', hne, hf w hw']
        have hmain := h f' hf'
        have hmap_eq : vs.reverse.map (fun w ↦ (w, (f' w).val)) =
            vs.reverse.map (fun w ↦ (w, (f w).val)) := by
          apply List.map_congr_left
          intro w hw
          have hne : w ≠ v := fun he ↦ hnd.1 (he ▸ List.mem_reverse.1 hw)
          simp [f', hne]
        have hfv : (f' v).val = q := by simp [f']
        simpa [List.reverse_cons, List.append_assoc, hmap_eq, hfv] using hmain

private theorem computableInPolyTime_checkRuleVars (k : ℕ) :
    ComputableInPolyTime
      (fun x : ((((EncDFTA × List Bool) × List (List Bool)) × EncRule) × List ℕ) ×
          List (ℕ × ℕ) ↦
        checkRuleVars x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 k x.1.2 x.2)
      (encPair (encPair (encPair (encPair (encPair encEncDFTA (encList encBool))
        (encList (encList encBool))) encEncRule) (encList encNat))
        (encList (encPair encNat encNat)))
      encBool := by
  let encAR := encPair encEncDFTA (encList encBool)
  let encARM := encPair encAR (encList (encList encBool))
  let encARMR := encPair encARM encEncRule
  let encBase := encPair encARMR (encList encNat)
  let encAs := encList (encPair encNat encNat)
  let encX := encPair encBase encAs
  have hBaseEval : ComputableInPolyTime
      (fun x : ((((EncDFTA × List Bool) × List (List Bool)) × EncRule) × List ℕ) ×
          List (ℕ × ℕ) ↦
        (x.1.1.1.2.getD (x.1.1.1.1.1.evalTermState x.2 x.1.1.2.lhs) []).getD
          (x.1.1.1.1.1.evalTermState x.2 x.1.1.2.rhs) false) encX encBool := by
    have hA : ComputableInPolyTime (fun x ↦ x.1.1.1.1.1) encX encEncDFTA :=
      (fst encEncDFTA (encList encBool)).comp
        ((fst encAR (encList (encList encBool))).comp
          ((fst encARM encEncRule).comp ((fst encARMR (encList encNat)).comp (fst encBase encAs))))
    have hM : ComputableInPolyTime (fun x ↦ x.1.1.1.2) encX (encList (encList encBool)) :=
      (snd encAR (encList (encList encBool))).comp
        ((fst encARM encEncRule).comp ((fst encARMR (encList encNat)).comp (fst encBase encAs)))
    have hr : ComputableInPolyTime (fun x ↦ x.1.1.2) encX encEncRule :=
      (snd encARM encEncRule).comp ((fst encARMR (encList encNat)).comp (fst encBase encAs))
    have hAs : ComputableInPolyTime (fun x ↦ x.2) encX encAs := snd encBase encAs
    have hql := EncDFTA.computableInPolyTime_evalTermState.comp
      ((hA.prod hAs).prod (encEncRule_lhs_deg.computableInPolyTime.comp hr))
    have hqr := EncDFTA.computableInPolyTime_evalTermState.comp
      ((hA.prod hAs).prod (encEncRule_rhs_deg.computableInPolyTime.comp hr))
    exact ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encList encBool) false
      (ComputableInPolyTime.listGetD_binary (encA := encList encBool)
        (encL := encList (encList encBool)) [] hM hql) hqr
  induction k with
  | zero => exact hBaseEval
  | succ k ih =>
    have hvs : ComputableInPolyTime (fun x ↦ x.1.2) encX (encList encNat) :=
      (snd encARMR (encList encNat)).comp (fst encBase encAs)
    have hnil : ComputableInPolyTime (fun x ↦ decide (x.1.2 = [])) encX encBool :=
      ComputableInPolyTime.decide_eq' hvs (ComputableInPolyTime.const [])
    have hA : ComputableInPolyTime (fun x ↦ x.1.1.1.1.1) encX encEncDFTA :=
      (fst encEncDFTA (encList encBool)).comp
        ((fst encAR (encList (encList encBool))).comp
          ((fst encARM encEncRule).comp ((fst encARMR (encList encNat)).comp (fst encBase encAs))))
    have hreach : ComputableInPolyTime (fun x ↦ x.1.1.1.1.2) encX (encList encBool) :=
      (snd encEncDFTA (encList encBool)).comp
        ((fst encAR (encList (encList encBool))).comp
          ((fst encARM encEncRule).comp ((fst encARMR (encList encNat)).comp (fst encBase encAs))))
    have hrange : ComputableInPolyTime (fun x ↦ List.range x.1.1.1.1.1.accept.length)
        encX (encList encUnary) :=
      ComputableInPolyTime.unary_range'
        ((ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp
          (encEncDFTA_accept_deg.computableInPolyTime.comp hA))
    have hhead : ComputableInPolyTime (fun x ↦ x.1.2.getD 0 0) encX encNat :=
      ComputableInPolyTime.listGetDWithInput hvs (ComputableInPolyTime.const 0) 0
    have htail : ComputableInPolyTime (fun x ↦ x.1.2.drop 1) encX (encList encNat) :=
      ComputableInPolyTime.listDropWithInput hvs (ComputableInPolyTime.const 1)
    have hConsBranch : ComputableInPolyTime
        (fun x ↦ (List.range x.1.1.1.1.1.accept.length).all fun q ↦
          !x.1.1.1.1.2.getD q false ||
          checkRuleVars x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 k
            (x.1.2.drop 1) ((x.1.2.getD 0 0, q) :: x.2)) encX encBool := by
      refine ComputableInPolyTime.allWithInput hrange ?_
      let encQ := encPair encX encUnary
      have hreachQ : ComputableInPolyTime (fun y ↦ y.1.1.1.1.1.2) encQ (encList encBool) :=
        hreach.comp (fst encX encUnary)
      have hqU : ComputableInPolyTime (fun y ↦ y.2) encQ encUnary := snd encX encUnary
      have hqB : ComputableInPolyTime (fun y ↦ y.2) encQ encNat :=
        ComputableInPolyTime.unary_to_binary.comp hqU
      have hgetR : ComputableInPolyTime (fun y ↦ y.1.1.1.1.1.2.getD y.2 false) encQ encBool :=
        ComputableInPolyTime.listGetDWithInput hreachQ hqU false
      have hARMR : ComputableInPolyTime (fun y ↦ y.1.1.1) encQ encARMR :=
        ((fst encARMR (encList encNat)).comp (fst encBase encAs)).comp (fst encX encUnary)
      have htailQ : ComputableInPolyTime (fun y ↦ y.1.1.2.drop 1) encQ (encList encNat) :=
        htail.comp (fst encX encUnary)
      have hheadQ : ComputableInPolyTime (fun y ↦ y.1.1.2.getD 0 0) encQ encNat :=
        hhead.comp (fst encX encUnary)
      have hAsQ : ComputableInPolyTime (fun y ↦ y.1.2) encQ encAs :=
        (snd encBase encAs).comp (fst encX encUnary)
      have hnewAs : ComputableInPolyTime
          (fun y : (((((EncDFTA × List Bool) × List (List Bool)) × EncRule) × List ℕ) ×
              List (ℕ × ℕ)) × ℕ ↦ (y.1.1.2.getD 0 0, y.2) :: y.1.2) encQ encAs :=
        ComputableInPolyTime.cons' (hheadQ.prod hqB) hAsQ
      have hrec := ih.comp ((hARMR.prod htailQ).prod hnewAs)
      exact pt_boolOr (pt_boolNot hgetR) hrec
    have hite := ComputableInPolyTime.ite' hnil hBaseEval hConsBranch
    have heq : (fun x : ((((EncDFTA × List Bool) × List (List Bool)) × EncRule) × List ℕ) ×
            List (ℕ × ℕ) ↦
          if decide (x.1.2 = []) then
            (x.1.1.1.2.getD (x.1.1.1.1.1.evalTermState x.2 x.1.1.2.lhs) []).getD
              (x.1.1.1.1.1.evalTermState x.2 x.1.1.2.rhs) false
          else
            (List.range x.1.1.1.1.1.accept.length).all fun q ↦
              !x.1.1.1.1.2.getD q false ||
              checkRuleVars x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 k
                (x.1.2.drop 1) ((x.1.2.getD 0 0, q) :: x.2)) =
        fun x ↦ checkRuleVars x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 (k + 1) x.1.2 x.2 := by
      funext ⟨⟨⟨⟨⟨A, reach⟩, mat⟩, r⟩, vs⟩, assign⟩
      cases vs with
      | nil => simp [checkRuleVars]
      | cons v vs => simp [checkRuleVars]
    rwa [heq] at hite

private theorem computableInPolyTime_boundedVarDecider (useSubsumed : Bool) (N : ℕ) :
    ComputableInPolyTime (boundedVarDecider useSubsumed N)
      (encPair encEncDFTA encEncTRS) encBool := by
  unfold boundedVarDecider
  let encP := encPair encEncDFTA encEncTRS
  have hA : ComputableInPolyTime (fun p : EncDFTA × EncTRS ↦ p.1) encP encEncDFTA :=
    fst encEncDFTA encEncTRS
  have hR : ComputableInPolyTime (fun p : EncDFTA × EncTRS ↦ p.2) encP encEncTRS :=
    snd encEncDFTA encEncTRS
  have hwf : ComputableInPolyTime
      (fun p : EncDFTA × EncTRS ↦ p.1.wellFormedBool && EncTRS.wellFormedBool p.1 p.2)
      encP encBool :=
    pt_boolAnd (EncDFTA.computableInPolyTime_wellFormedBool.comp hA)
      EncTRS.computableInPolyTime_wellFormedBool
  have hreach : ComputableInPolyTime (fun p : EncDFTA × EncTRS ↦ p.1.computeReach)
      encP (encList encBool) :=
    EncDFTA.computableInPolyTime_computeReach.comp hA
  have hmat : ComputableInPolyTime
      (fun p : EncDFTA × EncTRS ↦
        if useSubsumed then p.1.computeSubsumed else p.1.computeEquiv)
      encP (encList (encList encBool)) := by
    cases useSubsumed
    · exact EncDFTA.computableInPolyTime_computeEquiv.comp hA
    · exact EncDFTA.computableInPolyTime_computeSubsumed.comp hA
  have hall : ComputableInPolyTime
      (fun p : EncDFTA × EncTRS ↦
        p.2.all fun r ↦
          decide (r.distinctVars.length ≤ N) &&
          checkRuleVars p.1 p.1.computeReach
            (if useSubsumed then p.1.computeSubsumed else p.1.computeEquiv)
            r N r.distinctVars []) encP encBool := by
    refine ComputableInPolyTime.allWithInput hR ?_
    let encQ := encPair encP encEncRule
    have hrQ : ComputableInPolyTime (fun q : (EncDFTA × EncTRS) × EncRule ↦ q.2)
        encQ encEncRule := snd encP encEncRule
    have hraw : ComputableInPolyTime
        (fun q : (EncDFTA × EncTRS) × EncRule ↦ q.2.lhs.varList ++ q.2.rhs.varList)
        encQ (encList encNat) :=
      ComputableInPolyTime.listAppend'
        (EncTerm.computableInPolyTime_varList.comp
          (encEncRule_lhs_deg.computableInPolyTime.comp hrQ))
        (EncTerm.computableInPolyTime_varList.comp
          (encEncRule_rhs_deg.computableInPolyTime.comp hrQ))
    have hvs : ComputableInPolyTime
        (fun q : (EncDFTA × EncTRS) × EncRule ↦ q.2.distinctVars) encQ (encList encNat) := by
      unfold EncRule.distinctVars
      refine ComputableInPolyTime.eraseDupsByWithInput hraw ?_
      exact ComputableInPolyTime.decide_eq'
        ((snd encQ encNat).comp (fst (encPair encQ encNat) encNat))
        (snd (encPair encQ encNat) encNat)
    have hlen : ComputableInPolyTime
        (fun q : (EncDFTA × EncTRS) × EncRule ↦ q.2.distinctVars.length) encQ encNat :=
      (ComputableInPolyTime.length_list_binary encNat).comp hvs
    have hle : ComputableInPolyTime
        (fun q : (EncDFTA × EncTRS) × EncRule ↦ decide (q.2.distinctVars.length ≤ N))
        encQ encBool :=
      ComputableInPolyTime.binary_le' hlen (ComputableInPolyTime.const N)
    have hchk := (computableInPolyTime_checkRuleVars N).comp
      ((((((hA.comp (fst encP encEncRule)).prod (hreach.comp (fst encP encEncRule))).prod
        (hmat.comp (fst encP encEncRule))).prod hrQ).prod hvs).prod
        (ComputableInPolyTime.const []))
    exact pt_boolAnd hle hchk
  exact ComputableInPolyTime.ite' (pt_boolNot hwf) (ComputableInPolyTime.const false) hall

private theorem boundedVarDecider_eq_true_iff (useSubsumed : Bool) (N : ℕ) (p : EncDFTA × EncTRS) :
    p ∈ (if useSubsumed then BoundedVarPosConsistencyProblem N
         else BoundedVarConsistencyProblem N) ↔
      boundedVarDecider useSubsumed N p = true := by
  rcases p with ⟨A, R⟩
  unfold boundedVarDecider
  by_cases hwf : A.WellFormed ∧ EncTRS.WellFormed A R
  · rcases hwf with ⟨hA, hR⟩
    have hwfB : (A.wellFormedBool && EncTRS.wellFormedBool A R) = true := by
      simp [EncDFTA.wellFormedBool_eq_true_iff, EncTRS.wellFormedBool_eq_true_iff, hA, hR]
    simp only [hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    have hrule_iff : ∀ (r : EncRule) (hr : r ∈ R) (hlen : r.distinctVars.length ≤ N),
        checkRuleVars A A.computeReach
          (if useSubsumed then A.computeSubsumed else A.computeEquiv)
          r N r.distinctVars [] = true ↔
        ∀ ρ : ℕ → Fin A.accept.length,
          (∀ v, (A.toDFTA hA.accept_pos).Reachable (ρ v)) →
          let ql := (A.toDFTA hA.accept_pos).evalTerm (r.lhs.toTerm A (hR.mem_lhs hr)) ρ
          let qr := (A.toDFTA hA.accept_pos).evalTerm (r.rhs.toTerm A (hR.mem_rhs hr)) ρ
          if useSubsumed then (A.toDFTA hA.accept_pos).ContextSubsumed ql qr
          else (A.toDFTA hA.accept_pos).StateEquiv ql qr := by
      intro r hr hlen
      have hnd : r.distinctVars.Nodup :=
        List.nodup_eraseDupsBy_eq (r.lhs.varList ++ r.rhs.varList)
      rw [checkRuleVars_eq_true_iff hA _ r N r.distinctVars [] hlen hnd (by simp)]
      have hmem_vs : ∀ v, v ∈ r.distinctVars ↔ v ∈ r.lhs.varList ++ r.rhs.varList :=
        fun _ ↦ List.mem_eraseDupsBy_eq
      have heval : ∀ (f : ℕ → Fin A.accept.length),
          A.evalTermState (r.distinctVars.reverse.map (fun v ↦ (v, (f v).val)) ++ []) r.lhs =
            ((A.toDFTA hA.accept_pos).evalTerm (r.lhs.toTerm A (hR.mem_lhs hr)) f).val ∧
          A.evalTermState (r.distinctVars.reverse.map (fun v ↦ (v, (f v).val)) ++ []) r.rhs =
            ((A.toDFTA hA.accept_pos).evalTerm (r.rhs.toTerm A (hR.mem_rhs hr)) f).val := by
        intro f
        rw [List.append_nil]
        have hlt : ∀ q ∈ r.distinctVars.reverse.map (fun v ↦ (v, (f v).val)),
            q.2 < A.accept.length := by
          intro q hq
          rcases List.mem_map.1 hq with ⟨v, _, rfl⟩
          exact (f v).isLt
        constructor
        · rw [EncDFTA.evalTermState_eq_evalTerm hA _ hlt r.lhs (hR.mem_lhs hr)]
          congr 1; apply evalTerm_eq_of_eq_on_varList
          intro v hv; rw [EncTerm.varList_toTerm] at hv
          have hv' : v ∈ r.distinctVars.reverse :=
            List.mem_reverse.2 ((hmem_vs v).2 (List.mem_append_left _ hv))
          have hlu := lookupAssign_map_eq r.distinctVars.reverse (fun v ↦ (f v).val) hv'
          apply Fin.ext; dsimp only; rw [hlu]; exact Nat.mod_eq_of_lt (f v).isLt
        · rw [EncDFTA.evalTermState_eq_evalTerm hA _ hlt r.rhs (hR.mem_rhs hr)]
          congr 1; apply evalTerm_eq_of_eq_on_varList
          intro v hv; rw [EncTerm.varList_toTerm] at hv
          have hv' : v ∈ r.distinctVars.reverse :=
            List.mem_reverse.2 ((hmem_vs v).2 (List.mem_append_right _ hv))
          have hlu := lookupAssign_map_eq r.distinctVars.reverse (fun v ↦ (f v).val) hv'
          apply Fin.ext; dsimp only; rw [hlu]; exact Nat.mod_eq_of_lt (f v).isLt
      constructor
      · intro h ρ hρ
        have hstep := h ρ fun v _ ↦ hρ v
        rcases heval ρ with ⟨hl, hr'⟩
        rw [hl, hr'] at hstep
        cases useSubsumed
        · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          exact (EncDFTA.computeEquiv_eq_true_iff hA _ _).1 hstep
        · simp only [↓reduceIte] at hstep ⊢
          exact (EncDFTA.computeSubsumed_eq_true_iff hA _ _).1 hstep
      · intro h f hf
        rcases EncDFTA.exists_reachable_state hA with ⟨q₀, hq₀⟩
        let ρ : ℕ → Fin A.accept.length := fun v ↦ if v ∈ r.distinctVars then f v else q₀
        have hρ : ∀ v, (A.toDFTA hA.accept_pos).Reachable (ρ v) := by
          intro v; dsimp only [ρ]; split_ifs with hv
          · exact hf v hv
          · exact hq₀
        have hstep := h ρ hρ
        have heqL : (A.toDFTA hA.accept_pos).evalTerm (r.lhs.toTerm A (hR.mem_lhs hr)) ρ =
            (A.toDFTA hA.accept_pos).evalTerm (r.lhs.toTerm A (hR.mem_lhs hr)) f := by
          apply evalTerm_eq_of_eq_on_varList
          intro v hv; rw [EncTerm.varList_toTerm] at hv
          simp [ρ, (hmem_vs v).2 (List.mem_append_left _ hv)]
        have heqR : (A.toDFTA hA.accept_pos).evalTerm (r.rhs.toTerm A (hR.mem_rhs hr)) ρ =
            (A.toDFTA hA.accept_pos).evalTerm (r.rhs.toTerm A (hR.mem_rhs hr)) f := by
          apply evalTerm_eq_of_eq_on_varList
          intro v hv; rw [EncTerm.varList_toTerm] at hv
          simp [ρ, (hmem_vs v).2 (List.mem_append_right _ hv)]
        rcases heval f with ⟨hl, hr'⟩
        rw [hl, hr']
        rw [heqL, heqR] at hstep
        cases useSubsumed
        · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          exact (EncDFTA.computeEquiv_eq_true_iff hA _ _).2 hstep
        · simp only [↓reduceIte] at hstep ⊢
          exact (EncDFTA.computeSubsumed_eq_true_iff hA _ _).2 hstep
    cases useSubsumed
    · simp only [Bool.false_eq_true, ↓reduceIte, BoundedVarConsistencyProblem,
        ConsistencyProblem, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, _, hcons⟩, hvars⟩ r hr
        refine ⟨hvars r hr, (hrule_iff r hr (hvars r hr)).2 fun ρ hρ ↦ ?_⟩
        exact (consistent_iff_evalTerm_stateEquiv (A.toDFTA hA.accept_pos) _).1 hcons
          _ ((EncTRS.mem_toTRS_iff A R hR _).2 ⟨r, hr, rfl⟩) ρ hρ
      · intro h
        refine ⟨⟨hA, hR, (consistent_iff_evalTerm_stateEquiv (A.toDFTA hA.accept_pos) _).2 ?_⟩,
          fun r hr ↦ (h r hr).1⟩
        intro rwRule hmemR ρ hρ
        rcases (EncTRS.mem_toTRS_iff A R hR rwRule).1 hmemR with ⟨r, hr, rfl⟩
        exact (hrule_iff r hr (h r hr).1).1 (h r hr).2 ρ hρ
    · simp only [↓reduceIte, BoundedVarPosConsistencyProblem,
        PosConsistencyProblem, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, _, hpos⟩, hvars⟩ r hr
        refine ⟨hvars r hr, (hrule_iff r hr (hvars r hr)).2 fun ρ hρ ↦ ?_⟩
        exact (DFTA.posConsistent_iff_contextSubsumed_reachable (A.toDFTA hA.accept_pos) _).1 hpos
          _ ((EncTRS.mem_toTRS_iff A R hR _).2 ⟨r, hr, rfl⟩) ρ hρ
      · intro h
        refine ⟨⟨hA, hR, (DFTA.posConsistent_iff_contextSubsumed_reachable
            (A.toDFTA hA.accept_pos) _).2 ?_⟩, fun r hr ↦ (h r hr).1⟩
        intro rwRule hmemR ρ hρ
        rcases (EncTRS.mem_toTRS_iff A R hR rwRule).1 hmemR with ⟨r, hr, rfl⟩
        exact (hrule_iff r hr (h r hr).1).1 (h r hr).2 ρ hρ
  · have hwfF : (A.wellFormedBool && EncTRS.wellFormedBool A R) = false := by
      cases h : A.wellFormedBool && EncTRS.wellFormedBool A R
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, EncDFTA.wellFormedBool_eq_true_iff,
          EncTRS.wellFormedBool_eq_true_iff] at h
        exact hwf h
    simp only [hwfF, Bool.not_false, ↓reduceIte, Bool.false_eq_true, iff_false]
    cases useSubsumed <;>
      · rintro ⟨⟨hA, hR, _⟩, _⟩
        exact hwf ⟨hA, hR⟩

/-- **Proposition (`main.tex:499-503`, part 2)**: for any fixed constant `N : ℕ`, checking
consistency of a TRS with at most `N` distinct variables per rule against a DFTA is in `P`. -/
theorem boundedVarConsistencyProblem_mem_P (N : ℕ) :
    BoundedVarConsistencyProblem N ∈ Cslib.Complexity.P (encPair encEncDFTA encEncTRS) :=
  ⟨boundedVarDecider false N, computableInPolyTime_boundedVarDecider false N,
    boundedVarDecider_eq_true_iff false N⟩

/-- For any fixed constant `N : ℕ`, checking positive consistency of a TRS with at most `N`
distinct variables per rule against a DFTA is in `P`. -/
theorem boundedVarPosConsistencyProblem_mem_P (N : ℕ) :
    BoundedVarPosConsistencyProblem N ∈ Cslib.Complexity.P (encPair encEncDFTA encEncTRS) :=
  ⟨boundedVarDecider true N, computableInPolyTime_boundedVarDecider true N,
    boundedVarDecider_eq_true_iff true N⟩

end

end Papers.arxiv_2605_07710
