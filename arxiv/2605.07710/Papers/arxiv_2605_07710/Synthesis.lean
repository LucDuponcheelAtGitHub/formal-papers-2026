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
public import Papers.arxiv_2605_07710.MyhillNerode
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import Mathlib.Data.List.GetD

/-!
# Rule Synthesis and Polynomial-Time Context-Rule Existence (Section 7)

This module formalizes the positive and structural results of Section 7 (`main.tex:1026-1127`):

1. **Fact (`main.tex:1037-1039`)**: From any finite DFTA `A`, we construct a finite ground TRS
   `groundTRSOfDFTA A` consistent with `A.lang` that reduces every tree `t` to a canonical state
   representative `A.stateRep (A.evalTree t) _`, thereby completely characterizing `A.lang` from
   the finitely many state-representative membership answers.
2. **Definition (`main.tex:1050-1055`)**: Rule Synthesis predicates (`IsConsistentNonGroundRule`,
   `IsConsistentNonGroundGroundRule`, `HasConsistentNonGroundGroundRule`,
   `minNonGroundGroundRuleSize`).
3. **Lemma (`main.tex:1102-1127`)**: Černý's pair-mergeability characterization for DFTAs and
   polynomial-time decidability (`ExistsConsistentContextGroundRule ∈ P encEncDFTA`) of whether a
   given DFTA admits a consistent rule `l → r` with `l` a context and `r` ground.

## Main definitions

- `Papers.arxiv_2605_07710.DFTA.groundTRSOfDFTA`
- `Papers.arxiv_2605_07710.DFTA.IsConsistentNonGroundRule`
- `Papers.arxiv_2605_07710.DFTA.IsConsistentNonGroundGroundRule`
- `Papers.arxiv_2605_07710.EncDFTA.IsConsistentNonGroundGroundRule`
- `Papers.arxiv_2605_07710.EncDFTA.minNonGroundGroundRuleSize`
- `Papers.arxiv_2605_07710.DFTA.Mergeable`
- `Papers.arxiv_2605_07710.DFTA.HasSyncContext`
- `Papers.arxiv_2605_07710.ExistsConsistentContextGroundRule`
- `Papers.arxiv_2605_07710.EncDFTA.hasConsistentContextGroundRuleDec`

## Main results

- `Papers.arxiv_2605_07710.DFTA.groundTRSOfDFTA_consistent`
- `Papers.arxiv_2605_07710.DFTA.groundTRSOfDFTA_completely_characterizes` (`main.tex:1037-1039`)
- `Papers.arxiv_2605_07710.DFTA.hasSyncContext_iff_allPairsMergeable` (Černý's theorem for DFTAs)
- `Papers.arxiv_2605_07710.DFTA.exists_consistent_context_ground_rule_iff_hasSyncContext`
- `Papers.arxiv_2605_07710.existsConsistentContextGroundRule_mem_P` (`main.tex:1102-1106`)
-/

namespace Papers.arxiv_2605_07710

open Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime (fst snd prod)

public section

universe u v

/-! ### Part 1: Ground TRS characterizing a DFTA (`main.tex:1037-1039`) -/

section GroundTRS

variable {S : Signature.{u}} {Q : Type v}

/-- Reachability is closed under the transition function `A.delta`. -/
theorem DFTA.reachable_delta (A : DFTA S Q) (f : S.Symbol) (u : Fin (S.arity f) → Q)
    (hu : ∀ i, A.Reachable (u i)) : A.Reachable (A.delta f u) := by
  classical
  rw [DFTA.reachable_iff]
  refine ⟨.app f fun i ↦ Classical.choose ((A.reachable_iff _).1 (hu i)), ?_⟩
  rw [DFTA.evalTree_app]
  congr 1; funext i
  exact Classical.choose_spec ((A.reachable_iff _).1 (hu i))

/-- Canonical ground tree representative for a reachable state `q` of `A`. -/
noncomputable def DFTA.stateRep (A : DFTA S Q) (q : Q) (hq : A.Reachable q) : Tree S :=
  Classical.choose ((A.reachable_iff q).1 hq)

theorem DFTA.evalTree_stateRep (A : DFTA S Q) (q : Q) (hq : A.Reachable q) :
    A.evalTree (A.stateRep q hq) = q :=
  Classical.choose_spec ((A.reachable_iff q).1 hq)

/-- Transition-table ground TRS `\mathcal{R}_{\mathcal{A}}` associated to a DFTA `A`
(`main.tex:1033-1039`): contains `f(rep(u 0), ..., rep(u (k-1))) → rep(δ(f, u))` for every symbol
`f` and tuple `u` of reachable states. -/
noncomputable def DFTA.groundTRSOfDFTA (A : DFTA S Q) : TRS S ℕ :=
  { r | ∃ (f : S.Symbol) (u : Fin (S.arity f) → Q) (hu : ∀ i, A.Reachable (u i)),
      r = ⟨Term.ofTree (.app f fun i ↦ A.stateRep (u i) (hu i)),
           Term.ofTree (A.stateRep (A.delta f u) (A.reachable_delta f u hu))⟩ }

theorem DFTA.groundTRSOfDFTA_finite (A : DFTA S Q) [Finite S.Symbol] [Finite Q] :
    (A.groundTRSOfDFTA).Finite := by
  let dom := Σ f : S.Symbol, { u : Fin (S.arity f) → Q // ∀ i, A.Reachable (u i) }
  let g : dom → RewriteRule S ℕ := fun ⟨f, u, hu⟩ ↦
    ⟨Term.ofTree (.app f fun i ↦ A.stateRep (u i) (hu i)),
     Term.ofTree (A.stateRep (A.delta f u) (A.reachable_delta f u hu))⟩
  have hsub : A.groundTRSOfDFTA ⊆ Set.range g := by
    rintro r ⟨f, u, hu, rfl⟩
    exact ⟨⟨f, u, hu⟩, rfl⟩
  exact (Set.finite_range g).subset hsub

theorem DFTA.groundTRSOfDFTA_ground (A : DFTA S Q) {r : RewriteRule S ℕ}
    (hr : r ∈ A.groundTRSOfDFTA) : r.lhs.IsGround ∧ r.rhs.IsGround := by
  rcases hr with ⟨f, u, hu, rfl⟩
  exact ⟨Term.isGround_ofTree _, Term.isGround_ofTree _⟩

theorem DFTA.groundTRSOfDFTA_consistent (A : DFTA S Q) :
    Consistent A.groundTRSOfDFTA A.lang := by
  rw [consistent_iff_evalTerm_stateEquiv]
  rintro r ⟨f, u, hu, rfl⟩ ρ _
  have hl : A.evalTerm (Term.ofTree (.app f fun i ↦ A.stateRep (u i) (hu i))) ρ =
      A.delta f u := by
    rw [DFTA.evalTerm_ofTree, DFTA.evalTree_app]
    congr 1; funext i; exact A.evalTree_stateRep (u i) (hu i)
  have hr : A.evalTerm (Term.ofTree (A.stateRep (A.delta f u) (A.reachable_delta f u hu))) ρ =
      A.delta f u := by
    rw [DFTA.evalTerm_ofTree, A.evalTree_stateRep]
  rw [hl, hr, DFTA.stateEquiv_iff]
  intro _; exact Iff.rfl

theorem DFTA.groundTRSOfDFTA_reduces (A : DFTA S Q) (t : Tree S) :
    GroundSteps A.groundTRSOfDFTA t (A.stateRep (A.evalTree t) (A.reachable_evalTree t)) := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    have hargs : GroundSteps A.groundTRSOfDFTA (.app f args)
        (.app f fun i ↦ A.stateRep (A.evalTree (args i)) (A.reachable_evalTree (args i))) :=
      GroundSteps.congr ih
    let u : Fin (S.arity f) → Q := fun i ↦ A.evalTree (args i)
    have hu : ∀ i, A.Reachable (u i) := fun i ↦ A.reachable_evalTree (args i)
    have hmem : (⟨Term.ofTree (.app f fun i ↦ A.stateRep (u i) (hu i)),
        Term.ofTree (A.stateRep (A.delta f u) (A.reachable_delta f u hu))⟩ : RewriteRule S ℕ) ∈
        A.groundTRSOfDFTA := ⟨f, u, hu, rfl⟩
    have hstep : GroundStep A.groundTRSOfDFTA
        (.app f fun i ↦ A.stateRep (u i) (hu i))
        (A.stateRep (A.delta f u) (A.reachable_delta f u hu)) := by
      have h0 := GroundStep.rule hmem (fun _ : ℕ ↦ .app f args)
      simpa only [Term.subst_ofTree_tree] using h0
    have heval : A.evalTree (.app f args) = A.delta f u := rfl
    have hrep : A.stateRep (A.delta f u) (A.reachable_delta f u hu) =
        A.stateRep (A.evalTree (.app f args)) (A.reachable_evalTree (.app f args)) := rfl
    exact hargs.tail (hrep ▸ hstep)

/-- **Fact (`main.tex:1037-1039`)**: The finite ground TRS `groundTRSOfDFTA A` is consistent with
`A.lang` and completely characterizes `A.lang` — any tree language `L'` consistent with
`groundTRSOfDFTA A` that agrees with `A.lang` on the canonical state representatives equals
`A.lang`. -/
theorem DFTA.groundTRSOfDFTA_completely_characterizes (A : DFTA S Q) {L' : Set (Tree S)}
    (hcons : Consistent A.groundTRSOfDFTA L')
    (hreps : ∀ (q : Q) (hq : A.Reachable q), A.stateRep q hq ∈ L' ↔ q ∈ A.accept) :
    L' = A.lang := by
  ext t
  have hred := A.groundTRSOfDFTA_reduces t
  rw [consistent_iff] at hcons
  rw [hcons t _ hred, hreps (A.evalTree t) (A.reachable_evalTree t), DFTA.mem_lang_iff]

end GroundTRS

/-! ### Part 2: Rule Synthesis definitions (`main.tex:1050-1055`) -/

section SynthesisDefs

variable {S : Signature.{u}} {Q : Type v}

/-- A rewrite rule `l → r` is a consistent non-ground rule for `A` (`main.tex:1050-1055`). -/
def DFTA.IsConsistentNonGroundRule (A : DFTA S Q) (r : RewriteRule S ℕ) : Prop :=
  ¬ r.lhs.IsGround ∧ Consistent {r} A.lang

/-- A rewrite rule `l → r` is a consistent non-ground-to-ground rule for `A`
(`main.tex:1079-1081`). -/
def DFTA.IsConsistentNonGroundGroundRule (A : DFTA S Q) (r : RewriteRule S ℕ) : Prop :=
  ¬ r.lhs.IsGround ∧ r.rhs.IsGround ∧ Consistent {r} A.lang

/-- Encoded version of `IsConsistentNonGroundGroundRule` for an `EncDFTA` (`main.tex:1079-1081`).
-/
def EncDFTA.IsConsistentNonGroundGroundRule (A : EncDFTA) (hA : A.WellFormed)
    (rule : EncRule) : Prop :=
  ∃ (hl : rule.lhs.WellFormed A) (hr : rule.rhs.WellFormed A),
    ¬ rule.lhs.IsGround ∧ rule.rhs.IsGround ∧
    Consistent {⟨rule.lhs.toTerm A hl, rule.rhs.toTerm A hr⟩} (A.toDFTA hA.accept_pos).lang

theorem EncDFTA.isConsistentNonGroundGroundRule_iff (A : EncDFTA) (hA : A.WellFormed)
    (rule : EncRule) :
    A.IsConsistentNonGroundGroundRule hA rule ↔
      ∃ (hl : rule.lhs.WellFormed A) (hr : rule.rhs.WellFormed A),
        ¬ rule.lhs.IsGround ∧ rule.rhs.IsGround ∧
        Consistent {⟨rule.lhs.toTerm A hl, rule.rhs.toTerm A hr⟩} (A.toDFTA hA.accept_pos).lang :=
  Iff.rfl

/-- Existence of a consistent non-ground-to-ground rule for an `EncDFTA`. -/
def EncDFTA.HasConsistentNonGroundGroundRule (A : EncDFTA) (hA : A.WellFormed) : Prop :=
  ∃ rule : EncRule, A.IsConsistentNonGroundGroundRule hA rule

theorem EncDFTA.hasConsistentNonGroundGroundRule_iff (A : EncDFTA) (hA : A.WellFormed) :
    A.HasConsistentNonGroundGroundRule hA ↔
      ∃ rule : EncRule, A.IsConsistentNonGroundGroundRule hA rule :=
  Iff.rfl

/-- Minimum total size `|l| + |r|` of a consistent non-ground-to-ground rule for `A`
(`main.tex:1054, 1079-1081`). Returns `0` when no such rule exists. -/
noncomputable def EncDFTA.minNonGroundGroundRuleSize (A : EncDFTA) (hA : A.WellFormed) : ℕ :=
  sInf { n : ℕ | ∃ rule : EncRule,
    A.IsConsistentNonGroundGroundRule hA rule ∧ rule.lhs.size + rule.rhs.size = n }

theorem EncDFTA.minNonGroundGroundRuleSize_le {A : EncDFTA} (hA : A.WellFormed)
    {rule : EncRule} (hrule : A.IsConsistentNonGroundGroundRule hA rule) :
    A.minNonGroundGroundRuleSize hA ≤ rule.lhs.size + rule.rhs.size :=
  Nat.sInf_le ⟨rule, hrule, rfl⟩

theorem EncDFTA.exists_minNonGroundGroundRule {A : EncDFTA} (hA : A.WellFormed)
    (hex : A.HasConsistentNonGroundGroundRule hA) :
    ∃ rule : EncRule, A.IsConsistentNonGroundGroundRule hA rule ∧
      rule.lhs.size + rule.rhs.size = A.minNonGroundGroundRuleSize hA := by
  rcases hex with ⟨rule₀, hrule₀⟩
  have hne : ({ n : ℕ | ∃ rule : EncRule,
      A.IsConsistentNonGroundGroundRule hA rule ∧ rule.lhs.size + rule.rhs.size = n }).Nonempty :=
    ⟨rule₀.lhs.size + rule₀.rhs.size, rule₀, hrule₀, rfl⟩
  exact Nat.sInf_mem hne

theorem EncDFTA.le_minNonGroundGroundRuleSize {A : EncDFTA} (hA : A.WellFormed)
    (hex : A.HasConsistentNonGroundGroundRule hA) {k : ℕ}
    (hle : ∀ rule : EncRule, A.IsConsistentNonGroundGroundRule hA rule →
      k ≤ rule.lhs.size + rule.rhs.size) :
    k ≤ A.minNonGroundGroundRuleSize hA := by
  rcases A.exists_minNonGroundGroundRule hA hex with ⟨rule, hrule, hsize⟩
  exact hsize ▸ hle rule hrule

end SynthesisDefs

/-! ### Part 3: Černý pair-mergeability and `P`-time context-rule existence (`main.tex:1102`) -/

section CernyContexts

variable {S : Signature.{u}} {Q : Type v}

/-- Two states `q₁, q₂` are mergeable in `A` if some context maps them into `StateEquiv` states. -/
def DFTA.Mergeable (A : DFTA S Q) (q₁ q₂ : Q) : Prop :=
  ∃ c : Context S, A.StateEquiv (A.evalContext c q₁) (A.evalContext c q₂)

theorem DFTA.mergeable_iff (A : DFTA S Q) (q₁ q₂ : Q) :
    A.Mergeable q₁ q₂ ↔ ∃ c : Context S, A.StateEquiv (A.evalContext c q₁) (A.evalContext c q₂) :=
  Iff.rfl

/-- `A` admits a synchronizing context mapping all reachable states into one `StateEquiv` class. -/
def DFTA.HasSyncContext (A : DFTA S Q) : Prop :=
  ∃ c : Context S, ∀ q₁ q₂, A.Reachable q₁ → A.Reachable q₂ →
    A.StateEquiv (A.evalContext c q₁) (A.evalContext c q₂)

theorem DFTA.hasSyncContext_iff (A : DFTA S Q) :
    A.HasSyncContext ↔ ∃ c : Context S, ∀ q₁ q₂, A.Reachable q₁ → A.Reachable q₂ →
      A.StateEquiv (A.evalContext c q₁) (A.evalContext c q₂) :=
  Iff.rfl

private theorem DFTA.stateEquiv_evalContext (A : DFTA S Q) (c : Context S) {q₁ q₂ : Q}
    (h : A.StateEquiv q₁ q₂) : A.StateEquiv (A.evalContext c q₁) (A.evalContext c q₂) := by
  rw [DFTA.stateEquiv_iff] at h ⊢
  intro c'
  rw [← DFTA.evalContext_comp, ← DFTA.evalContext_comp]
  exact h (c'.comp c)

private theorem DFTA.reachable_evalContext (A : DFTA S Q) (c : Context S) {q : Q}
    (hq : A.Reachable q) : A.Reachable (A.evalContext c q) := by
  rcases (A.reachable_iff q).1 hq with ⟨t, rfl⟩
  rw [DFTA.reachable_iff]
  exact ⟨c.plug t, A.evalTree_plug c t⟩

/-- **Černý's pair-mergeability theorem for DFTAs** (`main.tex:1102-1127`): a finite DFTA admits
a synchronizing context iff every pair of reachable states is mergeable. -/
theorem DFTA.hasSyncContext_iff_allPairsMergeable [Finite Q] (A : DFTA S Q) :
    A.HasSyncContext ↔ ∀ q₁ q₂, A.Reachable q₁ → A.Reachable q₂ → A.Mergeable q₁ q₂ := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  constructor
  · rintro ⟨c, hc⟩ q₁ q₂ h1 h2
    exact ⟨c, hc q₁ q₂ h1 h2⟩
  · intro hall
    have hfin : ∀ (T : Finset Q), (∀ q ∈ T, A.Reachable q) →
        ∃ c : Context S, ∀ q₁ ∈ T, ∀ q₂ ∈ T,
          A.StateEquiv (A.evalContext c q₁) (A.evalContext c q₂) := by
      intro T
      induction T using Finset.induction with
      | empty => intro _; exact ⟨.hole, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      | @insert a T' ha ih =>
        intro hreach
        obtain ⟨c', hc'⟩ := ih fun q hq ↦ hreach q (Finset.mem_insert_of_mem hq)
        by_cases hne : T'.Nonempty
        · obtain ⟨b, hb⟩ := hne
          have ha_r : A.Reachable (A.evalContext c' a) :=
            A.reachable_evalContext c' (hreach a (Finset.mem_insert_self a T'))
          have hb_r : A.Reachable (A.evalContext c' b) :=
            A.reachable_evalContext c' (hreach b (Finset.mem_insert_of_mem hb))
          obtain ⟨c₁₂, hc₁₂⟩ := hall _ _ ha_r hb_r
          refine ⟨c₁₂.comp c', fun q₁ h1 q₂ h2 ↦ ?_⟩
          have hmerge_all : ∀ x ∈ insert a T',
              A.StateEquiv (A.evalContext (c₁₂.comp c') x)
                (A.evalContext (c₁₂.comp c') b) := by
            intro x hx
            rw [DFTA.evalContext_comp, DFTA.evalContext_comp]
            rcases Finset.mem_insert.1 hx with rfl | hx'
            · exact hc₁₂
            · exact A.stateEquiv_evalContext c₁₂ (hc' x hx' b hb)
          rw [DFTA.stateEquiv_iff]
          intro c0
          exact ((DFTA.stateEquiv_iff _ _ _).1 (hmerge_all q₁ h1) c0).trans
            ((DFTA.stateEquiv_iff _ _ _).1 (hmerge_all q₂ h2) c0).symm
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          subst hne
          refine ⟨.hole, fun q₁ h1 q₂ h2 ↦ ?_⟩
          rw [Finset.mem_singleton.1 h1, Finset.mem_singleton.1 h2, DFTA.stateEquiv_iff]
          intro _; exact Iff.rfl
    obtain ⟨c, hc⟩ := hfin (Finset.univ.filter fun q ↦ A.Reachable q)
      (fun q hq ↦ (Finset.mem_filter.1 hq).2)
    refine ⟨c, fun q₁ q₂ h1 h2 ↦ hc q₁ ?_ q₂ ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩

/-- Lift a `Context S` to a `Term S ℕ` whose unique variable is `x`. -/
@[expose] def Context.toNatTerm (c : Context S) (x : ℕ) : Term S ℕ :=
  c.toTerm.subst fun _ ↦ .var x

theorem Context.varList_toNatTerm (c : Context S) (x : ℕ) : (c.toNatTerm x).varList = [x] := by
  induction c with
  | hole => rfl
  | node f idx sibs inner ih =>
    simp only [toNatTerm, toTerm, Term.subst_app, Term.varList_app]
    have hsplit : ∀ j : Fin (S.arity f),
        ((if h : j = idx then inner.toTerm else Term.ofTree (sibs j h)).subst
          (fun _ ↦ Term.var x)).varList = if j = idx then [x] else [] := by
      intro j; split_ifs with h
      · exact ih
      · rw [Term.subst_ofTree, Term.varList_ofTree]
    simp_rw [hsplit]
    have hmem : idx ∈ List.finRange (S.arity f) := List.mem_finRange idx
    have hnodup : (List.finRange (S.arity f)).Nodup := List.nodup_finRange (S.arity f)
    clear hsplit ih sibs inner
    generalize List.finRange (S.arity f) = l at hmem hnodup ⊢
    induction l with
    | nil => simp at hmem
    | cons a l ihl =>
      rw [List.nodup_cons] at hnodup
      rw [List.flatMap_cons]
      rcases List.mem_cons.1 hmem with rfl | hm
      · have hzero : l.flatMap (fun j ↦ if j = idx then [x] else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro j hj
          have hne : j ≠ idx := fun heq ↦ hnodup.1 (heq ▸ hj)
          simp [hne]
        simp [hzero]
      · have hne : a ≠ idx := fun heq ↦ hnodup.1 (heq ▸ hm)
        simp [hne, ihl hm hnodup.2]

theorem DFTA.evalTerm_toNatTerm (A : DFTA S Q) (c : Context S) (x : ℕ) (ρ : ℕ → Q) :
    A.evalTerm (c.toNatTerm x) ρ = A.evalContext c (ρ x) := by
  rw [Context.toNatTerm, DFTA.evalTerm_subst, DFTA.evalContext_eq_evalTerm_toTerm]
  rfl

/-- Any term over `ℕ` with `t.varList.length = 1` is `c.toNatTerm x` for a context `c` and
variable `x`. -/
theorem Term.exists_context_of_varList_length_one {t : Term S ℕ} (h : t.varList.length = 1) :
    ∃ (c : Context S) (x : ℕ), c.toNatTerm x = t := by
  have hunit : (t.subst (fun _ ↦ Term.var ())).varList.length = 1 := by
    have hv : ∀ u : Term S ℕ,
        (u.subst (fun _ ↦ Term.var ())).varList.length = u.varList.length := by
      intro u
      induction u with
      | var _ => rfl
      | app f args ih =>
        simp only [Term.subst_app, Term.varList_app, List.length_flatMap]
        congr 1; exact List.map_congr_left fun i _ ↦ ih i
    rw [hv t, h]
  let c : Context S := Context.ofSingleVarTerm (t.subst fun _ ↦ .var ()) hunit
  have hhead : ∃ x : ℕ, t.varList = [x] := by
    rcases hx : t.varList with _ | ⟨x, _ | _⟩
    · simp [hx] at h
    · exact ⟨x, rfl⟩
    · simp [hx] at h
  rcases hhead with ⟨x, hx⟩
  refine ⟨c, x, ?_⟩
  have hct : c.toTerm = t.subst fun _ ↦ .var () := Context.toTerm_ofSingleVarTerm _ hunit
  rw [Context.toNatTerm, hct, Term.subst_comp]
  have hcongr : t.subst (fun _ ↦ Term.var x) = t.subst Term.var := by
    apply Term.subst_congr
    intro y hy
    rw [hx, List.mem_singleton] at hy
    rw [hy]
  simpa only [Term.subst_var, Term.subst_id] using hcongr

/-- **Semantic characterization of consistent context-to-ground rules**: over any signature with a
constant, `A` admits a consistent context-to-ground rule iff `A.HasSyncContext`. -/
theorem DFTA.exists_consistent_context_ground_rule_iff_hasSyncContext (A : DFTA S Q)
    (hconst : S.HasConstant) :
    (∃ (c : Context S) (r : Tree S), Consistent {⟨c.toNatTerm 0, Term.ofTree r⟩} A.lang) ↔
      A.HasSyncContext := by
  constructor
  · rintro ⟨c, r, hcons⟩
    have hse := (consistent_iff_evalTerm_stateEquiv A _).1 hcons ⟨c.toNatTerm 0, Term.ofTree r⟩
      (Set.mem_singleton _)
    refine ⟨c, fun q₁ q₂ h1 h2 ↦ ?_⟩
    have h1' := hse (fun _ ↦ q₁) (fun _ ↦ h1)
    have h2' := hse (fun _ ↦ q₂) (fun _ ↦ h2)
    rw [A.evalTerm_toNatTerm, A.evalTerm_ofTree] at h1' h2'
    rw [DFTA.stateEquiv_iff]
    intro c0
    exact ((DFTA.stateEquiv_iff _ _ _).1 h1' c0).trans ((DFTA.stateEquiv_iff _ _ _).1 h2' c0).symm
  · rintro ⟨c, hc⟩
    obtain ⟨t₀⟩ := Term.nonempty_tree_of_hasConstant hconst
    refine ⟨c, c.plug t₀, ?_⟩
    rw [consistent_iff_evalTerm_stateEquiv]
    intro rwRule hmem ρ hρ
    rw [Set.mem_singleton_iff] at hmem; subst hmem
    rw [A.evalTerm_toNatTerm, A.evalTerm_ofTree, A.evalTree_plug]
    exact hc (ρ 0) (A.evalTree t₀) (hρ 0) (A.reachable_evalTree t₀)

/-! #### Least fixed-point characterization of `DFTA.Mergeable` -/

/-- One backward-mergeability step: pairs already in `R`, or mapped into `R` by a height-1
reachable context. -/
def DFTA.mergeableStep (A : DFTA S Q) (R : Q → Q → Prop) (q₁ q₂ : Q) : Prop :=
  R q₁ q₂ ∨
  ∃ (f : S.Symbol) (idx : Fin (S.arity f))
    (sibs : (j : Fin (S.arity f)) → j ≠ idx → Q),
    (∀ j hj, A.Reachable (sibs j hj)) ∧
    R (A.delta f fun j ↦ if h : j = idx then q₁ else sibs j h)
      (A.delta f fun j ↦ if h : j = idx then q₂ else sibs j h)

theorem DFTA.mergeableStep_iff (A : DFTA S Q) (R : Q → Q → Prop) (q₁ q₂ : Q) :
    A.mergeableStep R q₁ q₂ ↔
      R q₁ q₂ ∨
      ∃ (f : S.Symbol) (idx : Fin (S.arity f))
        (sibs : (j : Fin (S.arity f)) → j ≠ idx → Q),
        (∀ j hj, A.Reachable (sibs j hj)) ∧
        R (A.delta f fun j ↦ if h : j = idx then q₁ else sibs j h)
          (A.delta f fun j ↦ if h : j = idx then q₂ else sibs j h) :=
  Iff.rfl

/-- `k`-fold iteration of `mergeableStep` starting from `StateEquiv`. -/
def DFTA.mergeableIter (A : DFTA S Q) : ℕ → Q → Q → Prop
  | 0 => A.StateEquiv
  | k + 1 => A.mergeableStep (A.mergeableIter k)

theorem DFTA.mergeableIter_zero (A : DFTA S Q) (q₁ q₂ : Q) :
    A.mergeableIter 0 q₁ q₂ ↔ A.StateEquiv q₁ q₂ := Iff.rfl

theorem DFTA.mergeableIter_succ (A : DFTA S Q) (k : ℕ) (q₁ q₂ : Q) :
    A.mergeableIter (k + 1) q₁ q₂ ↔ A.mergeableStep (A.mergeableIter k) q₁ q₂ := Iff.rfl

private theorem DFTA.mergeableIter_monotone (A : DFTA S Q) {k : ℕ} {q₁ q₂ : Q}
    (h : A.mergeableIter k q₁ q₂) : A.mergeableIter (k + 1) q₁ q₂ :=
  Or.inl h

private theorem DFTA.mergeableIter_imp_mergeable (A : DFTA S Q) (k : ℕ) {q₁ q₂ : Q}
    (h : A.mergeableIter k q₁ q₂) : A.Mergeable q₁ q₂ := by
  induction k generalizing q₁ q₂ with
  | zero => exact ⟨.hole, h⟩
  | succ k ih =>
    rcases h with hprev | ⟨f, idx, sibs, hsibs, hstep⟩
    · exact ih hprev
    · classical
      obtain ⟨c, hc⟩ := ih hstep
      let ts : (j : Fin (S.arity f)) → j ≠ idx → Tree S :=
        fun j hj ↦ Classical.choose ((A.reachable_iff _).1 (hsibs j hj))
      have hts : ∀ j hj, A.evalTree (ts j hj) = sibs j hj :=
        fun j hj ↦ Classical.choose_spec ((A.reachable_iff _).1 (hsibs j hj))
      refine ⟨c.comp (.node f idx ts .hole), ?_⟩
      simp only [DFTA.evalContext_comp, DFTA.evalContext_node, DFTA.evalContext_hole]
      have h1 : (fun j ↦ if h : j = idx then q₁ else A.evalTree (ts j h)) =
          fun j ↦ if h : j = idx then q₁ else sibs j h := by
        funext j; split_ifs with hj
        · rfl
        · exact hts j hj
      have h2 : (fun j ↦ if h : j = idx then q₂ else A.evalTree (ts j h)) =
          fun j ↦ if h : j = idx then q₂ else sibs j h := by
        funext j; split_ifs with hj
        · rfl
        · exact hts j hj
      rw [h1, h2]
      exact hc

private theorem DFTA.mergeable_imp_exists_iter (A : DFTA S Q) {q₁ q₂ : Q}
    (h : A.Mergeable q₁ q₂) : ∃ k : ℕ, A.mergeableIter k q₁ q₂ := by
  rcases h with ⟨c, hc⟩
  induction c generalizing q₁ q₂ with
  | hole => exact ⟨0, hc⟩
  | node f idx sibs inner ih =>
    have hcomp : A.evalContext (.node f idx sibs inner) q₁ =
        A.evalContext (.node f idx sibs .hole) (A.evalContext inner q₁) := rfl
    have h1 : A.Mergeable (A.evalContext inner q₁) (A.evalContext inner q₂) :=
      ⟨.node f idx sibs .hole, hc⟩
    -- Induct bottom-up by decomposing outer step from inner context:
    clear hcomp h1 ih
    suffices hgen : ∀ (c : Context S) (q₁ q₂ : Q),
        A.StateEquiv (A.evalContext c q₁) (A.evalContext c q₂) →
        ∃ k : ℕ, A.mergeableIter k q₁ q₂ from
      hgen (.node f idx sibs inner) q₁ q₂ hc
    intro c
    -- Reverse induction on `c`: peel one outer layer at a time via `c = c_outer.comp c_inner`.
    have hstep_rev : ∀ (c : Context S) (p₁ p₂ : Q) (k : ℕ),
        A.mergeableIter k (A.evalContext c p₁) (A.evalContext c p₂) →
        ∃ m : ℕ, A.mergeableIter m p₁ p₂ := by
      intro c
      induction c with
      | hole => intro p₁ p₂ k hk; exact ⟨k, hk⟩
      | node f' idx' sibs' inner' ih' =>
        intro p₁ p₂ k hk
        refine ih' p₁ p₂ (k + 1) (Or.inr ⟨f', idx', fun j hj ↦ A.evalTree (sibs' j hj),
          fun j hj ↦ A.reachable_evalTree _, hk⟩)
    intro q₁ q₂ hse
    exact hstep_rev c q₁ q₂ 0 hse

/-- **Least fixed-point characterization of `Mergeable`**: after `|Q|^2 + 1` iterations,
`mergeableIter` coincides with `Mergeable`. -/
theorem DFTA.mergeableIter_card_sq_iff [Fintype Q] (A : DFTA S Q) (q₁ q₂ : Q) :
    A.mergeableIter (Fintype.card Q ^ 2 + 1) q₁ q₂ ↔ A.Mergeable q₁ q₂ := by
  classical
  refine ⟨A.mergeableIter_imp_mergeable _, fun hmerge ↦ ?_⟩
  let Sset (k : ℕ) : Finset (Q × Q) := Finset.univ.filter fun p ↦ A.mergeableIter k p.1 p.2
  have hmono : ∀ k, Sset k ⊆ Sset (k + 1) := fun k p hp ↦ by
    simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact A.mergeableIter_monotone hp
  have hstab : ∃ k ≤ Fintype.card Q ^ 2, Sset (k + 1) = Sset k := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k ≤ Fintype.card Q ^ 2, (Sset k).card < (Sset (k + 1)).card := by
      intro k hk
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hmono k, (hno k hk).symm⟩)
    have hasc : ∀ k ≤ Fintype.card Q ^ 2 + 1, k ≤ (Sset k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hlt k (Nat.le_of_succ_le_succ hk)
        omega
    have hcard_le : (Sset (Fintype.card Q ^ 2 + 1)).card ≤ Fintype.card Q ^ 2 := by
      calc (Sset (Fintype.card Q ^ 2 + 1)).card
          ≤ (Finset.univ : Finset (Q × Q)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Fintype.card Q ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
    have hfinal := hasc (Fintype.card Q ^ 2 + 1) le_rfl
    omega
  rcases hstab with ⟨k, hk, heq⟩
  have hstep_closed : ∀ a b, A.mergeableStep (A.mergeableIter k) a b → A.mergeableIter k a b := by
    intro a b hab
    have hmem : (a, b) ∈ Sset (k + 1) := by simp [Sset, DFTA.mergeableIter_succ, hab]
    rw [heq] at hmem
    simpa [Sset] using hmem
  have hall_le : ∀ m a b, A.mergeableIter m a b → A.mergeableIter k a b := by
    intro m
    induction m with
    | zero =>
      intro a b h0
      have hge : ∀ n, A.mergeableIter 0 a b → A.mergeableIter n a b := by
        intro n
        induction n with
        | zero => exact id
        | succ n ihn => intro h; exact A.mergeableIter_monotone (ihn h)
      exact hge k h0
    | succ m ih =>
      intro a b hm
      rcases hm with hprev | ⟨f, idx, sibs, hsibs, hstep⟩
      · exact ih a b hprev
      · exact hstep_closed a b (Or.inr ⟨f, idx, sibs, hsibs, ih _ _ hstep⟩)
  obtain ⟨m, hm⟩ := A.mergeable_imp_exists_iter hmerge
  have hk_mem : A.mergeableIter k q₁ q₂ := hall_le m q₁ q₂ hm
  have hlift : ∀ d, A.mergeableIter k q₁ q₂ → A.mergeableIter (k + d) q₁ q₂ := by
    intro d
    induction d with
    | zero => exact id
    | succ d ihd => intro h; exact A.mergeableIter_monotone (ihd h)
  have heqk : k + (Fintype.card Q ^ 2 + 1 - k) = Fintype.card Q ^ 2 + 1 := by omega
  rw [← heqk]
  exact hlift _ hk_mem

end CernyContexts

/-! ### Polynomial-time algorithm for consistent context-to-ground rule existence -/

/-- Decision problem (`main.tex:1102-1106`): well-formed DFTAs admitting a consistent rewrite rule
`l → r` where `l` is a context (`IsContext`) and `r` is ground (`IsGround`). -/
def ExistsConsistentContextGroundRule : Set EncDFTA :=
  { A | ∃ (hA : A.WellFormed) (rule : EncRule)
      (hl : rule.lhs.WellFormed A) (hr : rule.rhs.WellFormed A),
      rule.lhs.IsContext ∧ rule.rhs.IsGround ∧
      Consistent {⟨rule.lhs.toTerm A hl, rule.rhs.toTerm A hr⟩} (A.toDFTA hA.accept_pos).lang }

theorem mem_existsConsistentContextGroundRule_iff (A : EncDFTA) :
    A ∈ ExistsConsistentContextGroundRule ↔
      ∃ (hA : A.WellFormed) (rule : EncRule)
        (hl : rule.lhs.WellFormed A) (hr : rule.rhs.WellFormed A),
        rule.lhs.IsContext ∧ rule.rhs.IsGround ∧
        Consistent {⟨rule.lhs.toTerm A hl, rule.rhs.toTerm A hr⟩} (A.toDFTA hA.accept_pos).lang :=
  Iff.rfl

theorem mem_existsConsistentContextGroundRule_iff_hasSyncContext (A : EncDFTA) :
    A ∈ ExistsConsistentContextGroundRule ↔
      ∃ hA : A.WellFormed, (A.toDFTA hA.accept_pos).HasSyncContext := by
  rw [mem_existsConsistentContextGroundRule_iff]
  constructor
  · rintro ⟨hA, rule, hl, hr, hctx, hgnd, hcons⟩
    refine ⟨hA, ?_⟩
    have hlen : (rule.lhs.toTerm A hl).varList.length = 1 := by
      rw [EncTerm.varList_toTerm]; exact (EncTerm.isContext_iff _).1 hctx
    obtain ⟨c, x, hcx⟩ := Term.exists_context_of_varList_length_one hlen
    have hgnd' : (rule.rhs.toTerm A hr).IsGround := (EncTerm.isGround_toTerm_iff A _ hr).2 hgnd
    obtain ⟨t, ht⟩ := (Term.isGround_iff_exists_tree _).1 hgnd'
    have hse := (consistent_iff_evalTerm_stateEquiv (A.toDFTA hA.accept_pos) _).1 hcons
      ⟨rule.lhs.toTerm A hl, rule.rhs.toTerm A hr⟩ (Set.mem_singleton _)
    refine ⟨c, fun q₁ q₂ h1 h2 ↦ ?_⟩
    have h1' := hse (fun _ ↦ q₁) (fun _ ↦ h1)
    have h2' := hse (fun _ ↦ q₂) (fun _ ↦ h2)
    rw [← hcx, ← ht, DFTA.evalTerm_toNatTerm, DFTA.evalTerm_ofTree] at h1' h2'
    rw [DFTA.stateEquiv_iff]
    intro c0
    exact ((DFTA.stateEquiv_iff _ _ _).1 h1' c0).trans ((DFTA.stateEquiv_iff _ _ _).1 h2' c0).symm
  · rintro ⟨hA, hsync⟩
    have hconst : A.toSignature.HasConstant := by
      rw [Signature.hasConstant_iff]
      rcases List.mem_iff_getElem.1 hA.hasZero with ⟨f, hf, h0⟩
      exact ⟨⟨f, hf⟩, h0⟩
    obtain ⟨c, r, hcons⟩ :=
      ((A.toDFTA hA.accept_pos).exists_consistent_context_ground_rule_iff_hasSyncContext hconst).2
        hsync
    let lhsE := EncTerm.ofTerm A (c.toNatTerm 0)
    let rhsE := EncTerm.ofTerm A (Term.ofTree r)
    have hl := EncTerm.ofTerm_wellFormed A (c.toNatTerm 0)
    have hr := EncTerm.ofTerm_wellFormed A (Term.ofTree r)
    refine ⟨hA, ⟨lhsE, rhsE⟩, hl, hr, ?_, ?_, ?_⟩
    · rw [EncTerm.isContext_iff]
      rw [← EncTerm.varList_toTerm A lhsE hl, EncTerm.toTerm_ofTerm, Context.varList_toNatTerm]
      rfl
    · rw [← EncTerm.isGround_toTerm_iff A rhsE hr, EncTerm.toTerm_ofTerm]
      exact Term.isGround_ofTree r
    · simpa only [lhsE, rhsE, EncTerm.toTerm_ofTerm] using hcons

namespace EncDFTA

/-- One Boolean least-fixed-point step for pair-mergeability in `A`. -/
@[expose] def mergeStepBool (A : EncDFTA) (reach : List Bool) (mat : List (List Bool)) :
    List (List Bool) :=
  let n := A.accept.length
  (List.range n).map fun q₁ ↦
    (List.range n).map fun q₂ ↦
      (mat.getD q₁ []).getD q₂ false ||
      A.transitions.any fun e ↦
        (List.range e.2.1.length).any fun idx ↦
          decide (e.2.1.getD idx 0 = q₁) &&
          ((List.range e.2.1.length).all fun j ↦
            decide (j = idx) || reach.getD (e.2.1.getD j 0) false) &&
          (mat.getD e.2.2 []).getD (A.lookupDelta e.1 (listSet e.2.1 idx q₂)) false

/-- Compute the `|Q| × |Q|` Boolean pair-mergeability matrix in polynomial time. -/
@[expose] def computeMergeable (A : EncDFTA) : List (List Bool) :=
  let n := A.accept.length
  let reach := A.computeReach
  let init := A.computeEquiv
  (A.mergeStepBool reach)^[n * n + 1] init

/-- Polynomial-time decider for `ExistsConsistentContextGroundRule` (`main.tex:1102-1106`). -/
@[expose] def hasConsistentContextGroundRuleDec (A : EncDFTA) : Bool :=
  let n := A.accept.length
  let reach := A.computeReach
  let merge := A.computeMergeable
  A.wellFormedBool &&
  (List.range n).all fun q₁ ↦
    (List.range n).all fun q₂ ↦
      !(reach.getD q₁ false && reach.getD q₂ false) ||
      (merge.getD q₁ []).getD q₂ false

private theorem mergeStepBool_dims (A : EncDFTA) (reach : List Bool) (mat : List (List Bool)) :
    (A.mergeStepBool reach mat).length = A.accept.length ∧
    ∀ r ∈ A.mergeStepBool reach mat, r.length = A.accept.length := by
  refine ⟨by simp [mergeStepBool], fun r hr ↦ ?_⟩
  simp only [mergeStepBool, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩
  simp

private theorem mergeStepBool_iter_dims (A : EncDFTA) (reach : List Bool) (k : ℕ) :
    ((A.mergeStepBool reach)^[k] A.computeEquiv).length = A.accept.length ∧
    ∀ r ∈ (A.mergeStepBool reach)^[k] A.computeEquiv, r.length = A.accept.length := by
  induction k with
  | zero => exact A.computeEquiv_dims
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact mergeStepBool_dims A reach _

private theorem mergeStepBool_getD_eq_true_iff (A : EncDFTA) (reach : List Bool)
    (mat : List (List Bool)) {q₁ q₂ : ℕ}
    (hq₁ : q₁ < A.accept.length) (hq₂ : q₂ < A.accept.length) :
    ((A.mergeStepBool reach mat).getD q₁ []).getD q₂ false = true ↔
      (mat.getD q₁ []).getD q₂ false = true ∨
      ∃ e ∈ A.transitions, ∃ idx < e.2.1.length,
        e.2.1.getD idx 0 = q₁ ∧
        (∀ j < e.2.1.length, j ≠ idx → reach.getD (e.2.1.getD j 0) false = true) ∧
        (mat.getD e.2.2 []).getD (A.lookupDelta e.1 (listSet e.2.1 idx q₂)) false = true := by
  have hlen1 : q₁ < (A.mergeStepBool reach mat).length := by simp [mergeStepBool, hq₁]
  rw [List.getD_eq_getElem _ _ hlen1]
  have hlen2 : q₂ < ((A.mergeStepBool reach mat)[q₁]'hlen1).length := by simp [mergeStepBool, hq₂]
  rw [List.getD_eq_getElem _ _ hlen2]
  simp only [mergeStepBool, List.getElem_map, List.getElem_range, Bool.or_eq_true, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine or_congr_right ?_
  constructor
  · rintro ⟨e, he, idx, hidx, ⟨hq1, hall⟩, hmat⟩
    refine ⟨e, he, idx, hidx, hq1, fun j hj hne ↦ ?_, hmat⟩
    rcases hall j hj with rfl | hr
    · exact absurd rfl hne
    · exact hr
  · rintro ⟨e, he, idx, hidx, hq1, hall, hmat⟩
    refine ⟨e, he, idx, hidx, ⟨hq1, fun j hj ↦ ?_⟩, hmat⟩
    by_cases hje : j = idx
    · exact Or.inl hje
    · exact Or.inr (hall j hj hje)

private theorem mergeStepBool_iter_iff {A : EncDFTA} (hA : A.WellFormed) (k : ℕ) :
    ∀ q₁ q₂ (hq₁ : q₁ < A.accept.length) (hq₂ : q₂ < A.accept.length),
      (((A.mergeStepBool A.computeReach)^[k] A.computeEquiv).getD q₁ []).getD q₂ false = true ↔
        (A.toDFTA hA.accept_pos).mergeableIter k ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ := by
  induction k with
  | zero =>
    intro q₁ q₂ hq₁ hq₂
    simpa [Function.iterate_zero_apply, DFTA.mergeableIter_zero] using
      computeEquiv_eq_true_iff hA hq₁ hq₂
  | succ k ih =>
    intro q₁ q₂ hq₁ hq₂
    rw [Function.iterate_succ_apply', mergeStepBool_getD_eq_true_iff A _ _ hq₁ hq₂,
      DFTA.mergeableIter_succ, DFTA.mergeableStep_iff]
    refine or_congr (ih q₁ q₂ hq₁ hq₂) ⟨?_, ?_⟩
    · rintro ⟨⟨f, u, q'⟩, he, idx, hidx, hq1, hall, hmat⟩
      dsimp only at hidx hq1 hall hmat
      rcases hA.entries _ he with ⟨hf, hlen, hvals, hq'lt⟩
      dsimp only at hf hlen hvals hq'lt
      have hlen' : u.length = A.toSignature.arity ⟨f, hf⟩ := by
        rw [EncDFTA.toSignature_arity_eq_getD]; exact hlen
      let idx' : Fin (A.toSignature.arity ⟨f, hf⟩) := ⟨idx, by omega⟩
      let sibs : (j : Fin (A.toSignature.arity ⟨f, hf⟩)) → j ≠ idx' → Fin A.accept.length :=
        fun j _ ↦ ⟨u[j.val]'(by have := j.isLt; omega), hvals _ (List.getElem_mem _)⟩
      have hsibs_r : ∀ j hj, (A.toDFTA hA.accept_pos).Reachable (sibs j hj) := by
        intro j hj
        have hj_u : j.val < u.length := by have := j.isLt; omega
        have hne : j.val ≠ idx := fun h ↦ hj (Fin.ext h)
        have hreach := hall j.val hj_u hne
        rw [List.getD_eq_getElem _ _ hj_u] at hreach
        exact (computeReach_eq_true_iff hA (hvals _ (List.getElem_mem _))).1 hreach
      have hd1 : ((A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ fun j ↦
          if h : j = idx' then ⟨q₁, hq₁⟩ else sibs j h).val = q' := by
        rw [toDFTA_delta_val hA]
        have hu_eq : (List.ofFn fun j : Fin (A.toSignature.arity ⟨f, hf⟩) ↦
            (if h : j = idx' then (⟨q₁, hq₁⟩ : Fin A.accept.length) else sibs j h).val) = u := by
          apply List.ext_getElem
          · simp [hlen']
          · intro j hj₁ hj₂
            simp only [List.getElem_ofFn]
            split_ifs with hj
            · have hje : j = idx := congrArg Fin.val hj
              subst hje
              rw [List.getD_eq_getElem _ _ hidx] at hq1
              exact hq1.symm
            · rfl
        rw [hu_eq]
        exact lookupDelta_eq_of_mem hA he
      have hd2 : ((A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ fun j ↦
          if h : j = idx' then ⟨q₂, hq₂⟩ else sibs j h).val =
          A.lookupDelta f (listSet u idx q₂) := by
        rw [toDFTA_delta_val hA]
        congr 1; apply List.ext_getElem
        · rw [listSet_length hidx]; simp [hlen']
        · intro j hj₁ hj₂
          simp only [List.getElem_ofFn]
          have hj_u : j < u.length := by rwa [listSet_length hidx] at hj₂
          split_ifs with hj
          · have hje : j = idx := congrArg Fin.val hj
            subst hje
            exact (listSet_getElem_self hidx).symm
          · have hjne : j ≠ idx := fun h ↦ hj (Fin.ext h)
            exact (listSet_getElem_ne hidx hj_u hjne).symm
      have hq2'_lt : A.lookupDelta f (listSet u idx q₂) < A.accept.length := by
        rw [← hd2]; exact ((A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ _).isLt
      have he1 : (A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ (fun j ↦
          if h : j = idx' then ⟨q₁, hq₁⟩ else sibs j h) = ⟨q', hq'lt⟩ := Fin.ext hd1
      have he2 : (A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ (fun j ↦
          if h : j = idx' then ⟨q₂, hq₂⟩ else sibs j h) =
          ⟨A.lookupDelta f (listSet u idx q₂), hq2'_lt⟩ := Fin.ext hd2
      exact ⟨⟨f, hf⟩, idx', sibs, hsibs_r, by
        rw [he1, he2]; exact (ih q' _ hq'lt hq2'_lt).1 hmat⟩
    · rintro ⟨⟨f, hf⟩, idx, sibs, hsibs, hstep⟩
      let u : List ℕ := List.ofFn fun j : Fin (A.toSignature.arity ⟨f, hf⟩) ↦
        (if h : j = idx then (⟨q₁, hq₁⟩ : Fin A.accept.length) else sibs j h).val
      have hlen_u : u.length = A.arities.getD f 0 := by
        simp [u, hf]
      have hvals_u : ∀ s ∈ u, s < A.accept.length := by
        intro s hs
        simp only [u, List.mem_ofFn] at hs
        rcases hs with ⟨j, rfl⟩
        split_ifs <;> [exact hq₁; exact (sibs j _).isLt]
      rcases hA.complete f hf u hlen_u hvals_u with ⟨q', he⟩
      have hq'lt : q' < A.accept.length := (hA.entries _ he).2.2.2
      have hidx_u : idx.val < u.length := by simp [u]
      have hd1 : ((A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ fun j ↦
          if h : j = idx then ⟨q₁, hq₁⟩ else sibs j h).val = q' := by
        rw [toDFTA_delta_val hA]
        exact lookupDelta_eq_of_mem hA he
      have hd2 : ((A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ fun j ↦
          if h : j = idx then ⟨q₂, hq₂⟩ else sibs j h).val =
          A.lookupDelta f (listSet u idx.val q₂) := by
        rw [toDFTA_delta_val hA]
        congr 1; apply List.ext_getElem
        · rw [listSet_length hidx_u]; simp [u]
        · intro j hj₁ hj₂
          simp only [List.getElem_ofFn]
          have hj_u : j < u.length := by rwa [listSet_length hidx_u] at hj₂
          split_ifs with hj
          · have hje : j = idx.val := congrArg Fin.val hj
            subst hje
            exact (listSet_getElem_self hidx_u).symm
          · have hjne : j ≠ idx.val := fun h ↦ hj (Fin.ext h)
            rw [listSet_getElem_ne hidx_u hj_u hjne]
            simp only [u, List.getElem_ofFn]
            split_ifs with h'
            · exact absurd h' hj
            · rfl
      have hq2'_lt : A.lookupDelta f (listSet u idx.val q₂) < A.accept.length := by
        rw [← hd2]; exact ((A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ _).isLt
      have he1 : (A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ (fun j ↦
          if h : j = idx then ⟨q₁, hq₁⟩ else sibs j h) = ⟨q', hq'lt⟩ := Fin.ext hd1
      have he2 : (A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ (fun j ↦
          if h : j = idx then ⟨q₂, hq₂⟩ else sibs j h) =
          ⟨A.lookupDelta f (listSet u idx.val q₂), hq2'_lt⟩ := Fin.ext hd2
      rw [he1, he2] at hstep
      refine ⟨(f, u, q'), he, idx.val, hidx_u, ?_, ?_, (ih q' _ hq'lt hq2'_lt).2 hstep⟩
      · rw [List.getD_eq_getElem _ _ hidx_u]
        simp [u]
      · intro j hj hne
        rw [List.getD_eq_getElem _ _ hj]
        have hj' : j < A.toSignature.arity ⟨f, hf⟩ := by simpa [u] using hj
        have hne' : (⟨j, hj'⟩ : Fin (A.toSignature.arity ⟨f, hf⟩)) ≠ idx :=
          fun h ↦ hne (congrArg Fin.val h)
        have hget : u[j]'hj = (sibs ⟨j, hj'⟩ hne').val := by
          simp only [u, List.getElem_ofFn]
          split_ifs with h'
          · exact absurd h' hne'
          · rfl
        rw [hget]
        exact (computeReach_eq_true_iff hA (sibs ⟨j, hj'⟩ hne').isLt).2 (hsibs ⟨j, hj'⟩ hne')

/-- Exact semantic correctness of `computeMergeable`. -/
theorem computeMergeable_eq_true_iff {A : EncDFTA} (hA : A.WellFormed) {q₁ q₂ : ℕ}
    (hq₁ : q₁ < A.accept.length) (hq₂ : q₂ < A.accept.length) :
    (A.computeMergeable.getD q₁ []).getD q₂ false = true ↔
      (A.toDFTA hA.accept_pos).Mergeable ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ := by
  rw [computeMergeable, mergeStepBool_iter_iff hA (A.accept.length * A.accept.length + 1)
    q₁ q₂ hq₁ hq₂]
  have hsq : A.accept.length * A.accept.length + 1 =
      Fintype.card (Fin A.accept.length) ^ 2 + 1 := by simp [sq]
  rw [hsq]
  exact (A.toDFTA hA.accept_pos).mergeableIter_card_sq_iff ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩

/-- Exact semantic correctness of `hasConsistentContextGroundRuleDec`. -/
theorem hasConsistentContextGroundRuleDec_eq_true_iff (A : EncDFTA) :
    A.hasConsistentContextGroundRuleDec = true ↔ A ∈ ExistsConsistentContextGroundRule := by
  rw [mem_existsConsistentContextGroundRule_iff_hasSyncContext]
  unfold hasConsistentContextGroundRuleDec
  rw [Bool.and_eq_true, wellFormedBool_eq_true_iff]
  constructor
  · rintro ⟨hA, hall⟩
    refine ⟨hA,
      ((A.toDFTA hA.accept_pos).hasSyncContext_iff_allPairsMergeable).2 fun q₁ q₂ h1 h2 ↦ ?_⟩
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff] at hall
    have hcell := hall q₁.val q₁.isLt q₂.val q₂.isLt
    have hr1 := (computeReach_eq_true_iff hA q₁.isLt).2 h1
    have hr2 := (computeReach_eq_true_iff hA q₂.isLt).2 h2
    rcases hcell with (hbad | hbad) | hok
    · rw [hr1] at hbad; cases hbad
    · rw [hr2] at hbad; cases hbad
    · exact (computeMergeable_eq_true_iff hA q₁.isLt q₂.isLt).1 hok
  · rintro ⟨hA, hsync⟩
    refine ⟨hA, ?_⟩
    have hall := ((A.toDFTA hA.accept_pos).hasSyncContext_iff_allPairsMergeable).1 hsync
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff]
    intro q₁ hq₁ q₂ hq₂
    by_cases hr1 : A.computeReach.getD q₁ false = true
    · by_cases hr2 : A.computeReach.getD q₂ false = true
      · refine Or.inr ((computeMergeable_eq_true_iff hA hq₁ hq₂).2 (hall ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ?_ ?_))
        · exact (computeReach_eq_true_iff hA hq₁).1 hr1
        · exact (computeReach_eq_true_iff hA hq₂).1 hr2
      · exact Or.inl (Or.inr (Bool.eq_false_iff.2 hr2))
    · exact Or.inl (Or.inl (Bool.eq_false_iff.2 hr1))

private theorem length_encList_listBool_le_syn (M : List (List Bool)) (n : ℕ)
    (hrows : ∀ r ∈ M, r.length ≤ n) :
    (encList (encList encBool) M).length ≤ M.length * (10 * n + 1) := by
  have hb : ∀ b : Bool, (encBool b).length ≤ 2 := fun b ↦ by cases b <;> decide
  have hrow : ∀ r : List Bool, (encList encBool r).length ≤ 5 * r.length := by
    intro r
    induction r with
    | nil =>
      have h0 : encList encBool [] = [] := rfl
      simp [h0]
    | cons b bs ih =>
      have hbl := hb b
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      omega
  induction M with
  | nil =>
    have h0 : encList (encList encBool) [] = [] := rfl
    simp [h0]
  | cons r rs ih =>
    have hr_le : r.length ≤ n := hrows r (by simp)
    have hr_enc := hrow r
    have hrs := ih fun s hs ↦ hrows s (List.mem_cons_of_mem r hs)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

/-- Polynomial-time computability of `EncDFTA.mergeStepBool`. -/
@[fun_prop] theorem computableInPolyTime_mergeStepBool :
    ComputableInPolyTime
      (fun p : (EncDFTA × List Bool) × List (List Bool) ↦ p.1.1.mergeStepBool p.1.2 p.2)
      (encPair (encPair encEncDFTA (encList encBool)) (encList (encList encBool)))
      (encList (encList encBool)) := by
  unfold mergeStepBool
  let encPar := encPair encEncDFTA (encList encBool)
  let encMat := encList (encList encBool)
  let encP := encPair encPar encMat
  have hnP : ComputableInPolyTime
      (fun p : (EncDFTA × List Bool) × List (List Bool) ↦ p.1.1.accept.length) encP encUnary :=
    ((ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp
      encEncDFTA_accept_deg.computableInPolyTime).comp ((fst _ _).comp (fst _ _))
  have hrange1 : ComputableInPolyTime
      (fun p : (EncDFTA × List Bool) × List (List Bool) ↦ List.range p.1.1.accept.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.unary_range' hnP
  refine ComputableInPolyTime.mapWithInput hrange1 ?_
  let encQ1 := encPair encP encUnary
  refine ComputableInPolyTime.mapWithInput (hrange1.comp (fst encP encUnary)) ?_
  let encQ2 := encPair encQ1 encUnary
  have hA : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.1.1)
      encQ2 encEncDFTA :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hR : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.1.2)
      encQ2 (encList encBool) :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hM : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.2)
      encQ2 encMat :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hq1 : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.2)
      encQ2 encUnary :=
    (snd _ _).comp (fst _ _)
  have hq2 : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.2)
      encQ2 encUnary :=
    snd _ _
  have hM12 : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦
        (x.1.1.2.getD x.1.2 []).getD x.2 false) encQ2 encBool :=
    ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hM hq1 []) hq2 false
  have hTrans : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.1.1.transitions)
      encQ2 (encList encTransition) :=
    encEncDFTA_transitions_deg.computableInPolyTime.comp hA
  have hAnyE : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦
        x.1.1.1.1.transitions.any fun e ↦
          (List.range e.2.1.length).any fun idx ↦
            decide (e.2.1.getD idx 0 = x.1.2) &&
            ((List.range e.2.1.length).all fun j ↦
              decide (j = idx) || x.1.1.1.2.getD (e.2.1.getD j 0) false) &&
            (x.1.1.2.getD e.2.2 []).getD
              (x.1.1.1.1.lookupDelta e.1 (listSet e.2.1 idx x.2)) false)
      encQ2 encBool := by
    refine ComputableInPolyTime.anyWithInput hTrans ?_
    let encE := encPair encQ2 encTransition
    have he21 : ComputableInPolyTime
        (fun y : ((((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ) × EncTransition ↦
          y.2.2.1) encE (encList encNat) :=
      (fst (encList encNat) encNat).comp ((snd encNat _).comp (snd _ _))
    have hUlen : ComputableInPolyTime
        (fun y : ((((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ) × EncTransition ↦
          List.range y.2.2.1.length) encE (encList encUnary) :=
      ComputableInPolyTime.unary_range'
        ((ComputableInPolyTime.length (enc := encNat) (encL := encList encNat)).comp he21)
    refine ComputableInPolyTime.anyWithInput hUlen ?_
    let encI := encPair encE encUnary
    have hAE : ComputableInPolyTime (fun z ↦ z.1.1.1.1.1.1) encI encEncDFTA :=
      hA.comp ((fst _ _).comp (fst _ _))
    have hRE : ComputableInPolyTime (fun z ↦ z.1.1.1.1.1.2) encI (encList encBool) :=
      hR.comp ((fst _ _).comp (fst _ _))
    have hME : ComputableInPolyTime (fun z ↦ z.1.1.1.1.2) encI encMat :=
      hM.comp ((fst _ _).comp (fst _ _))
    have hq1B : ComputableInPolyTime (fun z ↦ z.1.1.1.2) encI encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hq1.comp ((fst _ _).comp (fst _ _)))
    have hq2B : ComputableInPolyTime (fun z ↦ z.1.1.2) encI encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hq2.comp ((fst _ _).comp (fst _ _)))
    have he1I : ComputableInPolyTime (fun z ↦ z.1.2.1) encI encNat :=
      (fst encNat _).comp ((snd _ _).comp (fst _ _))
    have he21I : ComputableInPolyTime (fun z ↦ z.1.2.2.1) encI (encList encNat) :=
      he21.comp (fst _ _)
    have he22I : ComputableInPolyTime (fun z ↦ z.1.2.2.2) encI encNat :=
      (snd (encList encNat) encNat).comp ((snd encNat _).comp ((snd _ _).comp (fst _ _)))
    have hidx : ComputableInPolyTime (fun z ↦ z.2) encI encUnary := snd _ _
    have hmatchQ1 : ComputableInPolyTime (fun z ↦ decide (z.1.2.2.1.getD z.2 0 = z.1.1.1.2))
        encI encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.listGetDWithInput he21I hidx 0) hq1B
    have hAllJ : ComputableInPolyTime
        (fun z ↦ (List.range z.1.2.2.1.length).all fun j ↦
          decide (j = z.2) || z.1.1.1.1.1.2.getD (z.1.2.2.1.getD j 0) false)
        encI encBool := by
      refine ComputableInPolyTime.allWithInput (hUlen.comp (fst _ _)) ?_
      let encJ := encPair encI encUnary
      have hj : ComputableInPolyTime (fun w ↦ w.2) encJ encUnary := snd _ _
      have hidxJ : ComputableInPolyTime (fun w ↦ w.1.2) encJ encUnary := hidx.comp (fst _ _)
      have hRJ : ComputableInPolyTime (fun w ↦ w.1.1.1.1.1.1.2) encJ (encList encBool) :=
        hRE.comp (fst _ _)
      have he21J : ComputableInPolyTime (fun w ↦ w.1.1.2.2.1) encJ (encList encNat) :=
        he21I.comp (fst _ _)
      have hgetJ : ComputableInPolyTime (fun w ↦ w.1.1.2.2.1.getD w.2 0) encJ encNat :=
        ComputableInPolyTime.listGetDWithInput he21J hj 0
      exact pt_boolOr (ComputableInPolyTime.decide_eq' hj hidxJ)
        (ComputableInPolyTime.listGetD_binary false hRJ hgetJ)
    have hset : ComputableInPolyTime (fun z ↦ listSet z.1.2.2.1 z.2 z.1.1.2)
        encI (encList encNat) :=
      computableInPolyTime_listSet.comp (he21I.prod (hidx.prod hq2B))
    have hlu : ComputableInPolyTime
        (fun z ↦ z.1.1.1.1.1.1.lookupDelta z.1.2.1 (listSet z.1.2.2.1 z.2 z.1.1.2)) encI encNat :=
      computableInPolyTime_lookupDelta.comp (hAE.prod (he1I.prod hset))
    have hrowM : ComputableInPolyTime (fun z ↦ z.1.1.1.1.2.getD z.1.2.2.2 [])
        encI (encList encBool) :=
      ComputableInPolyTime.listGetD_binary [] hME he22I
    have hcellM : ComputableInPolyTime
        (fun z ↦ (z.1.1.1.1.2.getD z.1.2.2.2 []).getD
          (z.1.1.1.1.1.1.lookupDelta z.1.2.1 (listSet z.1.2.2.1 z.2 z.1.1.2)) false)
        encI encBool :=
      ComputableInPolyTime.listGetD_binary false hrowM hlu
    exact pt_boolAnd (pt_boolAnd hmatchQ1 hAllJ) hcellM
  exact pt_boolOr hM12 hAnyE

/-- Polynomial-time computability of `EncDFTA.computeMergeable`. -/
@[fun_prop] theorem computableInPolyTime_computeMergeable :
    ComputableInPolyTime EncDFTA.computeMergeable encEncDFTA (encList (encList encBool)) := by
  unfold computeMergeable
  have hn : ComputableInPolyTime (fun A : EncDFTA ↦ A.accept.length) encEncDFTA encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp
      encEncDFTA_accept_deg.computableInPolyTime
  have hcnt : ComputableInPolyTime (fun A : EncDFTA ↦ A.accept.length * A.accept.length + 1)
      encEncDFTA encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hn hn)
      (ComputableInPolyTime.const 1)
  have hpar : ComputableInPolyTime (fun A : EncDFTA ↦ (A, A.computeReach))
      encEncDFTA (encPair encEncDFTA (encList encBool)) :=
    (ComputableInPolyTime.id').prod computableInPolyTime_computeReach
  refine ComputableInPolyTime.iterateWith (encPar := encPair encEncDFTA (encList encBool))
    (par := fun A : EncDFTA ↦ (A, A.computeReach))
    (count := fun A : EncDFTA ↦ A.accept.length * A.accept.length + 1)
    (init := EncDFTA.computeEquiv)
    (step := fun p mat ↦ p.1.mergeStepBool p.2 mat)
    hpar hcnt computableInPolyTime_computeEquiv computableInPolyTime_mergeStepBool
    (bound := fun A : EncDFTA ↦ A.accept.length * (10 * A.accept.length + 1)) ?_ ?_
  · refine PolyBounded.of_forall_le 11 2 fun A ↦ ?_
    have hle : A.accept.length ≤ (encEncDFTA A).length := encEncDFTA_accept_length_le A
    nlinarith
  · intro A i _
    rcases mergeStepBool_iter_dims A A.computeReach i with ⟨hlen, hrows⟩
    exact (length_encList_listBool_le_syn _ A.accept.length (fun r hr ↦ (hrows r hr).le)).trans
      (by rw [hlen])

/-- Polynomial-time computability of `EncDFTA.hasConsistentContextGroundRuleDec`. -/
@[fun_prop] theorem computableInPolyTime_hasConsistentContextGroundRuleDec :
    ComputableInPolyTime EncDFTA.hasConsistentContextGroundRuleDec encEncDFTA encBool := by
  have hn : ComputableInPolyTime (fun A : EncDFTA ↦ A.accept.length) encEncDFTA encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp
      encEncDFTA_accept_deg.computableInPolyTime
  have hpack : ComputableInPolyTime
      (fun A : EncDFTA ↦ (A, A.computeReach, A.computeMergeable))
      encEncDFTA (encPair encEncDFTA (encPair (encList encBool) (encList (encList encBool)))) :=
    ComputableInPolyTime.id'.prod
      (computableInPolyTime_computeReach.prod computableInPolyTime_computeMergeable)
  let encP := encPair encEncDFTA (encPair (encList encBool) (encList (encList encBool)))
  have hcore : ComputableInPolyTime
      (fun p : EncDFTA × List Bool × List (List Bool) ↦
        p.1.wellFormedBool &&
        (List.range p.1.accept.length).all fun q₁ ↦
          (List.range p.1.accept.length).all fun q₂ ↦
            !(p.2.1.getD q₁ false && p.2.1.getD q₂ false) ||
            (p.2.2.getD q₁ []).getD q₂ false)
      encP encBool := by
    have hwf : ComputableInPolyTime (fun p : EncDFTA × List Bool × List (List Bool) ↦
        p.1.wellFormedBool) encP encBool :=
      computableInPolyTime_wellFormedBool.comp (fst _ _)
    have hr1 : ComputableInPolyTime (fun p : EncDFTA × List Bool × List (List Bool) ↦
        List.range p.1.accept.length) encP (encList encUnary) :=
      ComputableInPolyTime.unary_range' (hn.comp (fst _ _))
    have hall : ComputableInPolyTime
        (fun p : EncDFTA × List Bool × List (List Bool) ↦
          (List.range p.1.accept.length).all fun q₁ ↦
            (List.range p.1.accept.length).all fun q₂ ↦
              !(p.2.1.getD q₁ false && p.2.1.getD q₂ false) ||
              (p.2.2.getD q₁ []).getD q₂ false)
        encP encBool := by
      refine ComputableInPolyTime.allWithInput hr1 ?_
      let encQ1 := encPair encP encUnary
      refine ComputableInPolyTime.allWithInput (hr1.comp (fst _ _)) ?_
      let encQ2 := encPair encQ1 encUnary
      have hR : ComputableInPolyTime
          (fun x : ((EncDFTA × List Bool × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.2.1)
          encQ2 (encList encBool) :=
        (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
      have hM : ComputableInPolyTime
          (fun x : ((EncDFTA × List Bool × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.2.2)
          encQ2 (encList (encList encBool)) :=
        (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
      have hq1 : ComputableInPolyTime
          (fun x : ((EncDFTA × List Bool × List (List Bool)) × ℕ) × ℕ ↦ x.1.2)
          encQ2 encUnary := (snd _ _).comp (fst _ _)
      have hq2 : ComputableInPolyTime
          (fun x : ((EncDFTA × List Bool × List (List Bool)) × ℕ) × ℕ ↦ x.2)
          encQ2 encUnary := snd _ _
      have hr1' := ComputableInPolyTime.listGetDWithInput hR hq1 false
      have hr2' := ComputableInPolyTime.listGetDWithInput hR hq2 false
      have hm12 := ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput hM hq1 []) hq2 false
      exact pt_boolOr (pt_boolNot (pt_boolAnd hr1' hr2')) hm12
    exact pt_boolAnd hwf hall
  exact hcore.comp hpack

end EncDFTA

/-- **Lemma (`main.tex:1102-1106`)**: Given a DFTA `A`, it is decidable in polynomial time whether
there exists a consistent rewrite rule `l → r` with `l` a context and `r` a ground term. -/
theorem existsConsistentContextGroundRule_mem_P :
    ExistsConsistentContextGroundRule ∈ Cslib.Complexity.P encEncDFTA :=
  Cslib.Complexity.mem_P.2
    ⟨EncDFTA.hasConsistentContextGroundRuleDec,
     EncDFTA.computableInPolyTime_hasConsistentContextGroundRuleDec,
     fun A ↦ (EncDFTA.hasConsistentContextGroundRuleDec_eq_true_iff A).symm⟩

end

end Papers.arxiv_2605_07710
