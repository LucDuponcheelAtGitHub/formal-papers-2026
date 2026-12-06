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

public import Papers.arxiv_2605_07710.Consistency
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Concrete Finite Encodings of Terms, TRSs, and DFTAs

Explicit polynomial-time-encodable representations (`EncTerm`, `EncRule`, `EncTRS`, `EncDFTA`)
bridging `Papers.arxiv_2605_07710.Defs` to `CslibFrontier`'s multi-tape Turing machine
polynomial-time framework (`Turing.MultiTapeTM.ComputableInPolyTime`).

## Main definitions

* `Papers.arxiv_2605_07710.EncTerm`, `EncTerm.enc`: concrete terms encoded via injective
  postfix token streams (`EncTerm.toTokens`).
* `Papers.arxiv_2605_07710.EncRule`, `encEncRule`, `EncTRS`, `encEncTRS`: finite rewrite
  rules and TRSs.
* `Papers.arxiv_2605_07710.EncDFTA`, `encEncDFTA`: explicit-table DFTAs with symbol arities,
  acceptance bits, and transition triples `(f, args, target)`.
* `EncDFTA.WellFormed`, `EncDFTA.wellFormedBool`, `EncDFTA.toSignature`, `EncDFTA.toDFTA`:
  exact well-formedness specification, polynomial-time validator, and semantic bridge.
* `EncDFTA.evalTermState`, `EncDFTA.evalTokenStep`: stack-based postfix term evaluator.

## Main results

* `EncTerm.toTokens_injective`: postfix token encoding is injective.
* `EncDFTA.wellFormedBool_eq_true_iff`, `EncDFTA.computableInPolyTime_wellFormedBool`:
  polynomial-time decidability of complete, deterministic DFTA well-formedness.
* `EncDFTA.evalTermState_eq_evalTerm`: exact agreement between the stack evaluator and
  `DFTA.evalTerm` on `A.toDFTA`.
* `EncDFTA.computableInPolyTime_evalTermState`: polynomial-time computability of term evaluation.
-/

public section

namespace Papers.arxiv_2605_07710

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Small Boolean combinator certificates -/

private theorem pt_and {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) enc encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool ↦ p.1 && p.2)).comp (hf.prod hg)

private theorem pt_or {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x || g x) enc encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool ↦ p.1 || p.2)).comp (hf.prod hg)

private theorem pt_not {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x ↦ !f x) enc encBool :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
    (fun b : Bool ↦ !b)).comp hf

/-! ### Encoded terms via postfix token streams -/

/-- A concrete finite term over natural-number function symbols and variables. -/
inductive EncTerm : Type
  /-- Variable `x`. -/
  | var (x : ℕ) : EncTerm
  /-- Symbol application `f(args)`. -/
  | app (f : ℕ) (args : List EncTerm) : EncTerm

/-- A postfix token: `(false, x, 0)` for `var x`, or `(true, f, k)` for `app f` of arity `k`. -/
abbrev TermToken : Type := Bool × ℕ × ℕ

/-- Framed binary encoding of a `TermToken`. -/
abbrev encToken : TermToken ↪ List Bool := encPair encBool (encPair encNat encNat)

theorem length_encToken_ge_fst (tok : TermToken) :
    (encNat tok.2.1).length ≤ (encToken tok).length := by
  simp only [encToken, length_encPair]; omega

namespace EncTerm

/-- Postfix token stream of an `EncTerm`. -/
@[expose] def toTokens : EncTerm → List TermToken
  | .var x => [(false, x, 0)]
  | .app f args => args.attach.flatMap (fun ⟨a, _⟩ ↦ a.toTokens) ++ [(true, f, args.length)]

theorem toTokens_var (x : ℕ) : (EncTerm.var x).toTokens = [(false, x, 0)] := by
  rw [toTokens]

private theorem flatMap_attach_eq {α β : Type*} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun ⟨a, _⟩ ↦ f a) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (f a ++ ·) ih

theorem toTokens_app (f : ℕ) (args : List EncTerm) :
    (EncTerm.app f args).toTokens = args.flatMap toTokens ++ [(true, f, args.length)] := by
  rw [toTokens, flatMap_attach_eq]

private def parseTokens : List TermToken → List EncTerm → Option (List EncTerm)
  | [], st => some st
  | (false, x, _) :: rest, st => parseTokens rest (.var x :: st)
  | (true, f, k) :: rest, st =>
    if k ≤ st.length then
      parseTokens rest (.app f (st.take k).reverse :: st.drop k)
    else
      none

private theorem parseTokens_toTokens_append (t : EncTerm) :
    ∀ (rest : List TermToken) (st : List EncTerm),
      parseTokens (t.toTokens ++ rest) st = parseTokens rest (t :: st) := by
  induction t using EncTerm.rec
      (motive_2 := fun args ↦ ∀ (rest : List TermToken) (st : List EncTerm),
        parseTokens (args.flatMap toTokens ++ rest) st =
          parseTokens rest (args.reverse ++ st)) with
  | var x =>
    intro rest st
    rw [toTokens_var, List.singleton_append]
    rfl
  | app f args ih =>
    intro rest st
    rw [toTokens_app, List.append_assoc, List.singleton_append, ih]
    simp only [parseTokens, List.length_append, List.length_reverse, Nat.le_add_right, ↓reduceIte,
      List.take_left', List.reverse_reverse, List.drop_left']
  | nil =>
    simp
  | cons a l iha ihl =>
    rw [List.flatMap_cons, List.append_assoc, iha, ihl]
    simp [List.reverse_cons]

/-- Postfix token encoding is injective on all `EncTerm`s. -/
theorem toTokens_injective : Function.Injective toTokens := by
  intro t₁ t₂ h
  have h1 := parseTokens_toTokens_append t₁ [] []
  have h2 := parseTokens_toTokens_append t₂ [] []
  rw [List.append_nil] at h1 h2
  rw [h, h2] at h1
  simp only [parseTokens, Option.some.injEq, List.cons.injEq, and_true] at h1
  exact h1.symm

instance instDecidableEq : DecidableEq EncTerm :=
  fun a b ↦ decidable_of_iff (a.toTokens = b.toTokens) toTokens_injective.eq_iff

/-- Framed binary encoding of `EncTerm` via its postfix token stream. -/
@[expose] def enc : EncTerm ↪ List Bool :=
  ⟨fun t ↦ encList encToken t.toTokens,
   (encList encToken).injective.comp toTokens_injective⟩

/-- Size (node count) of an `EncTerm`, equal to the number of tokens. -/
@[expose] def size (t : EncTerm) : ℕ := t.toTokens.length

theorem size_var (x : ℕ) : (EncTerm.var x).size = 1 := by
  simp [size, toTokens_var]

theorem size_app (f : ℕ) (args : List EncTerm) :
    (EncTerm.app f args).size = 1 + (args.map size).sum := by
  simp only [size, toTokens_app, List.length_append, List.length_flatMap, List.length_singleton]
  rw [Nat.add_comm]
  rfl

/-- Left-to-right list of variable occurrences in an `EncTerm`. -/
@[expose] def varList (t : EncTerm) : List ℕ :=
  (t.toTokens.filter fun tok ↦ !tok.1).map fun tok ↦ tok.2.1

theorem varList_var (x : ℕ) : (EncTerm.var x).varList = [x] := by
  simp [varList, toTokens_var]

theorem varList_app (f : ℕ) (args : List EncTerm) :
    (EncTerm.app f args).varList = args.flatMap varList := by
  simp only [varList, toTokens_app, List.filter_append, List.filter_cons, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil, List.filter_flatMap,
    List.map_flatMap]
  rfl

theorem mem_varList_iff_exists_token (t : EncTerm) (x : ℕ) :
    x ∈ t.varList ↔ ∃ tok ∈ t.toTokens, tok.1 = false ∧ tok.2.1 = x := by
  simp [varList]

theorem length_varList_le_toTokens (t : EncTerm) : t.varList.length ≤ t.toTokens.length := by
  simp only [varList, List.length_map]
  exact List.length_filter_le _ _

/-- Groundness predicate on `EncTerm`. -/
def IsGround (t : EncTerm) : Prop := t.varList = []

theorem isGround_iff (t : EncTerm) : t.IsGround ↔ t.varList = [] := Iff.rfl

/-- Boolean groundness test on `EncTerm`. -/
@[expose] def isGroundBool (t : EncTerm) : Bool :=
  t.toTokens.all fun tok ↦ tok.1

theorem isGroundBool_eq_true_iff (t : EncTerm) : t.isGroundBool = true ↔ t.IsGround := by
  simp only [isGroundBool, IsGround, varList, List.all_eq_true, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, Bool.not_eq_true', Bool.eq_false_iff, not_not]

/-- Linearity predicate on `EncTerm`. -/
def IsLinear (t : EncTerm) : Prop := t.varList.Nodup

theorem isLinear_iff (t : EncTerm) : t.IsLinear ↔ t.varList.Nodup := Iff.rfl

/-- Boolean linearity test on `EncTerm`. -/
@[expose] def isLinearBool (t : EncTerm) : Bool :=
  t.varList.all fun v ↦ decide (t.varList.count v ≤ 1)

theorem isLinearBool_eq_true_iff (t : EncTerm) : t.isLinearBool = true ↔ t.IsLinear := by
  simp only [isLinearBool, IsLinear, List.all_eq_true, decide_eq_true_eq,
    List.nodup_iff_count_le_one]
  refine ⟨fun h v ↦ ?_, fun h v _ ↦ h v⟩
  by_cases hv : v ∈ t.varList
  · exact h v hv
  · simp [List.count_eq_zero.2 hv]

/-- Context predicate on `EncTerm`: exactly one variable occurrence. -/
def IsContext (t : EncTerm) : Prop := t.varList.length = 1

theorem isContext_iff (t : EncTerm) : t.IsContext ↔ t.varList.length = 1 := Iff.rfl

/-- Variables bounded below `N` (`main.tex:501-502`). -/
def VarsBounded (N : ℕ) (t : EncTerm) : Prop := ∀ x ∈ t.varList, x < N

/-- Boolean check that all variables of `t` are `< N`. -/
@[expose] def varsBoundedBool (N : ℕ) (t : EncTerm) : Bool :=
  t.toTokens.all fun tok ↦ tok.1 || decide (tok.2.1 < N)

theorem varsBoundedBool_eq_true_iff (N : ℕ) (t : EncTerm) :
    t.varsBoundedBool N = true ↔ t.VarsBounded N := by
  simp only [varsBoundedBool, VarsBounded, varList, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro h x ⟨tok, ⟨htok, hfalse⟩, rfl⟩
    rcases h tok htok with ht | hlt
    · simp [hfalse] at ht
    · exact hlt
  · intro h tok htok
    cases hb : tok.1
    · exact Or.inr (h tok.2.1 ⟨tok, ⟨htok, hb⟩, rfl⟩)
    · exact Or.inl rfl

@[fun_prop] theorem computableInPolyTime_toTokens :
    ComputableInPolyTime toTokens enc (encList encToken) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

@[fun_prop] theorem computableInPolyTime_varList :
    ComputableInPolyTime varList enc (encList encNat) := by
  have hfilt : ComputableInPolyTime (fun t : EncTerm ↦ t.toTokens.filter fun tok ↦ !tok.1)
      enc (encList encToken) :=
    (ComputableInPolyTime.filter (pt_not (fst encBool (encPair encNat encNat)))).comp
      computableInPolyTime_toTokens
  have hmap : ComputableInPolyTime
      (fun l : List TermToken ↦ l.map fun tok ↦ tok.2.1)
      (encList encToken) (encList encNat) :=
    ComputableInPolyTime.mapWith (encP := encBool) (encA := encToken) (encB := encNat)
      (par := fun _ : List TermToken ↦ false) (list := fun l ↦ l)
      (f := fun p : Bool × TermToken ↦ p.2.2.1)
      ((fst encNat encNat).comp ((snd encBool (encPair encNat encNat)).comp (snd encBool encToken)))
      (ComputableInPolyTime.const false) ComputableInPolyTime.id'
  exact hmap.comp hfilt

@[fun_prop] theorem computableInPolyTime_isGroundBool :
    ComputableInPolyTime isGroundBool enc encBool := by
  unfold isGroundBool
  exact ComputableInPolyTime.allWithInput computableInPolyTime_toTokens
    ((fst encBool (encPair encNat encNat)).comp (snd enc encToken))

@[fun_prop] theorem computableInPolyTime_isLinearBool :
    ComputableInPolyTime isLinearBool enc encBool := by
  unfold isLinearBool
  refine ComputableInPolyTime.allWithInput computableInPolyTime_varList ?_
  have hcount : ComputableInPolyTime (fun p : EncTerm × ℕ ↦ p.1.varList.count p.2)
      (encPair enc encNat) encUnary := by
    have hfilt : ComputableInPolyTime
        (fun p : EncTerm × ℕ ↦ p.1.varList.filter (fun x ↦ x == p.2))
        (encPair enc encNat) (encList encNat) :=
      ComputableInPolyTime.filterWithInput (computableInPolyTime_varList.comp (fst _ _))
        (ComputableInPolyTime.beq (snd (encPair enc encNat) encNat)
          ((snd enc encNat).comp (fst (encPair enc encNat) encNat)))
    have hlen : ComputableInPolyTime (fun l : List ℕ ↦ l.length) (encList encNat) encUnary :=
      ComputableInPolyTime.length (enc := encNat) (encL := encList encNat)
    have heq : (fun p : EncTerm × ℕ ↦ p.1.varList.count p.2) =
        fun p ↦ (p.1.varList.filter (fun x ↦ x == p.2)).length := by
      funext ⟨t, v⟩
      rw [List.count_eq_length_filter]
    rw [heq]
    exact hlen.comp hfilt
  have hle : ComputableInPolyTime (fun n : ℕ ↦ decide (n ≤ 1)) encUnary encBool :=
    ComputableInPolyTime.unary_le' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  exact hle.comp hcount

@[fun_prop] theorem computableInPolyTime_varsBoundedBool (N : ℕ) :
    ComputableInPolyTime (varsBoundedBool N) enc encBool := by
  unfold varsBoundedBool
  refine ComputableInPolyTime.allWithInput computableInPolyTime_toTokens ?_
  have h1 : ComputableInPolyTime (fun q : EncTerm × TermToken ↦ q.2.1)
      (encPair enc encToken) encBool :=
    (fst encBool (encPair encNat encNat)).comp (snd enc encToken)
  have h2 : ComputableInPolyTime (fun q : EncTerm × TermToken ↦ decide (q.2.2.1 < N))
      (encPair enc encToken) encBool :=
    ComputableInPolyTime.binary_lt'
      ((fst encNat encNat).comp ((snd encBool (encPair encNat encNat)).comp (snd enc encToken)))
      (ComputableInPolyTime.const N)
  exact pt_or h1 h2

end EncTerm

/-! ### Encoded rules and TRSs -/

/-- A concrete finite rewrite rule `lhs → rhs`. -/
@[ext]
structure EncRule : Type where
  /-- Left-hand side term. -/
  lhs : EncTerm
  /-- Right-hand side term. -/
  rhs : EncTerm
  deriving DecidableEq

/-- Framed binary encoding of `EncRule`. -/
enc_structure encEncRule : EncRule where
  lhs : EncTerm.enc,
  rhs : EncTerm.enc

/-- A concrete finite term rewriting system. -/
abbrev EncTRS : Type := List EncRule

/-- Framed binary encoding of `EncTRS`. -/
abbrev encEncTRS : EncTRS ↪ List Bool := encList encEncRule

/-! ### Encoded DFTAs with explicit transition tables -/

/-- A transition table entry `(f, [q₀, ..., q_{k-1}], q_out)`. -/
abbrev EncTransition : Type := ℕ × List ℕ × ℕ

/-- Framed binary encoding of a transition triple. -/
abbrev encTransition : EncTransition ↪ List Bool :=
  encPair encNat (encPair (encList encNat) encNat)

/-- A concrete finite DFTA represented by its symbol arities, acceptance bitvector, and explicit
transition table. States are `0, ..., accept.length - 1` and symbols are
`0, ..., arities.length - 1`. -/
@[ext]
structure EncDFTA : Type where
  /-- Arities of symbols `0, ..., arities.length - 1`. -/
  arities : List ℕ
  /-- Acceptance indicator bits for states `0, ..., accept.length - 1`. -/
  accept : List Bool
  /-- Explicit transition table triples `(f, args, target)`. -/
  transitions : List EncTransition
  deriving DecidableEq

/-- Framed binary encoding of `EncDFTA`. -/
enc_structure encEncDFTA : EncDFTA where
  arities : (encList encNat),
  accept : encBits,
  transitions : (encList encTransition)

namespace EncDFTA

/-- Number of states `|Q|` of an encoded DFTA. -/
@[expose] def numStates (A : EncDFTA) : ℕ := A.accept.length

/-- Table lookup for `δ(f, args)` in `A.transitions` (defaulting to `0` if absent). -/
@[expose] def lookupDelta (A : EncDFTA) (f : ℕ) (args : List ℕ) : ℕ :=
  match A.transitions.find? (fun e ↦ decide (e.1 = f ∧ e.2.1 = args)) with
  | some e => e.2.2
  | none => 0

/-- Exact well-formedness specification of an encoded DFTA:
1. the signature has at least one constant symbol (`0 ∈ A.arities`),
2. the state set is nonempty (`0 < A.accept.length`),
3. every transition entry has valid symbol, arity-matching in-range state tuple, and in-range
   target state,
4. transition keys `(f, args)` are duplicate-free (determinism),
5. every valid `(f, args)` tuple occurs in `A.transitions` (completeness). -/
def WellFormed (A : EncDFTA) : Prop :=
  0 ∈ A.arities ∧
  0 < A.accept.length ∧
  (∀ e ∈ A.transitions,
    e.1 < A.arities.length ∧
    e.2.1.length = A.arities.getD e.1 0 ∧
    (∀ s ∈ e.2.1, s < A.accept.length) ∧
    e.2.2 < A.accept.length) ∧
  (A.transitions.map fun e ↦ (e.1, e.2.1)).Nodup ∧
  (∀ f < A.arities.length, ∀ u : List ℕ,
    u.length = A.arities.getD f 0 → (∀ s ∈ u, s < A.accept.length) →
    ∃ q, (f, u, q) ∈ A.transitions)

theorem wellFormed_iff (A : EncDFTA) :
    A.WellFormed ↔
      0 ∈ A.arities ∧
      0 < A.accept.length ∧
      (∀ e ∈ A.transitions,
        e.1 < A.arities.length ∧
        e.2.1.length = A.arities.getD e.1 0 ∧
        (∀ s ∈ e.2.1, s < A.accept.length) ∧
        e.2.2 < A.accept.length) ∧
      (A.transitions.map fun e ↦ (e.1, e.2.1)).Nodup ∧
      (∀ f < A.arities.length, ∀ u : List ℕ,
        u.length = A.arities.getD f 0 → (∀ s ∈ u, s < A.accept.length) →
        ∃ q, (f, u, q) ∈ A.transitions) :=
  Iff.rfl

theorem WellFormed.hasZero {A : EncDFTA} (hA : A.WellFormed) : 0 ∈ A.arities :=
  ((wellFormed_iff A).1 hA).1

theorem WellFormed.accept_pos {A : EncDFTA} (hA : A.WellFormed) : 0 < A.accept.length :=
  ((wellFormed_iff A).1 hA).2.1

theorem WellFormed.entries {A : EncDFTA} (hA : A.WellFormed) :
    ∀ e ∈ A.transitions,
      e.1 < A.arities.length ∧
      e.2.1.length = A.arities.getD e.1 0 ∧
      (∀ s ∈ e.2.1, s < A.accept.length) ∧
      e.2.2 < A.accept.length :=
  ((wellFormed_iff A).1 hA).2.2.1

theorem WellFormed.nodup {A : EncDFTA} (hA : A.WellFormed) :
    (A.transitions.map fun e ↦ (e.1, e.2.1)).Nodup :=
  ((wellFormed_iff A).1 hA).2.2.2.1

theorem WellFormed.complete {A : EncDFTA} (hA : A.WellFormed) :
    ∀ f < A.arities.length, ∀ u : List ℕ,
      u.length = A.arities.getD f 0 → (∀ s ∈ u, s < A.accept.length) →
      ∃ q, (f, u, q) ∈ A.transitions :=
  ((wellFormed_iff A).1 hA).2.2.2.2

/-- Exact check for `n ^ k = m` using at most `Nat.size m` multiplications when `n ≥ 2`. -/
@[expose] def checkPowEq (n k m : ℕ) : Bool :=
  if n == 0 then
    (k == 0 && m == 1) || (decide (0 < k) && m == 0)
  else if n == 1 then
    m == 1
  else
    decide (k ≤ Nat.size m) && decide (n ^ (min k (Nat.size m)) = m)

theorem checkPowEq_eq_true_iff (n k m : ℕ) : checkPowEq n k m = true ↔ n ^ k = m := by
  unfold checkPowEq
  by_cases h0 : n = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    cases k with
    | zero => simp [eq_comm]
    | succ k => simp [eq_comm]
  · have h0b : (n == 0) = false := beq_false_of_ne h0
    rw [h0b]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : n = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, one_pow]
      exact eq_comm
    · have h1b : (n == 1) = false := beq_false_of_ne h1
      rw [h1b]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      have hn2 : 2 ≤ n := by omega
      constructor
      · rintro ⟨hk, hpow⟩
        rwa [Nat.min_eq_left hk] at hpow
      · intro hpow
        have hk : k ≤ Nat.size m := by
          by_contra hgt
          push Not at hgt
          have hlt : m < 2 ^ Nat.size m := Nat.lt_size_self m
          have h2k : 2 ^ Nat.size m ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hgt.le
          have hnk : 2 ^ k ≤ n ^ k := Nat.pow_le_pow_left hn2 k
          omega
        exact ⟨hk, by rwa [Nat.min_eq_left hk]⟩

/-- Polynomial-time Boolean validator for `EncDFTA.WellFormed`. -/
@[expose] def wellFormedBool (A : EncDFTA) : Bool :=
  let n := A.accept.length
  A.arities.contains 0 &&
  decide (0 < n) &&
  (A.transitions.all fun e ↦
    decide (e.1 < A.arities.length) &&
    decide (e.2.1.length = A.arities.getD e.1 0) &&
    (e.2.1.all fun s ↦ decide (s < n)) &&
    decide (e.2.2 < n)) &&
  (let keys := A.transitions.map fun e ↦ (e.1, e.2.1)
   keys.all fun k ↦ decide (keys.count k ≤ 1)) &&
  ((List.range A.arities.length).all fun f ↦
    let cnt := (A.transitions.filter fun e ↦ e.1 == f).length
    checkPowEq n (A.arities.getD f 0) cnt)

private theorem fArgs_nodup_of_keys_nodup (A : EncDFTA) (f : ℕ)
    (hnd : (A.transitions.map fun e ↦ (e.1, e.2.1)).Nodup) :
    ((A.transitions.filter fun e ↦ e.1 == f).map fun e ↦ e.2.1).Nodup := by
  let fTrans := A.transitions.filter fun e ↦ e.1 == f
  have h1 : (A.transitions.map fun e ↦ (e.1, e.2.1)).filter (fun p ↦ p.1 == f) =
      fTrans.map fun e ↦ (e.1, e.2.1) := by
    rw [List.filter_map]; rfl
  have hsub : (fTrans.map fun e ↦ (e.1, e.2.1)).Nodup := h1 ▸ hnd.filter _
  have hinj : ∀ a ∈ fTrans.map (fun e ↦ (e.1, e.2.1)),
      ∀ b ∈ fTrans.map (fun e ↦ (e.1, e.2.1)), a.2 = b.2 → a = b := by
    intro a ha b hb hab
    simp only [fTrans, List.mem_map, List.mem_filter, beq_iff_eq] at ha hb
    rcases ha with ⟨ea, ⟨_, hfa⟩, rfl⟩
    rcases hb with ⟨eb, ⟨_, hfb⟩, rfl⟩
    exact Prod.ext (hfa.trans hfb.symm) hab
  have hmap : fTrans.map (fun e ↦ e.2.1) = (fTrans.map fun e ↦ (e.1, e.2.1)).map Prod.snd := by
    simp [List.map_map]
  rw [hmap]
  exact List.Nodup.map_on hinj hsub

/-- Exact equivalence between `wellFormedBool` and `WellFormed`. -/
theorem wellFormedBool_eq_true_iff (A : EncDFTA) : A.wellFormedBool = true ↔ A.WellFormed := by
  classical
  simp only [wellFormedBool, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, checkPowEq_eq_true_iff]
  have hnodup_iff :
      (∀ k ∈ A.transitions.map fun e ↦ (e.1, e.2.1),
        (A.transitions.map fun e ↦ (e.1, e.2.1)).count k ≤ 1) ↔
      (A.transitions.map fun e ↦ (e.1, e.2.1)).Nodup := by
    rw [List.nodup_iff_count_le_one]
    refine ⟨fun h k ↦ ?_, fun h k _ ↦ h k⟩
    by_cases hk : k ∈ A.transitions.map fun e ↦ (e.1, e.2.1)
    · exact h k hk
    · simp [List.count_eq_zero.2 hk]
  constructor
  · rintro ⟨⟨⟨⟨h0, hpos⟩, hentries⟩, hkeys⟩, hcounts⟩
    have hnd : (A.transitions.map fun e ↦ (e.1, e.2.1)).Nodup := hnodup_iff.1 hkeys
    have hentries' : ∀ e ∈ A.transitions,
        e.1 < A.arities.length ∧
        e.2.1.length = A.arities.getD e.1 0 ∧
        (∀ s ∈ e.2.1, s < A.accept.length) ∧
        e.2.2 < A.accept.length := by
      intro e he
      rcases hentries e he with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    refine ⟨h0, hpos, hentries', hnd, fun f hf u hu hsu ↦ ?_⟩
    let k := A.arities.getD f 0
    let n := A.accept.length
    let fTrans := A.transitions.filter fun e ↦ e.1 == f
    let fArgs : List (List ℕ) := fTrans.map fun e ↦ e.2.1
    have hfArgs_nodup : fArgs.Nodup := fArgs_nodup_of_keys_nodup A f hnd
    let toList : (Fin k → Fin n) → List ℕ := fun g ↦ List.ofFn fun i ↦ (g i).val
    have htoList_inj : Function.Injective toList := by
      intro g₁ g₂ h
      funext i
      have hget := congrArg (fun l ↦ l[i.val]?) h
      simp only [toList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
      exact Fin.ext hget
    let S_all : Finset (List ℕ) := Finset.univ.image toList
    have hS_all_card : S_all.card = n ^ k := by
      rw [Finset.card_image_of_injective _ htoList_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    have hsub_fin : fArgs.toFinset ⊆ S_all := by
      intro v hv
      rw [List.mem_toFinset] at hv
      simp only [fArgs, fTrans, List.mem_map, List.mem_filter, beq_iff_eq] at hv
      rcases hv with ⟨e, ⟨he, rfl⟩, rfl⟩
      rcases hentries' e he with ⟨_, hlen, hvals, _⟩
      rw [Finset.mem_image]
      refine ⟨fun i ↦ ⟨e.2.1[i.val]'(by omega), hvals _ (List.getElem_mem _)⟩,
        Finset.mem_univ _, ?_⟩
      apply List.ext_getElem
      · simp [toList, hlen, k]
      · intro i hi₁ hi₂; simp [toList]
    have hcard_eq : fArgs.toFinset.card = S_all.card := by
      rw [List.toFinset_card_of_nodup hfArgs_nodup, hS_all_card]
      simpa [fArgs, fTrans, n, k] using (hcounts f hf).symm
    have hset_eq : fArgs.toFinset = S_all := Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
    have hu_in_all : u ∈ S_all := by
      rw [Finset.mem_image]
      refine ⟨fun i ↦ ⟨u[i.val]'(by omega), hsu _ (List.getElem_mem _)⟩, Finset.mem_univ _, ?_⟩
      apply List.ext_getElem
      · simp [toList, hu, k]
      · intro i hi₁ hi₂; simp [toList]
    rw [← hset_eq, List.mem_toFinset] at hu_in_all
    simp only [fArgs, fTrans, List.mem_map, List.mem_filter, beq_iff_eq] at hu_in_all
    rcases hu_in_all with ⟨⟨f', u', q⟩, ⟨he, hf'⟩, hu'⟩
    dsimp only at hf' hu'
    subst hf'; subst hu'
    exact ⟨q, he⟩
  · rintro ⟨h0, hpos, hentries, hnd, hcomp⟩
    refine ⟨⟨⟨⟨h0, hpos⟩, fun e he ↦ ?_⟩, hnodup_iff.2 hnd⟩, fun f hf ↦ ?_⟩
    · rcases hentries e he with ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · let k := A.arities.getD f 0
      let n := A.accept.length
      let fTrans := A.transitions.filter fun e ↦ e.1 == f
      let fArgs : List (List ℕ) := fTrans.map fun e ↦ e.2.1
      have hfArgs_nodup : fArgs.Nodup := fArgs_nodup_of_keys_nodup A f hnd
      let toList : (Fin k → Fin n) → List ℕ := fun g ↦ List.ofFn fun i ↦ (g i).val
      have htoList_inj : Function.Injective toList := by
        intro g₁ g₂ h
        funext i
        have hget := congrArg (fun l ↦ l[i.val]?) h
        simp only [toList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
        exact Fin.ext hget
      let S_all : Finset (List ℕ) := Finset.univ.image toList
      have hS_all_card : S_all.card = n ^ k := by
        rw [Finset.card_image_of_injective _ htoList_inj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
      have hset_eq : fArgs.toFinset = S_all := by
        ext v
        rw [List.mem_toFinset, Finset.mem_image]
        constructor
        · intro hv
          simp only [fArgs, fTrans, List.mem_map, List.mem_filter, beq_iff_eq] at hv
          rcases hv with ⟨e, ⟨he, rfl⟩, rfl⟩
          rcases hentries e he with ⟨_, hlen, hvals, _⟩
          refine ⟨fun i ↦ ⟨e.2.1[i.val]'(by omega), hvals _ (List.getElem_mem _)⟩,
            Finset.mem_univ _, ?_⟩
          apply List.ext_getElem
          · simp [toList, hlen, k]
          · intro i hi₁ hi₂; simp [toList]
        · rintro ⟨g, _, rfl⟩
          have hlen : (toList g).length = k := by simp [toList]
          have hvals : ∀ s ∈ toList g, s < n := by
            intro s hs
            simp only [toList, List.mem_ofFn] at hs
            rcases hs with ⟨i, rfl⟩
            exact (g i).isLt
          rcases hcomp f hf (toList g) hlen hvals with ⟨q, hq⟩
          simp only [fArgs, fTrans, List.mem_map, List.mem_filter, beq_iff_eq]
          exact ⟨(f, toList g, q), ⟨hq, rfl⟩, rfl⟩
      have hlen_eq : fTrans.length = fArgs.length := by simp [fArgs]
      rw [← List.toFinset_card_of_nodup hfArgs_nodup, hset_eq, hS_all_card] at hlen_eq
      exact hlen_eq.symm

theorem lookupDelta_spec {A : EncDFTA} (hA : A.WellFormed) {f : ℕ} {u : List ℕ}
    (hf : f < A.arities.length) (hu : u.length = A.arities.getD f 0)
    (hsu : ∀ s ∈ u, s < A.accept.length) :
    (f, u, A.lookupDelta f u) ∈ A.transitions ∧ A.lookupDelta f u < A.accept.length := by
  have hentries := hA.entries
  have hcomp := hA.complete
  rcases hcomp f hf u hu hsu with ⟨q, hq⟩
  cases hfind : A.transitions.find? (fun e ↦ decide (e.1 = f ∧ e.2.1 = u)) with
  | none =>
    have hnone := List.find?_eq_none.1 hfind (f, u, q) hq
    simp at hnone
  | some e =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    have hlu : A.lookupDelta f u = e.2.2 := by simp only [lookupDelta, hfind]
    have heq : (f, u, A.lookupDelta f u) = e := by
      rw [hlu]
      rcases e with ⟨f', u', q'⟩
      simp only at hpred
      rcases hpred with ⟨rfl, rfl⟩
      rfl
    rw [heq, hlu]
    exact ⟨hmem, (hentries e hmem).2.2.2⟩

theorem lookupDelta_eq_of_mem {A : EncDFTA} (hA : A.WellFormed) {f q : ℕ} {u : List ℕ}
    (hmem : (f, u, q) ∈ A.transitions) : A.lookupDelta f u = q := by
  have hentries := hA.entries
  have hnd := hA.nodup
  rcases hentries _ hmem with ⟨hf, hu, hsu, _⟩
  have hspec := (lookupDelta_spec hA hf hu hsu).1
  have huniq : ∀ e₁ ∈ A.transitions, ∀ e₂ ∈ A.transitions,
      e₁.1 = e₂.1 → e₁.2.1 = e₂.2.1 → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ hf' hu'
    rcases List.mem_iff_getElem.1 h₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.1 h₂ with ⟨i₂, hi₂, rfl⟩
    let j₁ : Fin (A.transitions.map fun e ↦ (e.1, e.2.1)).length := ⟨i₁, by simpa using hi₁⟩
    let j₂ : Fin (A.transitions.map fun e ↦ (e.1, e.2.1)).length := ⟨i₂, by simpa using hi₂⟩
    have hki : (A.transitions.map fun e ↦ (e.1, e.2.1))[j₁] =
        (A.transitions.map fun e ↦ (e.1, e.2.1))[j₂] := by
      simp only [j₁, j₂, Fin.getElem_fin, List.getElem_map]
      exact Prod.ext hf' hu'
    have hjj : j₁ = j₂ := (List.nodup_iff_injective_getElem.1 hnd) hki
    have hii : i₁ = i₂ := congrArg Fin.val hjj
    subst hii; rfl
  have heq := huniq _ hspec _ hmem rfl rfl
  exact congrArg (fun e ↦ e.2.2) heq

/-- Polynomial-time computability of `lookupDelta`. -/
@[fun_prop] theorem computableInPolyTime_lookupDelta :
    ComputableInPolyTime (fun p : EncDFTA × ℕ × List ℕ ↦ p.1.lookupDelta p.2.1 p.2.2)
      (encPair encEncDFTA (encPair encNat (encList encNat))) encNat := by
  unfold lookupDelta
  let encP := encPair encEncDFTA (encPair encNat (encList encNat))
  have htrans : ComputableInPolyTime (fun p : EncDFTA × ℕ × List ℕ ↦ p.1.transitions)
      encP (encList encTransition) :=
    (encEncDFTA_transitions_deg.computableInPolyTime).comp (fst _ _)
  have hfind : ComputableInPolyTime
      (fun p : EncDFTA × ℕ × List ℕ ↦
        p.1.transitions.find? (fun e ↦ decide (e.1 = p.2.1 ∧ e.2.1 = p.2.2)))
      encP (encOption encTransition) := by
    refine ComputableInPolyTime.findWithInput htrans ?_
    have hf1 : ComputableInPolyTime (fun q : (EncDFTA × ℕ × List ℕ) × EncTransition ↦ q.2.1)
        (encPair encP encTransition) encNat :=
      (fst encNat _).comp (snd encP encTransition)
    have hf2 : ComputableInPolyTime (fun q : (EncDFTA × ℕ × List ℕ) × EncTransition ↦ q.1.2.1)
        (encPair encP encTransition) encNat :=
      (fst encNat _).comp ((snd encEncDFTA _).comp (fst encP encTransition))
    have hu1 : ComputableInPolyTime (fun q : (EncDFTA × ℕ × List ℕ) × EncTransition ↦ q.2.2.1)
        (encPair encP encTransition) (encList encNat) :=
      (fst (encList encNat) encNat).comp ((snd encNat _).comp (snd encP encTransition))
    have hu2 : ComputableInPolyTime (fun q : (EncDFTA × ℕ × List ℕ) × EncTransition ↦ q.1.2.2)
        (encPair encP encTransition) (encList encNat) :=
      (snd encNat (encList encNat)).comp ((snd encEncDFTA _).comp (fst encP encTransition))
    have h1 := ComputableInPolyTime.decide_eq' hf1 hf2
    have h2 := ComputableInPolyTime.decide_eq' hu1 hu2
    have h12 := pt_and h1 h2
    have heq12 : (fun x : (EncDFTA × ℕ × List ℕ) × EncTransition ↦
          decide (x.2.1 = x.1.2.1) && decide (x.2.2.1 = x.1.2.2)) =
        fun x ↦ decide (x.2.1 = x.1.2.1 ∧ x.2.2.1 = x.1.2.2) := by
      funext x; simp
    rwa [heq12] at h12
  have hbody : ComputableInPolyTime
      (fun p : (EncDFTA × ℕ × List ℕ) × EncTransition ↦ p.2.2.2)
      (encPair encP encTransition) encNat :=
    (snd (encList encNat) encNat).comp ((snd encNat _).comp (snd encP encTransition))
  have hres := ComputableInPolyTime.optionElimWithInput (body := fun _ e ↦ e.2.2)
    hfind (ComputableInPolyTime.const 0) hbody
  have heq : (fun p : EncDFTA × ℕ × List ℕ ↦
        Option.elim (p.1.transitions.find? (fun e ↦ decide (e.1 = p.2.1 ∧ e.2.1 = p.2.2)))
          0 (fun e ↦ e.2.2)) =
      fun p ↦ match p.1.transitions.find? (fun e ↦ decide (e.1 = p.2.1 ∧ e.2.1 = p.2.2)) with
        | some e => e.2.2
        | none => 0 := by
    funext p; cases p.1.transitions.find? _ <;> rfl
  rwa [heq] at hres

/-- Polynomial-time computability of `checkPowEq`. -/
theorem computableInPolyTime_checkPowEq :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ checkPowEq p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encBool := by
  unfold checkPowEq
  let encT := encPair encNat (encPair encNat encNat)
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.1) encT encNat := fst _ _
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.2.1) encT encNat :=
    (fst encNat encNat).comp (snd _ _)
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.2.2) encT encNat :=
    (snd encNat encNat).comp (snd _ _)
  have hszU : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ Nat.size p.2.2) encT encUnary :=
    ComputableInPolyTime.binary_size.comp hm
  have hszB : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ Nat.size p.2.2) encT encNat :=
    ComputableInPolyTime.unary_to_binary.comp hszU
  have hmin : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ ↦ min p.2.1 (Nat.size p.2.2)) encT encUnary := by
    simpa only [min_comm] using ComputableInPolyTime.binary_min_unary' hszU hk
  have hpow : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ ↦ p.1 ^ min p.2.1 (Nat.size p.2.2)) encT encNat :=
    ComputableInPolyTime.binary_pow' hn hmin
  have hc0 := ComputableInPolyTime.beq hn (ComputableInPolyTime.const 0)
  have hc1 := ComputableInPolyTime.beq hn (ComputableInPolyTime.const 1)
  have hbr0 := pt_or
    (pt_and (ComputableInPolyTime.beq hk (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.beq hm (ComputableInPolyTime.const 1)))
    (pt_and (ComputableInPolyTime.binary_pos.comp hk)
      (ComputableInPolyTime.beq hm (ComputableInPolyTime.const 0)))
  have hbr1 := ComputableInPolyTime.beq hm (ComputableInPolyTime.const 1)
  have hbr2 := pt_and (ComputableInPolyTime.binary_le' hk hszB)
    (ComputableInPolyTime.decide_eq' hpow hm)
  exact ComputableInPolyTime.ite' hc0 hbr0 (ComputableInPolyTime.ite' hc1 hbr1 hbr2)

/-- Polynomial-time computability of `EncDFTA.wellFormedBool`. -/
@[fun_prop] theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime wellFormedBool encEncDFTA encBool := by
  unfold wellFormedBool
  have harities : ComputableInPolyTime EncDFTA.arities encEncDFTA (encList encNat) :=
    encEncDFTA_arities_deg.computableInPolyTime
  have haccept : ComputableInPolyTime EncDFTA.accept encEncDFTA encBits :=
    encEncDFTA_accept_deg.computableInPolyTime
  have htrans : ComputableInPolyTime EncDFTA.transitions encEncDFTA (encList encTransition) :=
    encEncDFTA_transitions_deg.computableInPolyTime
  have hlenQ_u : ComputableInPolyTime (fun A : EncDFTA ↦ A.accept.length) encEncDFTA encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp haccept
  have hlenQ_b : ComputableInPolyTime (fun A : EncDFTA ↦ A.accept.length) encEncDFTA encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlenQ_u
  have hlenA_u : ComputableInPolyTime (fun A : EncDFTA ↦ A.arities.length) encEncDFTA encUnary :=
    (ComputableInPolyTime.length (enc := encNat) (encL := encList encNat)).comp harities
  have hlenA_b : ComputableInPolyTime (fun A : EncDFTA ↦ A.arities.length) encEncDFTA encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlenA_u
  have h1 : ComputableInPolyTime (fun A : EncDFTA ↦ A.arities.contains 0) encEncDFTA encBool :=
    ComputableInPolyTime.contains harities (ComputableInPolyTime.const 0)
  have h2 : ComputableInPolyTime (fun A : EncDFTA ↦ decide (0 < A.accept.length))
      encEncDFTA encBool :=
    ComputableInPolyTime.binary_pos.comp hlenQ_b
  have h3 : ComputableInPolyTime
      (fun A : EncDFTA ↦ A.transitions.all fun e ↦
        decide (e.1 < A.arities.length) &&
        decide (e.2.1.length = A.arities.getD e.1 0) &&
        (e.2.1.all fun s ↦ decide (s < A.accept.length)) &&
        decide (e.2.2 < A.accept.length))
      encEncDFTA encBool := by
    refine ComputableInPolyTime.allWithInput htrans ?_
    let encE := encPair encEncDFTA encTransition
    have he1 : ComputableInPolyTime (fun p : EncDFTA × EncTransition ↦ p.2.1) encE encNat :=
      (fst encNat _).comp (snd _ _)
    have heu : ComputableInPolyTime (fun p : EncDFTA × EncTransition ↦ p.2.2.1)
        encE (encList encNat) :=
      (fst (encList encNat) encNat).comp ((snd encNat _).comp (snd _ _))
    have heq : ComputableInPolyTime (fun p : EncDFTA × EncTransition ↦ p.2.2.2) encE encNat :=
      (snd (encList encNat) encNat).comp ((snd encNat _).comp (snd _ _))
    have hlen_u : ComputableInPolyTime (fun p : EncDFTA × EncTransition ↦ p.2.2.1.length)
        encE encNat :=
      (ComputableInPolyTime.length_list_binary encNat).comp heu
    have hget : ComputableInPolyTime
        (fun p : EncDFTA × EncTransition ↦ p.1.arities.getD p.2.1 0) encE encNat :=
      ComputableInPolyTime.listGetD_binary 0 (harities.comp (fst _ _)) he1
    have hall_u : ComputableInPolyTime
        (fun p : EncDFTA × EncTransition ↦ p.2.2.1.all fun s ↦ decide (s < p.1.accept.length))
        encE encBool :=
      ComputableInPolyTime.allWithInput heu
        (ComputableInPolyTime.binary_lt' (snd _ _) (hlenQ_b.comp ((fst _ _).comp (fst _ _))))
    exact pt_and (pt_and (pt_and
      (ComputableInPolyTime.binary_lt' he1 (hlenA_b.comp (fst _ _)))
      (ComputableInPolyTime.decide_eq' hlen_u hget)) hall_u)
      (ComputableInPolyTime.binary_lt' heq (hlenQ_b.comp (fst _ _)))
  have hkeys : ComputableInPolyTime
      (fun A : EncDFTA ↦ A.transitions.map fun e ↦ (e.1, e.2.1))
      encEncDFTA (encList (encPair encNat (encList encNat))) :=
    ComputableInPolyTime.mapWith
      (encP := encBool) (encA := encTransition) (encB := encPair encNat (encList encNat))
      (par := fun _ : EncDFTA ↦ false) (list := EncDFTA.transitions)
      (f := fun p : Bool × EncTransition ↦ (p.2.1, p.2.2.1))
      (((fst encNat _).comp (snd encBool encTransition)).prod
        ((fst (encList encNat) encNat).comp ((snd encNat _).comp (snd encBool encTransition))))
      (ComputableInPolyTime.const false) htrans
  have h4 : ComputableInPolyTime
      (fun A : EncDFTA ↦
        let keys := A.transitions.map fun e ↦ (e.1, e.2.1)
        keys.all fun k ↦ decide (keys.count k ≤ 1))
      encEncDFTA encBool := by
    refine ComputableInPolyTime.allWithInput hkeys ?_
    let encK := encPair encNat (encList encNat)
    have hfilt : ComputableInPolyTime
        (fun p : EncDFTA × (ℕ × List ℕ) ↦
          (p.1.transitions.map fun e ↦ (e.1, e.2.1)).filter fun x ↦ x == p.2)
        (encPair encEncDFTA encK) (encList encK) :=
      ComputableInPolyTime.filterWithInput (hkeys.comp (fst _ _))
        (ComputableInPolyTime.beq (snd (encPair encEncDFTA encK) encK)
          ((snd encEncDFTA encK).comp (fst (encPair encEncDFTA encK) encK)))
    have hlen : ComputableInPolyTime
        (fun p : EncDFTA × (ℕ × List ℕ) ↦
          ((p.1.transitions.map fun e ↦ (e.1, e.2.1)).filter fun x ↦ x == p.2).length)
        (encPair encEncDFTA encK) encUnary :=
      (ComputableInPolyTime.length (enc := encK) (encL := encList encK)).comp hfilt
    have hle := ComputableInPolyTime.unary_le' hlen (ComputableInPolyTime.const 1)
    have heq : (fun p : EncDFTA × (ℕ × List ℕ) ↦
          decide ((p.1.transitions.map fun e ↦ (e.1, e.2.1)).count p.2 ≤ 1)) =
        fun p ↦ decide (((p.1.transitions.map fun e ↦ (e.1, e.2.1)).filter
          fun x ↦ x == p.2).length ≤ 1) := by
      funext ⟨A, k⟩
      rw [List.count_eq_length_filter]
    rwa [heq]
  have h5 : ComputableInPolyTime
      (fun A : EncDFTA ↦
        (List.range A.arities.length).all fun f ↦
          checkPowEq A.accept.length (A.arities.getD f 0)
            (A.transitions.filter fun e ↦ e.1 == f).length)
      encEncDFTA encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hlenA_u) ?_
    let encF := encPair encEncDFTA encUnary
    have hf_bin : ComputableInPolyTime (fun p : EncDFTA × ℕ ↦ p.2) encF encNat :=
      ComputableInPolyTime.unary_to_binary.comp (snd _ _)
    have har : ComputableInPolyTime (fun p : EncDFTA × ℕ ↦ p.1.arities.getD p.2 0) encF encNat :=
      ComputableInPolyTime.listGetDWithInput (harities.comp (fst _ _)) (snd _ _) 0
    have hfilt : ComputableInPolyTime
        (fun p : EncDFTA × ℕ ↦ p.1.transitions.filter fun e ↦ e.1 == p.2)
        encF (encList encTransition) :=
      ComputableInPolyTime.filterWithInput (htrans.comp (fst _ _))
        (ComputableInPolyTime.beq
          ((fst encNat _).comp (snd encF encTransition))
          (hf_bin.comp (fst encF encTransition)))
    have hcnt : ComputableInPolyTime
        (fun p : EncDFTA × ℕ ↦ (p.1.transitions.filter fun e ↦ e.1 == p.2).length) encF encNat :=
      (ComputableInPolyTime.length_list_binary encTransition).comp hfilt
    exact computableInPolyTime_checkPowEq.comp
      ((hlenQ_b.comp (fst _ _)).prod (har.prod hcnt))
  exact pt_and (pt_and (pt_and (pt_and h1 h2) h3) h4) h5

/-! ### Semantic bridge from `EncDFTA` / `EncTerm` / `EncTRS` to `DFTA` / `Term` / `TRS` -/

/-- The ranked signature determined by `A.arities`. -/
abbrev toSignature (A : EncDFTA) : Signature.{0} where
  Symbol := Fin A.arities.length
  arity f := A.arities[f]

theorem toSignature_arity_eq_getD (A : EncDFTA) (f : A.toSignature.Symbol) :
    A.toSignature.arity f = A.arities.getD f.val 0 := by
  simp [List.getD_eq_getElem?_getD, f.isLt]

theorem hasConstant_toSignature {A : EncDFTA} (hA : A.WellFormed) :
    A.toSignature.HasConstant := by
  rw [Signature.hasConstant_iff]
  rcases List.mem_iff_getElem.1 hA.hasZero with ⟨c, hc, hval⟩
  exact ⟨⟨c, hc⟩, hval⟩

/-- Semantic bottom-up DFTA over `A.toSignature` with state space `Fin A.accept.length`. -/
@[expose] def toDFTA (A : EncDFTA) (hpos : 0 < A.accept.length) :
    DFTA A.toSignature (Fin A.accept.length) where
  accept := { q | A.accept[q] = true }
  delta f u :=
    ⟨A.lookupDelta f.val (List.ofFn fun i ↦ (u i).val) % A.accept.length,
     Nat.mod_lt _ hpos⟩

theorem toDFTA_delta_val {A : EncDFTA} (hA : A.WellFormed) (f : A.toSignature.Symbol)
    (u : Fin (A.toSignature.arity f) → Fin A.accept.length) :
    ((A.toDFTA hA.accept_pos).delta f u).val =
      A.lookupDelta f.val (List.ofFn fun i ↦ (u i).val) := by
  have hu : (List.ofFn fun i ↦ (u i).val).length = A.arities.getD f.val 0 := by
    simp [toSignature, List.getD_eq_getElem?_getD, f.isLt]
  have hsu : ∀ s ∈ (List.ofFn fun i ↦ (u i).val), s < A.accept.length := by
    intro s hs
    simp only [List.mem_ofFn] at hs
    rcases hs with ⟨i, rfl⟩
    exact (u i).isLt
  have hlt := (lookupDelta_spec hA f.isLt hu hsu).2
  exact Nat.mod_eq_of_lt hlt

end EncDFTA

namespace EncTerm

/-- Well-formedness of an `EncTerm` with respect to an `EncDFTA`'s signature. -/
def WellFormed (A : EncDFTA) (t : EncTerm) : Prop :=
  ∀ tok ∈ t.toTokens,
    tok.1 = true → tok.2.1 < A.arities.length ∧ tok.2.2 = A.arities.getD tok.2.1 0

/-- Polynomial-time Boolean check for `EncTerm.WellFormed`. -/
@[expose] def wellFormedBool (A : EncDFTA) (t : EncTerm) : Bool :=
  t.toTokens.all fun tok ↦
    !tok.1 || (decide (tok.2.1 < A.arities.length) && decide (tok.2.2 = A.arities.getD tok.2.1 0))

theorem wellFormedBool_eq_true_iff (A : EncDFTA) (t : EncTerm) :
    t.wellFormedBool A = true ↔ t.WellFormed A := by
  simp only [wellFormedBool, WellFormed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h tok htok ht
    rcases h tok htok with hf | hgood
    · simp [ht] at hf
    · exact hgood
  · intro h tok htok
    cases hb : tok.1
    · exact Or.inl rfl
    · exact Or.inr (h tok htok hb)

theorem wellFormed_app_iff (A : EncDFTA) (f : ℕ) (args : List EncTerm) :
    (EncTerm.app f args).WellFormed A ↔
      f < A.arities.length ∧ args.length = A.arities.getD f 0 ∧
        ∀ a ∈ args, a.WellFormed A := by
  simp only [WellFormed, toTokens_app, List.mem_append, List.mem_flatMap, List.mem_singleton]
  constructor
  · intro h
    have hroot := h (true, f, args.length) (Or.inr rfl) rfl
    exact ⟨hroot.1, hroot.2, fun a ha tok htok ↦ h tok (Or.inl ⟨a, ha, htok⟩)⟩
  · rintro ⟨hf, hlen, hargs⟩ tok (⟨a, ha, htok⟩ | rfl) ht
    · exact hargs a ha tok htok ht
    · exact ⟨hf, hlen⟩

theorem wellFormed_var (A : EncDFTA) (x : ℕ) : (EncTerm.var x).WellFormed A := by
  intro tok htok ht
  rw [toTokens_var, List.mem_singleton] at htok
  subst htok; cases ht

@[fun_prop] theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime (fun p : EncDFTA × EncTerm ↦ p.2.wellFormedBool p.1)
      (encPair encEncDFTA EncTerm.enc) encBool := by
  unfold wellFormedBool
  refine ComputableInPolyTime.allWithInput
    (computableInPolyTime_toTokens.comp (snd _ _)) ?_
  let encQ := encPair (encPair encEncDFTA EncTerm.enc) encToken
  have harities : ComputableInPolyTime (fun q : (EncDFTA × EncTerm) × TermToken ↦ q.1.1.arities)
      encQ (encList encNat) :=
    encEncDFTA_arities_deg.computableInPolyTime.comp ((fst _ _).comp (fst _ _))
  have hlen : ComputableInPolyTime
      (fun q : (EncDFTA × EncTerm) × TermToken ↦ q.1.1.arities.length) encQ encNat :=
    (ComputableInPolyTime.length_list_binary encNat).comp harities
  have htok1 : ComputableInPolyTime (fun q : (EncDFTA × EncTerm) × TermToken ↦ q.2.1)
      encQ encBool :=
    (fst encBool _).comp (snd _ _)
  have htokF : ComputableInPolyTime (fun q : (EncDFTA × EncTerm) × TermToken ↦ q.2.2.1)
      encQ encNat :=
    (fst encNat encNat).comp ((snd encBool _).comp (snd _ _))
  have htokK : ComputableInPolyTime (fun q : (EncDFTA × EncTerm) × TermToken ↦ q.2.2.2)
      encQ encNat :=
    (snd encNat encNat).comp ((snd encBool _).comp (snd _ _))
  have hget : ComputableInPolyTime
      (fun q : (EncDFTA × EncTerm) × TermToken ↦ q.1.1.arities.getD q.2.2.1 0) encQ encNat :=
    ComputableInPolyTime.listGetD_binary 0 harities htokF
  exact pt_or (pt_not htok1)
    (pt_and (ComputableInPolyTime.binary_lt' htokF hlen)
      (ComputableInPolyTime.decide_eq' htokK hget))

/-- Convert a well-formed `EncTerm` into a semantic `Term A.toSignature ℕ`. -/
@[expose] def toTerm (A : EncDFTA) : (t : EncTerm) → t.WellFormed A → Term A.toSignature ℕ
  | .var x, _ => .var x
  | .app f args, h =>
    let hf : f < A.arities.length := ((wellFormed_app_iff A f args).1 h).1
    let sym : A.toSignature.Symbol := (⟨f, hf⟩ : Fin A.arities.length)
    let hlen : args.length = A.toSignature.arity sym := by
      have := ((wellFormed_app_iff A f args).1 h).2.1
      simpa [EncDFTA.toSignature, sym, List.getD_eq_getElem?_getD, hf] using this
    .app sym fun i ↦
      (args[i.val]'(by rw [hlen]; exact i.isLt)).toTerm A
        (((wellFormed_app_iff A f args).1 h).2.2 _ (List.getElem_mem _))
termination_by t => t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem (show i.val < args.length by
    rw [hlen]; exact i.isLt))
  simp_wf
  omega

theorem toTerm_var (A : EncDFTA) (x : ℕ) (h : (EncTerm.var x).WellFormed A) :
    (EncTerm.var x).toTerm A h = Term.var x := by
  rw [toTerm]

theorem toTerm_app (A : EncDFTA) (f : ℕ) (args : List EncTerm)
    (h : (EncTerm.app f args).WellFormed A) :
    let hf : f < A.arities.length := ((wellFormed_app_iff A f args).1 h).1
    let sym : A.toSignature.Symbol := (⟨f, hf⟩ : Fin A.arities.length)
    let hlen : args.length = A.toSignature.arity sym := by
      have := ((wellFormed_app_iff A f args).1 h).2.1
      simpa [EncDFTA.toSignature, sym, List.getD_eq_getElem?_getD, hf] using this
    (EncTerm.app f args).toTerm A h =
      Term.app sym fun i ↦
        (args[i.val]'(by rw [hlen]; exact i.isLt)).toTerm A
          (((wellFormed_app_iff A f args).1 h).2.2 _ (List.getElem_mem _)) := by
  rw [toTerm]

theorem varList_toTerm (A : EncDFTA) (t : EncTerm) (h : t.WellFormed A) :
    (t.toTerm A h).varList = t.varList := by
  induction t using EncTerm.rec
      (motive_2 := fun args ↦ ∀ (hargs : ∀ a ∈ args, a.WellFormed A),
        ((List.finRange args.length).flatMap fun i ↦
          (args[i.val].toTerm A (hargs _ (List.getElem_mem _))).varList) =
        args.flatMap EncTerm.varList) with
  | var x => simp [toTerm_var, varList_var]
  | app f args ih =>
    rcases (wellFormed_app_iff A f args).1 h with ⟨hf, hlen, hargs⟩
    let sym : A.toSignature.Symbol := (⟨f, hf⟩ : Fin A.arities.length)
    have hlen' : args.length = A.toSignature.arity sym := by
      simpa [EncDFTA.toSignature, sym, List.getD_eq_getElem?_getD, hf] using hlen
    rw [toTerm_app, Term.varList_app, varList_app, ← ih hargs]
    have hcast : ∀ (n : ℕ) (hn : args.length = n),
        ((List.finRange n).flatMap fun i ↦
          (args[i.val]'(hn ▸ i.isLt)).toTerm A (hargs _ (List.getElem_mem _)) |>.varList) =
        ((List.finRange args.length).flatMap fun i ↦
          (args[i.val].toTerm A (hargs _ (List.getElem_mem _))).varList) := by
      rintro _ rfl; rfl
    exact hcast (A.toSignature.arity sym) hlen'
  | nil => rfl
  | cons a l iha ihl =>
    simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [iha _, ihl fun x hx ↦ by simp_all]

theorem size_toTerm (A : EncDFTA) (t : EncTerm) (h : t.WellFormed A) :
    (t.toTerm A h).size = t.size := by
  induction t using EncTerm.rec
      (motive_2 := fun args ↦ ∀ (hargs : ∀ a ∈ args, a.WellFormed A),
        (∑ i : Fin args.length, (args[i.val].toTerm A (hargs _ (List.getElem_mem _))).size) =
        (args.map EncTerm.size).sum) with
  | var x => simp [toTerm_var, size_var]
  | app f args ih =>
    rcases (wellFormed_app_iff A f args).1 h with ⟨hf, hlen, hargs⟩
    let sym : A.toSignature.Symbol := (⟨f, hf⟩ : Fin A.arities.length)
    have hlen' : args.length = A.toSignature.arity sym := by
      simpa [EncDFTA.toSignature, sym, List.getD_eq_getElem?_getD, hf] using hlen
    rw [toTerm_app, Term.size_app, size_app]
    congr 1
    rw [← ih hargs]
    have hcast : ∀ (n : ℕ) (hn : args.length = n),
        (∑ i : Fin n, ((args[i.val]'(hn ▸ i.isLt)).toTerm A
          (hargs _ (List.getElem_mem _))).size) =
        (∑ i : Fin args.length,
          (args[i.val].toTerm A (hargs _ (List.getElem_mem _))).size) := by
      rintro _ rfl; rfl
    exact hcast (A.toSignature.arity sym) hlen'
  | nil => simp
  | cons a l iha ihl =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 1
    · exact iha _
    · exact ihl fun x hx ↦ by simp_all

theorem isGround_toTerm_iff (A : EncDFTA) (t : EncTerm) (h : t.WellFormed A) :
    (t.toTerm A h).IsGround ↔ t.IsGround := by
  rw [Term.isGround_iff, IsGround, varList_toTerm]

theorem isLinear_toTerm_iff (A : EncDFTA) (t : EncTerm) (h : t.WellFormed A) :
    (t.toTerm A h).IsLinear ↔ t.IsLinear := by
  rw [Term.isLinear_iff, IsLinear, varList_toTerm]

/-- Convert any semantic `Term A.toSignature ℕ` back into a well-formed `EncTerm`. -/
@[expose] def ofTerm (A : EncDFTA) : Term A.toSignature ℕ → EncTerm
  | .var x => .var x
  | .app f args => .app f.val (List.ofFn fun i ↦ ofTerm A (args i))

theorem ofTerm_wellFormed (A : EncDFTA) (t : Term A.toSignature ℕ) :
    (ofTerm A t).WellFormed A := by
  induction t with
  | var x =>
    intro tok htok ht
    rw [ofTerm, toTokens_var, List.mem_singleton] at htok
    subst htok; simp at ht
  | app f args ih =>
    rw [ofTerm, wellFormed_app_iff]
    refine ⟨f.isLt, ?_, fun a ha ↦ ?_⟩
    · simp [EncDFTA.toSignature, List.getD_eq_getElem?_getD, f.isLt]
    · simp only [List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      exact ih i

theorem toTerm_ofTerm (A : EncDFTA) (t : Term A.toSignature ℕ) :
    (ofTerm A t).toTerm A (ofTerm_wellFormed A t) = t := by
  induction t with
  | var x => simp only [ofTerm, toTerm_var]
  | app f args ih =>
    rcases f with ⟨f, hf⟩
    simp only [ofTerm, toTerm_app]
    congr 1; funext i
    have hget : (List.ofFn fun j ↦ ofTerm A (args j))[i.val]'(by simp) = ofTerm A (args i) := by
      simp
    generalize_proofs _ h1 h2
    have heq : (List.ofFn fun j ↦ ofTerm A (args j))[i.val]'h1 = ofTerm A (args i) := hget
    revert h2
    rw [heq]
    intro _
    exact ih i

end EncTerm

/-- Well-formedness of an `EncTRS` relative to an `EncDFTA`. -/
def EncTRS.WellFormed (A : EncDFTA) (R : EncTRS) : Prop :=
  ∀ r ∈ R, r.lhs.WellFormed A ∧ r.rhs.WellFormed A

theorem EncTRS.wellFormed_iff (A : EncDFTA) (R : EncTRS) :
    EncTRS.WellFormed A R ↔ ∀ r ∈ R, r.lhs.WellFormed A ∧ r.rhs.WellFormed A := Iff.rfl

theorem EncTRS.WellFormed.mem_lhs {A : EncDFTA} {R : EncTRS} (hR : EncTRS.WellFormed A R)
    {r : EncRule} (hr : r ∈ R) : r.lhs.WellFormed A :=
  (hR r hr).1

theorem EncTRS.WellFormed.mem_rhs {A : EncDFTA} {R : EncTRS} (hR : EncTRS.WellFormed A R)
    {r : EncRule} (hr : r ∈ R) : r.rhs.WellFormed A :=
  (hR r hr).2

/-- Boolean validator for `EncTRS.WellFormed`. -/
@[expose] def EncTRS.wellFormedBool (A : EncDFTA) (R : EncTRS) : Bool :=
  R.all fun r ↦ r.lhs.wellFormedBool A && r.rhs.wellFormedBool A

theorem EncTRS.wellFormedBool_eq_true_iff (A : EncDFTA) (R : EncTRS) :
    EncTRS.wellFormedBool A R = true ↔ EncTRS.WellFormed A R := by
  simp only [EncTRS.wellFormedBool, EncTRS.WellFormed, List.all_eq_true, Bool.and_eq_true,
    EncTerm.wellFormedBool_eq_true_iff]

@[fun_prop] theorem EncTRS.computableInPolyTime_wellFormedBool :
    ComputableInPolyTime (fun p : EncDFTA × EncTRS ↦ EncTRS.wellFormedBool p.1 p.2)
      (encPair encEncDFTA encEncTRS) encBool := by
  unfold EncTRS.wellFormedBool
  refine ComputableInPolyTime.allWithInput (snd encEncDFTA encEncTRS) ?_
  let encQ := encPair (encPair encEncDFTA encEncTRS) encEncRule
  have hA : ComputableInPolyTime (fun q : (EncDFTA × EncTRS) × EncRule ↦ q.1.1) encQ encEncDFTA :=
    (fst encEncDFTA encEncTRS).comp (fst (encPair encEncDFTA encEncTRS) encEncRule)
  have hlhs : ComputableInPolyTime (fun q : (EncDFTA × EncTRS) × EncRule ↦ q.2.lhs)
      encQ EncTerm.enc :=
    encEncRule_lhs_deg.computableInPolyTime.comp (snd (encPair encEncDFTA encEncTRS) encEncRule)
  have hrhs : ComputableInPolyTime (fun q : (EncDFTA × EncTRS) × EncRule ↦ q.2.rhs)
      encQ EncTerm.enc :=
    encEncRule_rhs_deg.computableInPolyTime.comp (snd (encPair encEncDFTA encEncTRS) encEncRule)
  exact pt_and (EncTerm.computableInPolyTime_wellFormedBool.comp (hA.prod hlhs))
    (EncTerm.computableInPolyTime_wellFormedBool.comp (hA.prod hrhs))

/-- Convert a well-formed `EncTRS` into a semantic `TRS A.toSignature ℕ`. -/
def EncTRS.toTRS (A : EncDFTA) (R : EncTRS) (hR : EncTRS.WellFormed A R) :
    TRS A.toSignature ℕ :=
  { rwRule | ∃ (r : EncRule) (hr : r ∈ R),
      rwRule = ⟨r.lhs.toTerm A (hR.mem_lhs hr), r.rhs.toTerm A (hR.mem_rhs hr)⟩ }

theorem EncTRS.mem_toTRS_iff (A : EncDFTA) (R : EncTRS) (hR : EncTRS.WellFormed A R)
    (rwRule : RewriteRule A.toSignature ℕ) :
    rwRule ∈ EncTRS.toTRS A R hR ↔
      ∃ (r : EncRule) (hr : r ∈ R),
        rwRule = ⟨r.lhs.toTerm A (hR.mem_lhs hr), r.rhs.toTerm A (hR.mem_rhs hr)⟩ := Iff.rfl

/-! ### Stack-based postfix evaluation of `EncTerm` on `EncDFTA` -/

namespace EncDFTA

/-- Look up variable `x` in an association list `assign : List (ℕ × ℕ)` (default `0`). -/
@[expose] def lookupAssign (assign : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  match assign.find? (fun p ↦ p.1 == x) with
  | some p => p.2
  | none => 0

theorem lookupAssign_eq_of_find?_eq_some {assign : List (ℕ × ℕ)} {x : ℕ} {p : ℕ × ℕ}
    (h : assign.find? (fun p ↦ p.1 == x) = some p) : lookupAssign assign x = p.2 := by
  simp [lookupAssign, h]

/-- One stack step of evaluating a postfix `TermToken` on `A` under variable assignment `assign`. -/
@[expose] def evalTokenStep (A : EncDFTA) (assign : List (ℕ × ℕ))
    (stack : List ℕ) (tok : TermToken) : List ℕ :=
  if !tok.1 then
    lookupAssign assign tok.2.1 :: stack
  else
    let k := min tok.2.2 stack.length
    let args := (stack.take k).reverse
    let q := A.lookupDelta tok.2.1 args
    q :: stack.drop k

/-- Evaluate an `EncTerm` on `A` under assignment `assign : List (ℕ × ℕ)`. -/
@[expose] def evalTermState (A : EncDFTA) (assign : List (ℕ × ℕ)) (t : EncTerm) : ℕ :=
  (t.toTokens.foldl (A.evalTokenStep assign) []).headD 0

private theorem foldl_evalTokenStep_toTokens {A : EncDFTA} (hA : A.WellFormed)
    (assign : List (ℕ × ℕ))
    (hassign : ∀ p ∈ assign, p.2 < A.accept.length)
    (t : EncTerm) (ht : t.WellFormed A) :
    ∀ stack : List ℕ,
      t.toTokens.foldl (A.evalTokenStep assign) stack =
        ((A.toDFTA hA.accept_pos).evalTerm (t.toTerm A ht)
          (fun x ↦ ⟨lookupAssign assign x % A.accept.length, Nat.mod_lt _ hA.accept_pos⟩)).val ::
            stack := by
  induction t using EncTerm.rec
      (motive_2 := fun args ↦ ∀ (hargs : ∀ a ∈ args, a.WellFormed A) (stack : List ℕ),
        (args.flatMap EncTerm.toTokens).foldl (A.evalTokenStep assign) stack =
          (args.attach.map fun ⟨a, ha⟩ ↦
            ((A.toDFTA hA.accept_pos).evalTerm (a.toTerm A (hargs a ha))
              (fun x ↦ ⟨lookupAssign assign x % A.accept.length,
                Nat.mod_lt _ hA.accept_pos⟩)).val).reverse ++ stack) with
  | var x =>
    intro stack
    simp only [EncTerm.toTokens_var, List.foldl_cons, List.foldl_nil, evalTokenStep,
      Bool.not_false, ↓reduceIte, EncTerm.toTerm_var, DFTA.evalTerm_var]
    have hlt : lookupAssign assign x < A.accept.length := by
      unfold lookupAssign
      cases hfind : assign.find? (fun p ↦ p.1 == x) with
      | none => exact hA.accept_pos
      | some p => exact hassign p (List.mem_of_find?_eq_some hfind)
    rw [Nat.mod_eq_of_lt hlt]
  | app f args ih =>
    intro stack
    rcases (EncTerm.wellFormed_app_iff A f args).1 ht with ⟨hf, hlen, hargs⟩
    have hlen' : args.length = A.arities[f]'hf := by
      simpa [List.getD_eq_getElem?_getD, hf] using hlen
    rw [EncTerm.toTokens_app, List.foldl_append, ih hargs stack, List.foldl_cons, List.foldl_nil]
    simp only [evalTokenStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let vals : List ℕ := args.attach.map fun ⟨a, ha⟩ ↦
      ((A.toDFTA hA.accept_pos).evalTerm (a.toTerm A (hargs a ha))
        (fun x ↦ ⟨lookupAssign assign x % A.accept.length, Nat.mod_lt _ hA.accept_pos⟩)).val
    have hvals_len : vals.length = args.length := by simp [vals]
    have hmin : min args.length (vals.reverse ++ stack).length = args.length := by
      rw [List.length_append, List.length_reverse, hvals_len]
      exact Nat.min_eq_left (Nat.le_add_right _ _)
    have htake : ((vals.reverse ++ stack).take args.length).reverse = vals := by
      rw [← hvals_len, ← List.length_reverse (as := vals), List.take_left, List.reverse_reverse]
    have hdrop : (vals.reverse ++ stack).drop args.length = stack := by
      rw [← hvals_len, ← List.length_reverse (as := vals), List.drop_left]
    rw [hmin, htake, hdrop]
    congr 1
    rw [EncTerm.toTerm_app, DFTA.evalTerm_app, toDFTA_delta_val hA]
    congr 1
    apply List.ext_getElem
    · simp [vals, hlen']
    · intro i hi₁ hi₂
      simp only [vals, List.getElem_map, List.getElem_attach, List.getElem_ofFn]
  | nil => simp
  | cons a l iha ihl =>
    rw [List.flatMap_cons, List.foldl_append, iha (by simp_all) _, ihl (fun x hx ↦ by simp_all)]
    simp [List.reverse_cons, List.append_assoc]

/-- Exact agreement of `evalTermState` with semantic `DFTA.evalTerm` on `A.toDFTA`. -/
theorem evalTermState_eq_evalTerm {A : EncDFTA} (hA : A.WellFormed)
    (assign : List (ℕ × ℕ)) (hassign : ∀ p ∈ assign, p.2 < A.accept.length)
    (t : EncTerm) (ht : t.WellFormed A) :
    A.evalTermState assign t =
      ((A.toDFTA hA.accept_pos).evalTerm (t.toTerm A ht)
        (fun x ↦ ⟨lookupAssign assign x % A.accept.length, Nat.mod_lt _ hA.accept_pos⟩)).val := by
  rw [evalTermState, foldl_evalTokenStep_toTokens hA assign hassign t ht []]
  rfl

private theorem lookupAssign_bound (assign : List (ℕ × ℕ)) (x : ℕ) :
    (encNat (lookupAssign assign x)).length ≤
      (encList (encPair encNat encNat) assign).length + 1 := by
  unfold lookupAssign
  cases hfind : assign.find? (fun p ↦ p.1 == x) with
  | none =>
    change (encNat 0).length ≤ _
    have h0 : (encNat 0).length = 0 := rfl
    omega
  | some p =>
    change (encNat p.2).length ≤ _
    have hmem := List.mem_of_find?_eq_some hfind
    have h1 := SizedListEncoding.length_elem_le (encA := encPair encNat encNat)
      (encL := encList (encPair encNat encNat)) assign p hmem
    have h2 : (encNat p.2).length ≤ (encPair encNat encNat p).length := by
      simp only [length_encPair]; omega
    omega

private theorem lookupDelta_bound (A : EncDFTA) (f : ℕ) (args : List ℕ) :
    (encNat (A.lookupDelta f args)).length ≤ (encEncDFTA A).length + 1 := by
  unfold lookupDelta
  cases hfind : A.transitions.find? (fun e ↦ decide (e.1 = f ∧ e.2.1 = args)) with
  | none =>
    change (encNat 0).length ≤ _
    have h0 : (encNat 0).length = 0 := rfl
    omega
  | some e =>
    change (encNat e.2.2).length ≤ _
    have hmem := List.mem_of_find?_eq_some hfind
    have h1 := SizedListEncoding.length_elem_le (encA := encTransition)
      (encL := encList encTransition) A.transitions e hmem
    have h2 : (encNat e.2.2).length ≤ (encTransition e).length := by
      simp only [encTransition, length_encPair]; omega
    have h3 : (encList encTransition A.transitions).length ≤ (encEncDFTA A).length :=
      encEncDFTA_transitions_length_le A
    omega

private theorem length_encList_nat_le (l : List ℕ) (M : ℕ)
    (h : ∀ x ∈ l, (encNat x).length ≤ M) :
    (encList encNat l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil =>
    have h0 : encList encNat [] = [] := rfl
    simp [h0]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

/-- Polynomial-time computability of `lookupAssign`. -/
@[fun_prop] theorem computableInPolyTime_lookupAssign :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ lookupAssign p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold lookupAssign
  let encA := encPair (encList (encPair encNat encNat)) encNat
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ ↦ p.1.find? (fun q ↦ q.1 == p.2))
      encA (encOption (encPair encNat encNat)) :=
    ComputableInPolyTime.findWithInput (fst _ _)
      (ComputableInPolyTime.beq
        ((fst encNat encNat).comp (snd encA (encPair encNat encNat)))
        ((snd (encList (encPair encNat encNat)) encNat).comp (fst encA (encPair encNat encNat))))
  have hbody : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ p.2.2)
      (encPair encA (encPair encNat encNat)) encNat :=
    (snd encNat encNat).comp (snd encA (encPair encNat encNat))
  have hres := ComputableInPolyTime.optionElimWithInput (body := fun _ q ↦ q.2)
    hfind (ComputableInPolyTime.const 0) hbody
  have heq : (fun p : List (ℕ × ℕ) × ℕ ↦
        Option.elim (p.1.find? (fun q ↦ q.1 == p.2)) 0 (fun q ↦ q.2)) =
      fun p ↦ match p.1.find? (fun q ↦ q.1 == p.2) with
        | some q => q.2
        | none => 0 := by
    funext p; cases p.1.find? _ <;> rfl
  rwa [heq] at hres

/-- Polynomial-time computability of `EncDFTA.evalTermState`. -/
@[fun_prop] theorem computableInPolyTime_evalTermState :
    ComputableInPolyTime
      (fun p : (EncDFTA × List (ℕ × ℕ)) × EncTerm ↦ p.1.1.evalTermState p.1.2 p.2)
      (encPair (encPair encEncDFTA (encList (encPair encNat encNat))) EncTerm.enc) encNat := by
  unfold evalTermState
  let encP := encPair encEncDFTA (encList (encPair encNat encNat))
  let encIn := encPair encP EncTerm.enc
  have hstep : ComputableInPolyTime
      (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        q.1.1.1.evalTokenStep q.1.1.2 q.1.2 q.2)
      (encPair (encPair encP (encList encNat)) encToken) (encList encNat) := by
    unfold evalTokenStep
    let encS := encPair (encPair encP (encList encNat)) encToken
    have hA : ComputableInPolyTime (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        q.1.1.1) encS encEncDFTA :=
      (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hAs : ComputableInPolyTime (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        q.1.1.2) encS (encList (encPair encNat encNat)) :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hSt : ComputableInPolyTime (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        q.1.2) encS (encList encNat) :=
      (snd _ _).comp (fst _ _)
    have hT1 : ComputableInPolyTime (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        q.2.1) encS encBool :=
      (fst encBool _).comp (snd _ _)
    have hT21 : ComputableInPolyTime (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        q.2.2.1) encS encNat :=
      (fst encNat encNat).comp ((snd encBool _).comp (snd _ _))
    have hT22 : ComputableInPolyTime (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        q.2.2.2) encS encNat :=
      (snd encNat encNat).comp ((snd encBool _).comp (snd _ _))
    have hlen : ComputableInPolyTime (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        q.1.2.length) encS encUnary :=
      (ComputableInPolyTime.length (enc := encNat) (encL := encList encNat)).comp hSt
    have hk : ComputableInPolyTime (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        min q.2.2.2 q.1.2.length) encS encUnary := by
      simpa only [min_comm] using ComputableInPolyTime.binary_min_unary' hlen hT22
    have htake : ComputableInPolyTime (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        (q.1.2.take (min q.2.2.2 q.1.2.length)).reverse) encS (encList encNat) :=
      (ComputableInPolyTime.listReverse encNat).comp
        (ComputableInPolyTime.listTakeWithInput hSt hk)
    have hdrop : ComputableInPolyTime (fun q : ((EncDFTA × List (ℕ × ℕ)) × List ℕ) × TermToken ↦
        q.1.2.drop (min q.2.2.2 q.1.2.length)) encS (encList encNat) :=
      ComputableInPolyTime.listDropWithInput hSt hk
    have hlu := computableInPolyTime_lookupAssign.comp (hAs.prod hT21)
    have hld := computableInPolyTime_lookupDelta.comp (hA.prod (hT21.prod htake))
    have hbrT := (ComputableInPolyTime.cons encNat).comp (hlu.prod hSt)
    have hbrF := (ComputableInPolyTime.cons encNat).comp (hld.prod hdrop)
    exact ComputableInPolyTime.ite' (pt_not hT1) hbrT hbrF
  have hfold : ComputableInPolyTime
      (fun p : (EncDFTA × List (ℕ × ℕ)) × EncTerm ↦
        p.2.toTokens.foldl (p.1.1.evalTokenStep p.1.2) [])
      encIn (encList encNat) := by
    let B : ((EncDFTA × List (ℕ × ℕ)) × EncTerm) → ℕ := fun p ↦
      (encIn p).length * (2 * ((encIn p).length + 1) + 1)
    have hB : PolyBounded (fun p ↦ (encIn p).length) B := by
      refine PolyBounded.of_forall_le 4 2 fun p ↦ ?_
      dsimp only [B]
      nlinarith
    refine ComputableInPolyTime.foldlWith (encP := encP) (encA := encToken)
      (encB := encList encNat) (encL := encList encToken)
      (par := fun p : (EncDFTA × List (ℕ × ℕ)) × EncTerm ↦ p.1)
      (list := fun p : (EncDFTA × List (ℕ × ℕ)) × EncTerm ↦ p.2.toTokens)
      (init := fun _ : (EncDFTA × List (ℕ × ℕ)) × EncTerm ↦ [])
      (step := fun par st tok ↦ par.1.evalTokenStep par.2 st tok)
      (fst encP EncTerm.enc) (EncTerm.computableInPolyTime_toTokens.comp (snd encP EncTerm.enc))
      (ComputableInPolyTime.const []) hstep hB ?_
    intro p i hi
    have hinv : ∀ (l : List TermToken),
        (l.foldl (p.1.1.evalTokenStep p.1.2) []).length ≤ l.length ∧
        ∀ x ∈ l.foldl (p.1.1.evalTokenStep p.1.2) [],
          (encNat x).length ≤ (encIn p).length + 1 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l tok ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases ih with ⟨hlen_ih, hval_ih⟩
        have hA_le : (encEncDFTA p.1.1).length ≤ (encIn p).length := by
          simp only [encIn, encP, length_encPair]; omega
        have hAs_le : (encList (encPair encNat encNat) p.1.2).length ≤ (encIn p).length := by
          simp only [encIn, encP, length_encPair]; omega
        generalize hst : l.foldl (p.1.1.evalTokenStep p.1.2) [] = st at hlen_ih hval_ih ⊢
        unfold evalTokenStep
        split_ifs
        · refine ⟨by simp; omega, fun x hx ↦ ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact (lookupAssign_bound p.1.2 tok.2.1).trans (by omega)
          · exact hval_ih x hx'
        · refine ⟨by simp; omega, fun x hx ↦ ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact (lookupDelta_bound p.1.1 tok.2.1 _).trans (by omega)
          · exact hval_ih x (List.mem_of_mem_drop hx')
    rcases hinv (p.2.toTokens.take i) with ⟨hlen, hval⟩
    have hlen_le : ((p.2.toTokens.take i).foldl (p.1.1.evalTokenStep p.1.2) []).length ≤
        (encIn p).length := by
      have h1 : (p.2.toTokens.take i).length ≤ p.2.toTokens.length := by simp [List.length_take]
      have h2 : p.2.toTokens.length ≤ (EncTerm.enc p.2).length :=
        SizedListEncoding.length_le (encA := encToken) (encL := encList encToken) p.2.toTokens
      have h3 : (EncTerm.enc p.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      omega
    exact (length_encList_nat_le _ ((encIn p).length + 1) hval).trans
      (Nat.mul_le_mul_right _ hlen_le)
  exact (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hfold

end EncDFTA

end Papers.arxiv_2605_07710
