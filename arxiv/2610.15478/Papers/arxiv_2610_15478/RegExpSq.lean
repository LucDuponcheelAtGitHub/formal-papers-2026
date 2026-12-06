module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.ComplexityUtils
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular Expressions with Binary Fixed-Length Wildcards: Shortest Non-Member & `EXPSPACE`-Hardness

This module provides the self-contained formalization of the Stockmeyer–Meyer (1973) regular
expression universality lower bound and doubly-exponential shortest non-member bound used in
Theorem 2 of `arXiv:2610.15478` (`ET-opacity.tex:1579-1600, 1975-1980`):

* `RegexTerm`, `RegExpDNF`, `encRegExpDNF`: union-of-concatenations regular expressions with
  single-letter match (`char`), letter complement (`notChar`), universal Kleene star (`anyStar`),
  and binary-encoded fixed-length wildcards `Σ^k` (`anyPow k`) and `Σ^{< k}` (`anyLt k`).
  (Note: `Σ^{2^m}` is the `m`-fold squaring of `Σ` in regular expressions with squaring.)
* `RegExpDNFNonUniversal`: the non-universality decision problem
  `{ e | ∃ w ∈ Σ*, w ∉ L(e) }`.
* `expBound`, `computableInPolyTime_expBound`, `exists_short_nonmember_of_nonUniversal`:
  every non-universal `e : RegExpDNF` admits a non-member `w ∉ L(e)` of length strictly less than
  `2 ^ (2 ^ expBound e)`, proved via an explicit zero-ε NFA construction and subset-automaton
  pigeonhole.
* `regExpDNFNonUniversal_EXPSPACEHard`: unconditional Stockmeyer–Meyer (1973) `EXPSPACE`-hardness
  of `RegExpDNFNonUniversal` via multi-track broadcasted-summary computation-history encoding of
  arbitrary `2 ^ (n ^ k)`-space deterministic multi-tape Turing machines.
-/

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Part 1: Syntax, Binary-Wildcard Encoding, and Language Semantics -/

/-- Atomic term in a bounded-exponentiation regular expression. -/
inductive RegexTerm : Type
  /-- Single symbol `a`. -/
  | char (a : ℕ)
  /-- Any alphabet symbol other than `a`. -/
  | notChar (a : ℕ)
  /-- Arbitrary word `Σ*`. -/
  | anyStar
  /-- Any word of exact length `k` (`Σ^k`, `k` encoded in binary). -/
  | anyPow (k : ℕ)
  /-- Any word of length strictly less than `k` (`Σ^{< k}`, `k` encoded in binary). -/
  | anyLt (k : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Tuple representation `(tag, unaryArg, binaryArg)` of `RegexTerm`. -/
@[expose] def regexTermToTuple : RegexTerm → ℕ × ℕ × ℕ
  | .char a => (0, a, 0)
  | .notChar a => (1, a, 0)
  | .anyStar => (2, 0, 0)
  | .anyPow k => (3, 0, k)
  | .anyLt k => (4, 0, k)

lemma regexTermToTuple_injective : Function.Injective regexTermToTuple := by
  intro x y h
  cases x <;> cases y <;> simp [regexTermToTuple] at h <;> simp_all

/-- Canonical bitstring encoding of `RegexTerm` (`encUnary` for tags/letters, `encNat` for
wildcard lengths). -/
@[expose] def encRegexTerm : RegexTerm ↪ List Bool :=
  ⟨fun t ↦ encPair encUnary (encPair encUnary encNat) (regexTermToTuple t),
    (encPair _ _).injective.comp regexTermToTuple_injective⟩

/-- Canonical encoding of a concatenation branch `List RegexTerm`. -/
abbrev encRegexBranch : List RegexTerm ↪ List Bool := encList encRegexTerm

/-- Canonical encoding of a list of branches `List (List RegexTerm)`. -/
abbrev encRegexBranchList : List (List RegexTerm) ↪ List Bool := encList encRegexBranch

/-- A regular expression in union-of-concatenations form over alphabet `{0, ..., numChars - 1}`
with binary-encoded fixed-length wildcards. -/
@[ext]
structure RegExpDNF where
  /-- Alphabet size `|Σ|`. -/
  numChars : ℕ
  /-- Disjunction of concatenation branches. -/
  branches : List (List RegexTerm)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bitstring encoding of `RegExpDNF`. -/
enc_structure encRegExpDNF : RegExpDNF where
  numChars : encUnary,
  branches : encRegexBranchList

/-- Matching predicate of a single `RegexTerm` over alphabet `{0, ..., numChars - 1}`. -/
@[expose] def RegexTerm.matches (numChars : ℕ) : RegexTerm → List ℕ → Prop
  | .char a, w => a < numChars ∧ w = [a]
  | .notChar a, w => ∃ b < numChars, b ≠ a ∧ w = [b]
  | .anyStar, w => ∀ b ∈ w, b < numChars
  | .anyPow k, w => w.length = k ∧ ∀ b ∈ w, b < numChars
  | .anyLt k, w => w.length < k ∧ ∀ b ∈ w, b < numChars

/-- Matching predicate of a concatenation branch `List RegexTerm`. -/
@[expose] def branchMatches (numChars : ℕ) : List RegexTerm → List ℕ → Prop
  | [], w => w = []
  | t :: ts, w => ∃ u v, w = u ++ v ∧ t.matches numChars u ∧ branchMatches numChars ts v

/-- Language membership for `RegExpDNF`. -/
@[expose] def RegExpDNF.matches (e : RegExpDNF) (w : List ℕ) : Prop :=
  ∃ B ∈ e.branches, branchMatches e.numChars B w

/-- The non-universality problem for `RegExpDNF`: `e ∈ RegExpDNFNonUniversal` iff there exists
a word `w ∈ {0, ..., e.numChars - 1}*` not matched by `e`. -/
@[expose] def RegExpDNFNonUniversal : Set RegExpDNF :=
  { e | ∃ w : List ℕ, (∀ b ∈ w, b < e.numChars) ∧ ¬ e.matches w }

lemma RegexTerm.matches_alphabet {A : ℕ} {t : RegexTerm} {w : List ℕ}
    (h : t.matches A w) : ∀ b ∈ w, b < A := by
  cases t with
  | char a => rcases h with ⟨ha, rfl⟩; intro b hb; simp at hb; omega
  | notChar a => rcases h with ⟨c, hc, _, rfl⟩; intro b hb; simp at hb; omega
  | anyStar => exact h
  | anyPow k => exact h.2
  | anyLt k => exact h.2

lemma branchMatches_alphabet {A : ℕ} {B : List RegexTerm} {w : List ℕ}
    (h : branchMatches A B w) : ∀ b ∈ w, b < A := by
  induction B generalizing w with
  | nil => simp only [branchMatches] at h; subst h; simp
  | cons t ts ih =>
    rcases h with ⟨u, v, rfl, hu, hv⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact RegexTerm.matches_alphabet hu b hb
    · exact ih hv b hb

lemma branchMatches_append {A : ℕ} {B₁ B₂ : List RegexTerm} {w : List ℕ} :
    branchMatches A (B₁ ++ B₂) w ↔
      ∃ u v, w = u ++ v ∧ branchMatches A B₁ u ∧ branchMatches A B₂ v := by
  induction B₁ generalizing w with
  | nil =>
    simp only [List.nil_append, branchMatches]
    exact ⟨fun h ↦ ⟨[], w, rfl, rfl, h⟩, fun ⟨u, v, hw, hu, hv⟩ ↦ by subst hu; simpa [hw] using hv⟩
  | cons t ts ih =>
    simp only [List.cons_append, branchMatches]
    constructor
    · rintro ⟨u₁, v₁, hw, ht, hv₁⟩
      obtain ⟨u₂, v₂, hv₁_eq, hts, hB₂⟩ := ih.mp hv₁
      exact ⟨u₁ ++ u₂, v₂, by simp [hw, hv₁_eq, List.append_assoc], ⟨u₁, u₂, rfl, ht, hts⟩, hB₂⟩
    · rintro ⟨u, v, hw, ⟨u₁, u₂, hu, ht, hts⟩, hB₂⟩
      exact ⟨u₁, u₂ ++ v, by simp [hw, hu, List.append_assoc], ht, ih.mpr ⟨u₂, v, rfl, hts, hB₂⟩⟩

/-! ### Part 2: Zero-ε NFA Compilation and Doubly-Exponential Shortest Non-Member Bound -/

/-- Exact number of NFA states contributed by a single `RegexTerm`. -/
abbrev termStates : RegexTerm → ℕ
  | .char _ => 1
  | .notChar _ => 1
  | .anyStar => 1
  | .anyPow k => k
  | .anyLt k => k

/-- Exact number of NFA states for a branch. -/
@[expose] def branchStates (B : List RegexTerm) : ℕ :=
  1 + (B.map termStates).sum

/-- Total NFA states for a `RegExpDNF`. -/
@[expose] def totalStates (e : RegExpDNF) : ℕ :=
  (e.branches.map branchStates).sum

/-- Logarithmic upper bound on `termStates` (linear in the binary encoding length of `t`). -/
@[expose] def termLogBound : RegexTerm → ℕ
  | .char _ => 2
  | .notChar _ => 2
  | .anyStar => 2
  | .anyPow k => Nat.size k + 2
  | .anyLt k => Nat.size k + 2

/-- Polynomial-time computable unary exponent `E` such that `totalStates e ≤ 2 ^ E`. -/
@[expose] def expBound (e : RegExpDNF) : ℕ :=
  e.branches.foldl (fun acc B ↦ acc + B.foldl (fun a t ↦ a + termLogBound t) 2) 2

private lemma two_pow_add_le_two_pow_sum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ a + 2 ^ b ≤ 2 ^ (a + b) := by
  have h1 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  rw [pow_add]
  nlinarith

private lemma termStates_le_two_pow_termLogBound (t : RegexTerm) :
    termStates t ≤ 2 ^ termLogBound t := by
  cases t with
  | char _ => norm_num [termStates, termLogBound]
  | notChar _ => norm_num [termStates, termLogBound]
  | anyStar => norm_num [termStates, termLogBound]
  | anyPow k =>
    simp only [termStates, termLogBound]
    exact (Nat.lt_size_self k).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  | anyLt k =>
    simp only [termStates, termLogBound]
    exact (Nat.lt_size_self k).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma foldl_add_eq {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun a x ↦ a + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma branchStates_le_two_pow (B : List RegexTerm) :
    branchStates B ≤ 2 ^ (B.foldl (fun a t ↦ a + termLogBound t) 2) := by
  rw [foldl_add_eq, branchStates]
  induction B with
  | nil => norm_num
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := termStates_le_two_pow_termLogBound t
    have h2 : 2 + (termLogBound t + (ts.map termLogBound).sum) =
        termLogBound t + (2 + (ts.map termLogBound).sum) := by omega
    rw [h2]
    have htl : 1 ≤ termLogBound t := by cases t <;> simp [termLogBound]
    have hsum := two_pow_add_le_two_pow_sum htl (by omega : 1 ≤ 2 + (ts.map termLogBound).sum)
    omega

/-- `totalStates e ≤ 2 ^ expBound e` for every `e : RegExpDNF`. -/
theorem totalStates_le_two_pow_expBound (e : RegExpDNF) :
    totalStates e ≤ 2 ^ expBound e := by
  unfold totalStates expBound
  set f : List RegexTerm → ℕ := fun B ↦ B.foldl (fun a t ↦ a + termLogBound t) 2
  rw [foldl_add_eq f]
  induction e.branches with
  | nil => norm_num
  | cons B Bs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : branchStates B ≤ 2 ^ f B := branchStates_le_two_pow B
    have hbExp_ge : 1 ≤ f B := by
      dsimp only [f]; rw [foldl_add_eq]; omega
    have h2 : 2 + (f B + (Bs.map f).sum) = f B + (2 + (Bs.map f).sum) := by omega
    rw [h2]
    have hsum := two_pow_add_le_two_pow_sum hbExp_ge (by omega : 1 ≤ 2 + (Bs.map f).sum)
    omega

/-- A finite zero-ε NFA on `S` states over natural-number alphabet symbols. -/
private structure FinNFA (S : ℕ) where
  init : Fin S → Bool
  trans : Fin S → ℕ → Fin S → Bool
  accept : Fin S → Bool

private def FinNFA.step {S : ℕ} (N : FinNFA S) (st : Fin S → Bool) (a : ℕ) : Fin S → Bool :=
  fun q' ↦ (List.finRange S).any fun q ↦ st q && N.trans q a q'

private def FinNFA.run {S : ℕ} (N : FinNFA S) (st : Fin S → Bool) (w : List ℕ) : Fin S → Bool :=
  w.foldl N.step st

private def FinNFA.accepts {S : ℕ} (N : FinNFA S) (w : List ℕ) : Bool :=
  (List.finRange S).any fun q ↦ N.run N.init w q && N.accept q

private lemma finNFA_step_true {S : ℕ} (N : FinNFA S) (st : Fin S → Bool) (a : ℕ) (q' : Fin S) :
    N.step st a q' = true ↔ ∃ q, st q = true ∧ N.trans q a q' = true := by
  simp [FinNFA.step]

private lemma finNFA_run_or {S : ℕ} (N : FinNFA S) (s1 s2 : Fin S → Bool) (w : List ℕ) :
    N.run (fun q ↦ s1 q || s2 q) w = fun q ↦ N.run s1 w q || N.run s2 w q := by
  induction w generalizing s1 s2 with
  | nil => rfl
  | cons a ws ih =>
    simp only [FinNFA.run, List.foldl_cons]
    have hstep : N.step (fun q ↦ s1 q || s2 q) a = fun q ↦ N.step s1 a q || N.step s2 a q := by
      funext q'; rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, finNFA_step_true]
      constructor
      · rintro ⟨q, h1 | h2, ht⟩
        · exact Or.inl ⟨q, h1, ht⟩
        · exact Or.inr ⟨q, h2, ht⟩
      · rintro (⟨q, h1, ht⟩ | ⟨q, h2, ht⟩)
        · exact ⟨q, Or.inl h1, ht⟩
        · exact ⟨q, Or.inr h2, ht⟩
    rw [hstep]
    exact ih (N.step s1 a) (N.step s2 a)

private lemma finNFA_run_false {S : ℕ} (N : FinNFA S) (w : List ℕ) :
    N.run (fun _ ↦ false) w = fun _ ↦ false := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    simp only [FinNFA.run, List.foldl_cons]
    have hstep : N.step (fun _ ↦ false) a = fun _ ↦ false := by
      funext q'; simp [FinNFA.step]
    rw [hstep]; exact ih

private lemma finNFA_run_append {S : ℕ} (N : FinNFA S) (st : Fin S → Bool) (u v : List ℕ) :
    N.run st (u ++ v) = N.run (N.run st u) v :=
  List.foldl_append

/-- Empty-word NFA (`1` state accepting only `[]`). -/
private def epsNFA : FinNFA 1 where
  init := fun _ ↦ true
  trans := fun _ _ _ ↦ false
  accept := fun _ ↦ true

private lemma epsNFA_accepts (w : List ℕ) : epsNFA.accepts w = true ↔ w = [] := by
  cases w with
  | nil => simp [FinNFA.accepts, FinNFA.run, epsNFA]
  | cons a ws =>
    have h0 : epsNFA.step epsNFA.init a = fun _ ↦ false := by
      funext q; simp [FinNFA.step, epsNFA]
    simp only [FinNFA.accepts, FinNFA.run, List.foldl_cons, h0]
    have hf := finNFA_run_false epsNFA ws
    simp only [FinNFA.run] at hf
    simp [hf]

/-- Helper to split `Fin (m + n)` into left (`< m`) and right (`≥ m`). -/
private def liftLeft {m n : ℕ} (i : Fin m) : Fin (m + n) := ⟨i.val, by omega⟩
private def liftRight {m n : ℕ} (j : Fin n) : Fin (m + n) := ⟨m + j.val, by omega⟩

/-- Prepend a single `RegexTerm` onto an existing NFA `N` with zero ε-transitions. -/
private def prependTermNFA (A : ℕ) : (t : RegexTerm) → {S : ℕ} → FinNFA S →
    FinNFA (termStates t + S)
  | .char c, S, N =>
    { init := fun (q : Fin (1 + S)) ↦ decide (q.val = 0)
      trans := fun (q : Fin (1 + S)) a (q' : Fin (1 + S)) ↦
        if hq : q.val = 0 then
          if hq' : 1 ≤ q'.val then
            decide (a = c ∧ a < A) && N.init ⟨q'.val - 1, by omega⟩
          else false
        else
          if hq' : 1 ≤ q'.val then
            N.trans ⟨q.val - 1, by omega⟩ a ⟨q'.val - 1, by omega⟩
          else false
      accept := fun (q : Fin (1 + S)) ↦
        if hq : 1 ≤ q.val then N.accept ⟨q.val - 1, by omega⟩ else false }
  | .notChar c, S, N =>
    { init := fun (q : Fin (1 + S)) ↦ decide (q.val = 0)
      trans := fun (q : Fin (1 + S)) a (q' : Fin (1 + S)) ↦
        if hq : q.val = 0 then
          if hq' : 1 ≤ q'.val then
            decide (a ≠ c ∧ a < A) && N.init ⟨q'.val - 1, by omega⟩
          else false
        else
          if hq' : 1 ≤ q'.val then
            N.trans ⟨q.val - 1, by omega⟩ a ⟨q'.val - 1, by omega⟩
          else false
      accept := fun (q : Fin (1 + S)) ↦
        if hq : 1 ≤ q.val then N.accept ⟨q.val - 1, by omega⟩ else false }
  | .anyStar, S, N =>
    { init := fun (q : Fin (1 + S)) ↦
        if hq : q.val = 0 then true else N.init ⟨q.val - 1, by omega⟩
      trans := fun (q : Fin (1 + S)) a (q' : Fin (1 + S)) ↦
        if hq : q.val = 0 then
          if hq' : q'.val = 0 then decide (a < A)
          else decide (a < A) && N.init ⟨q'.val - 1, by omega⟩
        else
          if hq' : 1 ≤ q'.val then
            N.trans ⟨q.val - 1, by omega⟩ a ⟨q'.val - 1, by omega⟩
          else false
      accept := fun (q : Fin (1 + S)) ↦
        if hq : 1 ≤ q.val then N.accept ⟨q.val - 1, by omega⟩ else false }
  | .anyPow 0, S, N =>
    { init := fun (q : Fin (0 + S)) ↦ N.init ⟨q.val, by omega⟩
      trans := fun (q : Fin (0 + S)) a (q' : Fin (0 + S)) ↦
        N.trans ⟨q.val, by omega⟩ a ⟨q'.val, by omega⟩
      accept := fun (q : Fin (0 + S)) ↦ N.accept ⟨q.val, by omega⟩ }
  | .anyPow (m + 1), S, N =>
    { init := fun (q : Fin (m + 1 + S)) ↦ decide (q.val = 0)
      trans := fun (q : Fin (m + 1 + S)) a (q' : Fin (m + 1 + S)) ↦
        if hq : q.val < m then
          decide (a < A ∧ q'.val = q.val + 1)
        else if hqm : q.val = m then
          if hq' : m + 1 ≤ q'.val then
            decide (a < A) && N.init ⟨q'.val - (m + 1), by omega⟩
          else false
        else
          if hq' : m + 1 ≤ q'.val then
            N.trans ⟨q.val - (m + 1), by omega⟩ a ⟨q'.val - (m + 1), by omega⟩
          else false
      accept := fun (q : Fin (m + 1 + S)) ↦
        if hq : m + 1 ≤ q.val then N.accept ⟨q.val - (m + 1), by omega⟩ else false }
  | .anyLt 0, _, _ =>
    { init := fun _ ↦ false
      trans := fun _ _ _ ↦ false
      accept := fun _ ↦ false }
  | .anyLt (m + 1), S, N =>
    { init := fun (q : Fin (m + 1 + S)) ↦
        if hq : q.val = 0 then true
        else if hq' : m + 1 ≤ q.val then N.init ⟨q.val - (m + 1), by omega⟩
        else false
      trans := fun (q : Fin (m + 1 + S)) a (q' : Fin (m + 1 + S)) ↦
        if hq : q.val < m then
          if hq' : m + 1 ≤ q'.val then
            decide (a < A) && N.init ⟨q'.val - (m + 1), by omega⟩
          else decide (a < A ∧ q'.val = q.val + 1)
        else if hqm : q.val = m then
          false
        else
          if hq' : m + 1 ≤ q'.val then
            N.trans ⟨q.val - (m + 1), by omega⟩ a ⟨q'.val - (m + 1), by omega⟩
          else false
      accept := fun (q : Fin (m + 1 + S)) ↦
        if hq : m + 1 ≤ q.val then N.accept ⟨q.val - (m + 1), by omega⟩ else false }

/-- Embedding of `N`'s states into the right half of `Fin (m + S)` when `trans` has no right-to-left
edges and restricts to `N.trans` on the right half. -/
private lemma right_subnfa_run {m S : ℕ} {M : FinNFA (m + S)} {N : FinNFA S}
    (hright : ∀ (q : Fin S) (a : ℕ) (q' : Fin (m + S)),
      M.trans ⟨m + q.val, by omega⟩ a q' =
        if hq' : m ≤ q'.val then N.trans q a ⟨q'.val - m, by omega⟩ else false)
    (st : Fin S → Bool) (w : List ℕ) :
    M.run (fun q ↦ if h : m ≤ q.val then st ⟨q.val - m, by omega⟩ else false) w =
      fun q ↦ if h : m ≤ q.val then N.run st w ⟨q.val - m, by omega⟩ else false := by
  induction w generalizing st with
  | nil => rfl
  | cons a ws ih =>
    simp only [FinNFA.run, List.foldl_cons]
    have hstep : M.step (fun q ↦ if h : m ≤ q.val then st ⟨q.val - m, by omega⟩ else false) a =
        fun q' ↦ if h : m ≤ q'.val then N.step st a ⟨q'.val - m, by omega⟩ else false := by
      funext q'; rw [Bool.eq_iff_iff]
      rw [finNFA_step_true]
      by_cases hq' : m ≤ q'.val
      · simp only [hq', ↓reduceDIte, finNFA_step_true]
        constructor
        · rintro ⟨q, hst, htr⟩
          by_cases hq : m ≤ q.val
          · simp only [hq, ↓reduceDIte] at hst
            let qSub : Fin S := ⟨q.val - m, by omega⟩
            have hqeq : q = ⟨m + qSub.val, by omega⟩ := Fin.ext (by dsimp [qSub]; omega)
            rw [hqeq, hright] at htr
            simp only [hq', ↓reduceDIte] at htr
            exact ⟨qSub, hst, htr⟩
          · simp [hq] at hst
        · rintro ⟨q, hst, htr⟩
          refine ⟨⟨m + q.val, by omega⟩, ?_, ?_⟩
          · simp [hst]
          · rw [hright]; simp [hq', htr]
      · simp only [hq', ↓reduceDIte, Bool.false_eq_true, iff_false, not_exists, not_and]
        intro q hst htr
        by_cases hq : m ≤ q.val
        · let qSub : Fin S := ⟨q.val - m, by omega⟩
          have hqeq : q = ⟨m + qSub.val, by omega⟩ := Fin.ext (by dsimp [qSub]; omega)
          rw [hqeq, hright] at htr
          simp [hq'] at htr
        · simp [hq] at hst
    rw [hstep]; exact ih (N.step st a)

private lemma right_subnfa_accepts {m S : ℕ} {M : FinNFA (m + S)} {N : FinNFA S}
    (hright : ∀ (q : Fin S) (a : ℕ) (q' : Fin (m + S)),
      M.trans ⟨m + q.val, by omega⟩ a q' =
        if hq' : m ≤ q'.val then N.trans q a ⟨q'.val - m, by omega⟩ else false)
    (hacc : ∀ q : Fin (m + S),
      M.accept q = if h : m ≤ q.val then N.accept ⟨q.val - m, by omega⟩ else false)
    (w : List ℕ) :
    ((List.finRange (m + S)).any fun q ↦
      M.run (fun q ↦ if h : m ≤ q.val then N.init ⟨q.val - m, by omega⟩ else false) w q &&
        M.accept q) = N.accepts w := by
  rw [right_subnfa_run hright, Bool.eq_iff_iff]
  simp only [FinNFA.accepts, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · rintro ⟨q, h1, h2⟩
    rw [hacc] at h2
    by_cases hq : m ≤ q.val
    · simp only [hq, ↓reduceDIte] at h1 h2
      exact ⟨⟨q.val - m, by omega⟩, h1, h2⟩
    · simp [hq] at h1
  · rintro ⟨q, h1, h2⟩
    refine ⟨⟨m + q.val, by omega⟩, ?_, ?_⟩
    · simp [h1]
    · rw [hacc]; simp [h2]

private lemma prependTermNFA_accepts (A : ℕ) (t : RegexTerm) {S : ℕ} (N : FinNFA S) (w : List ℕ) :
    (prependTermNFA A t N).accepts w = true ↔
      ∃ u v, w = u ++ v ∧ t.matches A u ∧ N.accepts v = true := by
  cases t with
  | char c =>
    let M : FinNFA (1 + S) := prependTermNFA A (.char c) N
    change M.accepts w = true ↔ _
    have hright : ∀ (q : Fin S) (a : ℕ) (q' : Fin (1 + S)),
        M.trans ⟨1 + q.val, by omega⟩ a q' =
          if hq' : 1 ≤ q'.val then N.trans q a ⟨q'.val - 1, by omega⟩ else false := by
      intro q a q'; by_cases hq' : 1 ≤ q'.val <;> simp [M, prependTermNFA, hq']
    have hacc : ∀ q : Fin (1 + S),
        M.accept q = if h : 1 ≤ q.val then N.accept ⟨q.val - 1, by omega⟩ else false :=
      fun _ ↦ rfl
    cases w with
    | nil =>
      simp only [FinNFA.accepts, FinNFA.run, List.foldl_nil, List.any_eq_true, List.mem_finRange,
        true_and, Bool.and_eq_true, M, prependTermNFA, RegexTerm.matches]
      constructor
      · rintro ⟨q, h1, h2⟩
        simp only [decide_eq_true_eq] at h1
        have hnot : ¬ (1 ≤ q.val) := by omega
        simp [hnot] at h2
      · rintro ⟨u, v, hnil, ⟨_, rfl⟩, _⟩; simp at hnil
    | cons a ws =>
      have hstep0 : M.step M.init a =
          fun q' ↦ if h : 1 ≤ q'.val then
            if a = c ∧ a < A then N.init ⟨q'.val - 1, by omega⟩ else false
          else false := by
        funext q'; rw [Bool.eq_iff_iff, finNFA_step_true]
        constructor
        · rintro ⟨q, hq0, htr⟩
          simp only [M, prependTermNFA, decide_eq_true_eq] at hq0 htr
          simp only [hq0, ↓reduceDIte] at htr
          by_cases hq' : 1 ≤ q'.val
          · simp only [hq', ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at htr
            rw [dite_eq_left hq', ite_eq_left htr.1]
            exact htr.2
          · simp [hq'] at htr
        · intro h
          by_cases hq' : 1 ≤ q'.val
          · by_cases hac : a = c ∧ a < A
            · rw [dite_eq_left hq', ite_eq_left hac] at h
              refine ⟨⟨0, by omega⟩, by simp [M, prependTermNFA], ?_⟩
              simp only [M, prependTermNFA, ↓reduceDIte, hq', Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hac, h⟩
            · rw [dite_eq_left hq', ite_eq_right hac] at h; cases h
          · rw [dite_eq_right hq'] at h; cases h
      simp only [FinNFA.accepts, FinNFA.run, List.foldl_cons, hstep0]
      by_cases hac : a = c ∧ a < A
      · have hrun : (fun q' : Fin (1 + S) ↦ if h : 1 ≤ q'.val then
            if a = c ∧ a < A then N.init ⟨q'.val - 1, by omega⟩ else false else false) =
            (fun q' : Fin (1 + S) ↦ if h : 1 ≤ q'.val then N.init ⟨q'.val - 1, by omega⟩
              else false) := by
          funext q'; by_cases hq' : 1 ≤ q'.val
          · rw [dite_eq_left hq', dite_eq_left hq', ite_eq_left hac]
          · rw [dite_eq_right hq', dite_eq_right hq']
        rw [hrun]
        have heq := right_subnfa_accepts hright hacc ws
        change ((List.finRange (1 + S)).any fun q ↦
          M.run (fun q' ↦ if h : 1 ≤ q'.val then N.init ⟨q'.val - 1, by omega⟩ else false) ws q &&
            M.accept q) = true ↔ _
        rw [heq]
        constructor
        · intro hN; exact ⟨[a], ws, rfl, ⟨hac.1 ▸ hac.2, by rw [hac.1]⟩, hN⟩
        · rintro ⟨u, v, heq', ⟨_, rfl⟩, hN⟩
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq'
          exact heq'.2 ▸ hN
      · have hrun : (fun q' : Fin (1 + S) ↦ if h : 1 ≤ q'.val then
            if a = c ∧ a < A then N.init ⟨q'.val - 1, by omega⟩ else false else false) =
            (fun _ ↦ false) := by
          funext q'; by_cases hq' : 1 ≤ q'.val
          · rw [dite_eq_left hq', ite_eq_right hac]
          · rw [dite_eq_right hq']
        rw [hrun]
        have hf := finNFA_run_false M ws
        simp only [FinNFA.run] at hf
        simp only [hf, Bool.false_and, List.any_eq_true, Bool.false_eq_true, and_false,
          exists_false, false_iff]
        rintro ⟨u, v, heq', ⟨hc, rfl⟩, _⟩
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq'
        exact hac ⟨heq'.1, heq'.1 ▸ hc⟩
  | notChar c =>
    let M : FinNFA (1 + S) := prependTermNFA A (.notChar c) N
    change M.accepts w = true ↔ _
    have hright : ∀ (q : Fin S) (a : ℕ) (q' : Fin (1 + S)),
        M.trans ⟨1 + q.val, by omega⟩ a q' =
          if hq' : 1 ≤ q'.val then N.trans q a ⟨q'.val - 1, by omega⟩ else false := by
      intro q a q'; by_cases hq' : 1 ≤ q'.val <;> simp [M, prependTermNFA, hq']
    have hacc : ∀ q : Fin (1 + S),
        M.accept q = if h : 1 ≤ q.val then N.accept ⟨q.val - 1, by omega⟩ else false :=
      fun _ ↦ rfl
    cases w with
    | nil =>
      simp only [FinNFA.accepts, FinNFA.run, List.foldl_nil, List.any_eq_true, List.mem_finRange,
        true_and, Bool.and_eq_true, M, prependTermNFA, RegexTerm.matches]
      constructor
      · rintro ⟨q, h1, h2⟩
        simp only [decide_eq_true_eq] at h1
        have hnot : ¬ (1 ≤ q.val) := by omega
        simp [hnot] at h2
      · rintro ⟨u, v, hnil, ⟨_, _, _, rfl⟩, _⟩; simp at hnil
    | cons a ws =>
      have hstep0 : M.step M.init a =
          fun q' ↦ if h : 1 ≤ q'.val then
            if a ≠ c ∧ a < A then N.init ⟨q'.val - 1, by omega⟩ else false
          else false := by
        funext q'; rw [Bool.eq_iff_iff, finNFA_step_true]
        constructor
        · rintro ⟨q, hq0, htr⟩
          simp only [M, prependTermNFA, decide_eq_true_eq] at hq0 htr
          simp only [hq0, ↓reduceDIte] at htr
          by_cases hq' : 1 ≤ q'.val
          · simp only [hq', ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at htr
            rw [dite_eq_left hq', ite_eq_left htr.1]
            exact htr.2
          · simp [hq'] at htr
        · intro h
          by_cases hq' : 1 ≤ q'.val
          · by_cases hac : a ≠ c ∧ a < A
            · rw [dite_eq_left hq', ite_eq_left hac] at h
              refine ⟨⟨0, by omega⟩, by simp [M, prependTermNFA], ?_⟩
              simp only [M, prependTermNFA, ↓reduceDIte, hq', Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hac, h⟩
            · rw [dite_eq_left hq', ite_eq_right hac] at h; cases h
          · rw [dite_eq_right hq'] at h; cases h
      simp only [FinNFA.accepts, FinNFA.run, List.foldl_cons, hstep0]
      by_cases hac : a ≠ c ∧ a < A
      · have hrun : (fun q' : Fin (1 + S) ↦ if h : 1 ≤ q'.val then
            if a ≠ c ∧ a < A then N.init ⟨q'.val - 1, by omega⟩ else false else false) =
            (fun q' : Fin (1 + S) ↦ if h : 1 ≤ q'.val then N.init ⟨q'.val - 1, by omega⟩
              else false) := by
          funext q'; by_cases hq' : 1 ≤ q'.val <;> simp [hq', hac]
        rw [hrun]
        have heq := right_subnfa_accepts hright hacc ws
        change ((List.finRange (1 + S)).any fun q ↦
          M.run (fun q' ↦ if h : 1 ≤ q'.val then N.init ⟨q'.val - 1, by omega⟩ else false) ws q &&
            M.accept q) = true ↔ _
        rw [heq]
        constructor
        · intro hN; exact ⟨[a], ws, rfl, ⟨a, hac.2, hac.1, rfl⟩, hN⟩
        · rintro ⟨u, v, heq', ⟨b, _, _, rfl⟩, hN⟩
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq'
          exact heq'.2 ▸ hN
      · have hrun : (fun q' : Fin (1 + S) ↦ if h : 1 ≤ q'.val then
            if a ≠ c ∧ a < A then N.init ⟨q'.val - 1, by omega⟩ else false else false) =
            (fun _ ↦ false) := by
          funext q'; by_cases hq' : 1 ≤ q'.val <;> simp [hq', hac]
        rw [hrun]
        have hf := finNFA_run_false M ws
        simp only [FinNFA.run] at hf
        simp only [hf, Bool.false_and, List.any_eq_true, Bool.false_eq_true, and_false,
          exists_false, false_iff]
        rintro ⟨u, v, heq', ⟨b, hb, hne, rfl⟩, _⟩
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq'
        exact hac ⟨heq'.1 ▸ hne, heq'.1 ▸ hb⟩
  | anyStar =>
    let M : FinNFA (1 + S) := prependTermNFA A .anyStar N
    change M.accepts w = true ↔ _
    have hright : ∀ (q : Fin S) (a : ℕ) (q' : Fin (1 + S)),
        M.trans ⟨1 + q.val, by omega⟩ a q' =
          if hq' : 1 ≤ q'.val then N.trans q a ⟨q'.val - 1, by omega⟩ else false := by
      intro q a q'; by_cases hq' : 1 ≤ q'.val <;> simp [M, prependTermNFA, hq']
    have hacc : ∀ q : Fin (1 + S),
        M.accept q = if h : 1 ≤ q.val then N.accept ⟨q.val - 1, by omega⟩ else false :=
      fun _ ↦ rfl
    have hinit_split : M.init = fun q ↦ decide (q.val = 0) ||
        (if h : 1 ≤ q.val then N.init ⟨q.val - 1, by omega⟩ else false) := by
      funext q; by_cases hq : q.val = 0
      · simp only [M, prependTermNFA, hq, ↓reduceDIte, decide_true, Bool.true_or]
      · simp only [M, prependTermNFA, hq, ↓reduceDIte, show 1 ≤ q.val by omega, decide_false,
          Bool.false_or]
    have hrun_any : ∀ w : List ℕ,
        (M.accepts w = true ↔ ∃ u v, w = u ++ v ∧ (∀ b ∈ u, b < A) ∧ N.accepts v = true) := by
      intro w
      induction w with
      | nil =>
        simp only [FinNFA.accepts, FinNFA.run, List.foldl_nil, hinit_split, List.any_eq_true,
          List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨q, h1, h2⟩
          rw [hacc] at h2
          by_cases hq : 1 ≤ q.val
          · simp only [hq, ↓reduceDIte] at h2
            rcases h1 with h0 | hN
            · omega
            · refine ⟨[], [], rfl, by simp, ?_⟩
              exact ⟨⟨q.val - 1, by omega⟩, by simpa [hq] using hN, h2⟩
          · simp [hq] at h2
        · rintro ⟨u, v, hnil, _, hN⟩
          have hv : v = [] := (List.append_eq_nil_iff.mp hnil.symm).2
          subst hv
          rcases hN with ⟨q, hq1, hq2⟩
          refine ⟨⟨1 + q.val, by omega⟩, Or.inr ?_, ?_⟩
          · rw [dite_eq_left (by simp)]; simpa using hq1
          · rw [hacc, dite_eq_left (by simp)]; simpa using hq2
      | cons a ws ih =>
        have hstep_zero : M.step (fun q ↦ decide (q.val = 0)) a =
            if a < A then M.init else fun _ ↦ false := by
          funext q'; rw [Bool.eq_iff_iff, finNFA_step_true]
          by_cases ha : a < A
          · simp only [ha, ↓reduceIte]
            constructor
            · rintro ⟨q, hq0, htr⟩
              simp only [decide_eq_true_eq] at hq0
              simp only [M, prependTermNFA, hq0, ↓reduceDIte] at htr ⊢
              by_cases hq' : q'.val = 0
              · simp [hq']
              · simp only [hq', ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at htr ⊢
                exact htr.2
            · intro hm
              refine ⟨⟨0, by omega⟩, by simp, ?_⟩
              simp only [M, prependTermNFA, ↓reduceDIte] at hm ⊢
              by_cases hq' : q'.val = 0
              · simp [hq', ha]
              · simp only [hq', ↓reduceDIte] at hm ⊢
                simp [ha, hm]
          · simp only [ha, ↓reduceIte, Bool.false_eq_true, iff_false, not_exists, not_and]
            intro q hq0 htr
            simp only [decide_eq_true_eq] at hq0
            simp only [M, prependTermNFA, hq0, ↓reduceDIte] at htr
            by_cases hq' : q'.val = 0 <;> simp [hq', ha] at htr
        have hrun_cons : M.run M.init (a :: ws) =
            fun q ↦ (if a < A then M.run M.init ws q else false) ||
              M.run (fun q' ↦ if h : 1 ≤ q'.val then N.init ⟨q'.val - 1, by omega⟩ else false)
                (a :: ws) q := by
          conv_lhs => rw [hinit_split]
          rw [finNFA_run_or]
          funext q; congr 1
          simp only [FinNFA.run, List.foldl_cons, hstep_zero]
          by_cases ha : a < A
          · simp [ha]
          · simp only [ha, ↓reduceIte]
            have hf := finNFA_run_false M ws
            simp only [FinNFA.run] at hf; rw [hf]
        have hacc_cons : M.accepts (a :: ws) = true ↔
            (a < A ∧ M.accepts ws = true) ∨ N.accepts (a :: ws) = true := by
          rw [← right_subnfa_accepts hright hacc (a :: ws)]
          simp only [FinNFA.accepts, hrun_cons, List.any_eq_true, List.mem_finRange, true_and,
            Bool.and_eq_true, Bool.or_eq_true]
          constructor
          · rintro ⟨q, h1 | h2, h3⟩
            · by_cases ha : a < A
              · simp only [ha, ↓reduceIte] at h1
                exact Or.inl ⟨ha, ⟨q, h1, h3⟩⟩
              · simp [ha] at h1
            · exact Or.inr ⟨q, h2, h3⟩
          · rintro (⟨ha, ⟨q, h1, h3⟩⟩ | ⟨q, h2, h3⟩)
            · exact ⟨q, Or.inl (by simp [ha, h1]), h3⟩
            · exact ⟨q, Or.inr h2, h3⟩
        rw [hacc_cons, ih]
        constructor
        · rintro (⟨ha, u, v, hws, hu, hN⟩ | hN)
          · exact ⟨a :: u, v, by simp [hws],
              fun b hb ↦ by rcases List.mem_cons.mp hb with rfl | hb; exacts [ha, hu b hb], hN⟩
          · exact ⟨[], a :: ws, rfl, by simp, hN⟩
        · rintro ⟨u, v, heq, hu, hN⟩
          cases u with
          | nil => right; simp only [List.nil_append] at heq; exact heq ▸ hN
          | cons b us =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            left
            exact ⟨hu a (by simp), us, v, rfl, fun c hc ↦ hu c (by simp [hc]), hN⟩
    exact hrun_any w
  | anyPow k =>
    cases k with
    | zero =>
      let M : FinNFA (0 + S) := prependTermNFA A (.anyPow 0) N
      change M.accepts w = true ↔ _
      simp only [RegexTerm.matches, List.length_eq_zero_iff]
      have hacc_eq : M.accepts w = N.accepts w := by
        have hrun_eq : ∀ (st : Fin (0 + S) → Bool) (w : List ℕ) (q : Fin (0 + S)),
            M.run st w q = N.run (fun i ↦ st ⟨i.val, by omega⟩) w ⟨q.val, by omega⟩ := by
          intro st w; induction w generalizing st with
          | nil => intro q; rfl
          | cons a ws ih =>
            intro q
            change M.run (M.step st a) ws q = N.run (N.step (fun i ↦ st ⟨i.val, by omega⟩) a) ws _
            rw [ih]
            congr 1; funext i; rw [Bool.eq_iff_iff, finNFA_step_true, finNFA_step_true]
            constructor
            · rintro ⟨r, hr1, hr2⟩
              exact ⟨⟨r.val, by omega⟩, hr1, hr2⟩
            · rintro ⟨r, hr1, hr2⟩
              exact ⟨⟨r.val, by omega⟩, hr1, hr2⟩
        rw [Bool.eq_iff_iff]
        simp only [FinNFA.accepts, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
        constructor
        · rintro ⟨q, h1, h2⟩
          rw [hrun_eq] at h1
          exact ⟨⟨q.val, by omega⟩, h1, h2⟩
        · rintro ⟨q, h1, h2⟩
          refine ⟨⟨q.val, by omega⟩, ?_, h2⟩
          rw [hrun_eq]; exact h1
      rw [hacc_eq]
      exact ⟨fun h ↦ ⟨[], w, rfl, ⟨rfl, by simp⟩, h⟩,
        fun ⟨u, v, hw, ⟨hu, _⟩, h⟩ ↦ by subst hu; simpa [hw] using h⟩
    | succ m =>
      let M : FinNFA (m + 1 + S) := prependTermNFA A (.anyPow (m + 1)) N
      change M.accepts w = true ↔ _
      have hright : ∀ (q : Fin S) (a : ℕ) (q' : Fin (m + 1 + S)),
          M.trans ⟨m + 1 + q.val, by omega⟩ a q' =
            if hq' : m + 1 ≤ q'.val then N.trans q a ⟨q'.val - (m + 1), by omega⟩ else false := by
        intro q a q'
        have h1 : ¬ m + 1 + q.val < m := by omega
        have h2 : m + 1 + q.val ≠ m := by omega
        dsimp only [M, prependTermNFA]
        rw [dite_eq_right h1, dite_eq_right h2]
        by_cases hq' : m + 1 ≤ q'.val
        · rw [dite_eq_left hq', dite_eq_left hq']; simp
        · rw [dite_eq_right hq', dite_eq_right hq']
      have hacc : ∀ q : Fin (m + 1 + S),
          M.accept q = if h : m + 1 ≤ q.val then N.accept ⟨q.val - (m + 1), by omega⟩
            else false := fun _ ↦ rfl
      have hprefix : ∀ (u : List ℕ), u.length ≤ m →
          M.run M.init u = fun q ↦ decide ((∀ b ∈ u, b < A) ∧ q.val = u.length) := by
        intro u
        induction u using List.reverseRecOn with
        | nil =>
          intro _; funext q; simp [FinNFA.run, M, prependTermNFA]
        | append_singleton u a ih =>
          intro hlen
          rw [List.length_append, List.length_singleton] at hlen
          rw [finNFA_run_append, ih (by omega)]
          change M.step _ a = _
          funext q'; rw [Bool.eq_iff_iff, finNFA_step_true]
          simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton, List.length_append,
            List.length_singleton]
          constructor
          · rintro ⟨q, ⟨hu, hqu⟩, htr⟩
            simp only [M, prependTermNFA, show q.val < m by omega, ↓reduceDIte,
              decide_eq_true_eq] at htr
            exact ⟨fun b hb ↦ hb.elim (hu b) (fun hba ↦ hba ▸ htr.1), by omega⟩
          · rintro ⟨hall, hq'⟩
            refine ⟨⟨u.length, by omega⟩, ⟨fun b hb ↦ hall b (Or.inl hb), rfl⟩, ?_⟩
            simp only [M, prependTermNFA, show u.length < m by omega, ↓reduceDIte,
              decide_eq_true_eq]
            exact ⟨hall a (Or.inr rfl), by omega⟩
      by_cases hlen : w.length < m + 1
      · have hrun := hprefix w (by omega)
        simp only [FinNFA.accepts, hrun, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq, RegexTerm.matches]
        constructor
        · rintro ⟨q, ⟨_, hq⟩, h2⟩
          rw [hacc] at h2; simp [show ¬ m + 1 ≤ q.val by omega] at h2
        · rintro ⟨u, v, hw, ⟨hu, _⟩, _⟩
          have := congrArg List.length hw; simp [hu] at this; omega
      · let u0 := w.take m
        let a := w[m]'(by omega)
        let v := w.drop (m + 1)
        have hw_split : w = (u0 ++ [a]) ++ v := by
          have h1 := (List.take_append_drop m w).symm
          have h2 : w.drop m = a :: v := List.drop_eq_getElem_cons (by omega)
          rw [h2] at h1; simpa [u0, List.append_assoc] using h1
        have hu0_len : u0.length = m := List.length_take_of_le (by omega)
        have hstep_m : M.run M.init (u0 ++ [a]) =
            fun q' ↦ if h : m + 1 ≤ q'.val then
              if (∀ b ∈ u0 ++ [a], b < A) then N.init ⟨q'.val - (m + 1), by omega⟩ else false
            else false := by
          rw [finNFA_run_append, hprefix u0 (by omega)]
          change M.step _ a = _
          funext q'; rw [Bool.eq_iff_iff, finNFA_step_true]
          constructor
          · rintro ⟨q, hq_st, htr⟩
            simp only [decide_eq_true_eq] at hq_st
            rcases hq_st with ⟨hu0, hqm⟩
            have hqm' : q.val = m := hqm.trans hu0_len
            have hnotlt : ¬ q.val < m := by omega
            dsimp only [M, prependTermNFA] at htr
            rw [dite_eq_right hnotlt, dite_eq_left hqm'] at htr
            by_cases hq' : m + 1 ≤ q'.val
            · rw [dite_eq_left hq'] at htr
              simp only [Bool.and_eq_true, decide_eq_true_eq] at htr
              have hall : ∀ b ∈ u0 ++ [a], b < A := by
                intro b hb
                rcases List.mem_append.mp hb with hb | hb
                · exact hu0 b hb
                · simp only [List.mem_singleton] at hb; exact hb ▸ htr.1
              rw [dite_eq_left hq', ite_eq_left hall]
              exact htr.2
            · rw [dite_eq_right hq'] at htr; cases htr
          · intro h
            by_cases hq' : m + 1 ≤ q'.val
            · by_cases hall : ∀ b ∈ u0 ++ [a], b < A
              · rw [dite_eq_left hq', ite_eq_left hall] at h
                refine ⟨⟨m, by omega⟩, by
                  simp only [decide_eq_true_eq]
                  exact ⟨fun b hb ↦ hall b (List.mem_append_left _ hb), hu0_len.symm⟩, ?_⟩
                dsimp only [M, prependTermNFA]
                rw [dite_eq_right (by omega), dite_eq_left rfl, dite_eq_left hq']
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨hall a (by simp), h⟩
              · rw [dite_eq_left hq', ite_eq_right hall] at h; cases h
            · rw [dite_eq_right hq'] at h; cases h
        have hacc_w : M.accepts w = true ↔ (∀ b ∈ u0 ++ [a], b < A) ∧ N.accepts v = true := by
          conv_lhs => rw [hw_split]
          rw [FinNFA.accepts, finNFA_run_append, hstep_m]
          by_cases hall : ∀ b ∈ u0 ++ [a], b < A
          · have hfn : (fun q' : Fin (m + 1 + S) ↦ if h : m + 1 ≤ q'.val then
                if (∀ b ∈ u0 ++ [a], b < A) then N.init ⟨q'.val - (m + 1), by omega⟩ else false
                else false) = (fun q' ↦ if h : m + 1 ≤ q'.val then
                  N.init ⟨q'.val - (m + 1), by omega⟩ else false) := by
              funext q'; by_cases hq' : m + 1 ≤ q'.val
              · rw [dite_eq_left hq', dite_eq_left hq', ite_eq_left hall]
              · rw [dite_eq_right hq', dite_eq_right hq']
            rw [hfn, right_subnfa_accepts hright hacc v]
            exact ⟨fun hN ↦ ⟨hall, hN⟩, fun h ↦ h.2⟩
          · have hfn : (fun q' : Fin (m + 1 + S) ↦ if h : m + 1 ≤ q'.val then
                if (∀ b ∈ u0 ++ [a], b < A) then N.init ⟨q'.val - (m + 1), by omega⟩ else false
                else false) = fun _ ↦ false := by
              funext q'; by_cases hq' : m + 1 ≤ q'.val
              · rw [dite_eq_left hq', ite_eq_right hall]
              · rw [dite_eq_right hq']
            rw [hfn, finNFA_run_false]
            simp only [Bool.false_and, List.any_eq_true, Bool.false_eq_true, and_false,
              exists_false, false_iff]
            exact fun h ↦ hall h.1
        rw [hacc_w]
        constructor
        · rintro ⟨hall, hN⟩
          exact ⟨u0 ++ [a], v, hw_split, ⟨by simp [hu0_len], hall⟩, hN⟩
        · rintro ⟨u', v', hw', ⟨hu'_len, hu'_al⟩, hN⟩
          have hu_eq : u' = u0 ++ [a] := by
            have := congrArg (List.take (m + 1)) (hw_split.symm.trans hw')
            rw [List.take_left' (by simp [hu0_len]), List.take_left' hu'_len] at this
            exact this.symm
          have hv_eq : v' = v := by
            have := congrArg (List.drop (m + 1)) (hw_split.symm.trans hw')
            rw [List.drop_left' (by simp [hu0_len]), List.drop_left' hu'_len] at this
            exact this.symm
          exact ⟨hu_eq ▸ hu'_al, hv_eq ▸ hN⟩
  | anyLt k =>
    cases k with
    | zero =>
      simp only [FinNFA.accepts, prependTermNFA, RegexTerm.matches]
      constructor
      · intro h
        simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_false,
          Bool.false_eq_true] at h
        rcases h with ⟨_, h⟩; exact h.elim
      · rintro ⟨_, _, _, ⟨h, _⟩, _⟩; omega
    | succ m =>
      let M : FinNFA (m + 1 + S) := prependTermNFA A (.anyLt (m + 1)) N
      change M.accepts w = true ↔ _
      have hright : ∀ (q : Fin S) (a : ℕ) (q' : Fin (m + 1 + S)),
          M.trans ⟨m + 1 + q.val, by omega⟩ a q' =
            if hq' : m + 1 ≤ q'.val then N.trans q a ⟨q'.val - (m + 1), by omega⟩ else false := by
        intro q a q'
        have h1 : ¬ m + 1 + q.val < m := by omega
        have h2 : m + 1 + q.val ≠ m := by omega
        dsimp only [M, prependTermNFA]
        rw [dite_eq_right h1, dite_eq_right h2]
        by_cases hq' : m + 1 ≤ q'.val
        · rw [dite_eq_left hq', dite_eq_left hq']; simp
        · rw [dite_eq_right hq', dite_eq_right hq']
      have hacc : ∀ q : Fin (m + 1 + S),
          M.accept q = if h : m + 1 ≤ q.val then N.accept ⟨q.val - (m + 1), by omega⟩
            else false := fun _ ↦ rfl
      have hchar : ∀ (w : List ℕ) (q : Fin (m + 1 + S)),
          M.run M.init w q = true ↔
            (q.val < m + 1 ∧ q.val = w.length ∧ ∀ b ∈ w, b < A) ∨
            (∃ hq : m + 1 ≤ q.val, ∃ u v, w = u ++ v ∧ u.length ≤ m ∧
              (∀ b ∈ u, b < A) ∧ N.run N.init v ⟨q.val - (m + 1), by omega⟩ = true) := by
        intro w
        induction w using List.reverseRecOn with
        | nil =>
          intro q
          simp only [FinNFA.run, List.foldl_nil, M, prependTermNFA, List.length_nil]
          by_cases h0 : q.val = 0
          · simp [h0]
          · by_cases hq : m + 1 ≤ q.val
            · rw [dite_eq_right h0, dite_eq_left hq]
              constructor
              · intro hN
                exact Or.inr ⟨hq, [], [], rfl, Nat.zero_le m, by simp, hN⟩
              · rintro (⟨hlt, _, _⟩ | ⟨_, u, v, hnil, _, _, hN⟩)
                · omega
                · have hv : v = [] := (List.append_eq_nil_iff.mp hnil.symm).2
                  subst hv; exact hN
            · rw [dite_eq_right h0, dite_eq_right hq]
              simp only [Bool.false_eq_true, false_iff, not_or, not_exists]
              exact ⟨fun h ↦ h0 h.2.1, fun h ↦ (hq h).elim⟩
        | append_singleton w a ih =>
          intro q'
          rw [finNFA_run_append]
          change M.step (M.run M.init w) a q' = true ↔ _
          rw [finNFA_step_true]
          constructor
          · rintro ⟨q, hq_run, htr⟩
            rw [ih q] at hq_run
            rcases hq_run with ⟨hql, hqlen, hwal⟩ | ⟨hqr, u, v, rfl, hulen, hual, hNv⟩
            · by_cases hqm : q.val < m
              · simp only [M, prependTermNFA, hqm, ↓reduceDIte] at htr
                by_cases hq'r : m + 1 ≤ q'.val
                · simp only [hq'r, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at htr
                  right
                  refine ⟨hq'r, w ++ [a], [], by simp, by simp; omega,
                    fun b hb ↦ by rcases List.mem_append.mp hb with hb | hb
                                  · exact hwal b hb
                                  · simp only [List.mem_singleton] at hb; exact hb ▸ htr.1,
                    by simpa [FinNFA.run] using htr.2⟩
                · simp only [hq'r, ↓reduceDIte, decide_eq_true_eq] at htr
                  left
                  refine ⟨by omega, by simp; omega,
                    fun b hb ↦ by rcases List.mem_append.mp hb with hb | hb
                                  · exact hwal b hb
                                  · simp only [List.mem_singleton] at hb; exact hb ▸ htr.1⟩
              · have hqm_eq : q.val = m := by omega
                simp [M, prependTermNFA, hqm_eq] at htr
            · let qSub : Fin S := ⟨q.val - (m + 1), by omega⟩
              have hqeq : q = ⟨m + 1 + qSub.val, by omega⟩ := Fin.ext (by dsimp [qSub]; omega)
              rw [hqeq, hright] at htr
              by_cases hq'r : m + 1 ≤ q'.val
              · simp only [hq'r, ↓reduceDIte] at htr
                right
                refine ⟨hq'r, u, v ++ [a], by simp [List.append_assoc], hulen, hual, ?_⟩
                rw [finNFA_run_append]
                change N.step (N.run N.init v) a _ = true
                exact (finNFA_step_true N (N.run N.init v) a _).mpr ⟨qSub, hNv, htr⟩
              · simp [hq'r] at htr
          · rintro (⟨hq'l, hq'len, hwal⟩ | ⟨hq'r, u, v, hwa, hulen, hual, hNv⟩)
            · simp only [List.length_append, List.length_singleton] at hq'len
              have hwm : w.length < m + 1 := by omega
              have hwlt : w.length < m := by omega
              refine ⟨⟨w.length, by omega⟩, (ih _).mpr (Or.inl ⟨hwm, rfl,
                fun b hb ↦ hwal b (List.mem_append_left _ hb)⟩), ?_⟩
              simp only [M, prependTermNFA, hwlt, show ¬ m + 1 ≤ q'.val by omega, ↓reduceDIte,
                decide_eq_true_eq]
              exact ⟨hwal a (by simp), by omega⟩
            · cases v using List.reverseRecOn with
              | nil =>
                simp only [List.append_nil] at hwa
                subst hwa
                simp only [List.length_append, List.length_singleton] at hulen
                have hwlt : w.length < m := by omega
                refine ⟨⟨w.length, by omega⟩, (ih _).mpr (Or.inl ⟨by simp; omega, rfl,
                  fun b hb ↦ hual b (List.mem_append_left _ hb)⟩), ?_⟩
                simp only [M, prependTermNFA, hwlt, hq'r, ↓reduceDIte, Bool.and_eq_true,
                  decide_eq_true_eq]
                exact ⟨hual a (by simp), by simpa [FinNFA.run] using hNv⟩
              | append_singleton v' b =>
                rw [← List.append_assoc] at hwa
                have hsplit := List.append_inj_right' hwa rfl
                have hleft := List.append_inj_left' hwa rfl
                simp only [List.cons.injEq, and_true] at hsplit
                subst hsplit
                rw [finNFA_run_append] at hNv
                change N.step (N.run N.init v') a _ = true at hNv
                obtain ⟨q0, hq0_run, hq0_tr⟩ := (finNFA_step_true N (N.run N.init v') a _).mp hNv
                refine ⟨⟨m + 1 + q0.val, by omega⟩, (ih _).mpr (Or.inr ⟨by simp, u, v', hleft,
                  hulen, hual, by simpa [Nat.add_sub_cancel_left] using hq0_run⟩), ?_⟩
                rw [hright]; simp [hq'r, hq0_tr]
      simp only [FinNFA.accepts, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        RegexTerm.matches]
      constructor
      · rintro ⟨q, hrun, ha⟩
        rw [hacc] at ha
        by_cases hq : m + 1 ≤ q.val
        · simp only [hq, ↓reduceDIte] at ha
          rcases (hchar w q).mp hrun with ⟨hlt, _, _⟩ | ⟨_, u, v, hw, hulen, hual, hNv⟩
          · omega
          · exact ⟨u, v, hw, ⟨by omega, hual⟩, ⟨⟨q.val - (m + 1), by omega⟩, hNv, ha⟩⟩
        · simp [hq] at ha
      · rintro ⟨u, v, hw, ⟨hulen, hual⟩, hN⟩
        rcases hN with ⟨q, hq1, hq2⟩
        refine ⟨⟨m + 1 + q.val, by omega⟩, (hchar w _).mpr (Or.inr ⟨by simp, u, v, hw,
          by omega, hual, by simpa [Nat.add_sub_cancel_left] using hq1⟩), ?_⟩
        rw [hacc]; simp [show m + 1 ≤ m + 1 + q.val by omega, hq2]

/-- Compile a concatenation branch to a zero-ε NFA of exact size `branchStates B`. -/
private def branchNFA (A : ℕ) : (B : List RegexTerm) → FinNFA (branchStates B)
  | [] => epsNFA
  | t :: ts =>
    let N := prependTermNFA A t (branchNFA A ts)
    have hEq : termStates t + branchStates ts = branchStates (t :: ts) := by
      simp [branchStates]; omega
    { init := fun q ↦ N.init ⟨q.val, lt_of_lt_of_eq q.isLt hEq.symm⟩
      trans := fun q a q' ↦
        N.trans ⟨q.val, lt_of_lt_of_eq q.isLt hEq.symm⟩ a ⟨q'.val, lt_of_lt_of_eq q'.isLt hEq.symm⟩
      accept := fun q ↦ N.accept ⟨q.val, lt_of_lt_of_eq q.isLt hEq.symm⟩ }

private lemma finNFA_cast_accepts {S1 S2 : ℕ} (h : S1 = S2) (N : FinNFA S1) (w : List ℕ) :
    (FinNFA.mk (fun q : Fin S2 ↦ N.init ⟨q.val, lt_of_lt_of_eq q.isLt h.symm⟩)
      (fun q a q' ↦
        N.trans ⟨q.val, lt_of_lt_of_eq q.isLt h.symm⟩ a ⟨q'.val, lt_of_lt_of_eq q'.isLt h.symm⟩)
      (fun q ↦ N.accept ⟨q.val, lt_of_lt_of_eq q.isLt h.symm⟩)).accepts w = N.accepts w := by
  subst h; rfl

private lemma branchNFA_accepts (A : ℕ) (B : List RegexTerm) (w : List ℕ) :
    (branchNFA A B).accepts w = true ↔ branchMatches A B w := by
  induction B generalizing w with
  | nil => exact epsNFA_accepts w
  | cons t ts ih =>
    have hEq : termStates t + branchStates ts = branchStates (t :: ts) := by
      simp [branchStates]; omega
    have hcast := finNFA_cast_accepts hEq (prependTermNFA A t (branchNFA A ts)) w
    change (FinNFA.mk ..).accepts w = true ↔ _
    rw [hcast, prependTermNFA_accepts]
    simp only [branchMatches, ih]

/-- Disjoint union of two NFAs. -/
private def unionNFA {S1 S2 : ℕ} (N1 : FinNFA S1) (N2 : FinNFA S2) : FinNFA (S1 + S2) where
  init := fun q ↦
    if h : q.val < S1 then N1.init ⟨q.val, h⟩ else N2.init ⟨q.val - S1, by omega⟩
  trans := fun q a q' ↦
    if h : q.val < S1 then
      if h' : q'.val < S1 then N1.trans ⟨q.val, h⟩ a ⟨q'.val, h'⟩ else false
    else
      if h' : q'.val < S1 then false
      else N2.trans ⟨q.val - S1, by omega⟩ a ⟨q'.val - S1, by omega⟩
  accept := fun q ↦
    if h : q.val < S1 then N1.accept ⟨q.val, h⟩ else N2.accept ⟨q.val - S1, by omega⟩

private lemma unionNFA_run {S1 S2 : ℕ} (N1 : FinNFA S1) (N2 : FinNFA S2)
    (st1 : Fin S1 → Bool) (st2 : Fin S2 → Bool) (w : List ℕ) :
    (unionNFA N1 N2).run (fun q ↦
      if h : q.val < S1 then st1 ⟨q.val, h⟩ else st2 ⟨q.val - S1, by omega⟩) w =
      fun q ↦ if h : q.val < S1 then N1.run st1 w ⟨q.val, h⟩
        else N2.run st2 w ⟨q.val - S1, by omega⟩ := by
  induction w generalizing st1 st2 with
  | nil => rfl
  | cons a ws ih =>
    simp only [FinNFA.run, List.foldl_cons]
    have hstep : (unionNFA N1 N2).step (fun q ↦
        if h : q.val < S1 then st1 ⟨q.val, h⟩ else st2 ⟨q.val - S1, by omega⟩) a =
        fun q' ↦ if h : q'.val < S1 then N1.step st1 a ⟨q'.val, h⟩
          else N2.step st2 a ⟨q'.val - S1, by omega⟩ := by
      funext q'; rw [Bool.eq_iff_iff, finNFA_step_true]
      by_cases hq' : q'.val < S1
      · simp only [hq', ↓reduceDIte, finNFA_step_true]
        constructor
        · rintro ⟨q, h1, h2⟩
          by_cases hq : q.val < S1
          · simp only [hq, ↓reduceDIte] at h1
            simp only [unionNFA, hq, hq', ↓reduceDIte] at h2
            exact ⟨⟨q.val, hq⟩, h1, h2⟩
          · simp [unionNFA, hq, hq'] at h2
        · rintro ⟨q, h1, h2⟩
          exact ⟨⟨q.val, by omega⟩, by simp [q.isLt, h1], by simp [unionNFA, q.isLt, hq', h2]⟩
      · simp only [hq', ↓reduceDIte, finNFA_step_true]
        constructor
        · rintro ⟨q, h1, h2⟩
          by_cases hq : q.val < S1
          · simp [unionNFA, hq, hq'] at h2
          · simp only [hq, ↓reduceDIte] at h1
            simp only [unionNFA, hq, hq', ↓reduceDIte] at h2
            exact ⟨⟨q.val - S1, by omega⟩, h1, h2⟩
        · rintro ⟨q, h1, h2⟩
          refine ⟨⟨S1 + q.val, by omega⟩, ?_, ?_⟩
          · simp [show ¬ S1 + q.val < S1 by omega, h1]
          · simp [unionNFA, show ¬ S1 + q.val < S1 by omega, hq', h2]
    rw [hstep]; exact ih (N1.step st1 a) (N2.step st2 a)

private lemma unionNFA_accepts {S1 S2 : ℕ} (N1 : FinNFA S1) (N2 : FinNFA S2) (w : List ℕ) :
    (unionNFA N1 N2).accepts w = (N1.accepts w || N2.accepts w) := by
  have hrun : (unionNFA N1 N2).run (unionNFA N1 N2).init w =
      fun q ↦ if h : q.val < S1 then N1.run N1.init w ⟨q.val, h⟩
        else N2.run N2.init w ⟨q.val - S1, by omega⟩ :=
    unionNFA_run N1 N2 N1.init N2.init w
  rw [Bool.eq_iff_iff]
  simp only [FinNFA.accepts, hrun, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
    true_and, Bool.and_eq_true]
  constructor
  · rintro ⟨q, h1, h2⟩
    by_cases hq : q.val < S1
    · simp only [hq, ↓reduceDIte] at h1
      simp only [unionNFA, hq, ↓reduceDIte] at h2
      exact Or.inl ⟨⟨q.val, hq⟩, h1, h2⟩
    · simp only [hq, ↓reduceDIte] at h1
      simp only [unionNFA, hq, ↓reduceDIte] at h2
      exact Or.inr ⟨⟨q.val - S1, by omega⟩, h1, h2⟩
  · rintro (⟨q, h1, h2⟩ | ⟨q, h1, h2⟩)
    · exact ⟨⟨q.val, by omega⟩, by simp [q.isLt, h1], by simp [unionNFA, q.isLt, h2]⟩
    · refine ⟨⟨S1 + q.val, by omega⟩, ?_, ?_⟩
      · simp [show ¬ S1 + q.val < S1 by omega, h1]
      · simp [unionNFA, show ¬ S1 + q.val < S1 by omega, h2]

private def branchesNFA (A : ℕ) : (Bs : List (List RegexTerm)) → FinNFA (Bs.map branchStates).sum
  | [] => { init := Fin.elim0, trans := fun q _ _ ↦ q.elim0, accept := Fin.elim0 }
  | B :: Bs => unionNFA (branchNFA A B) (branchesNFA A Bs)

private lemma branchesNFA_accepts (A : ℕ) (Bs : List (List RegexTerm)) (w : List ℕ) :
    (branchesNFA A Bs).accepts w = true ↔ ∃ B ∈ Bs, branchMatches A B w := by
  induction Bs with
  | nil => simp [branchesNFA, FinNFA.accepts]
  | cons B Bs ih =>
    change (unionNFA (branchNFA A B) (branchesNFA A Bs)).accepts w = true ↔ _
    rw [unionNFA_accepts, Bool.or_eq_true, branchNFA_accepts, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- **Doubly-exponential shortest non-member bound**: if `e ∈ RegExpDNFNonUniversal`, then there
exists a word `w ∉ L(e)` over `{0, ..., e.numChars - 1}` of length `< 2 ^ (2 ^ expBound e)`. -/
theorem exists_short_nonmember_of_nonUniversal {e : RegExpDNF}
    (h : e ∈ RegExpDNFNonUniversal) :
    ∃ w : List ℕ, (∀ b ∈ w, b < e.numChars) ∧ ¬ e.matches w ∧ w.length < 2 ^ (2 ^ expBound e) := by
  classical
  have hexLen : ∃ m : ℕ, ∃ w : List ℕ,
      w.length = m ∧ (∀ b ∈ w, b < e.numChars) ∧ ¬ e.matches w := by
    rcases h with ⟨w, hw, hnm⟩; exact ⟨w.length, w, rfl, hw, hnm⟩
  let m := Nat.find hexLen
  obtain ⟨w, hw_len, hw_al, hw_nm⟩ := Nat.find_spec hexLen
  have hmin : ∀ w' : List ℕ, (∀ b ∈ w', b < e.numChars) → ¬ e.matches w' → m ≤ w'.length := by
    intro w' hw' hnm'
    exact Nat.find_min' hexLen ⟨w', rfl, hw', hnm'⟩
  set N := branchesNFA e.numChars e.branches
  have hlt_S : w.length < 2 ^ totalStates e := by
    by_contra hge
    have hge' : 2 ^ totalStates e ≤ w.length := not_lt.mp hge
    let f : Fin (w.length + 1) → (Fin (totalStates e) → Bool) :=
      fun i ↦ N.run N.init (w.take i.val)
    have hcard : Fintype.card (Fin (totalStates e) → Bool) < Fintype.card (Fin (w.length + 1)) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm hfeq.symm (by have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega)
    let w' := w.take i.val ++ w.drop j.val
    have hw'_len : w'.length < m := by
      simp only [w', List.length_append, List.length_take, List.length_drop]
      omega
    have hw'_al : ∀ b ∈ w', b < e.numChars := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hw_al b (List.mem_of_mem_take hb)
      · exact hw_al b (List.mem_of_mem_drop hb)
    have hfeq' : N.run N.init (w.take i.val) = N.run N.init (w.take j.val) := hfeq
    have hrun_eq : N.run N.init w' = N.run N.init w := by
      calc N.run N.init w'
          = N.run (N.run N.init (w.take i.val)) (w.drop j.val) := finNFA_run_append ..
        _ = N.run (N.run N.init (w.take j.val)) (w.drop j.val) := by rw [hfeq']
        _ = N.run N.init (w.take j.val ++ w.drop j.val) := (finNFA_run_append ..).symm
        _ = N.run N.init w := by rw [List.take_append_drop]
    have hw'_nm : ¬ e.matches w' := by
      intro hm'
      have hacc' : N.accepts w' = true := (branchesNFA_accepts e.numChars e.branches w').mpr hm'
      have hacc : N.accepts w = true := by simpa [FinNFA.accepts, hrun_eq] using hacc'
      exact hw_nm ((branchesNFA_accepts e.numChars e.branches w).mp hacc)
    have := hmin w' hw'_al hw'_nm
    omega
  exact ⟨w, hw_al, hw_nm, lt_of_lt_of_le hlt_S
    (Nat.pow_le_pow_right (by norm_num) (totalStates_le_two_pow_expBound e))⟩

/-! ### Part 3: Polynomial-Time Combinators for `RegExpDNF` and `expBound` -/

/-- `termLogBound` is computable in polynomial time from `encRegexTerm` to `encUnary`. -/
theorem computableInPolyTime_termLogBound :
    ComputableInPolyTime termLogBound encRegexTerm encUnary := by
  have hdec : ComputableInPolyTime regexTermToTuple encRegexTerm
      (encPair encUnary (encPair encUnary encNat)) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl
  have htag : ComputableInPolyTime (fun t ↦ (regexTermToTuple t).1) encRegexTerm encUnary :=
    (ComputableInPolyTime.fst encUnary (encPair encUnary encNat)).comp hdec
  have hbin : ComputableInPolyTime (fun t ↦ (regexTermToTuple t).2.2) encRegexTerm encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encNat)).comp hdec)
  have hsz : ComputableInPolyTime (fun t ↦ Nat.size (regexTermToTuple t).2.2)
      encRegexTerm encUnary :=
    ComputableInPolyTime.binary_size.comp hbin
  have hge3 : ComputableInPolyTime (fun t ↦ decide (3 ≤ (regexTermToTuple t).1))
      encRegexTerm encBool := by
    have h3 : ComputableInPolyTime (fun _ : RegexTerm ↦ (3 : ℕ)) encRegexTerm encUnary :=
      ComputableInPolyTime.const 3
    have hle : ComputableInPolyTime (fun t ↦ decide (3 ≤ (regexTermToTuple t).1))
        encRegexTerm encBool := ComputableInPolyTime.unary_le.comp (h3.prod htag)
    exact hle
  have hadd2 : ComputableInPolyTime (fun t ↦ Nat.size (regexTermToTuple t).2.2 + 2)
      encRegexTerm encUnary :=
    ComputableInPolyTime.unary_add.comp (hsz.prod (ComputableInPolyTime.const 2))
  have hite : ComputableInPolyTime
      (fun t ↦ if decide (3 ≤ (regexTermToTuple t).1) then
        Nat.size (regexTermToTuple t).2.2 + 2 else 2) encRegexTerm encUnary :=
    ComputableInPolyTime.ite hge3 hadd2 (ComputableInPolyTime.const 2)
  refine hite.of_enc_eq fun t ↦ congrArg encUnary ?_
  cases t <;> rfl

/-- Sum of a unary-encoded list of natural numbers is computable in polynomial time. -/
private lemma pt_unary_sum : ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hflat : ComputableInPolyTime (fun l : List ℕ ↦ l.flatMap List.range)
      (encList encUnary) (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd (encList encUnary) encUnary))
  have hlen : ComputableInPolyTime (fun l : List ℕ ↦ (l.flatMap List.range).length)
      (encList encUnary) encUnary :=
    (ComputableInPolyTime.length encUnary).comp hflat
  refine hlen.of_enc_eq fun l ↦ congrArg encUnary ?_
  simp [List.length_flatMap]

/-- `expBound` is computable in polynomial time from `encRegExpDNF` to `encUnary`. -/
theorem computableInPolyTime_expBound :
    ComputableInPolyTime expBound encRegExpDNF encUnary := by
  have hbranch : ComputableInPolyTime
      (fun B : List RegexTerm ↦ B.foldl (fun a t ↦ a + termLogBound t) 2)
      encRegexBranch encUnary := by
    have hmap : ComputableInPolyTime (List.map termLogBound) encRegexBranch (encList encUnary) :=
      ComputableInPolyTime.map computableInPolyTime_termLogBound
    have h2 : ComputableInPolyTime (fun l : List ℕ ↦ 2 + l.sum) (encList encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 2).prod pt_unary_sum)
    refine (h2.comp hmap).of_enc_eq fun B ↦ congrArg encUnary ?_
    rw [foldl_add_eq termLogBound B 2]; rfl
  have hmapB : ComputableInPolyTime
      (List.map fun B : List RegexTerm ↦ B.foldl (fun a t ↦ a + termLogBound t) 2)
      encRegexBranchList (encList encUnary) :=
    ComputableInPolyTime.map hbranch
  have hsumB : ComputableInPolyTime (fun l : List ℕ ↦ 2 + l.sum) (encList encUnary) encUnary :=
    ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 2).prod pt_unary_sum)
  have hbr : ComputableInPolyTime (fun e : RegExpDNF ↦ e.branches)
      encRegExpDNF encRegexBranchList := by fun_prop
  refine (hsumB.comp (hmapB.comp hbr)).of_enc_eq fun e ↦ congrArg encUnary ?_
  unfold expBound
  rw [foldl_add_eq]; rfl

/-- Polynomial-time constructor for `RegexTerm.char`. -/
lemma computableInPolyTime_regexTerm_char {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a ↦ RegexTerm.char (f a)) enc encRegexTerm := by
  have ht : ComputableInPolyTime (fun a ↦ ((0, (f a, 0)) : ℕ × ℕ × ℕ)) enc
      (encPair encUnary (encPair encUnary encNat)) :=
    (ComputableInPolyTime.const 0).prod (hf.prod (ComputableInPolyTime.const 0))
  exact ht.of_enc_eq fun _ ↦ rfl

/-- Polynomial-time constructor for `RegexTerm.anyPow`. -/
lemma computableInPolyTime_regexTerm_anyPow {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a ↦ RegexTerm.anyPow (f a)) enc encRegexTerm := by
  have ht : ComputableInPolyTime (fun a ↦ ((3, (0, f a)) : ℕ × ℕ × ℕ)) enc
      (encPair encUnary (encPair encUnary encNat)) :=
    (ComputableInPolyTime.const 3).prod ((ComputableInPolyTime.const 0).prod hf)
  exact ht.of_enc_eq fun _ ↦ rfl

/-- Polynomial-time constructor for `RegexTerm.anyLt`. -/
lemma computableInPolyTime_regexTerm_anyLt {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a ↦ RegexTerm.anyLt (f a)) enc encRegexTerm := by
  have ht : ComputableInPolyTime (fun a ↦ ((4, (0, f a)) : ℕ × ℕ × ℕ)) enc
      (encPair encUnary (encPair encUnary encNat)) :=
    (ComputableInPolyTime.const 4).prod ((ComputableInPolyTime.const 0).prod hf)
  exact ht.of_enc_eq fun _ ↦ rfl

/-- Polynomial-time constructor for `RegexTerm.notChar`. -/
lemma computableInPolyTime_regexTerm_notChar {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a ↦ RegexTerm.notChar (f a)) enc encRegexTerm := by
  have ht : ComputableInPolyTime (fun a ↦ ((1, (f a, 0)) : ℕ × ℕ × ℕ)) enc
      (encPair encUnary (encPair encUnary encNat)) :=
    (ComputableInPolyTime.const 1).prod (hf.prod (ComputableInPolyTime.const 0))
  exact ht.of_enc_eq fun _ ↦ rfl

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem regexTermToTuple_def (t : RegexTerm) :
    regexTermToTuple t = match t with
      | .char a => (0, a, 0)
      | .notChar a => (1, a, 0)
      | .anyStar => (2, 0, 0)
      | .anyPow k => (3, 0, k)
      | .anyLt k => (4, 0, k) := by
  cases t <;> rfl

theorem RegexTerm.matches_def (numChars : ℕ) (t : RegexTerm) (w : List ℕ) :
    t.matches numChars w = match t with
      | .char a => a < numChars ∧ w = [a]
      | .notChar a => ∃ b < numChars, b ≠ a ∧ w = [b]
      | .anyStar => ∀ b ∈ w, b < numChars
      | .anyPow k => w.length = k ∧ ∀ b ∈ w, b < numChars
      | .anyLt k => w.length < k ∧ ∀ b ∈ w, b < numChars := by
  cases t <;> rfl

theorem branchMatches_nil (numChars : ℕ) (w : List ℕ) :
    branchMatches numChars [] w = (w = []) := rfl

theorem branchMatches_cons (numChars : ℕ) (t : RegexTerm) (ts : List RegexTerm) (w : List ℕ) :
    branchMatches numChars (t :: ts) w =
      ∃ u v, w = u ++ v ∧ t.matches numChars u ∧ branchMatches numChars ts v := rfl

theorem branchMatches_def (numChars : ℕ) (B : List RegexTerm) (w : List ℕ) :
    branchMatches numChars B w = match B with
      | [] => w = []
      | t :: ts => ∃ u v, w = u ++ v ∧ t.matches numChars u ∧ branchMatches numChars ts v := by
  cases B <;> rfl

end Papers.arxiv_2610_15478
