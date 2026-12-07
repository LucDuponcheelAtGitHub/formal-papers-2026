module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-!
# Concrete Example: Uncompletable Words for $\{00, 01, 11, 001\}$

This module formalizes the concrete binary code $C = \{00, 01, 11, 001\}$ in Lean with standard
axioms (`false` encodes `0` and `true` encodes `1`). It establishes unique decipherability via the
residual-`1` cancellation invariant, verifies the exact minimum uncompletable word length `5` via
the six-state flower automaton and an explicit `19`-bit covering concatenation, and checks the
cycle-compressed matrices $T_{11}$, $P$, $L_0$, $H$, and path counts $F_0 = 2$, $F_1 = 4$,
$F_2 = 7 < 8$.

## Main declarations

- `C`, `Completable`, `edge`, `step`, `run`: the code $\{00, 01, 11, 001\}$, completability, and
  flower-automaton transitions on `State = Fin 6`.
- `isCode_C`, `C_not_prefix_code`, `C_not_suffix_code`: unique decipherability and failure of the
  prefix/suffix conditions.
- `not_completable_of_killing`, `shortest_not_completable`, `constructed_not_completable`: killing
  criterion and uncompletability of `10110` (length `5`) and `00110001100` (length `11`).
- `coverPieces`, `cover`, `every_shorter_word_completable`, `minimum_is_five`: exact minimality
  `U(C) = 5` and bound `11 ≤ 4 * 3^2 - 3 * 3`.
- `B`, `BWord`, `L0`, `H`, `P`, `T`, `T11`, `A`, `F0`, `F1`, `F2`: flower adjacency matrices,
  cycle compression matrices, zero product `T11 * P * T11 = 0`, mass `1 < 2`, and weighted counts
  `F0 = 2`, `F1 = 4`, `F2 = 7 < 8`.

## Source correspondence

Formalizes the concrete example in Section 3 and Figure 3 of Chandelkar and Chadha
(`arXiv:2609.30817v2`, `code-bounds-proof.tex`, lines 634–716), extending the standalone
verification in `anc/proof/Proof/Concrete.lean` with unique decipherability, cycle-compression
matrices, weighted path counts, and a kernel-efficient covering check.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.Concrete

/-- Binary words over `{0, 1}`, where `false` represents `0` and `true` represents `1`. -/
abbrev Word := List Bool

/-- Definitional unfolding of `Word`. -/
theorem Word_def : Word = List Bool := rfl

/-- States of the six-vertex flower automaton for `{00, 01, 11, 001}` (`0` is the root). -/
abbrev State := Fin 6

/-- Definitional unfolding of `State`. -/
theorem State_def : State = Fin 6 := rfl

/-- The concrete binary code `{00, 01, 11, 001}`. -/
def C : Finset Word :=
  {[false, false], [false, true], [true, true], [false, false, true]}

/-- Definitional unfolding of `C`. -/
theorem C_def :
    C = {[false, false], [false, true], [true, true], [false, false, true]} := rfl

/-- A word is completable if it occurs as a contiguous factor of a concatenation of codewords. -/
def Completable (w : Word) : Prop :=
  ∃ cs : List Word, (∀ c ∈ cs, c ∈ C) ∧ w.IsInfix cs.flatten

/-- Definitional unfolding of `Completable`. -/
theorem Completable_def (w : Word) :
    Completable w ↔ ∃ cs : List Word, (∀ c ∈ cs, c ∈ C) ∧ w.IsInfix cs.flatten :=
  Iff.rfl

/-- Outgoing flower-automaton transitions from state `s` on symbol `b`. -/
def edge (s : State) (b : Bool) : Finset State :=
  match s.val, b with
  | 0, false => {1, 2, 4}
  | 0, true => {3}
  | 1, false => {0}
  | 2, true => {0}
  | 3, true => {0}
  | 4, false => {5}
  | 5, true => {0}
  | _, _ => ∅

/-- Definitional unfolding of `edge`. -/
theorem edge_def (s : State) (b : Bool) :
    edge s b =
      match s.val, b with
      | 0, false => {1, 2, 4}
      | 0, true => {3}
      | 1, false => {0}
      | 2, true => {0}
      | 3, true => {0}
      | 4, false => {5}
      | 5, true => {0}
      | _, _ => ∅ := rfl

/-- Single-letter image of a state set `S` under symbol `b`. -/
def step (S : Finset State) (b : Bool) : Finset State :=
  S.biUnion (fun s => edge s b)

/-- Definitional unfolding of `step`. -/
theorem step_def (S : Finset State) (b : Bool) :
    step S b = S.biUnion (fun s => edge s b) := rfl

/-- Multi-letter image of a state set `S` along a word `w`. -/
def run (S : Finset State) (w : Word) : Finset State :=
  w.foldl step S

/-- Definitional unfolding of `run`. -/
theorem run_def (S : Finset State) (w : Word) :
    run S w = w.foldl step S := rfl

/-- Single-letter transitions are monotone with respect to subset inclusion. -/
lemma step_mono (b : Bool) {S T : Finset State} (h : S ⊆ T) : step S b ⊆ step T b := by
  intro q hq
  obtain ⟨s, hs, hsq⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨s, h hs, hsq⟩

/-- Multi-letter runs are monotone with respect to subset inclusion. -/
lemma run_mono (w : Word) {S T : Finset State} (h : S ⊆ T) : run S w ⊆ run T w := by
  induction w generalizing S T with
  | nil => exact h
  | cons b w ih => exact ih (step_mono b h)

/-- Running a concatenation composes the runs sequentially. -/
lemma run_append (S : Finset State) (u v : Word) : run S (u ++ v) = run (run S u) v := by
  simp [run, List.foldl_append]

/-- Running any word from the empty state set produces the empty set. -/
lemma run_empty (w : Word) : run ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [run, step] using ih

/-- Every codeword in `C` induces a closed walk from the root `0` back to `0`. -/
lemma codeword_loop : ∀ c ∈ C, (0 : State) ∈ run {0} c := by decide

/-- Any concatenation of codewords in `C` maps the root `0` to a set containing `0`. -/
lemma concatenation_loop (cs : List Word) (hcs : ∀ c ∈ cs, c ∈ C) :
    (0 : State) ∈ run {0} cs.flatten := by
  induction cs with
  | nil => simp [run]
  | cons c cs ih =>
    have hc := codeword_loop c (hcs c (by simp))
    have hcs' : ∀ x ∈ cs, x ∈ C := fun x hx => hcs x (by simp [hx])
    have hsub : ({0} : Finset State) ⊆ run {0} c := by simpa using hc
    have ht := run_mono cs.flatten hsub (ih hcs')
    simpa [List.flatten_cons, run_append] using ht

/-- A word killing all six states cannot occur as a factor of any concatenation from `C`. -/
theorem not_completable_of_killing (w : Word) (hw : run Finset.univ w = ∅) :
    ¬ Completable w := by
  rintro ⟨cs, hcs, p, s, heq⟩
  have hloop := concatenation_loop cs hcs
  have hsub : run (run {0} p) w ⊆ run Finset.univ w :=
    run_mono w (Finset.subset_univ _)
  have hz : run (run {0} p) w = ∅ := Finset.subset_empty.mp (hw ▸ hsub)
  rw [← heq, run_append, run_append, hz, run_empty] at hloop
  exact Finset.notMem_empty _ hloop

/-- The shortest uncompletable word `10110` for `C`, of length `5`. -/
def shortest : Word := [true, false, true, true, false]

/-- Definitional unfolding of `shortest`. -/
theorem shortest_def : shortest = [true, false, true, true, false] := rfl

/-- The uncompletable word `00110001100` produced by the cycle-compression construction. -/
def constructed : Word :=
  [false, false, true, true, false, false, false, true, true, false, false]

/-- Definitional unfolding of `constructed`. -/
theorem constructed_def :
    constructed =
      [false, false, true, true, false, false, false, true, true, false, false] := rfl

/-- The word `10110` kills every state of the flower automaton. -/
theorem shortest_kills : run Finset.univ shortest = ∅ := by decide

/-- The constructed word `00110001100` kills every state of the flower automaton. -/
theorem constructed_kills : run Finset.univ constructed = ∅ := by decide

/-- The word `10110` is uncompletable for `C`. -/
theorem shortest_not_completable : ¬ Completable shortest :=
  not_completable_of_killing shortest shortest_kills

/-- The constructed word `00110001100` is uncompletable for `C`. -/
theorem constructed_not_completable : ¬ Completable constructed :=
  not_completable_of_killing constructed constructed_kills

/-- Sequence of nine codewords whose concatenation contains every binary word of length `< 5`. -/
def coverPieces : List Word :=
  [[true, true], [true, true], [false, false], [false, false, true], [false, false],
   [true, true], [false, true], [false, true], [true, true]]

/-- Definitional unfolding of `coverPieces`. -/
theorem coverPieces_def :
    coverPieces =
      [[true, true], [true, true], [false, false], [false, false, true], [false, false],
       [true, true], [false, true], [false, true], [true, true]] := rfl

/-- The flattened `19`-bit covering word `1111000010011010111`. -/
def cover : Word := coverPieces.flatten

/-- Definitional unfolding of `cover`. -/
theorem cover_def : cover = coverPieces.flatten := rfl

/-- Every piece of `coverPieces` is a codeword in `C`. -/
theorem cover_valid : ∀ c ∈ coverPieces, c ∈ C := by decide

/-- List of all binary words of exact length `n`. -/
def allWordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (allWordsOfLen n).map (false :: ·) ++ (allWordsOfLen n).map (true :: ·)

/-- Definitional unfolding of `allWordsOfLen`. -/
theorem allWordsOfLen_def (n : ℕ) :
    allWordsOfLen n =
      match n with
      | 0 => [[]]
      | k + 1 => (allWordsOfLen k).map (false :: ·) ++ (allWordsOfLen k).map (true :: ·) := by
  cases n <;> rfl

/-- Every word belongs to `allWordsOfLen` at its length. -/
theorem mem_allWordsOfLen (w : Word) : w ∈ allWordsOfLen w.length := by
  induction w with
  | nil => simp [allWordsOfLen]
  | cons b w ih =>
    cases b with
    | false => exact List.mem_append_left _ (List.mem_map_of_mem ih)
    | true => exact List.mem_append_right _ (List.mem_map_of_mem ih)

/-- Boolean prefix check for binary words. -/
def isPrefixBool : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => (a == b) && isPrefixBool u v

/-- Definitional unfolding of `isPrefixBool`. -/
theorem isPrefixBool_def (u v : Word) :
    isPrefixBool u v =
      match u, v with
      | [], _ => true
      | _ :: _, [] => false
      | a :: u', b :: v' => (a == b) && isPrefixBool u' v' := by
  cases u <;> cases v <;> rfl

/-- `isPrefixBool u v = true` holds if and only if `u` is a prefix of `v`. -/
theorem isPrefixBool_eq_true_iff (u v : Word) : isPrefixBool u v = true ↔ u <+: v := by
  induction u generalizing v with
  | nil => simp [isPrefixBool]
  | cons a u ih =>
    cases v with
    | nil => simp [isPrefixBool]
    | cons b v =>
      simp [isPrefixBool, Bool.and_eq_true, ih, List.cons_prefix_cons]

/-- Boolean infix (contiguous factor) check for binary words. -/
def isInfixBool (w : Word) : Word → Bool
  | [] => isPrefixBool w []
  | a :: v => isPrefixBool w (a :: v) || isInfixBool w v

/-- Definitional unfolding of `isInfixBool`. -/
theorem isInfixBool_def (w u : Word) :
    isInfixBool w u =
      match u with
      | [] => isPrefixBool w []
      | a :: v => isPrefixBool w (a :: v) || isInfixBool w v := by
  cases u <;> rfl

/-- If `isInfixBool w u = true`, then `w` is a contiguous factor of `u`. -/
theorem isInfixBool_imp_isInfix (w u : Word) (h : isInfixBool w u = true) : w.IsInfix u := by
  induction u with
  | nil =>
    exact ((isPrefixBool_eq_true_iff w []).mp h).isInfix
  | cons a v ih =>
    rcases Bool.or_eq_true_iff.mp h with hp | hi
    · exact ((isPrefixBool_eq_true_iff w (a :: v)).mp hp).isInfix
    · obtain ⟨s, t, hst⟩ := ih hi
      exact ⟨a :: s, t, by simpa using congrArg (a :: ·) hst⟩

/-- All binary words of length strictly less than `5`. -/
def shortWords : List Word :=
  allWordsOfLen 0 ++ allWordsOfLen 1 ++ allWordsOfLen 2 ++ allWordsOfLen 3 ++ allWordsOfLen 4

/-- Definitional unfolding of `shortWords`. -/
theorem shortWords_def :
    shortWords =
      allWordsOfLen 0 ++ allWordsOfLen 1 ++ allWordsOfLen 2 ++
        allWordsOfLen 3 ++ allWordsOfLen 4 := rfl

/-- Boolean verification that every word of length `< 5` occurs inside `cover`. -/
theorem all_short_words_infix_bool :
    shortWords.all (fun w => isInfixBool w cover) = true := by decide

/-- Every binary word of length `< 5` is a contiguous factor of `cover`. -/
theorem short_words_infix (w : Word) (hw : w.length < 5) : w.IsInfix cover := by
  have hall : ∀ u ∈ shortWords, isInfixBool u cover = true :=
    List.all_eq_true.mp all_short_words_infix_bool
  apply isInfixBool_imp_isInfix
  apply hall
  have hmem := mem_allWordsOfLen w
  have hn : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 ∨ w.length = 4 := by
    omega
  rcases hn with h | h | h | h | h <;> rw [h] at hmem <;> simp [shortWords, hmem]

/-- Every indexed binary word of length `< 5` is a contiguous factor of `cover`. -/
theorem short_words_in_cover :
    ∀ n : Fin 5, ∀ f : Fin n.val → Bool, (List.ofFn f).IsInfix cover := by
  intro n f
  exact short_words_infix (List.ofFn f) (by simp)

/-- Every binary word of length strictly less than `5` is completable for `C`. -/
theorem every_shorter_word_completable (w : Word) (hw : w.length < 5) : Completable w :=
  ⟨coverPieces, cover_valid, short_words_infix w hw⟩

/-- Exact minimum uncompletable word length for `C` is `5`. -/
theorem minimum_is_five :
    shortest.length = 5 ∧ ¬ Completable shortest ∧
      (∀ w : Word, w.length < 5 → Completable w) :=
  ⟨rfl, shortest_not_completable, every_shorter_word_completable⟩

/-- The constructed uncompletable word satisfies `length ≤ 4k^2 - 3k` at `k = 3`. -/
theorem constructed_within_bound : constructed.length ≤ 4 * 3 ^ 2 - 3 * 3 := by decide

/-- Membership characterization of `C = {00, 01, 11, 001}`. -/
private lemma mem_C_iff (c : Word) :
    c ∈ C ↔
      c = [false, false] ∨ c = [false, true] ∨ c = [true, true] ∨ c = [false, false, true] := by
  simp [C]

/-- Cancellation invariant for `C`: equal products agree and residual `[true]` never matches. -/
private lemma isCode_C_aux :
    ∀ n : ℕ, ∀ u v : List Word,
      u.flatten.length + v.flatten.length ≤ n →
      (∀ c ∈ u, c ∈ C) → (∀ c ∈ v, c ∈ C) →
      (u.flatten = v.flatten → u = v) ∧ ([true] ++ u.flatten ≠ v.flatten) := by
  intro n
  induction n with
  | zero =>
    intro u v hlen hu hv
    have hu0 : u = [] := by
      cases u with
      | nil => rfl
      | cons c u' =>
        rcases (mem_C_iff c).mp (hu c (by simp)) with rfl | rfl | rfl | rfl <;> simp at hlen
    have hv0 : v = [] := by
      cases v with
      | nil => rfl
      | cons d v' =>
        rcases (mem_C_iff d).mp (hv d (by simp)) with rfl | rfl | rfl | rfl <;> simp at hlen
    subst hu0 hv0
    exact ⟨fun _ => rfl, by simp⟩
  | succ n ih =>
    intro u v hlen hu hv
    refine ⟨?_, ?_⟩
    · intro heq
      cases u with
      | nil =>
        cases v with
        | nil => rfl
        | cons d v' =>
          rcases (mem_C_iff d).mp (hv d (by simp)) with rfl | rfl | rfl | rfl <;> simp at heq
      | cons c u' =>
        cases v with
        | nil =>
          rcases (mem_C_iff c).mp (hu c (by simp)) with rfl | rfl | rfl | rfl <;> simp at heq
        | cons d v' =>
          have hu' : ∀ x ∈ u', x ∈ C := fun x hx => hu x (by simp [hx])
          have hv' : ∀ x ∈ v', x ∈ C := fun x hx => hv x (by simp [hx])
          rcases (mem_C_iff c).mp (hu c (by simp)) with rfl | rfl | rfl | rfl <;>
            rcases (mem_C_iff d).mp (hv d (by simp)) with rfl | rfl | rfl | rfl <;>
            simp only [List.flatten_cons, List.cons_append, List.nil_append,
              List.cons.injEq, Bool.true_eq_false, Bool.false_eq_true,
              false_and, true_and] at heq
          · have hlt : u'.flatten.length + v'.flatten.length ≤ n := by
              simp only [List.flatten_cons, List.length_append, List.length_cons,
                List.length_nil] at hlen
              omega
            exact congrArg ([false, false] :: ·) ((ih u' v' hlt hu' hv').1 heq)
          · have hlt : v'.flatten.length + u'.flatten.length ≤ n := by
              simp only [List.flatten_cons, List.length_append, List.length_cons,
                List.length_nil] at hlen
              omega
            exact False.elim ((ih v' u' hlt hv' hu').2 heq.symm)
          · have hlt : u'.flatten.length + v'.flatten.length ≤ n := by
              simp only [List.flatten_cons, List.length_append, List.length_cons,
                List.length_nil] at hlen
              omega
            exact congrArg ([false, true] :: ·) ((ih u' v' hlt hu' hv').1 heq)
          · have hlt : u'.flatten.length + v'.flatten.length ≤ n := by
              simp only [List.flatten_cons, List.length_append, List.length_cons,
                List.length_nil] at hlen
              omega
            exact congrArg ([true, true] :: ·) ((ih u' v' hlt hu' hv').1 heq)
          · have hlt : u'.flatten.length + v'.flatten.length ≤ n := by
              simp only [List.flatten_cons, List.length_append, List.length_cons,
                List.length_nil] at hlen
              omega
            exact False.elim ((ih u' v' hlt hu' hv').2 heq)
          · have hlt : u'.flatten.length + v'.flatten.length ≤ n := by
              simp only [List.flatten_cons, List.length_append, List.length_cons,
                List.length_nil] at hlen
              omega
            exact congrArg ([false, false, true] :: ·) ((ih u' v' hlt hu' hv').1 heq)
    · intro hres
      cases v with
      | nil => simp at hres
      | cons d v' =>
        have hv' : ∀ x ∈ v', x ∈ C := fun x hx => hv x (by simp [hx])
        rcases (mem_C_iff d).mp (hv d (by simp)) with rfl | rfl | rfl | rfl
        · simp at hres
        · simp at hres
        · simp only [List.flatten_cons, List.cons_append, List.nil_append,
            List.cons.injEq, true_and] at hres
          have hlt : v'.flatten.length + u.flatten.length ≤ n := by
            simp only [List.flatten_cons, List.length_append, List.length_cons,
              List.length_nil] at hlen
            omega
          exact (ih v' u hlt hv' hu).2 hres.symm
        · simp at hres

/-- The set `C = {00, 01, 11, 001}` is uniquely decipherable (a code). -/
theorem isCode_C :
    ∀ u v : List Word,
      (∀ c ∈ u, c ∈ C) → (∀ c ∈ v, c ∈ C) → u.flatten = v.flatten → u = v :=
  fun u v hu hv heq =>
    (isCode_C_aux (u.flatten.length + v.flatten.length) u v le_rfl hu hv).1 heq

/-- `C` is not a prefix code because `00` is a proper prefix of `001`. -/
theorem C_not_prefix_code : ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ u <+: v :=
  ⟨[false, false], by decide, [false, false, true], by decide, by decide, by decide⟩

/-- `C` is not a suffix code because `01` is a proper suffix of `001`. -/
theorem C_not_suffix_code : ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ u <:+ v :=
  ⟨[false, true], by decide, [false, false, true], by decide, by decide, by decide⟩

/-- Single-letter adjacency matrix `B_b` on the six-state flower automaton. -/
def B (b : Bool) : Matrix State State ℕ :=
  fun p q => if q ∈ edge p b then 1 else 0

/-- Definitional unfolding of `B`. -/
theorem B_def (b : Bool) (p q : State) :
    B b p q = if q ∈ edge p b then 1 else 0 := rfl

/-- Word path-count matrix `B_w` on the six-state flower automaton. -/
def BWord : Word → Matrix State State ℕ
  | [] => 1
  | b :: w => B b * BWord w

/-- Definitional unfolding of `BWord`. -/
theorem BWord_def (w : Word) :
    BWord w =
      match w with
      | [] => 1
      | b :: ws => B b * BWord ws := by
  cases w <;> rfl

/-- Word path-count matrices are multiplicative under concatenation. -/
theorem BWord_append (u v : Word) : BWord (u ++ v) = BWord u * BWord v := by
  induction u with
  | nil => simp [BWord]
  | cons b u ih => simp [BWord, ih, Matrix.mul_assoc]

/-- Reachability along `run S w` matches positive entries of `BWord w`. -/
lemma mem_run_iff_exists_pos_BWord (S : Finset State) (w : Word) (q : State) :
    q ∈ run S w ↔ ∃ p ∈ S, 0 < BWord w p q := by
  induction w generalizing S with
  | nil =>
    simp only [run, List.foldl_nil, BWord, Matrix.one_apply]
    constructor
    · intro hq
      exact ⟨q, hq, by simp⟩
    · rintro ⟨p, hp, hpos⟩
      by_cases hpq : p = q
      · exact hpq ▸ hp
      · simp [hpq] at hpos
  | cons b w ih =>
    simp only [run, List.foldl_cons] at ih ⊢
    rw [ih (step S b)]
    constructor
    · rintro ⟨r, hr, hwr⟩
      obtain ⟨p, hp, hpr⟩ := Finset.mem_biUnion.mp hr
      refine ⟨p, hp, ?_⟩
      change 0 < (B b * BWord w) p q
      rw [Matrix.mul_apply]
      have hterm : 0 < B b p r * BWord w r q := by
        have hb : 0 < B b p r := by simp [B, hpr]
        exact Nat.mul_pos hb hwr
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun j => B b p j * BWord w j q)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
    · rintro ⟨p, hp, hpq⟩
      change 0 < (B b * BWord w) p q at hpq
      rw [Matrix.mul_apply] at hpq
      obtain ⟨r, _, hr⟩ := Finset.sum_pos_iff.mp hpq
      have hpos_mul : 0 < BWord w r q := Nat.pos_of_mul_pos_left hr
      have hpos_B : 0 < B b p r := Nat.pos_of_mul_pos_right hr
      have hpr : r ∈ edge p b := by
        by_contra hnot
        simp [B, hnot] at hpos_B
      exact ⟨r, Finset.mem_biUnion.mpr ⟨p, hp, hpr⟩, hpos_mul⟩

/-- Any word killing all states has zero path matrix `BWord w = 0`. -/
theorem BWord_eq_zero_of_killing (w : Word) (hw : run Finset.univ w = ∅) :
    BWord w = 0 := by
  ext p q
  by_contra hne
  have hpos : 0 < BWord w p q := Nat.pos_of_ne_zero hne
  have hmem : q ∈ run Finset.univ w :=
    (mem_run_iff_exists_pos_BWord Finset.univ w q).mpr ⟨p, Finset.mem_univ p, hpos⟩
  rw [hw] at hmem
  exact Finset.notMem_empty _ hmem

/-- Left compression matrix `L₀ ∈ ℕ^{6 × 2}` indexing `0`-only petal suffixes. -/
def L0 : Matrix State (Fin 2) ℕ :=
  fun q j =>
    match q.val, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | _, _ => 0

/-- Definitional unfolding of `L0`. -/
theorem L0_def (q : State) (j : Fin 2) :
    L0 q j =
      match q.val, j with
      | 0, 0 => 1
      | 1, 1 => 1
      | _, _ => 0 := rfl

/-- Right compression matrix `H ∈ ℕ^{2 × 6}` indexing `0`-only petal prefixes. -/
def H : Matrix (Fin 2) State ℕ :=
  fun i q =>
    match i, q.val with
    | 0, 0 => 1
    | 0, 5 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 1, 4 => 1
    | _, _ => 0

/-- Definitional unfolding of `H`. -/
theorem H_def (i : Fin 2) (q : State) :
    H i q =
      match i, q.val with
      | 0, 0 => 1
      | 0, 5 => 1
      | 1, 1 => 1
      | 1, 2 => 1
      | 1, 4 => 1
      | _, _ => 0 := rfl

/-- `H` and `L0` satisfy the projection-section identity `H * L0 = 1`. -/
theorem H_mul_L0 : H * L0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Cycle rotation matrix `P` on `Fin 2`. -/
def P : Matrix (Fin 2) (Fin 2) ℕ :=
  fun i j => if j = i + 1 then 1 else 0

/-- Definitional unfolding of `P`. -/
theorem P_def (i j : Fin 2) :
    P i j = if j = i + 1 then 1 else 0 := rfl

/-- Cycle-compressed matrix `T_w = H B_w L_0` on `Fin 2`. -/
def T (w : Word) : Matrix (Fin 2) (Fin 2) ℕ :=
  H * BWord w * L0

/-- Definitional unfolding of `T`. -/
theorem T_def (w : Word) : T w = H * BWord w * L0 := rfl

/-- Explicit compressed matrix `T_{11}` on `Fin 2`. -/
def T11 : Matrix (Fin 2) (Fin 2) ℕ :=
  fun i j =>
    match i, j with
    | 0, 0 => 1
    | _, _ => 0

/-- Definitional unfolding of `T11`. -/
theorem T11_def (i j : Fin 2) :
    T11 i j =
      match i, j with
      | 0, 0 => 1
      | _, _ => 0 := rfl

/-- Matrix mass (sum of all entries) on `2 × 2` matrices over `ℕ`. -/
def mass (M : Matrix (Fin 2) (Fin 2) ℕ) : ℕ :=
  ∑ i : Fin 2, ∑ j : Fin 2, M i j

/-- Definitional unfolding of `mass`. -/
theorem mass_def (M : Matrix (Fin 2) (Fin 2) ℕ) :
    mass M = ∑ i : Fin 2, ∑ j : Fin 2, M i j := rfl

/-- The compressed matrix of `11` equals `T11`. -/
theorem T_one_one : T [true, true] = T11 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The compressed matrix of `0` equals the cycle permutation `P`. -/
theorem T_zero : T [false] = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The compressed product `T_{11} P T_{11}` vanishes. -/
theorem T11_mul_P_mul_T11 : T11 * P * T11 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The matrix `T_{11}` has deficient mass `1 < 2`. -/
theorem T11_mass_eq : (∑ i : Fin 2, ∑ j : Fin 2, T11 i j) = 1 := by decide

/-- Equivalence of `T11_mass_eq` expressed via `mass`. -/
theorem mass_T11_eq : mass T11 = 1 := T11_mass_eq

/-- Padding inequality for `0^2` on the concrete flower automaton. -/
theorem BWord_zero_two_le (p q : State) :
    BWord [false, false] p q ≤ (L0 * P ^ 2 * H : Matrix State State ℕ) p q := by
  fin_cases p <;> fin_cases q <;> decide

/-- Padding inequality for `0^3` on the concrete flower automaton. -/
theorem BWord_zero_three_le (p q : State) :
    BWord [false, false, false] p q ≤ (L0 * P ^ 3 * H : Matrix State State ℕ) p q := by
  fin_cases p <;> fin_cases q <;> decide

/-- Exact idempotent equality `B_{0000} = L_0 H`. -/
theorem BWord_zero_four_eq : BWord [false, false, false, false] = L0 * H := by
  ext p q
  fin_cases p <;> fin_cases q <;> decide

/-- Path matrix of `constructed = 00110001100` is the zero matrix. -/
theorem BWord_constructed_eq_zero : BWord constructed = 0 :=
  BWord_eq_zero_of_killing constructed constructed_kills

/-- Total adjacency matrix `A = B_0 + B_1` of the flower automaton. -/
def A : Matrix State State ℕ := B false + B true

/-- Definitional unfolding of `A`. -/
theorem A_def : A = B false + B true := rfl

/-- Left endpoint weight vector `x = 1ᵀ H` on `State`. -/
def xVec : State → ℕ := fun q => ∑ i : Fin 2, H i q

/-- Definitional unfolding of `xVec`. -/
theorem xVec_def (q : State) : xVec q = ∑ i : Fin 2, H i q := rfl

/-- Right endpoint weight vector `y = L_0 1` on `State`. -/
def yVec : State → ℕ := fun p => ∑ j : Fin 2, L0 p j

/-- Definitional unfolding of `yVec`. -/
theorem yVec_def (p : State) : yVec p = ∑ j : Fin 2, L0 p j := rfl

/-- Weighted count `F_n = x A^n y` of length-`n` paths in the flower automaton. -/
def F (n : ℕ) : ℕ :=
  ∑ p : State, ∑ q : State, xVec p * (A ^ n) p q * yVec q

/-- Definitional unfolding of `F`. -/
theorem F_def (n : ℕ) :
    F n = ∑ p : State, ∑ q : State, xVec p * (A ^ n) p q * yVec q := rfl

/-- Weighted path count `F_0`. -/
def F0 : ℕ := F 0

/-- Definitional unfolding of `F0`. -/
theorem F0_def : F0 = F 0 := rfl

/-- Weighted path count `F_1`. -/
def F1 : ℕ := F 1

/-- Definitional unfolding of `F1`. -/
theorem F1_def : F1 = F 1 := rfl

/-- Weighted path count `F_2`. -/
def F2 : ℕ := F 2

/-- Definitional unfolding of `F2`. -/
theorem F2_def : F2 = F 2 := rfl

/-- The zeroth weighted path count satisfies `F_0 = 2`. -/
theorem F0_eq_two : F0 = 2 := by decide

/-- The first weighted path count satisfies `F_1 = 4`. -/
theorem F1_eq_four : F1 = 4 := by decide

/-- The second weighted path count satisfies `F_2 = 7`. -/
theorem F2_eq_seven : F2 = 7 := by decide

/-- Deficiency at length `2`: `F_2 = 7 < 2 * 2^2 = 8`. -/
theorem F2_lt_eight : F2 < 2 * 2 ^ 2 := by decide

/-- At length `2`, `F_2` matches the sum of compressed masses over all `2^2 = 4` binary words. -/
theorem F2_eq_sum_mass :
    F2 = mass (T [false, false]) + mass (T [false, true]) +
      mass (T [true, false]) + mass (T [true, true]) := by decide

end Papers.arxiv_2609_30817.Concrete
