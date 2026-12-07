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

public import Papers.arxiv_2609_30817.CostModel
public import Papers.arxiv_2609_30817.CostMatrix
public import Papers.arxiv_2609_30817.CostOutput
public import Papers.arxiv_2609_30817.InputBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost-Accounted Suffix Automaton and Cycle-State Preprocessing (`arXiv:2609.30817v2`)

Costed construction of the suffix-automaton transition matrices, deduplicated state enumeration
(`StateTable` / `IsStateTable`), and cycle-coordinate index table from an explicitly supplied code
list `cs : List (List (Fin d))`, together with functional refinement against `CodeAutomaton` and
explicit polynomial register-work bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostPreprocess.symbolEq`,
  `Papers.arxiv_2609_30817.CostPreprocess.symbolEq_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.symbolEq_cost`,
  `Papers.arxiv_2609_30817.CostPreprocess.wordEq`,
  `Papers.arxiv_2609_30817.CostPreprocess.wordEq_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.wordEq_value`,
  `Papers.arxiv_2609_30817.CostPreprocess.wordEq_cost`
* `Papers.arxiv_2609_30817.CostPreprocess.codeMatch`,
  `Papers.arxiv_2609_30817.CostPreprocess.codeMatch_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.rootEntry`,
  `Papers.arxiv_2609_30817.CostPreprocess.rootEntry_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.rootEntry_refines`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterEntry`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterEntry_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterEntry_refines`
* `Papers.arxiv_2609_30817.CostPreprocess.letterMatrixW`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterMatrixW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterMatrixW_refines`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterEntryBudget`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterEntryBudget_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterMatrixBudget`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterMatrixBudget_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterMatrixW_cost`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterMatricesW`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterMatricesW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.letterMatricesW_cost`
* `Papers.arxiv_2609_30817.CostPreprocess.tailsW`,
  `Papers.arxiv_2609_30817.CostPreprocess.tailsW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.suffixesW`,
  `Papers.arxiv_2609_30817.CostPreprocess.suffixesW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.wordMemW`,
  `Papers.arxiv_2609_30817.CostPreprocess.wordMemW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.dedupW`,
  `Papers.arxiv_2609_30817.CostPreprocess.dedupW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.stateNamesW`,
  `Papers.arxiv_2609_30817.CostPreprocess.stateNamesW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.stateEnumeration`,
  `Papers.arxiv_2609_30817.CostPreprocess.stateEnumeration_def`
* `Papers.arxiv_2609_30817.CostPreprocess.StateTable`,
  `Papers.arxiv_2609_30817.CostPreprocess.StateTable_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.IsStateTable`,
  `Papers.arxiv_2609_30817.CostPreprocess.IsStateTable_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.StateTable.equiv`,
  `Papers.arxiv_2609_30817.CostPreprocess.StateTable.equiv_apply`,
  `Papers.arxiv_2609_30817.CostPreprocess.StateTable.length_eq`,
  `Papers.arxiv_2609_30817.CostPreprocess.buildStatesW`,
  `Papers.arxiv_2609_30817.CostPreprocess.buildStatesW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.buildStatesW_spec`,
  `Papers.arxiv_2609_30817.CostPreprocess.buildStatesW_cost`
* `Papers.arxiv_2609_30817.CostPreprocess.wordIndexW`,
  `Papers.arxiv_2609_30817.CostPreprocess.wordIndexW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.cycleIndicesW`,
  `Papers.arxiv_2609_30817.CostPreprocess.cycleIndicesW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.cycleIndicesW_refines`,
  `Papers.arxiv_2609_30817.CostPreprocess.cycleIndicesW_cost`,
  `Papers.arxiv_2609_30817.CostPreprocess.cycleIndicesAtW`,
  `Papers.arxiv_2609_30817.CostPreprocess.cycleIndicesAtW_def`,
  `Papers.arxiv_2609_30817.CostPreprocess.cycleIndicesAtW_value`,
  `Papers.arxiv_2609_30817.CostPreprocess.cycleIndicesAtW_refines`,
  `Papers.arxiv_2609_30817.CostPreprocess.cycleIndicesAtW_cost`

## Source correspondence

* `code-bounds-proof.tex` (preprocessing of the suffix automaton,
  state enumeration, and transition matrix construction in Section 3, `thm:algorithm`, and
  ).
* `anc/proof/Proof/CostPreprocess.lean` (splitting `NumberedStates`
  into `StateTable` and `IsStateTable`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostPreprocess

open CostModel
open scoped BigOperators

/-- Compare two symbols in `Fin d`, charging `1 + Nat.size a.val + Nat.size b.val`. -/
def symbolEq {d : ℕ} (a b : Fin d) : Work Bool :=
  ⟨decide (a = b), 1 + Nat.size a.val + Nat.size b.val⟩

/-- Definitional unfolding of `symbolEq`. -/
theorem symbolEq_def {d : ℕ} (a b : Fin d) :
    symbolEq a b = ⟨decide (a = b), 1 + Nat.size a.val + Nat.size b.val⟩ := rfl

/-- Value returned by `symbolEq a b`. -/
@[simp] theorem symbolEq_value {d : ℕ} (a b : Fin d) :
    (symbolEq a b).value = decide (a = b) := rfl

/-- Register-work bound for `symbolEq a b`. -/
theorem symbolEq_cost {d : ℕ} (a b : Fin d) :
    (symbolEq a b).cost ≤ 1 + 2 * Nat.size d := by
  have ha := Nat.size_le_size a.isLt.le
  have hb := Nat.size_le_size b.isLt.le
  rw [symbolEq_def]
  dsimp only
  omega

/-- Compare two words over `Fin d` symbol by symbol, exiting at the first mismatch. -/
def wordEq {d : ℕ} : List (Fin d) → List (Fin d) → Work Bool
  | [], [] => ⟨true, 1⟩
  | [], _ :: _ => ⟨false, 1⟩
  | _ :: _, [] => ⟨false, 1⟩
  | a :: as, b :: bs =>
    let head := symbolEq a b
    if head.value then
      let tail := wordEq as bs
      ⟨tail.value, 1 + head.cost + tail.cost⟩
    else ⟨false, 1 + head.cost⟩

/-- Definitional unfolding of `wordEq`. -/
theorem wordEq_def {d : ℕ} (u v : List (Fin d)) :
    wordEq u v =
      match u, v with
      | [], [] => ⟨true, 1⟩
      | [], _ :: _ => ⟨false, 1⟩
      | _ :: _, [] => ⟨false, 1⟩
      | a :: as, b :: bs =>
        let head := symbolEq a b
        if head.value then
          let tail := wordEq as bs
          ⟨tail.value, 1 + head.cost + tail.cost⟩
        else ⟨false, 1 + head.cost⟩ := by
  cases u <;> cases v <;> rfl

/-- Value returned by `wordEq u v` equals `decide (u = v)`. -/
@[simp] theorem wordEq_value {d : ℕ} (u v : List (Fin d)) :
    (wordEq u v).value = decide (u = v) := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs =>
      by_cases h : a = b
      · subst b; simp [wordEq, symbolEq, ih]
      · simp [wordEq, symbolEq, h]

/-- Register-work bound for `wordEq u v`. -/
theorem wordEq_cost {d : ℕ} (u v : List (Fin d)) :
    (wordEq u v).cost ≤ 1 + u.length * (2 + 2 * Nat.size d) := by
  induction u generalizing v with
  | nil => cases v <;> simp [wordEq]
  | cons a as ih =>
    cases v with
    | nil => simp [wordEq]
    | cons b bs =>
      have hh := symbolEq_cost a b
      have ht := ih bs
      simp only [wordEq, List.length_cons]
      split <;> nlinarith

/-- Contribution of one codeword to the one-letter transition from the central root. -/
def codeMatch {d : ℕ} (a : Fin d) (t : List (Fin d)) : List (Fin d) → Work ℕ
  | [] => ⟨0, 1⟩
  | b :: bs =>
    let head := symbolEq b a
    if head.value then
      let tail := wordEq bs t
      ⟨if tail.value then 1 else 0, 1 + head.cost + tail.cost⟩
    else ⟨0, 1 + head.cost⟩

/-- Definitional unfolding of `codeMatch`. -/
theorem codeMatch_def {d : ℕ} (a : Fin d) (t c : List (Fin d)) :
    codeMatch a t c =
      match c with
      | [] => ⟨0, 1⟩
      | b :: bs =>
        let head := symbolEq b a
        if head.value then
          let tail := wordEq bs t
          ⟨if tail.value then 1 else 0, 1 + head.cost + tail.cost⟩
        else ⟨0, 1 + head.cost⟩ := by
  cases c <;> rfl

/-- Value returned by `codeMatch a t c`. -/
@[simp] theorem codeMatch_value {d : ℕ} (a : Fin d) (t c : List (Fin d)) :
    (codeMatch a t c).value = if c.head? = some a then
      if c.tail = t then 1 else 0 else 0 := by
  cases c with
  | nil => rfl
  | cons b bs =>
    by_cases h : b = a
    · subst b
      by_cases hbs : bs = t <;> simp [codeMatch, symbolEq, wordEq_value, hbs]
    · simp [codeMatch, symbolEq, h]

/-- Every `codeMatch` return value is at most `1`. -/
theorem codeMatch_value_le_one {d : ℕ} (a : Fin d) (t c : List (Fin d)) :
    (codeMatch a t c).value ≤ 1 := by
  rw [codeMatch_value]
  split_ifs <;> omega

/-- Register-work bound for `codeMatch a t c`. -/
theorem codeMatch_cost {d : ℕ} (a : Fin d) (t c : List (Fin d)) :
    (codeMatch a t c).cost ≤ 2 + c.length * (2 + 2 * Nat.size d) := by
  cases c with
  | nil => simp [codeMatch]
  | cons b bs =>
    have hh := symbolEq_cost b a
    have ht := wordEq_cost bs t
    simp only [codeMatch, List.length_cons]
    split <;> nlinarith

/-- Sum `codeMatch a t` across the explicitly supplied codeword list. -/
def rootEntry {d : ℕ} (a : Fin d) (t : List (Fin d)) : List (List (Fin d)) → Work ℕ
  | [] => ⟨0, 1⟩
  | c :: cs =>
    let head := codeMatch a t c
    let tail := rootEntry a t cs
    let result := natAdd head.value tail.value
    ⟨result.value, 1 + head.cost + tail.cost + result.cost⟩

/-- Definitional unfolding of `rootEntry`. -/
theorem rootEntry_def {d : ℕ} (a : Fin d) (t : List (Fin d)) (cs : List (List (Fin d))) :
    rootEntry a t cs =
      match cs with
      | [] => ⟨0, 1⟩
      | c :: cs =>
        let head := codeMatch a t c
        let tail := rootEntry a t cs
        let result := natAdd head.value tail.value
        ⟨result.value, 1 + head.cost + tail.cost + result.cost⟩ := by
  cases cs <;> rfl

/-- Value computed by `rootEntry a t cs`. -/
@[simp] theorem rootEntry_value {d : ℕ} (a : Fin d) (t : List (Fin d))
    (cs : List (List (Fin d))) :
    (rootEntry a t cs).value =
      (cs.map (fun c ↦ if c.head? = some a then if c.tail = t then 1 else 0 else 0)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [rootEntry, ih]

/-- Value computed by `rootEntry a t cs` is at most `cs.length`. -/
theorem rootEntry_value_le_length {d : ℕ} (a : Fin d) (t : List (Fin d))
    (cs : List (List (Fin d))) :
    (rootEntry a t cs).value ≤ cs.length := by
  induction cs with
  | nil => simp [rootEntry]
  | cons c cs ih =>
    have hh := codeMatch_value_le_one a t c
    simp only [rootEntry, natAdd_value, List.length_cons]
    omega

/-- Register-work bound for `rootEntry a t cs`. -/
theorem rootEntry_cost {d : ℕ} (a : Fin d) (t : List (Fin d))
    (cs : List (List (Fin d))) (k m : ℕ) (hm : cs.length ≤ m)
    (hk : ∀ c ∈ cs, c.length ≤ k) :
    (rootEntry a t cs).cost ≤
      1 + cs.length * (4 + k * (2 + 2 * Nat.size d) + 2 * Nat.size (m + 1)) := by
  induction cs with
  | nil => simp [rootEntry]
  | cons c cs ih =>
    have hcm : cs.length ≤ m := by simp only [List.length_cons] at hm; omega
    have hc := hk c (by simp)
    have hhead := (codeMatch_cost a t c).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) 2)
    have htail := ih (by omega) (fun x hx ↦ hk x (by simp [hx]))
    have hadd := natAdd_cost_le (codeMatch a t c).value (rootEntry a t cs).value (m + 1)
      ((codeMatch_value_le_one a t c).trans (by omega))
      ((rootEntry_value_le_length a t cs).trans (by omega))
    simp only [rootEntry, List.length_cons]
    nlinarith

private theorem sum_nodup {β : Type*} [DecidableEq β] (cs : List β)
    (hcs : cs.Nodup) (f : β → ℕ) : (cs.map f).sum = ∑ c ∈ cs.toFinset, f c := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hnodup := List.nodup_cons.mp hcs
    simp [hnodup.1, ih hnodup.2]

/-- Functional refinement of `rootEntry` against `CodeAutomaton.ways` on duplicate-free `cs`. -/
theorem rootEntry_refines {d : ℕ} (a : Fin d) (t : List (Fin d))
    (cs : List (List (Fin d))) (hcs : cs.Nodup) :
    (rootEntry a t cs).value = CodeAutomaton.ways cs.toFinset [a] [] t := by
  rw [rootEntry_value, sum_nodup cs hcs, CodeAutomaton.ways_cons_root]
  simp only [CodeAutomaton.ways_nil]

/-- Compute entry `(s, t)` of the one-letter transition matrix for `a`. -/
def letterEntry {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (s t : List (Fin d)) : Work ℕ :=
  match s with
  | [] => rootEntry a t cs
  | b :: bs =>
    let head := symbolEq a b
    if head.value then
      let tail := wordEq bs t
      ⟨if tail.value then 1 else 0, 1 + head.cost + tail.cost⟩
    else ⟨0, 1 + head.cost⟩

/-- Definitional unfolding of `letterEntry`. -/
theorem letterEntry_def {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (s t : List (Fin d)) :
    letterEntry cs a s t =
      match s with
      | [] => rootEntry a t cs
      | b :: bs =>
        let head := symbolEq a b
        if head.value then
          let tail := wordEq bs t
          ⟨if tail.value then 1 else 0, 1 + head.cost + tail.cost⟩
        else ⟨0, 1 + head.cost⟩ := by
  cases s <;> rfl

/-- Functional refinement of `letterEntry` against `CodeAutomaton.ways`. -/
theorem letterEntry_refines {d : ℕ} (cs : List (List (Fin d)))
    (hcs : cs.Nodup) (a : Fin d) (s t : List (Fin d)) :
    (letterEntry cs a s t).value = CodeAutomaton.ways cs.toFinset [a] s t := by
  cases s with
  | nil => exact rootEntry_refines a t cs hcs
  | cons b bs =>
    by_cases h : a = b
    · subst b
      simp [letterEntry_def, symbolEq_value, CodeAutomaton.ways_cons_cons, CodeAutomaton.ways_nil]
    · simp [letterEntry_def, symbolEq_value, CodeAutomaton.ways_cons_cons, h]

/-- Register-work bound for `letterEntry cs a s t`. -/
theorem letterEntry_cost {d : ℕ} (cs : List (List (Fin d))) (a : Fin d)
    (s t : List (Fin d)) (k : ℕ)
    (hk : ∀ c ∈ cs, c.length ≤ k) (hs : s.length ≤ k) :
    (letterEntry cs a s t).cost ≤
      1 + (cs.length + 1) * (4 + k * (2 + 2 * Nat.size d) + 2 * Nat.size (cs.length + 1)) := by
  cases s with
  | nil =>
    have hh := rootEntry_cost a t cs k cs.length (by rfl) hk
    rw [letterEntry_def]
    dsimp only
    nlinarith
  | cons b bs =>
    have hh := symbolEq_cost a b
    have ht := wordEq_cost bs t
    have hlen : bs.length ≤ k := by simp only [List.length_cons] at hs; omega
    have hmul : (bs.length + 1) * (2 + 2 * Nat.size d) ≤ k * (2 + 2 * Nat.size d) :=
      Nat.mul_le_mul_right _ hs
    have hd : 2 + 2 * Nat.size d ≤ k * (2 + 2 * Nat.size d) := by
      have hkpos : 1 ≤ k := by simp only [List.length_cons] at hs; omega
      simpa using Nat.mul_le_mul_right (2 + 2 * Nat.size d) hkpos
    simp only [letterEntry_def]
    split <;> nlinarith

/-- State-level register-work bound for `letterEntry` in terms of `totalLength cs.toFinset`. -/
theorem letterEntry_state_cost {d : ℕ} (cs : List (List (Fin d)))
    (hcs : cs.Nodup) (hne : cs ≠ []) (hpos : ∀ c ∈ cs, 0 < c.length)
    (a : Fin d) (s t : CodeAutomaton.State cs.toFinset) :
    (letterEntry cs a s.val t.val).cost ≤
      1 + (CodeAutomaton.totalLength cs.toFinset + 1) *
        (4 + CodeAutomaton.totalLength cs.toFinset * (2 + 2 * Nat.size d) +
          2 * Nat.size (CodeAutomaton.totalLength cs.toFinset + 1)) := by
  let C := cs.toFinset
  let L := CodeAutomaton.totalLength C
  have hC : C.Nonempty := by simpa [C] using hne
  have hpositive : ∀ c ∈ C, 0 < c.length := by simpa [C] using hpos
  have hL : 0 < L := CodeAutomaton.totalLength_pos C hC hpositive
  have hcard : cs.length ≤ L := by
    have hle := CodeAutomaton.code_card_le_totalLength C hpositive
    simpa [C, List.toFinset_card_of_nodup hcs] using hle
  have hwords : ∀ c ∈ cs, c.length ≤ L := by
    intro c hc
    exact CodeAutomaton.word_length_le_totalLength C c (by simpa [C] using hc)
  have hs := (CodeAutomaton.state_length_lt C L hL
    (CodeAutomaton.word_length_le_totalLength C) s.val s.property).le
  apply (letterEntry_cost cs a s.val t.val L hwords hs).trans
  change 1 + (cs.length + 1) * (4 + L * (2 + 2 * Nat.size d) + 2 * Nat.size (cs.length + 1)) ≤
    1 + (L + 1) * (4 + L * (2 + 2 * Nat.size d) + 2 * Nat.size (L + 1))
  gcongr
  exact Nat.size_le_size (by omega)

/-- Tabulate the stored `n × n` transition matrix for letter `a`, charging reads of the two
state-name references. -/
def letterMatrixW {d n : ℕ} (cs : List (List (Fin d)))
    (ss : Vector (CodeAutomaton.State cs.toFinset) n) (a : Fin d) : Work (Mat n) :=
  tabulate n (fun i ↦ tabulate n (fun j ↦
    bind (tick (2 + 2 * Nat.size n)) (fun _ ↦
      letterEntry cs a ss[i.val].val ss[j.val].val)))

/-- Definitional unfolding of `letterMatrixW`. -/
theorem letterMatrixW_def {d n : ℕ} (cs : List (List (Fin d)))
    (ss : Vector (CodeAutomaton.State cs.toFinset) n) (a : Fin d) :
    letterMatrixW cs ss a =
      tabulate n (fun i ↦ tabulate n (fun j ↦
        bind (tick (2 + 2 * Nat.size n)) (fun _ ↦
          letterEntry cs a ss[i.val].val ss[j.val].val))) := rfl

/-- Functional refinement of `letterMatrixW` against `CodeAutomaton.letterTransition`. -/
theorem letterMatrixW_refines {d n : ℕ} (cs : List (List (Fin d)))
    (hcs : cs.Nodup) (ss : Vector (CodeAutomaton.State cs.toFinset) n)
    (a : Fin d) (i j : Fin n) :
    matDenote (letterMatrixW cs ss a).value i j =
      CodeAutomaton.letterTransition cs.toFinset a ss[i.val] ss[j.val] := by
  simp only [matDenote_def, letterMatrixW_def, tabulate_value, bind_value]
  rw [letterEntry_refines cs hcs a]
  rfl

/-- Register-work budget for a single `letterEntry` evaluation. -/
def letterEntryBudget (d L : ℕ) : ℕ :=
  1 + (L + 1) * (4 + L * (2 + 2 * Nat.size d) + 2 * Nat.size (L + 1))

/-- Definitional unfolding of `letterEntryBudget`. -/
theorem letterEntryBudget_def (d L : ℕ) :
    letterEntryBudget d L =
      1 + (L + 1) * (4 + L * (2 + 2 * Nat.size d) + 2 * Nat.size (L + 1)) := rfl

/-- Register-work budget for tabulating one `n × n` letter matrix `letterMatrixW`. -/
def letterMatrixBudget (d L n : ℕ) : ℕ :=
  n * (n * (letterEntryBudget d L + 3 + 2 * Nat.size n) + 1)

/-- Definitional unfolding of `letterMatrixBudget`. -/
theorem letterMatrixBudget_def (d L n : ℕ) :
    letterMatrixBudget d L n =
      n * (n * (letterEntryBudget d L + 3 + 2 * Nat.size n) + 1) := rfl

/-- Register-work bound for `letterMatrixW cs ss a`. -/
theorem letterMatrixW_cost {d n : ℕ} (cs : List (List (Fin d)))
    (hcs : cs.Nodup) (hne : cs ≠ []) (hpos : ∀ c ∈ cs, 0 < c.length)
    (ss : Vector (CodeAutomaton.State cs.toFinset) n) (a : Fin d) :
    (letterMatrixW cs ss a).cost ≤
      letterMatrixBudget d (CodeAutomaton.totalLength cs.toFinset) n := by
  rw [letterMatrixW_def, letterMatrixBudget_def]
  apply tabulate_cost_le
  intro i
  apply (tabulate_cost_le n _
    (letterEntryBudget d (CodeAutomaton.totalLength cs.toFinset) + 2 + 2 * Nat.size n) ?_).trans
  · exact le_of_eq (by ring)
  intro j
  have h := letterEntry_state_cost cs hcs hne hpos a ss[i.val] ss[j.val]
  simp only [bind_cost, tick_cost]
  rw [letterEntryBudget_def]
  omega

/-- Materialize all `d` stored letter transition matrices over state vector `ss`. -/
def letterMatricesW {d n : ℕ} (cs : List (List (Fin d)))
    (ss : Vector (CodeAutomaton.State cs.toFinset) n) : Work (Vector (Mat n) d) :=
  tabulate d (letterMatrixW cs ss)

/-- Definitional unfolding of `letterMatricesW`. -/
theorem letterMatricesW_def {d n : ℕ} (cs : List (List (Fin d)))
    (ss : Vector (CodeAutomaton.State cs.toFinset) n) :
    letterMatricesW cs ss = tabulate d (letterMatrixW cs ss) := rfl

/-- Register-work bound for `letterMatricesW cs ss`. -/
theorem letterMatricesW_cost {d n : ℕ} (cs : List (List (Fin d)))
    (hcs : cs.Nodup) (hne : cs ≠ []) (hpos : ∀ c ∈ cs, 0 < c.length)
    (ss : Vector (CodeAutomaton.State cs.toFinset) n) :
    (letterMatricesW cs ss).cost ≤
      d * (letterMatrixBudget d (CodeAutomaton.totalLength cs.toFinset) n + 1) := by
  rw [letterMatricesW_def]
  exact tabulate_cost_le _ _ _ (letterMatrixW_cost cs hcs hne hpos ss)

/-- Enumerate suffix references `s.tails` without copying symbol lists. -/
def tailsW {d : ℕ} : List (Fin d) → Work (List (List (Fin d)))
  | [] => ⟨[[]], 1⟩
  | a :: as =>
    let rest := tailsW as
    ⟨(a :: as) :: rest.value, 1 + rest.cost⟩

/-- Definitional unfolding of `tailsW`. -/
theorem tailsW_def {d : ℕ} (s : List (Fin d)) :
    tailsW s =
      match s with
      | [] => ⟨[[]], 1⟩
      | a :: as =>
        let rest := tailsW as
        ⟨(a :: as) :: rest.value, 1 + rest.cost⟩ := by
  cases s <;> rfl

/-- Value returned by `tailsW s` equals `s.tails`. -/
@[simp] theorem tailsW_value {d : ℕ} (s : List (Fin d)) :
    (tailsW s).value = s.tails := by
  induction s with
  | nil => rfl
  | cons a as ih => simp [tailsW, ih]

/-- Exact register work charged by `tailsW s`. -/
@[simp] theorem tailsW_cost {d : ℕ} (s : List (Fin d)) :
    (tailsW s).cost = s.length + 1 := by
  induction s with
  | nil => rfl
  | cons a as ih => simp [tailsW, ih]; omega

/-- Collect all codeword tail suffixes across `cs` using `tailsW` and `CostOutput.appendW`. -/
def suffixesW {d : ℕ} : List (List (Fin d)) → Work (List (List (Fin d)))
  | [] => ⟨[], 1⟩
  | c :: cs =>
    let head := tailsW c.tail
    let tail := suffixesW cs
    let answer := CostOutput.appendW head.value tail.value
    ⟨answer.value, 1 + head.cost + tail.cost + answer.cost⟩

/-- Definitional unfolding of `suffixesW`. -/
theorem suffixesW_def {d : ℕ} (cs : List (List (Fin d))) :
    suffixesW cs =
      match cs with
      | [] => ⟨[], 1⟩
      | c :: cs =>
        let head := tailsW c.tail
        let tail := suffixesW cs
        let answer := CostOutput.appendW head.value tail.value
        ⟨answer.value, 1 + head.cost + tail.cost + answer.cost⟩ := by
  cases cs <;> rfl

/-- Value returned by `suffixesW cs` equals `cs.flatMap (fun c ↦ c.tail.tails)`. -/
@[simp] theorem suffixesW_value {d : ℕ} (cs : List (List (Fin d))) :
    (suffixesW cs).value = cs.flatMap (fun c ↦ c.tail.tails) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [suffixesW, ih]

/-- Exact register work charged by `suffixesW cs`. -/
theorem suffixesW_cost {d : ℕ} (cs : List (List (Fin d))) :
    (suffixesW cs).cost = 1 + 2 * (cs.map (fun c ↦ c.tail.length + 1)).sum + 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [suffixesW, ih]; ring

/-- Costed list membership check using `wordEq`. -/
def wordMemW {d : ℕ} (s : List (Fin d)) : List (List (Fin d)) → Work Bool
  | [] => ⟨false, 1⟩
  | t :: ts =>
    let head := wordEq s t
    if head.value then ⟨true, 1 + head.cost⟩
    else
      let tail := wordMemW s ts
      ⟨tail.value, 1 + head.cost + tail.cost⟩

/-- Definitional unfolding of `wordMemW`. -/
theorem wordMemW_def {d : ℕ} (s : List (Fin d)) (ss : List (List (Fin d))) :
    wordMemW s ss =
      match ss with
      | [] => ⟨false, 1⟩
      | t :: ts =>
        let head := wordEq s t
        if head.value then ⟨true, 1 + head.cost⟩
        else
          let tail := wordMemW s ts
          ⟨tail.value, 1 + head.cost + tail.cost⟩ := by
  cases ss <;> rfl

/-- Value returned by `wordMemW s ss` equals `decide (s ∈ ss)`. -/
@[simp] theorem wordMemW_value {d : ℕ} (s : List (Fin d))
    (ss : List (List (Fin d))) : (wordMemW s ss).value = decide (s ∈ ss) := by
  induction ss with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : s = t
    · subst t; simp [wordMemW, wordEq_value]
    · simp [wordMemW, wordEq_value, ih, h]

/-- Register-work bound for `wordMemW s ss`. -/
theorem wordMemW_cost {d : ℕ} (s : List (Fin d)) (ss : List (List (Fin d))) :
    (wordMemW s ss).cost ≤ 1 + ss.length * (2 + s.length * (2 + 2 * Nat.size d)) := by
  induction ss with
  | nil => simp [wordMemW]
  | cons t ts ih =>
    have hh := wordEq_cost s t
    simp only [wordMemW, List.length_cons]
    split <;> nlinarith

/-- Costed deduplication of a list of words over `Fin d`. -/
def dedupW {d : ℕ} : List (List (Fin d)) → Work (List (List (Fin d)))
  | [] => ⟨[], 1⟩
  | s :: ss =>
    let tail := dedupW ss
    let found := wordMemW s tail.value
    ⟨if found.value then tail.value else s :: tail.value, 1 + tail.cost + found.cost⟩

/-- Definitional unfolding of `dedupW`. -/
theorem dedupW_def {d : ℕ} (ss : List (List (Fin d))) :
    dedupW ss =
      match ss with
      | [] => ⟨[], 1⟩
      | s :: ss =>
        let tail := dedupW ss
        let found := wordMemW s tail.value
        ⟨if found.value then tail.value else s :: tail.value, 1 + tail.cost + found.cost⟩ := by
  cases ss <;> rfl

/-- Value returned by `dedupW ss` equals `ss.dedup`. -/
@[simp] theorem dedupW_value {d : ℕ} (ss : List (List (Fin d))) :
    (dedupW ss).value = ss.dedup := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    by_cases h : s ∈ ss
    · simp [dedupW, ih, h, List.dedup_cons_of_mem h]
    · simp [dedupW, ih, h, List.dedup_cons_of_notMem h]

/-- Register-work bound for `dedupW ss` when all words in `ss` have length at most `k`. -/
theorem dedupW_cost {d : ℕ} (ss : List (List (Fin d))) (k : ℕ)
    (hk : ∀ s ∈ ss, s.length ≤ k) :
    (dedupW ss).cost ≤ 1 + ss.length * (2 + ss.length * (2 + k * (2 + 2 * Nat.size d))) := by
  induction ss with
  | nil => simp [dedupW]
  | cons s ss ih =>
    have hs := hk s (by simp)
    have ht := ih (fun t ht ↦ hk t (by simp [ht]))
    have hm := wordMemW_cost s (dedupW ss).value
    have hlen : (dedupW ss).value.length ≤ ss.length := by
      simpa using (List.dedup_sublist ss).length_le
    have hterm : (dedupW ss).value.length * (2 + s.length * (2 + 2 * Nat.size d)) ≤
        ss.length * (2 + k * (2 + 2 * Nat.size d)) := by gcongr
    simp only [dedupW, List.length_cons]
    nlinarith

/-- Compute the duplicate-free list of suffix-automaton state names for `cs`. -/
def stateNamesW {d : ℕ} (cs : List (List (Fin d))) : Work (List (List (Fin d))) :=
  let suffixes := suffixesW cs
  let names := dedupW ([] :: suffixes.value)
  ⟨names.value, 1 + suffixes.cost + names.cost⟩

/-- Definitional unfolding of `stateNamesW`. -/
theorem stateNamesW_def {d : ℕ} (cs : List (List (Fin d))) :
    stateNamesW cs =
      let suffixes := suffixesW cs
      let names := dedupW ([] :: suffixes.value)
      ⟨names.value, 1 + suffixes.cost + names.cost⟩ := rfl

/-- Value returned by `stateNamesW cs`. -/
@[simp] theorem stateNamesW_value {d : ℕ} (cs : List (List (Fin d))) :
    (stateNamesW cs).value = ([] :: cs.flatMap (fun c ↦ c.tail.tails)).dedup := by
  simp [stateNamesW_def]

/-- The state-name list returned by `stateNamesW cs` has no duplicates. -/
theorem stateNamesW_nodup {d : ℕ} (cs : List (List (Fin d))) :
    (stateNamesW cs).value.Nodup := by
  rw [stateNamesW_value]
  exact List.nodup_dedup _

/-- The finset of state names returned by `stateNamesW cs` equals
`CodeAutomaton.states cs.toFinset`. -/
theorem stateNamesW_finset {d : ℕ} (cs : List (List (Fin d))) :
    (stateNamesW cs).value.toFinset = CodeAutomaton.states cs.toFinset := by
  ext s
  simp [stateNamesW_def, CodeAutomaton.states_def]

/-- Length of `(stateNamesW cs).value` equals `Fintype.card (CodeAutomaton.State cs.toFinset)`. -/
theorem stateNamesW_length {d : ℕ} (cs : List (List (Fin d))) :
    (stateNamesW cs).value.length = Fintype.card (CodeAutomaton.State cs.toFinset) := by
  rw [← List.toFinset_card_of_nodup (stateNamesW_nodup cs), stateNamesW_finset]
  simp

/-- Sum of `c.tail.length + 1` over duplicate-free positive-length codewords equals
`CodeAutomaton.totalLength cs.toFinset`. -/
theorem suffix_count_eq_totalLength {d : ℕ} (cs : List (List (Fin d)))
    (hcs : cs.Nodup) (hpos : ∀ c ∈ cs, 0 < c.length) :
    (cs.map (fun c ↦ c.tail.length + 1)).sum = CodeAutomaton.totalLength cs.toFinset := by
  rw [sum_nodup cs hcs, CodeAutomaton.totalLength_def]
  apply Finset.sum_congr rfl
  intro c hc
  have hp := hpos c (by simpa using hc)
  simp only [List.length_tail]
  omega

/-- Register-work bound for `stateNamesW cs`. -/
theorem stateNamesW_cost {d : ℕ} (cs : List (List (Fin d)))
    (hcs : cs.Nodup) (hne : cs ≠ []) (hpos : ∀ c ∈ cs, 0 < c.length) :
    (stateNamesW cs).cost ≤
      3 + 4 * CodeAutomaton.totalLength cs.toFinset +
        (CodeAutomaton.totalLength cs.toFinset + 1) *
          (2 + (CodeAutomaton.totalLength cs.toFinset + 1) *
            (2 + CodeAutomaton.totalLength cs.toFinset * (2 + 2 * Nat.size d))) := by
  let C := cs.toFinset
  let L := CodeAutomaton.totalLength C
  have hC : C.Nonempty := by simpa [C] using hne
  have hpositive : ∀ c ∈ C, 0 < c.length := by simpa [C] using hpos
  have hcard : cs.length ≤ L := by
    have hle := CodeAutomaton.code_card_le_totalLength C hpositive
    simpa [C, List.toFinset_card_of_nodup hcs] using hle
  have hlen : ([] :: (suffixesW cs).value).length = L + 1 := by
    simp only [List.length_cons, suffixesW_value, List.length_flatMap]
    have heq : (cs.map (fun c ↦ c.tail.tails.length)).sum = L := by
      simpa using suffix_count_eq_totalLength cs hcs hpos
    omega
  have hnames : ∀ s ∈ ([] :: (suffixesW cs).value), s.length ≤ L := by
    intro s hs
    have hm : s ∈ CodeAutomaton.states C := by
      rw [← stateNamesW_finset cs, stateNamesW_def]
      simpa using hs
    exact (CodeAutomaton.state_length_lt C L
      (CodeAutomaton.totalLength_pos C hC hpositive)
      (CodeAutomaton.word_length_le_totalLength C) s hm).le
  have hd := dedupW_cost ([] :: (suffixesW cs).value) L hnames
  have hs := suffixesW_cost cs
  rw [suffix_count_eq_totalLength cs hcs hpos] at hs
  rw [hlen] at hd
  rw [stateNamesW_def]
  change 1 + (suffixesW cs).cost + (dedupW ([] :: (suffixesW cs).value)).cost ≤ _
  change (suffixesW cs).cost = 1 + 2 * L + 2 * cs.length at hs
  change 1 + (suffixesW cs).cost + (dedupW ([] :: (suffixesW cs).value)).cost ≤
    3 + 4 * L + (L + 1) * (2 + (L + 1) * (2 + L * (2 + 2 * Nat.size d)))
  omega

/-- Concrete equivalence between indices of `(stateNamesW cs).value` and
`CodeAutomaton.State cs.toFinset`. -/
def stateEnumeration {d : ℕ} (cs : List (List (Fin d))) :
    Fin (stateNamesW cs).value.length ≃ CodeAutomaton.State cs.toFinset where
  toFun i := ⟨(stateNamesW cs).value[i.val], by
    rw [← stateNamesW_finset cs]
    exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
  invFun s := ⟨(stateNamesW cs).value.idxOf s.val, by
    apply List.idxOf_lt_length_of_mem
    have hs : s.val ∈ (stateNamesW cs).value.toFinset := by
      simpa only [stateNamesW_finset] using s.property
    exact List.mem_toFinset.mp hs⟩
  left_inv i := by
    apply Fin.ext
    exact (stateNamesW_nodup cs).idxOf_getElem i.val i.isLt
  right_inv s := by
    apply Subtype.ext
    exact List.getElem_idxOf _

/-- Definitional evaluation of `stateEnumeration`. -/
theorem stateEnumeration_def {d : ℕ} (cs : List (List (Fin d)))
    (i : Fin (stateNamesW cs).value.length) :
    (stateEnumeration cs i).val = (stateNamesW cs).value[i.val] := rfl

/-- Underlying state word of `stateEnumeration cs i`. -/
theorem stateEnumeration_value {d : ℕ} (cs : List (List (Fin d)))
    (i : Fin (stateNamesW cs).value.length) :
    (stateEnumeration cs i).val = (stateNamesW cs).value[i.val] := rfl

/-- Charged indexed list read charging traversal steps and index bit size. -/
def listGetW {β : Type*} : (xs : List β) → Fin xs.length → Work β
  | [], i => nomatch i
  | x :: _, ⟨0, _⟩ => ⟨x, 1⟩
  | _ :: xs, ⟨i + 1, hi⟩ =>
    let tail := listGetW xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    ⟨tail.value, 1 + Nat.size (i + 1) + tail.cost⟩

/-- Definitional unfolding of `listGetW`. -/
theorem listGetW_def {β : Type*} (xs : List β) (i : Fin xs.length) :
    listGetW xs i =
      match xs, i with
      | [], i => nomatch i
      | x :: _, ⟨0, _⟩ => ⟨x, 1⟩
      | _ :: xs, ⟨i + 1, hi⟩ =>
        let tail := listGetW xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        ⟨tail.value, 1 + Nat.size (i + 1) + tail.cost⟩ := by
  cases xs with
  | nil => exact Fin.elim0 i
  | cons x xs =>
    rcases i with ⟨j, hj⟩
    cases j <;> rfl

/-- Value returned by `listGetW xs i` equals `xs[i.val]`. -/
@[simp] theorem listGetW_value {β : Type*} (xs : List β) (i : Fin xs.length) :
    (listGetW xs i).value = xs[i.val] := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ i => simp [listGetW, ih]

/-- Register-work bound for `listGetW xs i`. -/
theorem listGetW_cost {β : Type*} (xs : List β) (i : Fin xs.length) :
    (listGetW xs i).cost ≤ (i.val + 1) * (1 + Nat.size i.val) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => simp [listGetW]
    | succ i =>
      have hh := ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      have hs := Nat.size_le_size (Nat.le_succ i)
      simp only [listGetW]
      nlinarith

/-- Charged list length traversal using `natAdd`. -/
def listLengthW {β : Type*} : List β → Work ℕ
  | [] => ⟨0, 1⟩
  | _ :: xs =>
    let tail := listLengthW xs
    let next := natAdd tail.value 1
    ⟨next.value, 1 + tail.cost + next.cost⟩

/-- Definitional unfolding of `listLengthW`. -/
theorem listLengthW_def {β : Type*} (xs : List β) :
    listLengthW xs =
      match xs with
      | [] => ⟨0, 1⟩
      | _ :: xs =>
        let tail := listLengthW xs
        let next := natAdd tail.value 1
        ⟨next.value, 1 + tail.cost + next.cost⟩ := by
  cases xs <;> rfl

/-- Value returned by `listLengthW xs` equals `xs.length`. -/
@[simp] theorem listLengthW_value {β : Type*} (xs : List β) :
    (listLengthW xs).value = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listLengthW, ih]

/-- Register-work bound for `listLengthW xs`. -/
theorem listLengthW_cost {β : Type*} (xs : List β) :
    (listLengthW xs).cost ≤ 1 + xs.length * (3 + Nat.size xs.length) := by
  induction xs with
  | nil => simp [listLengthW]
  | cons x xs ih =>
    have hs := Nat.size_le_size (Nat.le_succ xs.length)
    simp only [listLengthW, natAdd_cost, listLengthW_value, Nat.size_one, List.length_cons]
    nlinarith

/-- Data-only enumerated suffix-state table pairing an ordered list of state names `names` with a
stored vector `table` of suffix-automaton states. -/
structure StateTable {d : ℕ} (cs : List (List (Fin d))) where
  /-- Ordered list of suffix-automaton state names. -/
  names : List (List (Fin d))
  /-- Stored vector of suffix-automaton states indexed by position in `names`. -/
  table : Vector (CodeAutomaton.State cs.toFinset) names.length

/-- Definitional eta identity for `StateTable`. -/
theorem StateTable_def {d : ℕ} {cs : List (List (Fin d))} (st : StateTable cs) :
    st = ⟨st.names, st.table⟩ := rfl

/-- Correctness specification for a `StateTable`: `names` has no duplicates, covers
`CodeAutomaton.states cs.toFinset`, and agrees entrywise with `table`. -/
structure IsStateTable {d : ℕ} (cs : List (List (Fin d))) (st : StateTable cs) : Prop where
  /-- `st.names` contains no duplicate state names. -/
  nodup : st.names.Nodup
  /-- `st.names` covers every suffix-automaton state in `CodeAutomaton.states cs.toFinset`. -/
  covers : st.names.toFinset = CodeAutomaton.states cs.toFinset
  /-- Entry `i` of `st.table` represents state `st.names[i.val]`. -/
  table_correct : ∀ i : Fin st.names.length, st.table[i.val].val = st.names[i.val]

/-- Definitional characterization of `IsStateTable`. -/
theorem IsStateTable_def {d : ℕ} {cs : List (List (Fin d))} (st : StateTable cs) :
    IsStateTable cs st ↔
      st.names.Nodup ∧
        st.names.toFinset = CodeAutomaton.states cs.toFinset ∧
        (∀ i : Fin st.names.length, st.table[i.val].val = st.names[i.val]) :=
  ⟨fun h ↦ ⟨h.nodup, h.covers, h.table_correct⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalence `Fin st.names.length ≃ CodeAutomaton.State cs.toFinset` induced by a valid
`StateTable`. -/
def StateTable.equiv {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st) :
    Fin st.names.length ≃ CodeAutomaton.State cs.toFinset where
  toFun i := st.table[i.val]
  invFun s := ⟨st.names.idxOf s.val, by
    apply List.idxOf_lt_length_of_mem
    have hs : s.val ∈ st.names.toFinset := by simpa only [hst.covers] using s.property
    exact List.mem_toFinset.mp hs⟩
  left_inv i := by
    apply Fin.ext
    change List.idxOf st.table[i.val].val st.names = i.val
    rw [hst.table_correct]
    exact hst.nodup.idxOf_getElem i.val i.isLt
  right_inv s := by
    apply Subtype.ext
    rw [hst.table_correct]
    exact List.getElem_idxOf _

/-- Forward evaluation of `StateTable.equiv`. -/
theorem StateTable.equiv_apply {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st) (i : Fin st.names.length) :
    st.equiv hst i = st.table[i.val] := rfl

/-- The number of entries in a valid `StateTable` equals `Fintype.card (State cs.toFinset)`. -/
theorem StateTable.length_eq {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st) :
    st.names.length = Fintype.card (CodeAutomaton.State cs.toFinset) := by
  rw [← List.toFinset_card_of_nodup hst.nodup, hst.covers]
  simp

/-- Tabulate the stored vector of `CodeAutomaton.State cs.toFinset` entries corresponding to
`names`. -/
def stateTableW {d : ℕ} (cs : List (List (Fin d))) (names : List (List (Fin d)))
    (hcovers : names.toFinset = CodeAutomaton.states cs.toFinset) :
    Work (Vector (CodeAutomaton.State cs.toFinset) names.length) :=
  let count := listLengthW names
  let table := tabulate count.value (fun i ↦
    let read := listGetW names (Fin.cast (listLengthW_value names) i)
    ⟨⟨read.value, by
      rw [listGetW_value, ← hcovers]
      exact List.mem_toFinset.mpr (List.getElem_mem _)⟩, read.cost⟩)
  ⟨table.value.cast (listLengthW_value names), count.cost + table.cost⟩

/-- Definitional unfolding of `stateTableW`. -/
theorem stateTableW_def {d : ℕ} (cs : List (List (Fin d))) (names : List (List (Fin d)))
    (hcovers : names.toFinset = CodeAutomaton.states cs.toFinset) :
    stateTableW cs names hcovers =
      let count := listLengthW names
      let table := tabulate count.value (fun i ↦
        let read := listGetW names (Fin.cast (listLengthW_value names) i)
        ⟨⟨read.value, by
          rw [listGetW_value, ← hcovers]
          exact List.mem_toFinset.mpr (List.getElem_mem _)⟩, read.cost⟩)
      ⟨table.value.cast (listLengthW_value names), count.cost + table.cost⟩ := rfl

/-- Entry `i` of `(stateTableW cs names hcovers).value` represents `names[i.val]`. -/
@[simp] theorem stateTableW_value {d : ℕ} (cs : List (List (Fin d)))
    (names : List (List (Fin d))) (hcovers : names.toFinset = CodeAutomaton.states cs.toFinset)
    (i : Fin names.length) :
    (stateTableW cs names hcovers).value[i.val].val = names[i.val] := by
  rw [stateTableW_def]
  dsimp only
  simp only [Vector.getElem_cast]
  have htab := tabulate_value (listLengthW names).value
    (fun j ↦
      let read := listGetW names (Fin.cast (listLengthW_value names) j)
      (⟨⟨read.value, by
        rw [listGetW_value, ← hcovers]
        exact List.mem_toFinset.mpr (List.getElem_mem _)⟩, read.cost⟩ :
        Work (CodeAutomaton.State cs.toFinset)))
    (Fin.cast (listLengthW_value names).symm i)
  simpa only [Fin.val_cast, listGetW_value] using congrArg Subtype.val htab

/-- Register-work bound for `stateTableW cs names hcovers`. -/
theorem stateTableW_cost {d : ℕ} (cs : List (List (Fin d)))
    (names : List (List (Fin d))) (hcovers : names.toFinset = CodeAutomaton.states cs.toFinset) :
    (stateTableW cs names hcovers).cost ≤
      1 + names.length * (3 + Nat.size names.length) +
        names.length * (names.length * (1 + Nat.size names.length) + 1) := by
  have hlen := listLengthW_cost names
  rw [stateTableW_def]
  have ht := tabulate_cost_le (listLengthW names).value
    (fun i ↦
      let read := listGetW names (Fin.cast (listLengthW_value names) i)
      (⟨⟨read.value, by
        rw [listGetW_value, ← hcovers]
        exact List.mem_toFinset.mpr (List.getElem_mem _)⟩, read.cost⟩ :
        Work (CodeAutomaton.State cs.toFinset)))
    (names.length * (1 + Nat.size names.length)) (by
      intro i
      apply (listGetW_cost names _).trans
      have hi : i.val < names.length := by simpa using i.isLt
      simp only [Fin.val_cast]
      gcongr
      · omega
      · exact Nat.size_le_size (by omega))
  simp only [listLengthW_value] at ht
  exact Nat.add_le_add hlen ht

/-- Build the `StateTable` for code list `cs` and accumulate its construction work. -/
def buildStatesW {d : ℕ} (cs : List (List (Fin d))) : Work (StateTable cs) :=
  let names := stateNamesW cs
  let hcovers := stateNamesW_finset cs
  let table := stateTableW cs names.value hcovers
  ⟨⟨names.value, table.value⟩, names.cost + table.cost⟩

/-- Definitional unfolding of `buildStatesW`. -/
theorem buildStatesW_def {d : ℕ} (cs : List (List (Fin d))) :
    buildStatesW cs =
      let names := stateNamesW cs
      let hcovers := stateNamesW_finset cs
      let table := stateTableW cs names.value hcovers
      ⟨⟨names.value, table.value⟩, names.cost + table.cost⟩ := rfl

/-- The `StateTable` constructed by `buildStatesW cs` satisfies `IsStateTable cs`. -/
theorem buildStatesW_spec {d : ℕ} (cs : List (List (Fin d))) :
    IsStateTable cs (buildStatesW cs).value :=
  ⟨stateNamesW_nodup cs, stateNamesW_finset cs,
    stateTableW_value cs (stateNamesW cs).value (stateNamesW_finset cs)⟩

/-- Register-work budget for `stateNamesW` on alphabet size `d` and total code length `L`. -/
def stateNamesBudget (d L : ℕ) : ℕ :=
  3 + 4 * L + (L + 1) * (2 + (L + 1) * (2 + L * (2 + 2 * Nat.size d)))

/-- Definitional unfolding of `stateNamesBudget`. -/
theorem stateNamesBudget_def (d L : ℕ) :
    stateNamesBudget d L =
      3 + 4 * L + (L + 1) * (2 + (L + 1) * (2 + L * (2 + 2 * Nat.size d))) := rfl

/-- Register-work bound for `buildStatesW cs`. -/
theorem buildStatesW_cost {d : ℕ} (cs : List (List (Fin d)))
    (hcs : cs.Nodup) (hne : cs ≠ []) (hpos : ∀ c ∈ cs, 0 < c.length) :
    (buildStatesW cs).cost ≤ stateNamesBudget d (CodeAutomaton.totalLength cs.toFinset) +
      1 + CodeAutomaton.totalLength cs.toFinset *
        (3 + Nat.size (CodeAutomaton.totalLength cs.toFinset)) +
      CodeAutomaton.totalLength cs.toFinset *
        (CodeAutomaton.totalLength cs.toFinset *
          (1 + Nat.size (CodeAutomaton.totalLength cs.toFinset)) + 1) := by
  have hnames := stateNamesW_cost cs hcs hne hpos
  have htable := stateTableW_cost cs (stateNamesW cs).value (stateNamesW_finset cs)
  have hlen : (stateNamesW cs).value.length ≤ CodeAutomaton.totalLength cs.toFinset := by
    rw [stateNamesW_length]
    apply CodeAutomaton.state_card_le_totalLength
    · simpa using hne
    · simpa using hpos
  have hm : 1 + (stateNamesW cs).value.length * (3 + Nat.size (stateNamesW cs).value.length) +
      (stateNamesW cs).value.length *
        ((stateNamesW cs).value.length * (1 + Nat.size (stateNamesW cs).value.length) + 1) ≤
      1 + CodeAutomaton.totalLength cs.toFinset *
        (3 + Nat.size (CodeAutomaton.totalLength cs.toFinset)) +
      CodeAutomaton.totalLength cs.toFinset *
        (CodeAutomaton.totalLength cs.toFinset *
          (1 + Nat.size (CodeAutomaton.totalLength cs.toFinset)) + 1) := by
    gcongr <;> exact Nat.size_le_size hlen
  rw [buildStatesW_def, stateNamesBudget_def]
  dsimp only
  omega

/-- Costed list index lookup via `wordEq` and `natAdd`. -/
def wordIndexW {d : ℕ} (s : List (Fin d)) : List (List (Fin d)) → Work ℕ
  | [] => ⟨0, 1⟩
  | t :: ts =>
    let head := wordEq s t
    if head.value then ⟨0, 1 + head.cost⟩
    else
      let tail := wordIndexW s ts
      let index := natAdd tail.value 1
      ⟨index.value, 1 + head.cost + tail.cost + index.cost⟩

/-- Definitional unfolding of `wordIndexW`. -/
theorem wordIndexW_def {d : ℕ} (s : List (Fin d)) (ss : List (List (Fin d))) :
    wordIndexW s ss =
      match ss with
      | [] => ⟨0, 1⟩
      | t :: ts =>
        let head := wordEq s t
        if head.value then ⟨0, 1 + head.cost⟩
        else
          let tail := wordIndexW s ts
          let index := natAdd tail.value 1
          ⟨index.value, 1 + head.cost + tail.cost + index.cost⟩ := by
  cases ss <;> rfl

/-- Value returned by `wordIndexW s ss` equals `ss.idxOf s`. -/
@[simp] theorem wordIndexW_value {d : ℕ} (s : List (Fin d))
    (ss : List (List (Fin d))) : (wordIndexW s ss).value = ss.idxOf s := by
  induction ss with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : s = t
    · subst t; simp [wordIndexW]
    · simp [wordIndexW, h, ih, Ne.symm h]

/-- Value returned by `wordIndexW s ss` is at most `ss.length`. -/
theorem wordIndexW_value_le_length {d : ℕ} (s : List (Fin d))
    (ss : List (List (Fin d))) : (wordIndexW s ss).value ≤ ss.length := by
  simp only [wordIndexW_value]
  exact List.idxOf_le_length

/-- Register-work bound for `wordIndexW s ss`. -/
theorem wordIndexW_cost {d : ℕ} (s : List (Fin d)) (ss : List (List (Fin d)))
    (m : ℕ) (hm : ss.length ≤ m) :
    (wordIndexW s ss).cost ≤
      1 + ss.length * (3 + s.length * (2 + 2 * Nat.size d) + 2 * Nat.size (m + 1)) := by
  induction ss with
  | nil => simp [wordIndexW]
  | cons t ts ih =>
    have hh := wordEq_cost s t
    have ht := ih (by simp only [List.length_cons] at hm; omega)
    have hv := wordIndexW_value_le_length s ts
    have hadd := natAdd_cost_le (wordIndexW s ts).value 1 (m + 1)
      (by simp only [List.length_cons] at hm; omega) (by omega)
    simp only [wordIndexW, List.length_cons]
    split <;> nlinarith

/-- Look up the table indices of the `r + 1` pure-power cycle states `a ^ i`. -/
def cycleIndicesW {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st)
    (a : Fin d) (r : ℕ) (hpow : List.replicate (r + 1) a ∈ cs.toFinset) :
    Work (Vector (Fin st.names.length) (r + 1)) :=
  tabulate (r + 1) (fun i ↦
    let name := CostOutput.replicateW a i.val
    let index := wordIndexW name.value st.names
    ⟨⟨index.value, by
      dsimp only [index, name]
      simp only [wordIndexW_value, CostOutput.replicateW_value]
      apply List.idxOf_lt_length_of_mem
      have hmem := (CodeAutomaton.cycleState cs.toFinset a r hpow i).property
      have h : List.replicate i.val a ∈ st.names.toFinset := by
        simpa only [hst.covers, CodeAutomaton.cycleState_val] using hmem
      exact List.mem_toFinset.mp h⟩, name.cost + index.cost⟩)

/-- Definitional unfolding of `cycleIndicesW`. -/
theorem cycleIndicesW_def {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st)
    (a : Fin d) (r : ℕ) (hpow : List.replicate (r + 1) a ∈ cs.toFinset) :
    cycleIndicesW st hst a r hpow =
      tabulate (r + 1) (fun i ↦
        let name := CostOutput.replicateW a i.val
        let index := wordIndexW name.value st.names
        ⟨⟨index.value, by
          dsimp only [index, name]
          simp only [wordIndexW_value, CostOutput.replicateW_value]
          apply List.idxOf_lt_length_of_mem
          have hmem := (CodeAutomaton.cycleState cs.toFinset a r hpow i).property
          have h : List.replicate i.val a ∈ st.names.toFinset := by
            simpa only [hst.covers, CodeAutomaton.cycleState_val] using hmem
          exact List.mem_toFinset.mp h⟩, name.cost + index.cost⟩) := rfl

/-- Each index returned by `cycleIndicesW` maps under `st.equiv hst` to the corresponding
`CodeAutomaton.cycleState`. -/
theorem cycleIndicesW_refines {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st) (a : Fin d) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) (i : Fin (r + 1)) :
    st.equiv hst (cycleIndicesW st hst a r hpow).value[i.val] =
      CodeAutomaton.cycleState cs.toFinset a r hpow i := by
  apply Subtype.ext
  rw [StateTable.equiv_apply]
  change st.table[(cycleIndicesW st hst a r hpow).value[i.val].val].val =
    List.replicate i.val a
  rw [hst.table_correct]
  simp only [cycleIndicesW_def, tabulate_value, wordIndexW_value, CostOutput.replicateW_value]
  exact List.getElem_idxOf _

/-- Register-work bound for `cycleIndicesW st hst a r hpow`. -/
theorem cycleIndicesW_cost {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st) (a : Fin d) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) :
    (cycleIndicesW st hst a r hpow).cost ≤
      (r + 1) * (r + 3 + st.names.length * (3 + r * (2 + 2 * Nat.size d) +
        2 * Nat.size (st.names.length + 1))) := by
  rw [cycleIndicesW_def]
  apply (tabulate_cost_le (r + 1) _
    (r + 2 + st.names.length * (3 + r * (2 + 2 * Nat.size d) +
      2 * Nat.size (st.names.length + 1))) ?_).trans
  · exact le_of_eq (by ring)
  intro i
  have hh := wordIndexW_cost (CostOutput.replicateW a i.val).value st.names st.names.length
    (by rfl)
  simp only [CostOutput.replicateW_value, List.length_replicate] at hh
  have hm : st.names.length * (3 + i.val * (2 + 2 * Nat.size d) +
        2 * Nat.size (st.names.length + 1)) ≤
      st.names.length * (3 + r * (2 + 2 * Nat.size d) +
        2 * Nat.size (st.names.length + 1)) := by
    gcongr
    exact Nat.le_of_lt_succ i.isLt
  simp only [CostOutput.replicateW_cost, CostOutput.replicateW_value]
  have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
  omega

/-- Charged cycle-index lookup parameterized by an explicitly stored state count `N`, preventing
re-traversal of `st.names.length`. -/
def cycleIndicesAtW {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st)
    (N : ℕ) (hN : N = st.names.length)
    (a : Fin d) (r : ℕ) (hpow : List.replicate (r + 1) a ∈ cs.toFinset) :
    Work (Vector (Fin N) (r + 1)) :=
  tabulate (r + 1) (fun i ↦
    let name := CostOutput.replicateW a i.val
    let index := wordIndexW name.value st.names
    ⟨⟨index.value, by
      dsimp only [index, name]
      rw [hN]
      simp only [wordIndexW_value, CostOutput.replicateW_value]
      apply List.idxOf_lt_length_of_mem
      have hmem := (CodeAutomaton.cycleState cs.toFinset a r hpow i).property
      have h : List.replicate i.val a ∈ st.names.toFinset := by
        simpa only [hst.covers, CodeAutomaton.cycleState_val] using hmem
      exact List.mem_toFinset.mp h⟩, name.cost + index.cost⟩)

/-- Definitional unfolding of `cycleIndicesAtW`. -/
theorem cycleIndicesAtW_def {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st)
    (N : ℕ) (hN : N = st.names.length)
    (a : Fin d) (r : ℕ) (hpow : List.replicate (r + 1) a ∈ cs.toFinset) :
    cycleIndicesAtW st hst N hN a r hpow =
      tabulate (r + 1) (fun i ↦
        let name := CostOutput.replicateW a i.val
        let index := wordIndexW name.value st.names
        ⟨⟨index.value, by
          dsimp only [index, name]
          rw [hN]
          simp only [wordIndexW_value, CostOutput.replicateW_value]
          apply List.idxOf_lt_length_of_mem
          have hmem := (CodeAutomaton.cycleState cs.toFinset a r hpow i).property
          have h : List.replicate i.val a ∈ st.names.toFinset := by
            simpa only [hst.covers, CodeAutomaton.cycleState_val] using hmem
          exact List.mem_toFinset.mp h⟩, name.cost + index.cost⟩) := rfl

/-- Casting an entry of `cycleIndicesAtW` by `hN` yields the corresponding entry of
`cycleIndicesW`. -/
theorem cycleIndicesAtW_value {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st)
    (N : ℕ) (hN : N = st.names.length)
    (a : Fin d) (r : ℕ) (hpow : List.replicate (r + 1) a ∈ cs.toFinset)
    (i : Fin (r + 1)) :
    Fin.cast hN (cycleIndicesAtW st hst N hN a r hpow).value[i.val] =
      (cycleIndicesW st hst a r hpow).value[i.val] := by
  apply Fin.ext
  simp [cycleIndicesAtW_def, cycleIndicesW_def]

/-- Each entry of `cycleIndicesAtW` maps under `st.equiv hst` to `CodeAutomaton.cycleState`. -/
theorem cycleIndicesAtW_refines {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st)
    (N : ℕ) (hN : N = st.names.length)
    (a : Fin d) (r : ℕ) (hpow : List.replicate (r + 1) a ∈ cs.toFinset)
    (i : Fin (r + 1)) :
    st.equiv hst (Fin.cast hN (cycleIndicesAtW st hst N hN a r hpow).value[i.val]) =
      CodeAutomaton.cycleState cs.toFinset a r hpow i := by
  rw [cycleIndicesAtW_value]
  exact cycleIndicesW_refines st hst a r hpow i

/-- Register-work bound for `cycleIndicesAtW`. -/
theorem cycleIndicesAtW_cost {d : ℕ} {cs : List (List (Fin d))}
    (st : StateTable cs) (hst : IsStateTable cs st)
    (N : ℕ) (hN : N = st.names.length)
    (a : Fin d) (r : ℕ) (hpow : List.replicate (r + 1) a ∈ cs.toFinset) :
    (cycleIndicesAtW st hst N hN a r hpow).cost ≤
      (r + 1) * (r + 3 + N * (3 + r * (2 + 2 * Nat.size d) + 2 * Nat.size (N + 1))) := by
  subst N
  exact cycleIndicesW_cost st hst a r hpow

end CostPreprocess

end Papers.arxiv_2609_30817
