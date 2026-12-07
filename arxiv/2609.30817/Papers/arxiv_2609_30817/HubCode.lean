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

public import Papers.arxiv_2609_30817.HubPaths
public import Papers.arxiv_2609_30817.Statement
import Papers.arxiv_2609_30817.QuadraticBound
import Mathlib.Tactic.Push

/-!
# First-Return Codes and Closed-Walk Commuting Diagram (`arXiv:2609.30817v2`)

Constructs the finite first-return code `returnCode B q` at a cycle hub `q`, establishes its
unique decipherability under binary transition products (`returnCode_isCode`), relates zero
`wordMatrix` products to uncompletable words under strong connectivity (`returnCode_zero_iff`),
transfers the quadratic bound to strongly connected hub systems (`stronglyConnected_quadratic`),
and formalizes the four-bijection commuting square between first-return trace lists, closed walks,
codeword lists, and generated words (`return_diagram_commutes`).

## Main declarations

* `Papers.arxiv_2609_30817.Hub.flatten_valid`,
  `Papers.arxiv_2609_30817.Hub.label_flatten`,
  `Papers.arxiv_2609_30817.Hub.decompose`,
  `Papers.arxiv_2609_30817.Hub.decomposition_unique`
* `Papers.arxiv_2609_30817.Hub.wordsThrough`,
  `Papers.arxiv_2609_30817.Hub.wordsThrough_def`,
  `Papers.arxiv_2609_30817.Hub.mem_wordsThrough`,
  `Papers.arxiv_2609_30817.Hub.returnCode`,
  `Papers.arxiv_2609_30817.Hub.returnCode_def`,
  `Papers.arxiv_2609_30817.Hub.mem_returnCode`,
  `Papers.arxiv_2609_30817.Hub.returnCode_lengths`,
  `Papers.arxiv_2609_30817.Hub.lift_codewords`,
  `Papers.arxiv_2609_30817.Hub.returnCode_isCode`,
  `Papers.arxiv_2609_30817.Hub.closed_factorization`,
  `Papers.arxiv_2609_30817.Hub.codewords_closed`
* `Papers.arxiv_2609_30817.Hub.StronglyConnected`,
  `Papers.arxiv_2609_30817.Hub.StronglyConnected_def`,
  `Papers.arxiv_2609_30817.Hub.returnCode_zero_iff`,
  `Papers.arxiv_2609_30817.Hub.stronglyConnected_quadratic`
* `Papers.arxiv_2609_30817.Hub.FirstReturnTrace`,
  `Papers.arxiv_2609_30817.Hub.FirstReturnTrace_def`,
  `Papers.arxiv_2609_30817.Hub.ClosedWalk`,
  `Papers.arxiv_2609_30817.Hub.ClosedWalk_def`,
  `Papers.arxiv_2609_30817.Hub.ReturnWord`,
  `Papers.arxiv_2609_30817.Hub.ReturnWord_def`,
  `Papers.arxiv_2609_30817.Hub.ReturnStar`,
  `Papers.arxiv_2609_30817.Hub.ReturnStar_def`,
  `Papers.arxiv_2609_30817.Hub.firstReturnConcatEquiv`,
  `Papers.arxiv_2609_30817.Hub.firstReturnWordEquiv`,
  `Papers.arxiv_2609_30817.Hub.firstReturnLabelsEquiv`,
  `Papers.arxiv_2609_30817.Hub.closedWalkLabelEquiv`,
  `Papers.arxiv_2609_30817.Hub.returnCodeConcatEquiv`,
  `Papers.arxiv_2609_30817.Hub.return_diagram_commutes`

## Source correspondence

* `code-bounds-proof.tex` (Section 4, ,
  `\eqref{eq:return-factors}`, and the four-bijection commuting square on lines 748–758).
* `anc/proof/Proof/HubCode.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.Hub

open scoped BigOperators
open PrefixExtraction Target

section WalkLabels

/-- Labels distribute over trace flattening. -/
theorem label_flatten {α Q : Type*} (ts : List (Trace α Q)) :
    label ts.flatten = (ts.map label).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ih]

end WalkLabels

section WalkDecomposition

variable {α Q : Type*} [DecidableEq Q]

/-- Flattening a list of valid first-return traces at `q` produces a valid closed trace from `q`
back to `q`. -/
theorem flatten_valid (B : α → Matrix Q Q ℕ) (q : Q) (ts : List (Trace α Q))
    (h : ∀ t ∈ ts, Valid B q t ∧ First q t) :
    Valid B q ts.flatten ∧ finish q ts.flatten = q := by
  induction ts with
  | nil =>
    simp only [List.flatten_nil]
    rw [Valid_def]
    exact ⟨trivial, rfl⟩
  | cons t ts ih =>
    have ht := h t (by simp)
    have hi := ih (fun s hs ↦ h s (by simp [hs]))
    simp only [List.flatten_cons, valid_append, finish_append, first_finish ht.2]
    exact ⟨⟨ht.1, hi.1⟩, hi.2⟩

/-- Every valid closed trace from `q` back to `q` decomposes into a list of valid first-return
traces at `q`. -/
theorem decompose (B : α → Matrix Q Q ℕ) (q : Q) (t : Trace α Q)
    (hv : Valid B q t) (hf : finish q t = q) :
    ∃ ts : List (Trace α Q), ts.flatten = t ∧ ∀ s ∈ ts, Valid B q s ∧ First q s := by
  induction hn : t.length using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases he : t = []
    · subst t
      exact ⟨[], rfl, by simp⟩
    obtain ⟨u, v, ht, hu⟩ := split_first t he hf
    have hv' : Valid B q u ∧ Valid B q v := by
      simpa [ht, first_finish hu] using hv
    have hfv : finish q v = q := by
      simpa [ht, first_finish hu] using hf
    have hlen : v.length < n := by
      have hun := List.length_pos_iff.mpr (first_nonempty hu)
      rw [ht, List.length_append] at hn
      omega
    obtain ⟨vs, hvs, hs⟩ := ih v.length hlen v hv'.2 hfv rfl
    refine ⟨u :: vs, by simp [hvs, ht], ?_⟩
    intro s hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨hv'.1, hu⟩
    · exact hs s hmem

/-- Decomposition of a trace into first-return segments at `q` is unique. -/
theorem decomposition_unique (q : Q) (ts us : List (Trace α Q))
    (ht : ∀ t ∈ ts, First q t) (hu : ∀ u ∈ us, First q u)
    (he : ts.flatten = us.flatten) : ts = us := by
  induction ts generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us =>
      have hf := hu u (by simp)
      have hz : u = [] := (List.append_eq_nil_iff.mp he.symm).1
      exact (first_nonempty hf hz).elim
  | cons t ts ih =>
    cases us with
    | nil =>
      have hz : t = [] := (List.append_eq_nil_iff.mp he).1
      exact (first_nonempty (ht t (by simp)) hz).elim
    | cons u us =>
      have hp : t.IsPrefix (t ++ ts.flatten) := ⟨ts.flatten, rfl⟩
      have hq : u.IsPrefix (t ++ ts.flatten) := ⟨us.flatten, he.symm⟩
      have htu : t = u := by
        rcases List.prefix_or_prefix_of_prefix hp hq with h | h
        · exact first_prefix_eq (ht t (by simp)) (hu u (by simp)) h
        · exact (first_prefix_eq (hu u (by simp)) (ht t (by simp)) h).symm
      subst u
      have hh : ts.flatten = us.flatten := List.append_cancel_left he
      exact congrArg (List.cons t) (ih us (fun s hs ↦ ht s (by simp [hs]))
        (fun s hs ↦ hu s (by simp [hs])) hh)

end WalkDecomposition

section StrongConnectivity

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Strong connectivity of the nonnegative matrix system `B`: every ordered pair of states is
joined by some positive-weight word product. -/
def StronglyConnected (B : α → Matrix Q Q ℕ) : Prop :=
  ∀ p q, ∃ w, 0 < wordMatrix B w p q

/-- Definitional unfolding of `StronglyConnected`. -/
theorem StronglyConnected_def (B : α → Matrix Q Q ℕ) :
    StronglyConnected B = ∀ p q, ∃ w, 0 < wordMatrix B w p q := rfl

end StrongConnectivity

section ReturnCodeTheory

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]

/-- Finset of all words over `α` of length at most `n`. -/
def wordsThrough (n : ℕ) : Finset (List α) :=
  (Finset.range (n + 1)).biUnion
    (fun j ↦ Finset.univ.image (fun f : Fin j → α ↦ List.ofFn f))

/-- Definitional unfolding of `wordsThrough`. -/
theorem wordsThrough_def (n : ℕ) :
    (wordsThrough n : Finset (List α)) =
      (Finset.range (n + 1)).biUnion
        (fun j ↦ Finset.univ.image (fun f : Fin j → α ↦ List.ofFn f)) := rfl

/-- Membership in `wordsThrough n` characterizes words of length at most `n`. -/
theorem mem_wordsThrough (n : ℕ) (w : List α) :
    w ∈ (wordsThrough n : Finset (List α)) ↔ w.length ≤ n := by
  rw [wordsThrough_def]
  constructor
  · intro h
    obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hm
    subst w
    simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  · intro h
    apply Finset.mem_biUnion.mpr
    exact ⟨w.length, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩⟩

/-- Finite first-return language at hub `q`, constructed directly from valid first-return traces
of length at most `Fintype.card Q`. -/
noncomputable def returnCode (B : α → Matrix Q Q ℕ) (q : Q) : Finset (List α) := by
  classical
  exact (wordsThrough (Fintype.card Q)).filter
    (fun w ↦ ∃ t : Trace α Q, Valid B q t ∧ First q t ∧ label t = w)

/-- Definitional unfolding of `returnCode`. -/
theorem returnCode_def (B : α → Matrix Q Q ℕ) (q : Q) :
    returnCode B q =
      @Finset.filter (List α)
        (fun w ↦ ∃ t : Trace α Q, Valid B q t ∧ First q t ∧ label t = w)
        (Classical.decPred _) (wordsThrough (Fintype.card Q)) := by
  classical
  simp only [returnCode]

/-- Under an acyclic hub rank certificate, `returnCode B q` contains exactly the labels of valid
first-return traces at `q`. -/
theorem mem_returnCode (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (w : List α) :
    w ∈ returnCode B q ↔ ∃ t : Trace α Q, Valid B q t ∧ First q t ∧ label t = w := by
  classical
  simp only [returnCode, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    obtain ⟨t, hv, hf, rfl⟩ := h
    exact ⟨(mem_wordsThrough _ _).mpr (by simpa using (first_length B q height hR t hv hf).2),
      ⟨t, hv, hf, rfl⟩⟩

/-- Every codeword in `returnCode B q` has length between `1` and `Fintype.card Q`. -/
theorem returnCode_lengths (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) :
    ∀ w ∈ returnCode B q, 0 < w.length ∧ w.length ≤ Fintype.card Q := by
  intro w hw
  obtain ⟨t, hv, hf, rfl⟩ := (mem_returnCode B q height hR w).mp hw
  simpa using first_length B q height hR t hv hf

/-- Lifting a list of codewords in `returnCode B q` to a matching list of valid first-return
traces at `q`. -/
theorem lift_codewords (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (cs : List (List α))
    (hcs : ∀ c ∈ cs, c ∈ returnCode B q) :
    ∃ ts : List (Trace α Q), ts.map label = cs ∧
      ∀ t ∈ ts, Valid B q t ∧ First q t := by
  induction cs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons c cs ih =>
    obtain ⟨t, hv, hf, hl⟩ := (mem_returnCode B q height hR c).mp (hcs c (by simp))
    obtain ⟨ts, hts, hs⟩ := ih (fun s hs ↦ hcs s (by simp [hs]))
    refine ⟨t :: ts, by simp [hl, hts], ?_⟩
    intro s hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨hv, hf⟩
    · exact hs s hm

/-- When all word matrix entries are binary (`≤ 1`), `returnCode B q` is uniquely decipherable. -/
theorem returnCode_isCode (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1) :
    IsCode (returnCode B q) := by
  rw [isCode_def]
  intro cs ds hc hd he
  obtain ⟨ts, hts, hs⟩ := lift_codewords B q height hR cs hc
  obtain ⟨us, hus, hu⟩ := lift_codewords B q height hR ds hd
  have ht := flatten_valid B q ts hs
  have hv := flatten_valid B q us hu
  have htrace : ts.flatten = us.flatten := trace_unique B hbinary q _ _ ht.1 hv.1
    (by simpa [label_flatten, hts, hus] using he) (ht.2.trans hv.2.symm)
  have heq := decomposition_unique q ts us (fun t ht ↦ (hs t ht).2)
    (fun u hm ↦ (hu u hm).2) htrace
  simpa [hts, hus] using congrArg (List.map label) heq

/-- Any word witnessing a positive diagonal entry `(q, q)` factors into codewords of
`returnCode B q`. -/
theorem closed_factorization (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (w : List α) (hw : 0 < wordMatrix B w q q) :
    ∃ cs : List (List α), (∀ c ∈ cs, c ∈ returnCode B q) ∧ cs.flatten = w := by
  obtain ⟨t, hv, hl, hf⟩ := positive_trace B w q q hw
  obtain ⟨ts, ht, hs⟩ := decompose B q t hv hf
  refine ⟨ts.map label, ?_, ?_⟩
  · intro c hc
    obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hc
    exact (mem_returnCode B q height hR _).mpr ⟨s, (hs s hsm).1, (hs s hsm).2, rfl⟩
  · rw [← label_flatten, ht, hl]

/-- Every concatenation of codewords in `returnCode B q` witnesses a positive diagonal entry at
`(q, q)`. -/
theorem codewords_closed (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (cs : List (List α))
    (hcs : ∀ c ∈ cs, c ∈ returnCode B q) :
    0 < wordMatrix B cs.flatten q q := by
  obtain ⟨ts, hts, hs⟩ := lift_codewords B q height hR cs hcs
  have hv := flatten_valid B q ts hs
  simpa [label_flatten, hts, hv.2] using valid_positive B q ts.flatten hv.1

/-- Under strong connectivity, `wordMatrix B w = 0` iff `w` is uncompletable for `returnCode B q`.
-/
theorem returnCode_zero_iff (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hconn : StronglyConnected B) (w : List α) :
    wordMatrix B w = 0 ↔ ¬ Completable (returnCode B q) w := by
  constructor
  · intro hz hc
    rw [completable_def] at hc
    obtain ⟨cs, hcs, u, v, he⟩ := hc
    have hp := codewords_closed B q height hR cs hcs
    rw [← he, word_append, word_append, hz, Matrix.mul_zero, Matrix.zero_mul] at hp
    exact Nat.lt_irrefl 0 hp
  · intro hn
    by_contra hz
    have he : ∃ p s, 0 < wordMatrix B w p s := by
      by_contra h
      push Not at h
      exact hz (by ext p s; exact Nat.eq_zero_of_le_zero (h p s))
    obtain ⟨p, s, hw⟩ := he
    obtain ⟨u, hu⟩ := hconn q p
    obtain ⟨v, hv⟩ := hconn s q
    have hup : 0 < wordMatrix B (u ++ w) q s := by
      rw [word_append]
      exact (Nat.mul_pos hu hw).trans_le (mul_entry_lower _ _ q s p)
    have huv : 0 < wordMatrix B ((u ++ w) ++ v) q q := by
      rw [word_append]
      exact (Nat.mul_pos hup hv).trans_le (mul_entry_lower _ _ q q s)
    obtain ⟨cs, hcs, hcsw⟩ := closed_factorization B q height hR _ huv
    apply hn
    rw [completable_def]
    exact ⟨cs, hcs, u, v, hcsw.symm⟩

end ReturnCodeTheory

section StronglyConnectedQuadratic

/-- Strongly connected binary hub systems that admit a zero product have a zero product of length
at most `4 * |Q|^2 - 3 * |Q|` whenever a nonempty cycle exists at `q`. -/
theorem stronglyConnected_quadratic {α Q : Type*} [Fintype Q] [DecidableEq Q] [Finite α]
    (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hconn : StronglyConnected B)
    (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1)
    (hcycle : ∃ z : List α, z ≠ [] ∧ 0 < wordMatrix B z q q)
    (hmortal : ∃ z, wordMatrix B z = 0) :
    ∃ w, w.length ≤ 4 * (Fintype.card Q) ^ 2 - 3 * Fintype.card Q ∧
      wordMatrix B w = 0 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hk : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
  have hne : (returnCode B q).Nonempty := by
    obtain ⟨z, hz, hpos⟩ := hcycle
    obtain ⟨cs, hcs, hf⟩ := closed_factorization B q height hR z hpos
    cases cs with
    | nil => exact (hz hf.symm).elim
    | cons c cs => exact ⟨c, hcs c (by simp)⟩
  have hi : ∃ z, ¬ Completable (returnCode B q) z := by
    obtain ⟨z, hz⟩ := hmortal
    exact ⟨z, (returnCode_zero_iff B q height hR hconn z).mp hz⟩
  obtain ⟨w, hw, hn⟩ := CodeAutomaton.quadratic_bound (returnCode B q) (Fintype.card Q) hk
    hne (returnCode_lengths B q height hR) (returnCode_isCode B q height hR hbinary) hi
  exact ⟨w, hw, (returnCode_zero_iff B q height hR hconn w).mpr hn⟩

end StronglyConnectedQuadratic

section CommutingSquare

section TraceTypes

variable {α Q : Type*}

/-- The set `L_q` of valid closed walks from `q` back to `q` (including the empty walk). -/
abbrev ClosedWalk (B : α → Matrix Q Q ℕ) (q : Q) : Type _ :=
  {t : Trace α Q // Valid B q t ∧ finish q t = q}

/-- Definitional unfolding of `ClosedWalk`. -/
theorem ClosedWalk_def (B : α → Matrix Q Q ℕ) (q : Q) :
    ClosedWalk B q = {t : Trace α Q // Valid B q t ∧ finish q t = q} := rfl

end TraceTypes

section FirstReturnConcat

variable {α Q : Type*} [DecidableEq Q]

/-- The set `R_q` of valid first-return traces at the hub `q`. -/
abbrev FirstReturnTrace (B : α → Matrix Q Q ℕ) (q : Q) : Type _ :=
  {t : Trace α Q // Valid B q t ∧ First q t}

/-- Definitional unfolding of `FirstReturnTrace`. -/
theorem FirstReturnTrace_def (B : α → Matrix Q Q ℕ) (q : Q) :
    FirstReturnTrace B q = {t : Trace α Q // Valid B q t ∧ First q t} := rfl

/-- Top horizontal bijection `List(R_q) ≃ L_q` concatenating a sequence of first-return traces
into a closed walk at `q`. -/
noncomputable def firstReturnConcatEquiv (B : α → Matrix Q Q ℕ) (q : Q) :
    List (FirstReturnTrace B q) ≃ ClosedWalk B q where
  toFun ts :=
    ⟨(ts.map Subtype.val).flatten,
      flatten_valid B q (ts.map Subtype.val) fun s hs ↦ by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
        exact t.2⟩
  invFun t :=
    let h := decompose B q t.1 t.2.1 t.2.2
    (Classical.choose h).attach.map
      fun (s : {x : Trace α Q // x ∈ Classical.choose h}) ↦
        (⟨s.1, (Classical.choose_spec h).2 s.1 s.2⟩ : FirstReturnTrace B q)
  left_inv ts := by
    let h := decompose B q ((ts.map Subtype.val).flatten)
      (flatten_valid B q (ts.map Subtype.val) fun s hs ↦ by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
        exact t.2).1
      (flatten_valid B q (ts.map Subtype.val) fun s hs ↦ by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
        exact t.2).2
    have hspec := Classical.choose_spec h
    have hmap :
        ((Classical.choose h).attach.map
          (fun s ↦ (⟨s.1, hspec.2 s.1 s.2⟩ : FirstReturnTrace B q))).map Subtype.val =
          ts.map Subtype.val := by
      rw [List.map_map]
      change ((Classical.choose h).attach.map Subtype.val) = ts.map Subtype.val
      rw [List.map_attach_eq_pmap, List.pmap_eq_map]
      simp only [List.map_id']
      exact decomposition_unique q _ _
        (fun s hs ↦ (hspec.2 s hs).2)
        (fun s hs ↦ by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs; exact t.2.2)
        hspec.1
    exact (List.map_injective_iff.mpr Subtype.val_injective) hmap
  right_inv t := by
    apply Subtype.ext
    dsimp only
    rw [List.map_map]
    change ((Classical.choose (decompose B q t.1 t.2.1 t.2.2)).attach.map Subtype.val).flatten = t.1
    rw [List.map_attach_eq_pmap, List.pmap_eq_map]
    simp only [List.map_id']
    exact (Classical.choose_spec (decompose B q t.1 t.2.1 t.2.2)).1

/-- Definitional unfolding of `firstReturnConcatEquiv`. -/
theorem firstReturnConcatEquiv_def (B : α → Matrix Q Q ℕ) (q : Q) :
    firstReturnConcatEquiv B q =
      { toFun := fun ts ↦
          ⟨(ts.map Subtype.val).flatten,
            flatten_valid B q (ts.map Subtype.val) fun s hs ↦ by
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
              exact t.2⟩
        invFun := fun t ↦
          let h := decompose B q t.1 t.2.1 t.2.2
          (Classical.choose h).attach.map
            fun (s : {x : Trace α Q // x ∈ Classical.choose h}) ↦
              (⟨s.1, (Classical.choose_spec h).2 s.1 s.2⟩ : FirstReturnTrace B q)
        left_inv := (firstReturnConcatEquiv B q).left_inv
        right_inv := (firstReturnConcatEquiv B q).right_inv } := rfl

/-- Forward action of `firstReturnConcatEquiv`. -/
@[simp] theorem firstReturnConcatEquiv_apply (B : α → Matrix Q Q ℕ) (q : Q)
    (ts : List (FirstReturnTrace B q)) :
    (firstReturnConcatEquiv B q ts).1 = (ts.map Subtype.val).flatten := rfl

end FirstReturnConcat

section LabelSquare

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]

/-- The set `X` of first-return codewords in `returnCode B q`. -/
abbrev ReturnWord (B : α → Matrix Q Q ℕ) (q : Q) : Type _ :=
  {c : List α // c ∈ returnCode B q}

/-- Definitional unfolding of `ReturnWord`. -/
theorem ReturnWord_def (B : α → Matrix Q Q ℕ) (q : Q) :
    ReturnWord B q = {c : List α // c ∈ returnCode B q} := rfl

/-- The Kleene star `X^*` of concatenations of first-return codewords in `returnCode B q`. -/
abbrev ReturnStar (B : α → Matrix Q Q ℕ) (q : Q) : Type _ :=
  {w : List α // ∃ cs : List (List α), (∀ c ∈ cs, c ∈ returnCode B q) ∧ cs.flatten = w}

/-- Definitional unfolding of `ReturnStar`. -/
theorem ReturnStar_def (B : α → Matrix Q Q ℕ) (q : Q) :
    ReturnStar B q =
      {w : List α // ∃ cs : List (List α), (∀ c ∈ cs, c ∈ returnCode B q) ∧ cs.flatten = w} :=
  rfl

/-- Elementwise label bijection `R_q ≃ X` between first-return traces at `q` and codewords in
`returnCode B q` under binary transition products. -/
noncomputable def firstReturnWordEquiv (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1) :
    FirstReturnTrace B q ≃ ReturnWord B q where
  toFun t := ⟨label t.1, (mem_returnCode B q height hR _).mpr ⟨t.1, t.2.1, t.2.2, rfl⟩⟩
  invFun c :=
    let h := (mem_returnCode B q height hR c.1).mp c.2
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  left_inv t := by
    apply Subtype.ext
    have hspec := Classical.choose_spec
      ((mem_returnCode B q height hR (label t.1)).mp
        ((mem_returnCode B q height hR _).mpr ⟨t.1, t.2.1, t.2.2, rfl⟩))
    exact trace_unique B hbinary q _ t.1 hspec.1 t.2.1 hspec.2.2
      ((first_finish hspec.2.1).trans (first_finish t.2.2).symm)
  right_inv c := by
    apply Subtype.ext
    exact (Classical.choose_spec ((mem_returnCode B q height hR c.1).mp c.2)).2.2

/-- Forward action of `firstReturnWordEquiv`. -/
@[simp] theorem firstReturnWordEquiv_apply (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1)
    (t : FirstReturnTrace B q) :
    (firstReturnWordEquiv B q height hR hbinary t).1 = label t.1 := rfl

/-- Left vertical bijection `List(R_q) ≃ List(X)` mapping each first-return trace to its word
label. -/
noncomputable def firstReturnLabelsEquiv (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1) :
    List (FirstReturnTrace B q) ≃ List (ReturnWord B q) where
  toFun ts := ts.map (firstReturnWordEquiv B q height hR hbinary)
  invFun cs := cs.map (firstReturnWordEquiv B q height hR hbinary).symm
  left_inv ts := by simp [List.map_map]
  right_inv cs := by simp [List.map_map]

/-- Definitional unfolding of `firstReturnLabelsEquiv`. -/
theorem firstReturnLabelsEquiv_def (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1) :
    firstReturnLabelsEquiv B q height hR hbinary =
      { toFun := List.map (firstReturnWordEquiv B q height hR hbinary)
        invFun := List.map (firstReturnWordEquiv B q height hR hbinary).symm
        left_inv := (firstReturnLabelsEquiv B q height hR hbinary).left_inv
        right_inv := (firstReturnLabelsEquiv B q height hR hbinary).right_inv } := rfl

/-- Forward action of `firstReturnLabelsEquiv`. -/
@[simp] theorem firstReturnLabelsEquiv_apply (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1)
    (ts : List (FirstReturnTrace B q)) :
    firstReturnLabelsEquiv B q height hR hbinary ts =
      ts.map (firstReturnWordEquiv B q height hR hbinary) := rfl

/-- The label of any closed walk at `q` belongs to `returnCode B q`*. -/
theorem closedWalk_label_mem_returnStar (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (t : ClosedWalk B q) :
    ∃ cs : List (List α), (∀ c ∈ cs, c ∈ returnCode B q) ∧ cs.flatten = label t.1 := by
  obtain ⟨ts, hflat, hts⟩ := decompose B q t.1 t.2.1 t.2.2
  refine ⟨ts.map label, ?_, ?_⟩
  · intro c hc
    obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hc
    exact (mem_returnCode B q height hR _).mpr ⟨s, (hts s hsm).1, (hts s hsm).2, rfl⟩
  · rw [← label_flatten, hflat]

/-- Every word in `returnCode B q`* is realized as the label of some closed walk at `q`. -/
theorem returnStar_exists_closedWalk (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (w : ReturnStar B q) :
    ∃ t : Trace α Q, Valid B q t ∧ finish q t = q ∧ label t = w.1 := by
  obtain ⟨cs, hcs, hflat⟩ := w.2
  obtain ⟨ts, hlab, hts⟩ := lift_codewords B q height hR cs hcs
  have hv := flatten_valid B q ts hts
  exact ⟨ts.flatten, hv.1, hv.2, by rw [label_flatten, hlab, hflat]⟩

/-- Right vertical bijection `L_q ≃ X^*` mapping each closed walk at `q` to its word label. -/
noncomputable def closedWalkLabelEquiv (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1) :
    ClosedWalk B q ≃ ReturnStar B q where
  toFun t := ⟨label t.1, closedWalk_label_mem_returnStar B q height hR t⟩
  invFun w :=
    let h := returnStar_exists_closedWalk B q height hR w
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  left_inv t := by
    apply Subtype.ext
    have hspec := Classical.choose_spec (returnStar_exists_closedWalk B q height hR
      ⟨label t.1, closedWalk_label_mem_returnStar B q height hR t⟩)
    exact trace_unique B hbinary q _ t.1 hspec.1 t.2.1 hspec.2.2 (hspec.2.1.trans t.2.2.symm)
  right_inv w := by
    apply Subtype.ext
    exact (Classical.choose_spec (returnStar_exists_closedWalk B q height hR w)).2.2

/-- Definitional unfolding of `closedWalkLabelEquiv`. -/
theorem closedWalkLabelEquiv_def (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1) :
    closedWalkLabelEquiv B q height hR hbinary =
      { toFun := fun t ↦ ⟨label t.1, closedWalk_label_mem_returnStar B q height hR t⟩
        invFun := fun w ↦
          let h := returnStar_exists_closedWalk B q height hR w
          ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
        left_inv := (closedWalkLabelEquiv B q height hR hbinary).left_inv
        right_inv := (closedWalkLabelEquiv B q height hR hbinary).right_inv } := rfl

/-- Forward action of `closedWalkLabelEquiv`. -/
@[simp] theorem closedWalkLabelEquiv_apply (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1)
    (t : ClosedWalk B q) :
    (closedWalkLabelEquiv B q height hR hbinary t).1 = label t.1 := rfl

/-- Bottom horizontal bijection `List(X) ≃ X^*` concatenating a codeword sequence into a word in
`returnCode B q`*. -/
noncomputable def returnCodeConcatEquiv (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1) :
    List (ReturnWord B q) ≃ ReturnStar B q where
  toFun cs :=
    ⟨(cs.map Subtype.val).flatten,
      ⟨cs.map Subtype.val, fun c hc ↦ by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
        exact d.2, rfl⟩⟩
  invFun w :=
    (Classical.choose w.2).attach.map
      fun (c : {x : List α // x ∈ Classical.choose w.2}) ↦
        (⟨c.1, (Classical.choose_spec w.2).1 c.1 c.2⟩ : ReturnWord B q)
  left_inv cs := by
    have hcode := returnCode_isCode B q height hR hbinary
    rw [isCode_def] at hcode
    let w : ReturnStar B q :=
      ⟨(cs.map Subtype.val).flatten,
        ⟨cs.map Subtype.val, fun c hc ↦ by
          obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
          exact d.2, rfl⟩⟩
    have hspec := Classical.choose_spec w.2
    have hmap :
        ((Classical.choose w.2).attach.map
          (fun c ↦ (⟨c.1, hspec.1 c.1 c.2⟩ : ReturnWord B q))).map Subtype.val =
          cs.map Subtype.val := by
      rw [List.map_map]
      change ((Classical.choose w.2).attach.map Subtype.val) = cs.map Subtype.val
      rw [List.map_attach_eq_pmap, List.pmap_eq_map]
      simp only [List.map_id']
      exact hcode _ _ hspec.1 (fun c hc ↦ by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
        exact d.2) hspec.2
    exact (List.map_injective_iff.mpr Subtype.val_injective) hmap
  right_inv w := by
    apply Subtype.ext
    dsimp only
    rw [List.map_map]
    change ((Classical.choose w.2).attach.map Subtype.val).flatten = w.1
    rw [List.map_attach_eq_pmap, List.pmap_eq_map]
    simp only [List.map_id']
    exact (Classical.choose_spec w.2).2

/-- Definitional unfolding of `returnCodeConcatEquiv`. -/
theorem returnCodeConcatEquiv_def (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1) :
    returnCodeConcatEquiv B q height hR hbinary =
      { toFun := fun cs ↦
          ⟨(cs.map Subtype.val).flatten,
            ⟨cs.map Subtype.val, fun c hc ↦ by
              obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
              exact d.2, rfl⟩⟩
        invFun := fun w ↦
          (Classical.choose w.2).attach.map
            fun (c : {x : List α // x ∈ Classical.choose w.2}) ↦
              (⟨c.1, (Classical.choose_spec w.2).1 c.1 c.2⟩ : ReturnWord B q)
        left_inv := (returnCodeConcatEquiv B q height hR hbinary).left_inv
        right_inv := (returnCodeConcatEquiv B q height hR hbinary).right_inv } := rfl

/-- Forward action of `returnCodeConcatEquiv`. -/
@[simp] theorem returnCodeConcatEquiv_apply (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1)
    (cs : List (ReturnWord B q)) :
    (returnCodeConcatEquiv B q height hR hbinary cs).1 = (cs.map Subtype.val).flatten := rfl

/-- Commutativity of the Section 4 first-return path/codeword bijection square: concatenating
first-return traces then taking the label equals taking word labels then concatenating. -/
theorem return_diagram_commutes (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1)
    (ts : List (FirstReturnTrace B q)) :
    closedWalkLabelEquiv B q height hR hbinary (firstReturnConcatEquiv B q ts) =
      returnCodeConcatEquiv B q height hR hbinary
        (firstReturnLabelsEquiv B q height hR hbinary ts) := by
  apply Subtype.ext
  simp only [closedWalkLabelEquiv_apply, firstReturnConcatEquiv_apply,
    returnCodeConcatEquiv_apply, firstReturnLabelsEquiv_apply, List.map_map]
  simpa [Function.comp_def] using label_flatten (ts.map Subtype.val)

end LabelSquare

end CommutingSquare

end Papers.arxiv_2609_30817.Hub
