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

public import Papers.arxiv_2609_30817.CodeAutomaton

/-!
# Pure-Power Dichotomy and Cycle Periodicity (`arXiv:2609.30817v2`)

Dichotomy for unary words $a^n$ in the suffix automaton of a finite code $C$: either $C$ contains
no positive power of $a$, in which case $a^{2k-1}$ is already uncompletable (`missing_pure_power`),
or there is a unique pure codeword $a^r \in C$ (`pure_codeword_unique`), the transition matrix
becomes periodic with period $r$ from length $2k - 2$ onward (`transition_power_period`), and pure
paths between pure states depend only on that pure codeword (`pure_paths_singleton`,
`pure_end_length_lt`).

## Main declarations

* `Papers.arxiv_2609_30817.CodeAutomaton.ways_long_suffix`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_replicate_from_suffix`
* `Papers.arxiv_2609_30817.CodeAutomaton.pure_codeword_unique`,
  `Papers.arxiv_2609_30817.CodeAutomaton.pure_codeword_eq`,
  `Papers.arxiv_2609_30817.CodeAutomaton.pure_tail_and_head`,
  `Papers.arxiv_2609_30817.CodeAutomaton.long_power_from_root_has_pure_codeword`,
  `Papers.arxiv_2609_30817.CodeAutomaton.missing_pure_power`
* `Papers.arxiv_2609_30817.CodeAutomaton.root_power_long`,
  `Papers.arxiv_2609_30817.CodeAutomaton.root_power_period`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_power_period`
* `Papers.arxiv_2609_30817.CodeAutomaton.root_power_pure_end_step`,
  `Papers.arxiv_2609_30817.CodeAutomaton.pure_paths_singleton`,
  `Papers.arxiv_2609_30817.CodeAutomaton.pure_end_length_lt`

## Source correspondence

* `code-bounds-proof.tex` ( and the pure-path
  structural arguments in ).
* `anc/proof/Proof/PurePowers.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CodeAutomaton

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Once the input word is at least as long as the initial suffix, the automaton must consume
that suffix before continuing from the central root. -/
theorem ways_long_suffix (C : Finset (List α)) (w s t : List α)
    (hlen : s.length ≤ w.length) :
    ways C w s t = if s <+: w then ways C (w.drop s.length) [] t else 0 := by
  induction s generalizing w with
  | nil => simp
  | cons a s ih =>
    cases w with
    | nil => simp at hlen
    | cons b w =>
      have ht : s.length ≤ w.length := by simpa using hlen
      by_cases hab : b = a
      · subst b
        simpa using ih w ht
      · simp [hab, Ne.symm hab]

omit [DecidableEq α] in
private lemma isPrefix_replicate_iff {s : List α} {n : ℕ} {a : α} :
    s <+: List.replicate n a ↔ s.length ≤ n ∧ s = List.replicate s.length a := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨by have hlen := congrArg List.length ht; simp at hlen; omega, ?_⟩
    refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩
    have hmem : b ∈ List.replicate n a := ht ▸ List.mem_append_left t hb
    exact (List.mem_replicate.mp hmem).2
  · rintro ⟨hlen, hs⟩
    refine ⟨List.replicate (n - s.length) a, ?_⟩
    nth_rw 1 [hs]
    rw [← List.replicate_add, Nat.add_sub_cancel' hlen]

/-- Pure-letter path count from an arbitrary suffix `s` of length at most `n` forces `s` to be
a pure power of `a` and reduces the remaining word length by `s.length`. -/
theorem ways_replicate_from_suffix (C : Finset (List α)) (a : α) (n : ℕ)
    (s t : List α) (hlen : s.length ≤ n) :
    ways C (List.replicate n a) s t =
      if s = List.replicate s.length a then
        ways C (List.replicate (n - s.length) a) [] t else 0 := by
  rw [ways_long_suffix C _ s t (by simpa using hlen)]
  simp only [isPrefix_replicate_iff, hlen, true_and, List.drop_replicate]

omit [DecidableEq α] in
/-- Two distinct positive or zero powers of one letter would commute and violate unique
decipherability. -/
theorem pure_codeword_unique (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (r s : ℕ) (hr : List.replicate r a ∈ C)
    (hs : List.replicate s a ∈ C) : r = s := by
  rw [Target.isCode_def] at hcode
  have heq := hcode [List.replicate r a, List.replicate s a]
    [List.replicate s a, List.replicate r a]
    (by simpa using And.intro hr hs)
    (by simpa using And.intro hs hr)
    (by simp [Nat.add_comm])
  have hw := (List.cons.inj heq).1
  simpa using congrArg List.length hw

omit [DecidableEq α] in
/-- Any pure codeword over `a` in a uniquely decipherable code `C` equals the unique pure
codeword `List.replicate r a`. -/
theorem pure_codeword_eq (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (r : ℕ) (hr : List.replicate r a ∈ C)
    (c : List α) (hc : c ∈ C) (hp : c = List.replicate c.length a) :
    c = List.replicate r a := by
  have heq := pure_codeword_unique C hcode a r c.length hr (hp ▸ hc)
  simpa [heq] using hp

omit [DecidableEq α] in
/-- If a word starts with `a` and its tail is a pure power of `a`, then the word is a pure
power of `a`. -/
theorem pure_tail_and_head {a : α} {c : List α} (hh : c.head? = some a)
    (ht : c.tail = List.replicate c.tail.length a) :
    c = List.replicate c.length a := by
  cases c with
  | nil => simp at hh
  | cons b c =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst b
    simpa [List.replicate_succ] using congrArg (List.cons a) ht

/-- A positive pure-letter path starting at the central root of length at least `k` forces a
nonempty pure codeword in `C`. -/
theorem long_power_from_root_has_pure_codeword (C : Finset (List α))
    (a : α) (k n : ℕ) (hk : 0 < k) (hn : k ≤ n)
    (hbound : ∀ c ∈ C, c.length ≤ k) (t : List α)
    (hp : 0 < ways C (List.replicate n a) [] t) :
    ∃ r, 0 < r ∧ List.replicate r a ∈ C := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.replicate_succ, ways_cons_root] at hp
    have hex : ∃ c ∈ C, 0 <
        (if c.head? = some a then ways C (List.replicate n a) c.tail t else 0) := by
      by_contra hh
      have hz : (∑ c ∈ C,
          if c.head? = some a then ways C (List.replicate n a) c.tail t else 0) = 0 :=
        Finset.sum_eq_zero (fun c hc => Nat.eq_zero_of_not_pos (fun h => hh ⟨c, hc, h⟩))
      omega
    obtain ⟨c, hc, hcp⟩ := hex
    have hhead : c.head? = some a := by
      by_contra hh
      simp [hh] at hcp
    simp only [hhead, ↓reduceIte] at hcp
    have hlen : c.tail.length ≤ n := by
      have hcb := hbound c hc
      simp only [List.length_tail]
      omega
    rw [ways_replicate_from_suffix C a n c.tail t hlen] at hcp
    have hpure : c.tail = List.replicate c.tail.length a := by
      by_contra hh
      simp only [hh, ↓reduceIte] at hcp
      omega
    have hceq := pure_tail_and_head hhead hpure
    refine ⟨c.length, ?_, hceq ▸ hc⟩
    cases c with
    | nil => simp at hhead
    | cons b c => simp

omit [DecidableEq α] in
/-- If a letter `a` has no positive pure power in `C`, then `a ^ (2 * k - 1)` is already
uncompletable. -/
theorem missing_pure_power (C : Finset (List α)) (a : α) (k : ℕ) (hk : 1 ≤ k)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hmissing : ∀ r, 0 < r → List.replicate r a ∉ C) :
    ¬ Target.Completable C (List.replicate (2 * k - 1) a) := by
  classical
  apply (transition_zero_iff C hpos _).mp
  ext s t
  apply Nat.eq_zero_of_not_pos
  intro hp
  rw [transition_apply] at hp
  have hlen := state_length_lt C k (by omega) hbound s.val s.property
  rw [ways_replicate_from_suffix C a (2 * k - 1) s.val t.val (by omega)] at hp
  split_ifs at hp with hs
  · obtain ⟨r, hr, hc⟩ := long_power_from_root_has_pure_codeword C a k
      (2 * k - 1 - s.val.length) (by omega) (by omega) hbound t.val hp
    exact hmissing r hr hc
  · omega

omit [DecidableEq α] in
private lemma replicate_head (a : α) (r : ℕ) (hr : 0 < r) :
    (List.replicate r a).head? = some a := by
  cases r with
  | zero => omega
  | succ r => simp [List.replicate_succ]

/-- From the central root, a pure input of length `n ≥ k` must traverse the unique pure codeword
`a ^ r` on its first petal. -/
theorem root_power_long (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r n : ℕ) (hk : 0 < k) (hr : 0 < r)
    (hpow : List.replicate r a ∈ C) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hn : k ≤ n) (t : List α) :
    ways C (List.replicate n a) [] t = ways C (List.replicate (n - r) a) [] t := by
  cases n with
  | zero => omega
  | succ n =>
    have hrk : r ≤ k := by simpa using hbound _ hpow
    rw [List.replicate_succ, ways_cons_root, Finset.sum_eq_single (List.replicate r a)]
    · simp only [replicate_head a r hr, ↓reduceIte, List.tail_replicate]
      rw [ways_replicate_from_suffix C a n (List.replicate (r - 1) a) t (by simp; omega)]
      simp only [List.length_replicate, ↓reduceIte]
      congr 2
      omega
    · intro c hc hne
      by_cases hhead : c.head? = some a
      · simp only [hhead, ↓reduceIte]
        have hlen : c.tail.length ≤ n := by
          have hcb := hbound c hc
          simp only [List.length_tail]
          omega
        rw [ways_replicate_from_suffix C a n c.tail t hlen]
        have hpure : c.tail ≠ List.replicate c.tail.length a := by
          intro ht
          exact hne (pure_codeword_eq C hcode a r hpow c hc (pure_tail_and_head hhead ht))
        split_ifs with htail
        · exact (hpure htail).elim
        · rfl
      · simp [hhead]
    · exact fun hn => (hn hpow).elim

/-- From the central root, pure-letter path counts are `r`-periodic from length `k - 1` onward. -/
theorem root_power_period (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r n : ℕ) (hk : 0 < k) (hr : 0 < r)
    (hpow : List.replicate r a ∈ C) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hn : k - 1 ≤ n) (t : List α) :
    ways C (List.replicate (n + r) a) [] t = ways C (List.replicate n a) [] t := by
  simpa using root_power_long C hcode a k r (n + r) hk hr hpow hbound (by omega) t

/-- Transition matrices of pure powers of `a` are `r`-periodic from length `2 * k - 2` onward. -/
theorem transition_power_period (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r n : ℕ) (hk : 1 ≤ k) (hr : 0 < r)
    (hpow : List.replicate r a ∈ C) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hn : 2 * k - 2 ≤ n) :
    transition C (List.replicate (n + r) a) = transition C (List.replicate n a) := by
  ext s t
  have hs := state_length_lt C k (by omega) hbound s.val s.property
  rw [transition_apply, transition_apply]
  rw [ways_replicate_from_suffix C a (n + r) s.val t.val (by omega),
    ways_replicate_from_suffix C a n s.val t.val (by omega)]
  split_ifs
  · rw [show n + r - s.val.length = (n - s.val.length) + r by omega]
    exact root_power_period C hcode a k r (n - s.val.length) (by omega) hr hpow hbound
      (by omega) t.val
  · rfl

/-- A path with a pure input and a pure final suffix can only choose the unique pure codeword
whenever it leaves the central root. -/
theorem root_power_pure_end_step (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (r n j : ℕ) (hr : 0 < r) (hpow : List.replicate r a ∈ C) :
    ways C (List.replicate (n + 1) a) [] (List.replicate j a) =
      ways C (List.replicate n a) (List.replicate (r - 1) a) (List.replicate j a) := by
  rw [List.replicate_succ, ways_cons_root, Finset.sum_eq_single (List.replicate r a)]
  · simp [replicate_head a r hr]
  · intro c hc hne
    by_cases hhead : c.head? = some a
    · simp only [hhead, ↓reduceIte]
      apply Nat.eq_zero_of_not_pos
      intro hp
      have hj : ways C (List.replicate j a) (List.replicate j a) [] = 1 := by
        simpa using ways_suffix C (List.replicate j a) [] []
      have hl := ways_append_lower C (List.replicate n a) (List.replicate j a)
        c.tail [] (List.replicate j a)
      rw [hj, mul_one, ← List.replicate_add] at hl
      obtain ⟨cs, hcs, heq⟩ := path_to_root_factorization C _ c.tail (hp.trans_le hl)
      have hpre : c.tail <+: List.replicate (n + j) a := ⟨cs.flatten, heq.symm⟩
      have ht := (isPrefix_replicate_iff.mp hpre).2
      exact hne (pure_codeword_eq C hcode a r hpow c hc (pure_tail_and_head hhead ht))
    · simp [hhead]
  · exact fun hn => (hn hpow).elim

/-- Pure-letter paths between pure-letter suffixes depend only on the singleton pure codeword. -/
theorem pure_paths_singleton (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (r : ℕ) (hr : 0 < r) (hpow : List.replicate r a ∈ C) (n i j : ℕ) :
    ways C (List.replicate n a) (List.replicate i a) (List.replicate j a) =
      ways {List.replicate r a} (List.replicate n a) (List.replicate i a) (List.replicate j a) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    cases i with
    | zero =>
      rw [List.replicate_zero, root_power_pure_end_step C hcode a r n j hr hpow]
      rw [List.replicate_succ, ways_cons_root]
      simpa [replicate_head a r hr] using ih (r - 1)
    | succ i =>
      simp only [List.replicate_succ, ways_cons_cons, ↓reduceIte]
      exact ih i

/-- Any pure-letter suffix reachable from the root along a pure input is shorter than the pure
codeword length `r`. -/
theorem pure_end_length_lt (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (r : ℕ) (hr : 0 < r) (hpow : List.replicate r a ∈ C) (n j : ℕ)
    (hp : 0 < ways C (List.replicate n a) [] (List.replicate j a)) : j < r := by
  have heq := pure_paths_singleton C hcode a r hr hpow n 0 j
  simp only [List.replicate_zero] at heq
  rw [heq] at hp
  have hs := path_stays_in_states {List.replicate r a} _ [] _ (root_mem_states _) hp
  simpa using state_length_lt {List.replicate r a} r hr (by simp) _ hs

end CodeAutomaton

end Papers.arxiv_2609_30817
