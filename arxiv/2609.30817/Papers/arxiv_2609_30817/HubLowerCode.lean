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

public import Papers.arxiv_2609_30817.HubLowerMatrices
public import Papers.arxiv_2609_30817.Statement
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq

/-!
# Section 5 Lower-Bound Omitted Uniform Code (`arXiv:2609.30817v2`)

Connects the `(2k - 1)`-state partial deterministic lower-bound automaton `matrices k` to the
uniform length-`k` binary code `omittedUniform k = {0, 1}^k \ {0^(k-1) 1}`, proves first-return
length `k` (`first_return_length`), unique decipherability (`omittedUniform_isCode`), equivalence
between zero matrix products and uncompletable words (`omittedUniform_zero_iff`), and the exact
quadratic lower bound `U(omittedUniform k) = k^2 + k - 1` (`exact_omitted_code`) independently
of the upper-bound modules.

## Main declarations

* `Papers.arxiv_2609_30817.HubLower.step_remaining`,
  `Papers.arxiv_2609_30817.HubLower.run_remaining`,
  `Papers.arxiv_2609_30817.HubLower.matrix_positive_iff`,
  `Papers.arxiv_2609_30817.HubLower.first_return_length`
* `Papers.arxiv_2609_30817.HubLower.omittedUniform`,
  `Papers.arxiv_2609_30817.HubLower.omittedUniform_def`,
  `Papers.arxiv_2609_30817.HubLower.mem_omittedUniform`,
  `Papers.arxiv_2609_30817.HubLower.omittedUniform_nonempty`,
  `Papers.arxiv_2609_30817.HubLower.omittedUniform_isCode`,
  `Papers.arxiv_2609_30817.HubLower.omittedUniform_zero_iff`,
  `Papers.arxiv_2609_30817.HubLower.exact_omitted_code`

## Source correspondence

* `code-bounds-proof.tex` (Section 5, ,
  equivalence with the omitted uniform code $X_k$).
* `anc/proof/Proof/HubLowerCode.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.HubLower

open Counter PrefixExtraction Hub Target

/-- Every defined step decreases `remaining` by `1` modulo `k`. -/
theorem step_remaining (k : ℕ) (hk : 2 ≤ k) (s t : Counter) (a : Bool)
    (ht : step k s a = some t) : (remaining t + 1) % k = remaining s % k := by
  rw [step_def] at ht
  cases s with
  | free r =>
    cases r with
    | zero =>
      cases a <;> simp only [Option.some.injEq] at ht <;> subst t
      · have h : k - 2 + 1 + 1 = k := by omega
        simp [remaining_matching, remaining_free, h]
      · have h : k - 1 + 1 = k := by omega
        simp [remaining_free, h]
    | succ r =>
      cases a <;> simp only [Option.some.injEq] at ht <;> subst t <;> rfl
  | matching m =>
    cases m with
    | zero =>
      cases a
      · simp only [Option.some.injEq] at ht
        subst t
        rfl
      · cases ht
    | succ m =>
      cases a <;> simp only [Option.some.injEq] at ht <;> subst t <;> rfl

/-- Multi-step execution advances `remaining` negatively by word length modulo `k`. -/
theorem run_remaining (k : ℕ) (hk : 2 ≤ k) (s t : Counter) (w : List Bool)
    (hw : run k s w = some t) : (w.length + remaining t) % k = remaining s % k := by
  induction w generalizing s with
  | nil =>
    rw [run_nil] at hw
    have he : s = t := Option.some.inj hw
    simp [he]
  | cons a w ih =>
    rw [run_cons] at hw
    cases he : step k s a with
    | none => simp [he] at hw
    | some u =>
      have hrun : run k u w = some t := by simpa [he] using hw
      have hh := ih u hrun
      calc
        ((a :: w).length + remaining t) % k = ((w.length + remaining t) + 1) % k := by
          congr 1
          simp only [List.length_cons]
          omega
        _ = (remaining u + 1) % k := Nat.ModEq.add_right 1 hh
        _ = remaining s % k := step_remaining k hk s u a he

/-- Positive matrix entries of `wordMatrix (matrices k)` characterize successful runs in the
automaton. -/
theorem matrix_positive_iff (k : ℕ) (hk : 2 ≤ k) (w : List Bool) (p q : State k) :
    0 < wordMatrix (matrices k) w p q ↔ run k p.val w = some q.val := by
  rw [matrix_run k hk]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ Nat.one_pos⟩
  · exact ⟨fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), fun h1 ↦ absurd h1 h⟩

/-- Every valid first-return trace at `root k hk` has exact length `k`. -/
theorem first_return_length (k : ℕ) (hk : 2 ≤ k) (t : Trace Bool (State k))
    (hv : Valid (matrices k) (root k hk) t) (hf : First (root k hk) t) : t.length = k := by
  classical
  have hp := valid_positive (matrices k) (root k hk) t hv
  rw [first_finish hf] at hp
  have hr := (matrix_positive_iff k hk _ _ _).mp hp
  have hm := run_remaining k hk (free 0) (free 0) (label t) hr
  simp only [label_length, remaining_free, Nat.add_zero, Nat.zero_mod] at hm
  have hlen := first_length (matrices k) (root k hk) (hubHeight k) (isHubRank k hk) t hv hf
  rw [card_states k (by omega)] at hlen
  have he := Nat.mod_add_div t.length k
  rw [hm, Nat.zero_add] at he
  have hd : t.length / k = 1 := by
    have hdivlo : 0 < t.length / k := by
      by_contra h
      have hzero : t.length / k = 0 := Nat.eq_zero_of_not_pos h
      rw [hzero, Nat.mul_zero] at he
      omega
    have hdivhi : t.length / k < 2 := by
      by_contra h
      have htwo : 2 ≤ t.length / k := Nat.le_of_not_gt h
      have hh : 2 * k ≤ k * (t.length / k) := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left k htwo
      omega
    omega
  simpa [hd] using he.symm

/-- The uniform binary code `X_k = {0, 1}^k \ {0^(k - 1) 1}` omitting the single unbordered block
`forbidden k`. -/
def omittedUniform (k : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin k → Bool)).image List.ofFn).filter (· ≠ forbidden k)

/-- Definitional unfolding of `omittedUniform`. -/
theorem omittedUniform_def (k : ℕ) :
    omittedUniform k =
      ((Finset.univ : Finset (Fin k → Bool)).image List.ofFn).filter (· ≠ forbidden k) := rfl

/-- Membership characterization for `omittedUniform k`. -/
theorem mem_omittedUniform (k : ℕ) (w : List Bool) :
    w ∈ omittedUniform k ↔ w.length = k ∧ w ≠ forbidden k := by
  rw [omittedUniform_def]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hne⟩
    exact ⟨by simp, hne⟩
  · rintro ⟨hlen, hne⟩
    refine ⟨⟨fun i ↦ w[i.val]'(by omega), ?_⟩, hne⟩
    subst hlen
    exact List.ofFn_getElem

/-- `omittedUniform k` is nonempty (witnessed by `false^k`). -/
theorem omittedUniform_nonempty (k : ℕ) : (omittedUniform k).Nonempty := by
  refine ⟨List.replicate k false, (mem_omittedUniform k _).mpr ⟨by simp, ?_⟩⟩
  intro he
  have ht : true ∈ List.replicate k false := by
    rw [he, forbidden_def]
    simp
  simp at ht

/-- Because all words in `omittedUniform k` have fixed length `k > 0`, `omittedUniform k` is
uniquely decipherable. -/
theorem omittedUniform_isCode (k : ℕ) (hk : 2 ≤ k) : IsCode (omittedUniform k) := by
  rw [isCode_def]
  intro u v hu hv he
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons d ds =>
      have hd := ((mem_omittedUniform k d).mp (hv d (by simp))).1
      have hlen := congrArg List.length he
      simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append] at hlen
      omega
  | cons c cs ih =>
    cases v with
    | nil =>
      have hc := ((mem_omittedUniform k c).mp (hu c (by simp))).1
      have hlen := congrArg List.length he
      simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil] at hlen
      omega
    | cons d ds =>
      have hc : c.length = k := ((mem_omittedUniform k c).mp (hu c (by simp))).1
      have hd : d.length = k := ((mem_omittedUniform k d).mp (hv d (by simp))).1
      simp only [List.flatten_cons] at he
      have hcd : c = d := by
        have htake := congrArg (List.take k) he
        simpa [hc, hd] using htake
      subst d
      have hrest : cs.flatten = ds.flatten := List.append_cancel_left he
      exact congrArg (List.cons c)
        (ih ds (fun x hx ↦ hu x (by simp [hx])) (fun x hx ↦ hv x (by simp [hx])) hrest)

private lemma run_omitted_flatten (k : ℕ) (hk : 2 ≤ k) (cs : List (List Bool))
    (hcs : ∀ c ∈ cs, c ∈ omittedUniform k) :
    run k (free 0) cs.flatten = some (free 0) := by
  induction cs with
  | nil => simp [run_nil]
  | cons c cs ih =>
    have hc := (mem_omittedUniform k c).mp (hcs c (by simp))
    have hrun : run k (free 0) c = some (free 0) := by
      rw [root_block k hk c hc.1]
      split_ifs with hforb
      · exact (hc.2 hforb).elim
      · rfl
    rw [List.flatten_cons, run_append, hrun]
    exact ih (fun d hd ↦ hcs d (by simp [hd]))

private lemma split_run_blocks (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (z : List Bool)
    (hz : z.length = m * k) (hrun : run k (free 0) z = some (free 0)) :
    ∃ cs : List (List Bool), (∀ c ∈ cs, c ∈ omittedUniform k) ∧ cs.flatten = z := by
  induction m generalizing z with
  | zero =>
    have hnil : z = [] := List.length_eq_zero_iff.mp (by simpa using hz)
    exact ⟨[], by simp, hnil.symm⟩
  | succ m ih =>
    have hle : k ≤ z.length := by rw [hz]; exact Nat.le_mul_of_pos_left k (Nat.succ_pos m)
    let b := z.take k
    let rest := z.drop k
    have hb : b.length = k := by simp [b, List.length_take, Nat.min_eq_left hle]
    have hrest : rest.length = m * k := by simp [rest, hz, Nat.succ_mul]
    have hsplit : b ++ rest = z := List.take_append_drop k z
    rw [← hsplit, run_append, root_block k hk b hb] at hrun
    split_ifs at hrun with hforb
    · simp at hrun
    · obtain ⟨cs, hcs, hflat⟩ := ih rest hrest hrun
      refine ⟨b :: cs, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (mem_omittedUniform k b).mpr ⟨hb, hforb⟩
        · exact hcs c hc
      · rw [List.flatten_cons, hflat, hsplit]

/-- A word kills `matrices k` iff it is uncompletable with respect to `omittedUniform k`. -/
theorem omittedUniform_zero_iff (k : ℕ) (hk : 2 ≤ k) (w : List Bool) :
    wordMatrix (matrices k) w = 0 ↔ ¬ Completable (omittedUniform k) w := by
  constructor
  · intro hz hcomp
    rw [completable_def] at hcomp
    obtain ⟨cs, hcs, u, v, heq⟩ := hcomp
    have hrun := run_omitted_flatten k hk cs hcs
    have hpos : 0 < wordMatrix (matrices k) cs.flatten (root k hk) (root k hk) :=
      (matrix_positive_iff k hk _ _ _).mpr hrun
    rw [← heq, word_append, word_append, hz, Matrix.mul_zero, Matrix.zero_mul] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro hn
    by_contra hz
    have hex : ∃ p q : State k, 0 < wordMatrix (matrices k) w p q := by
      by_contra h
      push Not at h
      exact hz (by ext p q; exact Nat.eq_zero_of_le_zero (h p q))
    obtain ⟨p, q, hpq⟩ := hex
    have hwrun : run k p.val w = some q.val := (matrix_positive_iff k hk w p q).mp hpq
    obtain ⟨u, hu⟩ := from_root k hk p
    obtain ⟨v, hv⟩ := to_root k hk q
    have huv : run k (free 0) ((u ++ w) ++ v) = some (free 0) := by
      rw [run_append, run_append, hu]
      simpa [hwrun] using hv
    have hmod := run_remaining k hk (free 0) (free 0) ((u ++ w) ++ v) huv
    simp only [remaining_free, Nat.add_zero, Nat.zero_mod] at hmod
    have hdiv : ((u ++ w) ++ v).length = (((u ++ w) ++ v).length / k) * k := by
      have h := Nat.mod_add_div ((u ++ w) ++ v).length k
      rw [hmod, Nat.zero_add] at h
      simpa [Nat.mul_comm] using h.symm
    obtain ⟨cs, hcs, hflat⟩ :=
      split_run_blocks k hk (((u ++ w) ++ v).length / k) ((u ++ w) ++ v) hdiv huv
    apply hn
    rw [completable_def]
    exact ⟨cs, hcs, u, v, by simpa [List.append_assoc] using hflat.symm⟩

/-- The classical uniform binary code lower bound, tied directly to `matrices k` without
depending on upper-bound modules. -/
theorem exact_omitted_code (k : ℕ) (hk : 2 ≤ k) :
    IsCode (omittedUniform k) ∧
    (∀ c ∈ omittedUniform k, c.length = k) ∧
    ¬ Completable (omittedUniform k) (witness k) ∧
    (witness k).length = k ^ 2 + k - 1 ∧
    ∀ w, ¬ Completable (omittedUniform k) w → k ^ 2 + k - 1 ≤ w.length := by
  refine ⟨omittedUniform_isCode k hk, ?_,
    (omittedUniform_zero_iff k hk _).mp ((matrix_zero_iff k hk _).mpr (witness_kills k hk)),
    witness_length k hk, ?_⟩
  · intro c hc
    exact ((mem_omittedUniform k c).mp hc).1
  · intro w hw
    exact (sharp_binary_family k hk).2.2.2.2.2.2 w ((omittedUniform_zero_iff k hk w).mpr hw)

end Papers.arxiv_2609_30817.HubLower
