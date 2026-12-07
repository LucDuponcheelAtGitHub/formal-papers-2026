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

public import Papers.arxiv_2609_30817.CodeDeficiency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Bound for Uncompletable Words (`arXiv:2609.30817v2`)

Combines the short deficient word construction (`CodeDeficiency`), strict integer mass descent
(`ExtractionDescent`), and cycle-compression padding (`CycleCompression`, `MatrixCore`) to construct
uncompletable words of length at most `4 * k ^ 2 - 3 * k` for every finite nonempty incomplete
uniquely decipherable code of maximum word length `k ≥ 1`, together with the finite
decision-and-search version and the general-alphabet and `uncompletableMinLen` formulations.

## Main declarations

* `Papers.arxiv_2609_30817.CodeAutomaton.paddedWord`,
  `Papers.arxiv_2609_30817.CodeAutomaton.paddedWord_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_flatten`,
  `Papers.arxiv_2609_30817.CodeAutomaton.paddedWord_transition`,
  `Papers.arxiv_2609_30817.CodeAutomaton.paddedWord_length`,
  `Papers.arxiv_2609_30817.CodeAutomaton.rotation_sum_le`
* `Papers.arxiv_2609_30817.CodeAutomaton.paddedWord_not_completable`,
  `Papers.arxiv_2609_30817.CodeAutomaton.uncompletable_of_mass_power`
* `Papers.arxiv_2609_30817.CodeAutomaton.quadratic_bound_with_pure_codeword`,
  `Papers.arxiv_2609_30817.CodeAutomaton.constructive_cycle_from_aggregate`,
  `Papers.arxiv_2609_30817.CodeAutomaton.constructive_quadratic_bound_with_pure_codeword`,
  `Papers.arxiv_2609_30817.CodeAutomaton.decide_or_construct_with_pure_codeword`,
  `Papers.arxiv_2609_30817.CodeAutomaton.quadratic_bound`,
  `Papers.arxiv_2609_30817.CodeAutomaton.constructive_quadratic_bound`,
  `Papers.arxiv_2609_30817.CodeAutomaton.decide_or_construct`
* `Papers.arxiv_2609_30817.Target.quadraticBoundForGeneralCodes`,
  `Papers.arxiv_2609_30817.Target.quadraticBoundForCodes`,
  `Papers.arxiv_2609_30817.Target.constructiveQuadraticBoundForCodes`,
  `Papers.arxiv_2609_30817.Target.decideOrConstructForCodes`,
  `Papers.arxiv_2609_30817.Target.uncompletableMinLen_le_quadratic`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:quadratic}`, `\eqref{eq:killed-product}`, `\eqref{eq:output-word}`,
  `\eqref{eq:length-count}` in Subsection ,  in
  Section , and , `\eqref{eq:power-criterion}`,
  `\eqref{eq:quantitative-length}` in Appendix ).
* `anc/proof/Proof/QuadraticBound.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CodeAutomaton

open scoped BigOperators
open Target

section PaddedWordBasics

/-- Padded witness word `a ^ p ++ v ++ a ^ (p + i₁) ++ v ++ ... ++ a ^ (p + iₘ) ++ v ++ a ^ p`
constructed from a short word `v`, padding exponent `p`, and rotation indices `is`. -/
def paddedWord {α : Type*} {r : ℕ} (a : α) (p : ℕ) (v : List α)
    (is : List (Fin r)) : List α :=
  (List.replicate p a ++ v) ++
    (is.map (fun i => List.replicate (p + i.val) a ++ v)).flatten ++ List.replicate p a

/-- Definitional unfolding of `paddedWord`. -/
theorem paddedWord_def {α : Type*} {r : ℕ} (a : α) (p : ℕ) (v : List α)
    (is : List (Fin r)) :
    paddedWord a p v is =
      (List.replicate p a ++ v) ++
        (is.map (fun i => List.replicate (p + i.val) a ++ v)).flatten ++
          List.replicate p a := rfl

/-- Exact length formula for `paddedWord` in terms of `is.length`, `v.length`, `p`, and the
sum of rotation indices. -/
theorem paddedWord_length {α : Type*} {r : ℕ} (a : α) (p : ℕ) (v : List α)
    (is : List (Fin r)) :
    (paddedWord a p v is).length =
      (is.length + 1) * v.length + (is.length + 2) * p + (is.map Fin.val).sum := by
  have hmid : (is.map (fun i => List.replicate (p + i.val) a ++ v)).flatten.length =
      is.length * (p + v.length) + (is.map Fin.val).sum := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append,
        List.length_replicate, List.length_cons, List.sum_cons, ih]
      ring
  simp only [paddedWord_def, List.length_append, List.length_replicate, hmid]
  ring

/-- The sum of rotation indices in `Fin (r + 1)` is bounded by `is.length * r`. -/
theorem rotation_sum_le (r : ℕ) (is : List (Fin (r + 1))) :
    (is.map Fin.val).sum ≤ is.length * r := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
    nlinarith

end PaddedWordBasics

section TransitionBridge

variable {α : Type*} [DecidableEq α]

/-- Suffix-automaton transition matrices factor over flattened lists of words. -/
theorem transition_flatten (C : Finset (List α)) (ws : List (List α)) :
    transition C ws.flatten = (ws.map (transition C)).prod := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [transition_append, ih]

/-- Suffix-automaton transition matrix of `paddedWord a p v is`. -/
theorem paddedWord_transition {r : ℕ} (C : Finset (List α)) (a : α) (p : ℕ)
    (v : List α) (is : List (Fin r)) :
    transition C (paddedWord a p v is) =
      transition C (List.replicate p a) * transition C v *
        (is.map (fun i => transition C (List.replicate (p + i.val) a) * transition C v)).prod *
          transition C (List.replicate p a) := by
  simp [paddedWord_def, transition_append, transition_flatten, List.map_map, Function.comp_def,
    Matrix.mul_assoc]

/-- Short padding transfers any zero compressed product to an uncompletable padded word. -/
theorem paddedWord_not_completable (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (v : List α) (is : List (Fin (r + 1)))
    (hkill : compressed C a k r hpow v *
      (is.map (fun i => compressed C a k r hpow
        (List.replicate (k - 1 + i.val) a) * compressed C a k r hpow v)).prod = 0) :
    ¬ Completable C (paddedWord a (k - 1) v is) := by
  apply (transition_zero_iff C hpos _).mp
  rw [paddedWord_transition]
  apply padded_product_zero (cycleLeft C a k r hpow) (cycleRight C a k r hpow)
    (compressed C a k r hpow (List.replicate (k - 1) a)) (transition C v)
    (transition C (List.replicate (k - 1) a))
    (fun i : Fin (r + 1) => transition C (List.replicate (k - 1 + i.val) a))
    (fun i : Fin (r + 1) => compressed C a k r hpow (List.replicate (k - 1 + i.val) a))
    (compressed_padding C hcode a k r (k - 1) hk hpow hbound le_rfl)
    (fun i => compressed_padding C hcode a k r (k - 1 + i.val) hk hpow hbound (by omega)) is
  exact hkill

/-- Quantitative power-criterion certificate for an uncompletable word using `n` inserted
rotations around `n + 1` copies of `v`. -/
theorem uncompletable_of_mass_power (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (v : List α) (n : ℕ)
    (hpower : mass (compressed C a k r hpow v) ^ (n + 1) < (r + 1) ^ n) :
    ∃ w, w.length ≤ (n + 1) * v.length + (n + 2) * (k - 1) + n * r ∧ ¬ Completable C w := by
  let T := compressed C a k r hpow v
  let R : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
    fun i => compressed C a k r hpow (List.replicate (k - 1 + i.val) a)
  have hR : ∑ i, R i = allOnes := compressed_rotations_sum C hcode a k r hpow (k - 1)
  obtain ⟨is, hlen, hkill⟩ := killing_rotations_product_of_power T R hR n
    (by simpa [T] using hpower)
  refine ⟨paddedWord a (k - 1) v is, ?_,
    paddedWord_not_completable C hcode a k r hk hpow hpos hbound v is hkill⟩
  rw [paddedWord_length, hlen]
  exact Nat.add_le_add_left (by simpa [hlen] using rotation_sum_le r is) _

end TransitionBridge

section QuadraticBounds

/-- Pure-power cycle branch: constructs an uncompletable padded word of length at most
`4 * k ^ 2 - 3 * k`. -/
theorem quadratic_bound_with_pure_codeword {α : Type*} [Finite α]
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hincomplete : ∃ z, ¬ Completable C z) :
    ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w := by
  classical
  obtain ⟨v, hvlen, hv⟩ := short_deficient_code_word C hcode a k r hk hpow hpos hbound hincomplete
  let p := k - 1
  let T := compressed C a k r hpow v
  let R : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
    fun i => compressed C a k r hpow (List.replicate (p + i.val) a)
  have hR : ∑ i, R i = allOnes := compressed_rotations_sum C hcode a k r hpow p
  obtain ⟨is, his, hkill⟩ := killing_rotations_product T R hR (by simpa [T] using hv)
  refine ⟨paddedWord a p v is, ?_,
    paddedWord_not_completable C hcode a k r hk hpow hpos hbound v is hkill⟩
  have hrk : r + 1 ≤ k := by simpa using hbound _ hpow
  have hq : is.length + 1 ≤ r + 1 := by
    have hlt : is.length < r + 1 := by simpa using his
    omega
  have hrot : (is.map Fin.val).sum ≤ ((is.length + 1) - 1) * ((r + 1) - 1) := by
    simpa using rotation_sum_le r is
  rw [paddedWord_length]
  exact (parameterized_length_bound k (r + 1) (is.length + 1) v.length
    (is.map Fin.val).sum hq hvlen hrot).trans (universal_length_bound k (r + 1) hk hrk)

/-- Algorithmic cycle branch: extracts a short deficient word from a deficient aggregate length,
runs strict mass descent, and pads into an uncompletable word of length at most
`4 * k ^ 2 - 3 * k`. -/
theorem constructive_cycle_from_aggregate {α : Type*} [DecidableEq α] [Fintype α]
    [LinearOrder α]
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hagg : ∃ n < 2 * k,
      PrefixExtraction.scalar (compressedRow C a k r hpow)
        (PrefixExtraction.future (letterTransition C)
          (compressedColumn C a k r hpow) n) <
            (r + 1) * Fintype.card α ^ n) :
    ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w := by
  let B := letterTransition C
  let x := compressedRow C a k r hpow
  let y := compressedColumn C a k r hpow
  let v := PrefixExtraction.extractFromRange B x y (r + 1) (2 * k) hagg
  have hvlen : v.length ≤ 2 * k - 1 := by
    have hvl := PrefixExtraction.extractFromRange_length B x y (r + 1) (2 * k) hagg
    have hvlt : v.length < 2 * k := by simpa [v] using hvl
    omega
  have hvscalar : PrefixExtraction.scalar (PrefixExtraction.run B x v) y < r + 1 :=
    PrefixExtraction.extractFromRange_correct B x y (r + 1) (2 * k) hagg
  let p := k - 1
  let T := compressed C a k r hpow v
  let R : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
    fun i => compressed C a k r hpow (List.replicate (p + i.val) a)
  have hR : ∑ i, R i = allOnes := compressed_rotations_sum C hcode a k r hpow p
  have hT : mass T < Fintype.card (Fin (r + 1)) := by
    rw [show Fintype.card (Fin (r + 1)) = r + 1 by simp]
    rw [compressed_mass_eq_scalar]
    simpa [T, v, B, x, y] using hvscalar
  let is := MassDescent.rotations T R hR hT T
  have his : is.length < Fintype.card (Fin (r + 1)) :=
    MassDescent.rotations_length_lt_card T R hR hT
  have hkill : T * (is.map (fun i => R i * T)).prod = 0 :=
    MassDescent.rotations_product_zero T R hR hT
  have hzero : transition C (paddedWord a p v is) = 0 := by
    rw [paddedWord_transition]
    apply padded_product_zero (cycleLeft C a k r hpow) (cycleRight C a k r hpow)
      (compressed C a k r hpow (List.replicate p a)) (transition C v)
      (transition C (List.replicate p a))
      (fun i : Fin (r + 1) => transition C (List.replicate (p + i.val) a)) R
      (compressed_padding C hcode a k r p hk hpow hbound le_rfl)
      (fun i => compressed_padding C hcode a k r (p + i.val) hk hpow hbound (by omega)) is
    exact hkill
  refine ⟨paddedWord a p v is, ?_, (transition_zero_iff C hpos _).mp hzero⟩
  have hrk : r + 1 ≤ k := by simpa using hbound _ hpow
  have hq : is.length + 1 ≤ r + 1 := by
    have hlt : is.length < r + 1 := by simpa using his
    omega
  have hrot : (is.map Fin.val).sum ≤ ((is.length + 1) - 1) * ((r + 1) - 1) := by
    simpa using rotation_sum_le r is
  rw [paddedWord_length]
  exact (parameterized_length_bound k (r + 1) (is.length + 1) v.length
    (is.map Fin.val).sum hq hvlen hrot).trans (universal_length_bound k (r + 1) hk hrk)

/-- Algorithmic cycle branch derived from incompleteness. -/
theorem constructive_quadratic_bound_with_pure_codeword {α : Type*} [Finite α]
    [LinearOrder α]
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hincomplete : ∃ z, ¬ Completable C z) :
    ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w := by
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨hagg, _⟩ :=
    constructive_short_deficient_code_word C hcode a k r hk hpow hpos hbound hincomplete
  exact constructive_cycle_from_aggregate C hcode a k r hk hpow hpos hbound hagg

/-- Finite-scan decision and witness construction in the pure-power cycle branch. -/
theorem decide_or_construct_with_pure_codeword {α : Type*} [Finite α]
    [LinearOrder α]
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k) :
    (∀ w, Completable C w) ∨
      ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w := by
  let _ : Fintype α := Fintype.ofFinite α
  let deficient : ℕ → Prop := fun n =>
    PrefixExtraction.scalar (compressedRow C a k r hpow)
      (PrefixExtraction.future (letterTransition C)
        (compressedColumn C a k r hpow) n) <
          (r + 1) * Fintype.card α ^ n
  by_cases hscan : ∃ n ∈ Finset.range (2 * k), deficient n
  · right
    apply constructive_cycle_from_aggregate C hcode a k r hk hpow hpos hbound
    obtain ⟨n, hn, hd⟩ := hscan
    exact ⟨n, Finset.mem_range.mp hn, hd⟩
  · left
    apply complete_of_no_deficient_length C hcode a k r hk hpow hpos hbound
    intro n hn
    have hnot : ¬ deficient n := fun hd =>
      hscan ⟨n, Finset.mem_range.mpr hn, hd⟩
    exact Nat.le_of_not_gt hnot

/-- Every finite nonempty incomplete uniquely decipherable code whose codewords have length at
most `k` has an uncompletable word of length at most `4 * k ^ 2 - 3 * k`. -/
theorem quadratic_bound {α : Type*} [Finite α]
    (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) (hincomplete : ∃ z, ¬ Completable C z) :
    ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w := by
  classical
  have hpos : ∀ c ∈ C, c ≠ [] := fun c hc => List.length_pos_iff.mp (hwords c hc).1
  have hbound : ∀ c ∈ C, c.length ≤ k := fun c hc => (hwords c hc).2
  obtain ⟨c, hc⟩ := hne
  cases c with
  | nil => exact (hpos [] hc rfl).elim
  | cons a _ =>
    by_cases hp : ∃ r, 0 < r ∧ List.replicate r a ∈ C
    · obtain ⟨r, hr, hpow⟩ := hp
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      exact quadratic_bound_with_pure_codeword C hcode a k s hk hpow hpos hbound hincomplete
    · refine ⟨List.replicate (2 * k - 1) a, ?_, ?_⟩
      · have hh := universal_length_bound k 1 hk hk
        have hb : 2 * k - 1 + 2 * (k - 1) ≤ 4 * k ^ 2 - 3 * k := by simpa using hh
        simp only [List.length_replicate]
        omega
      · exact missing_pure_power C a k hk hpos hbound (fun r hr hmem => hp ⟨r, hr, hmem⟩)

/-- Promised-incomplete algorithmic quadratic bound over a finite linearly ordered alphabet. -/
theorem constructive_quadratic_bound {α : Type*} [Finite α] [LinearOrder α]
    (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) (hincomplete : ∃ z, ¬ Completable C z) :
    ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w := by
  have hpos : ∀ c ∈ C, c ≠ [] := fun c hc => List.length_pos_iff.mp (hwords c hc).1
  have hbound : ∀ c ∈ C, c.length ≤ k := fun c hc => (hwords c hc).2
  obtain ⟨c, hc⟩ := hne
  cases c with
  | nil => exact (hpos [] hc rfl).elim
  | cons a _ =>
    let _ : Nonempty α := ⟨a⟩
    by_cases hp : ∃ r, 0 < r ∧ List.replicate r a ∈ C
    · obtain ⟨r, hr, hpow⟩ := hp
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      exact constructive_quadratic_bound_with_pure_codeword
        C hcode a k s hk hpow hpos hbound hincomplete
    · refine ⟨List.replicate (2 * k - 1) a, ?_, ?_⟩
      · have hh := universal_length_bound k 1 hk hk
        have hb : 2 * k - 1 + 2 * (k - 1) ≤ 4 * k ^ 2 - 3 * k := by simpa using hh
        simp only [List.length_replicate]
        omega
      · exact missing_pure_power C a k hk hpos hbound
          (fun r hr hmem => hp ⟨r, hr, hmem⟩)

/-- Finite decision-and-search theorem deciding factor completeness or producing an uncompletable
word of length at most `4 * k ^ 2 - 3 * k`. -/
theorem decide_or_construct {α : Type*} [Finite α] [LinearOrder α]
    (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) :
    (∀ w, Completable C w) ∨
      ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w := by
  have hpos : ∀ c ∈ C, c ≠ [] := fun c hc => List.length_pos_iff.mp (hwords c hc).1
  have hbound : ∀ c ∈ C, c.length ≤ k := fun c hc => (hwords c hc).2
  let c := C.min' hne
  have hc : c ∈ C := Finset.min'_mem C hne
  cases heq : c with
  | nil => exact (hpos c hc heq).elim
  | cons a _ =>
    let _ : Nonempty α := ⟨a⟩
    let pure := (Finset.range k).filter
      (fun s => List.replicate (s + 1) a ∈ C)
    by_cases hp : pure.Nonempty
    · let s := pure.min' hp
      have hsmem : s ∈ pure := Finset.min'_mem pure hp
      have hpow : List.replicate (s + 1) a ∈ C := (Finset.mem_filter.mp hsmem).2
      exact decide_or_construct_with_pure_codeword
        C hcode a k s hk hpow hpos hbound
    · right
      refine ⟨List.replicate (2 * k - 1) a, ?_, ?_⟩
      · have hh := universal_length_bound k 1 hk hk
        have hb : 2 * k - 1 + 2 * (k - 1) ≤ 4 * k ^ 2 - 3 * k := by simpa using hh
        simp only [List.length_replicate]
        omega
      · apply missing_pure_power C a k hk hpos hbound
        intro r hr hmem
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
        have hlen := hbound _ hmem
        simp only [List.length_replicate] at hlen
        have hsk : s < k := by omega
        apply hp
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsk, hmem⟩⟩

end QuadraticBounds

end CodeAutomaton

namespace Target

/-- The universal quadratic bound for finite nonempty incomplete codes over arbitrary finite
alphabets, proved without requiring `DecidableEq` on the alphabet. -/
theorem quadraticBoundForGeneralCodes.{u} : QuadraticBoundForGeneralCodes.{u} := by
  intro α _ k hk C hne hwords hcode hincomplete
  exact CodeAutomaton.quadratic_bound C k hk hne hwords hcode hincomplete

/-- The universal quadratic bound over `Fin d` obtained by specializing the general-alphabet
theorem. -/
theorem quadraticBoundForCodes : QuadraticBoundForCodes :=
  quadraticBoundForCodes_of_general quadraticBoundForGeneralCodes.{0}

/-- Constructive proof of the universal quadratic bound over `Fin d` using the finite prefix scan
and strict mass descent. -/
theorem constructiveQuadraticBoundForCodes : QuadraticBoundForCodes := by
  intro d k hk C hne hwords hcode hincomplete
  exact CodeAutomaton.constructive_quadratic_bound
    C k hk hne hwords hcode hincomplete

/-- Decides factor completeness over `Fin d` or returns a witness satisfying the quadratic bound. -/
theorem decideOrConstructForCodes
    (d k : ℕ) (hk : 1 ≤ k) (C : Finset (List (Fin d)))
    (hne : C.Nonempty)
    (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) :
    (∀ w, Completable C w) ∨
      ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w :=
  CodeAutomaton.decide_or_construct C k hk hne hwords hcode

/-- Minimum uncompletable word length satisfies `uncompletableMinLen C ≤ 4 * k ^ 2 - 3 * k` for
every finite nonempty incomplete uniquely decipherable code of maximum word length at most `k`. -/
theorem uncompletableMinLen_le_quadratic {α : Type*} [Finite α]
    (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) (hincomplete : ∃ z, ¬ Completable C z) :
    uncompletableMinLen C ≤ 4 * k ^ 2 - 3 * k := by
  exact (uncompletableMinLen_le_iff C hincomplete (4 * k ^ 2 - 3 * k)).mpr
    (CodeAutomaton.quadratic_bound C k hk hne hwords hcode hincomplete)

end Target

end Papers.arxiv_2609_30817
