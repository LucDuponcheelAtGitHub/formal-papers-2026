module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esther Notik, "Golomb rulers with real
   marks: the real and integer optima agree up to ten marks", arXiv:2611.22656,
   https://arxiv.org/abs/2611.22656v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_22656.BranchAndBound
public import Papers.arxiv_2611_22656.SingerRulers
public import Papers.arxiv_2611_22656.Cert5
public import Papers.arxiv_2611_22656.Cert6
public import Papers.arxiv_2611_22656.Cert7
public import Papers.arxiv_2611_22656.Cert8
public import Papers.arxiv_2611_22656.Cert9
public import Papers.arxiv_2611_22656.Cert10
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality of Real and Integer Golomb Optima up to Ten Marks (`sec:results`)

This module formalizes Theorem 1 (`\label{thm:optima_le_10}`, Section 4 `\label{sec:results}`) of
Esther Notik, *Golomb rulers with real marks: the real and integer optima agree up to ten marks*
(`main.tex`, `arXiv:2611.22656v1`). Combining the verified
branch-and-bound lower-bound certificates `fullCert5`–`fullCert10` with explicit optimal integer
Golomb rulers for `n = 5..10`, it establishes `G_{\mathbb{R}}(n) = G_{\mathbb{Z}}(n)` for all
`2 ≤ n ≤ 10`.

## Main declarations

- **Optimal integer Golomb rulers (`n = 5..9`)**: `optRuler5`, `optRuler5_length`, `optRuler6`,
  `optRuler6_length`, `optRuler7`, `optRuler7_length`, `optRuler8`, `optRuler8_length`,
  `optRuler9`, `optRuler9_length` (reusing `optTenRuler` and `optTenRuler_length` for `n = 10`).
- **Exact optima (`n = 5..10`)**: `realGolombNum_five`, `intGolombNum_five`,
  `realGolombNum_six`, `intGolombNum_six`, `realGolombNum_seven`, `intGolombNum_seven`,
  `realGolombNum_eight`, `intGolombNum_eight`, `realGolombNum_nine`, `intGolombNum_nine`,
  `realGolombNum_ten`, `intGolombNum_ten`.
- **Headline theorem (`thm:optima_le_10`)**: `realGolombNum_eq_intGolombNum_of_le_ten`,
  `optima_le_ten`.

## Source correspondence

- Theorem 1 (`\label{thm:optima_le_10}`, Section 4 `\label{sec:results}`):
  `optRuler5`–`optRuler9`, `optTenRuler`, `realGolombNum_five`–`intGolombNum_ten`,
  `realGolombNum_eq_intGolombNum_of_le_ten`, `optima_le_ten`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Golomb

/-! ### Reusable constructor for small explicit integer Golomb rulers -/

private def insertPairBy {α : Type*} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertPairBy le x ys

private def sortPairBy {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertPairBy le x (sortPairBy le xs)

private theorem mem_insertPairBy {α : Type*} {le : α → α → Bool} {a x : α} :
    ∀ {xs : List α}, a ∈ insertPairBy le x xs ↔ a = x ∨ a ∈ xs
  | [] => by simp [insertPairBy]
  | y :: ys => by
    dsimp only [insertPairBy]
    split_ifs
    · simp
    · simp [mem_insertPairBy, or_left_comm]

private theorem mem_sortPairBy {α : Type*} {le : α → α → Bool} {a : α} :
    ∀ {xs : List α}, a ∈ sortPairBy le xs ↔ a ∈ xs
  | [] => by simp [sortPairBy]
  | x :: xs => by simp [sortPairBy, mem_insertPairBy, mem_sortPairBy]

private def allOrderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)

private theorem mem_allOrderedPairs {n : ℕ} {i j : Fin n} (hij : i < j) :
    (i, j) ∈ allOrderedPairs n := by
  simp only [allOrderedPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]
  exact ⟨i, j, hij, rfl⟩

private def checkStrictlyIncreasing {α : Type*} (f : α → ℕ) : List α → Bool
  | [] => true
  | [p] => decide (1 ≤ f p)
  | p :: q :: rest =>
    decide (1 ≤ f p) && decide (f p < f q) && checkStrictlyIncreasing f (q :: rest)

private theorem head_lt_tail_of_checkStrictlyIncreasing {α : Type*} {f : α → ℕ} (x : α) :
    ∀ {xs : List α}, checkStrictlyIncreasing f (x :: xs) = true → ∀ y ∈ xs, f x < f y
  | [], _, y, hy => by simp at hy
  | z :: zs, h, y, hy => by
    simp only [checkStrictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1.2
    · exact lt_trans h.1.2 (head_lt_tail_of_checkStrictlyIncreasing z h.2 y hy')

private theorem ne_of_checkStrictlyIncreasing {α : Type*} {f : α → ℕ}
    {L : List α} (h : checkStrictlyIncreasing f L = true) :
    ∀ p ∈ L, ∀ q ∈ L, p ≠ q → f p ≠ f q := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons x xs ih =>
    intro p hp q hq hpq
    have htail : checkStrictlyIncreasing f xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [checkStrictlyIncreasing, Bool.and_eq_true] at h
        exact h.2
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd rfl hpq
      · exact (head_lt_tail_of_checkStrictlyIncreasing p h q hq').ne
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact (head_lt_tail_of_checkStrictlyIncreasing q h p hp').ne'
      · exact ih htail p hp' q hq' hpq

private def pairDiff {n : ℕ} (ms : Fin n → ℕ) (p : Fin n × Fin n) : ℕ :=
  ms p.2 - ms p.1

private def sortedDiffPairs {n : ℕ} (ms : Fin n → ℕ) : List (Fin n × Fin n) :=
  sortPairBy (fun p q ↦ decide (pairDiff ms p ≤ pairDiff ms q)) (allOrderedPairs n)

private def checkAdjLt {n : ℕ} (ms : Fin n → ℕ) : Bool :=
  (List.finRange (n - 1)).all fun i ↦ decide (ms ⟨i.1, by omega⟩ < ms ⟨i.1 + 1, by omega⟩)

private theorem strictMono_of_checkAdjLt {n : ℕ} {ms : Fin n → ℕ}
    (hadj : checkAdjLt ms = true) : StrictMono ms := by
  have hstep : ∀ i : ℕ, (hi : i + 1 < n) → ms ⟨i, by omega⟩ < ms ⟨i + 1, hi⟩ := by
    intro i hi
    simp only [checkAdjLt, List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
      forall_true_left] at hadj
    exact hadj ⟨i, by omega⟩
  have hwalk : ∀ d i : ℕ, (hi : i + (d + 1) < n) →
      ms ⟨i, by omega⟩ < ms ⟨i + (d + 1), hi⟩ := by
    intro d
    induction d with
    | zero => intro i hi; exact hstep i hi
    | succ d ih =>
      intro i hi
      have h1 := ih i (by omega)
      have h2 := hstep (i + (d + 1)) hi
      exact lt_trans h1 h2
  intro a b hab
  have hd : b.1 = a.1 + ((b.1 - a.1 - 1) + 1) := by omega
  have hlt := hwalk (b.1 - a.1 - 1) a.1 (by omega)
  have hb : (⟨a.1 + ((b.1 - a.1 - 1) + 1), by omega⟩ : Fin n) = b := Fin.ext hd.symm
  rw [hb] at hlt
  exact hlt

private theorem diff_inj_of_sortedDiffPairs {n : ℕ} {ms : Fin n → ℕ}
    (hdiffs : checkStrictlyIncreasing (pairDiff ms) (sortedDiffPairs ms) = true) :
    ∀ i j k l : Fin n, i < j → k < l → (i, j) ≠ (k, l) →
      ms j - ms i ≠ ms l - ms k := fun i j k l hij hkl hne ↦
  ne_of_checkStrictlyIncreasing hdiffs
    (i, j) (mem_sortPairBy.mpr (mem_allOrderedPairs hij))
    (k, l) (mem_sortPairBy.mpr (mem_allOrderedPairs hkl)) hne

/-! ### Optimal integer Golomb rulers for `n = 5..9` -/

/-- Optimal `5`-mark integer Golomb ruler `{0, 1, 4, 9, 11}` of length `11`. -/
def optRuler5 : IntGolombRuler 5 where
  marks := ![0, 1, 4, 9, 11]
  zero_mark _ := rfl
  strictMono := by exact strictMono_of_checkAdjLt rfl
  diff_inj := by exact diff_inj_of_sortedDiffPairs rfl

/-- The length of `optRuler5` is `11`. -/
theorem optRuler5_length : optRuler5.length = 11 := rfl

/-- Optimal `6`-mark integer Golomb ruler `{0, 1, 4, 10, 12, 17}` of length `17`. -/
def optRuler6 : IntGolombRuler 6 where
  marks := ![0, 1, 4, 10, 12, 17]
  zero_mark _ := rfl
  strictMono := by exact strictMono_of_checkAdjLt rfl
  diff_inj := by exact diff_inj_of_sortedDiffPairs rfl

/-- The length of `optRuler6` is `17`. -/
theorem optRuler6_length : optRuler6.length = 17 := rfl

/-- Optimal `7`-mark integer Golomb ruler `{0, 1, 4, 10, 18, 23, 25}` of length `25`. -/
def optRuler7 : IntGolombRuler 7 where
  marks := ![0, 1, 4, 10, 18, 23, 25]
  zero_mark _ := rfl
  strictMono := by exact strictMono_of_checkAdjLt rfl
  diff_inj := by exact diff_inj_of_sortedDiffPairs rfl

/-- The length of `optRuler7` is `25`. -/
theorem optRuler7_length : optRuler7.length = 25 := rfl

/-- Optimal `8`-mark integer Golomb ruler `{0, 1, 4, 9, 15, 22, 32, 34}` of length `34`. -/
def optRuler8 : IntGolombRuler 8 where
  marks := ![0, 1, 4, 9, 15, 22, 32, 34]
  zero_mark _ := rfl
  strictMono := by exact strictMono_of_checkAdjLt rfl
  diff_inj := by exact diff_inj_of_sortedDiffPairs rfl

/-- The length of `optRuler8` is `34`. -/
theorem optRuler8_length : optRuler8.length = 34 := rfl

/-- Optimal `9`-mark integer Golomb ruler `{0, 1, 5, 12, 25, 27, 35, 41, 44}` of length `44`. -/
def optRuler9 : IntGolombRuler 9 where
  marks := ![0, 1, 5, 12, 25, 27, 35, 41, 44]
  zero_mark _ := rfl
  strictMono := by exact strictMono_of_checkAdjLt rfl
  diff_inj := by exact diff_inj_of_sortedDiffPairs rfl

/-- The length of `optRuler9` is `44`. -/
theorem optRuler9_length : optRuler9.length = 44 := rfl

/-! ### Exact real and integer Golomb numbers for `n = 5..10` -/

private theorem golombNums_eq_of_cert {n T : ℕ} {tree : BnBTree}
    (hn : 3 ≤ n) (hValid : ValidSubBounds n)
    (hcert : checkTree n (n - 1) T [] tree = true)
    (r : IntGolombRuler n) (hr : r.length = T) :
    realGolombNum n = (T : ℝ) ∧ intGolombNum n = T := by
  have hlow : (T : ℝ) ≤ realGolombNum n := realGolombNum_ge_of_checkTree hn hValid hcert
  have hupp : intGolombNum n ≤ T := hr ▸ intGolombNum_le_length r
  have huppR : (intGolombNum n : ℝ) ≤ (T : ℝ) := by exact_mod_cast hupp
  have hchain : realGolombNum n ≤ (intGolombNum n : ℝ) := realGolombNum_le_intGolombNum n
  have hreal : realGolombNum n = (T : ℝ) := by linarith
  have hintR : (intGolombNum n : ℝ) = (T : ℝ) := by linarith
  exact ⟨hreal, by exact_mod_cast hintR⟩

private theorem pair_five : realGolombNum 5 = 11 ∧ intGolombNum 5 = 11 := by
  simpa using golombNums_eq_of_cert (by decide) validSubBounds_five fullCert5
    optRuler5 optRuler5_length

/-- The real `1`-separated Golomb number for `n = 5` is `11`. -/
theorem realGolombNum_five : realGolombNum 5 = 11 := pair_five.1

/-- The integer Golomb number for `n = 5` is `11`. -/
theorem intGolombNum_five : intGolombNum 5 = 11 := pair_five.2

private theorem pair_six : realGolombNum 6 = 17 ∧ intGolombNum 6 = 17 := by
  have hValid : ValidSubBounds 6 :=
    validSubBounds_six (by rw [realGolombNum_five])
  simpa using golombNums_eq_of_cert (by decide) hValid fullCert6
    optRuler6 optRuler6_length

/-- The real `1`-separated Golomb number for `n = 6` is `17`. -/
theorem realGolombNum_six : realGolombNum 6 = 17 := pair_six.1

/-- The integer Golomb number for `n = 6` is `17`. -/
theorem intGolombNum_six : intGolombNum 6 = 17 := pair_six.2

private theorem pair_seven : realGolombNum 7 = 25 ∧ intGolombNum 7 = 25 := by
  have hValid : ValidSubBounds 7 :=
    validSubBounds_seven (by rw [realGolombNum_five]) (by rw [realGolombNum_six])
  simpa using golombNums_eq_of_cert (by decide) hValid fullCert7
    optRuler7 optRuler7_length

/-- The real `1`-separated Golomb number for `n = 7` is `25`. -/
theorem realGolombNum_seven : realGolombNum 7 = 25 := pair_seven.1

/-- The integer Golomb number for `n = 7` is `25`. -/
theorem intGolombNum_seven : intGolombNum 7 = 25 := pair_seven.2

private theorem pair_eight : realGolombNum 8 = 34 ∧ intGolombNum 8 = 34 := by
  have hValid : ValidSubBounds 8 :=
    validSubBounds_eight (by rw [realGolombNum_five]) (by rw [realGolombNum_six])
      (by rw [realGolombNum_seven])
  simpa using golombNums_eq_of_cert (by decide) hValid fullCert8
    optRuler8 optRuler8_length

/-- The real `1`-separated Golomb number for `n = 8` is `34`. -/
theorem realGolombNum_eight : realGolombNum 8 = 34 := pair_eight.1

/-- The integer Golomb number for `n = 8` is `34`. -/
theorem intGolombNum_eight : intGolombNum 8 = 34 := pair_eight.2

private theorem pair_nine : realGolombNum 9 = 44 ∧ intGolombNum 9 = 44 := by
  have hValid : ValidSubBounds 9 :=
    validSubBounds_nine (by rw [realGolombNum_five]) (by rw [realGolombNum_six])
      (by rw [realGolombNum_seven]) (by rw [realGolombNum_eight])
  simpa using golombNums_eq_of_cert (by decide) hValid fullCert9
    optRuler9 optRuler9_length

/-- The real `1`-separated Golomb number for `n = 9` is `44`. -/
theorem realGolombNum_nine : realGolombNum 9 = 44 := pair_nine.1

/-- The integer Golomb number for `n = 9` is `44`. -/
theorem intGolombNum_nine : intGolombNum 9 = 44 := pair_nine.2

private theorem pair_ten : realGolombNum 10 = 55 ∧ intGolombNum 10 = 55 := by
  have hValid : ValidSubBounds 10 :=
    validSubBounds_ten (by rw [realGolombNum_five]) (by rw [realGolombNum_six])
      (by rw [realGolombNum_seven]) (by rw [realGolombNum_eight])
      (by rw [realGolombNum_nine])
  simpa using golombNums_eq_of_cert (by decide) hValid fullCert10
    optTenRuler optTenRuler_length

/-- The real `1`-separated Golomb number for `n = 10` is `55`. -/
theorem realGolombNum_ten : realGolombNum 10 = 55 := pair_ten.1

/-- The integer Golomb number for `n = 10` is `55`. -/
theorem intGolombNum_ten : intGolombNum 10 = 55 := pair_ten.2

/-! ### Combined optima theorem up to ten marks (`thm:optima_le_10`) -/

/-- For `2 ≤ n ≤ 10`, the real `1`-separated and integer Golomb numbers agree and equal
`1, 3, 6, 11, 17, 25, 34, 44, 55`. -/
theorem optima_le_ten (n : ℕ) (hn2 : 2 ≤ n) (hn10 : n ≤ 10) :
    realGolombNum n = (intGolombNum n : ℝ) ∧
      intGolombNum n =
        match n with
        | 2 => 1
        | 3 => 3
        | 4 => 6
        | 5 => 11
        | 6 => 17
        | 7 => 25
        | 8 => 34
        | 9 => 44
        | 10 => 55
        | _ => 0 := by
  interval_cases n
  · obtain ⟨hr, hi⟩ := realGolombNum_eq_intGolombNum_of_le_four (n := 2) (by decide) (by decide)
    have hr1 : realGolombNum 2 = 1 := by linarith
    have hi1 : (intGolombNum 2 : ℝ) = 1 := by linarith
    exact ⟨by rw [hr1, hi1], by exact_mod_cast hi1⟩
  · obtain ⟨hr, hi⟩ := realGolombNum_eq_intGolombNum_of_le_four (n := 3) (by decide) (by decide)
    have hr3 : realGolombNum 3 = 3 := by linarith
    have hi3 : (intGolombNum 3 : ℝ) = 3 := by linarith
    exact ⟨by rw [hr3, hi3], by exact_mod_cast hi3⟩
  · obtain ⟨hr, hi⟩ := realGolombNum_eq_intGolombNum_of_le_four (n := 4) (by decide) (by decide)
    have hr6 : realGolombNum 4 = 6 := by linarith
    have hi6 : (intGolombNum 4 : ℝ) = 6 := by linarith
    exact ⟨by rw [hr6, hi6], by exact_mod_cast hi6⟩
  · exact ⟨by rw [realGolombNum_five, intGolombNum_five]; norm_num, intGolombNum_five⟩
  · exact ⟨by rw [realGolombNum_six, intGolombNum_six]; norm_num, intGolombNum_six⟩
  · exact ⟨by rw [realGolombNum_seven, intGolombNum_seven]; norm_num, intGolombNum_seven⟩
  · exact ⟨by rw [realGolombNum_eight, intGolombNum_eight]; norm_num, intGolombNum_eight⟩
  · exact ⟨by rw [realGolombNum_nine, intGolombNum_nine]; norm_num, intGolombNum_nine⟩
  · exact ⟨by rw [realGolombNum_ten, intGolombNum_ten]; norm_num, intGolombNum_ten⟩

/-- Equality `G_{\mathbb{R}}(n) = G_{\mathbb{Z}}(n)` for all `2 ≤ n ≤ 10`. -/
theorem realGolombNum_eq_intGolombNum_of_le_ten (n : ℕ) (hn2 : 2 ≤ n) (hn10 : n ≤ 10) :
    realGolombNum n = (intGolombNum n : ℝ) :=
  (optima_le_ten n hn2 hn10).1

end Golomb
