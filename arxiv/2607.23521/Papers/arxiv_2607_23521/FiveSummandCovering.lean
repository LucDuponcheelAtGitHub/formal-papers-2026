module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takayuki Kuriyama, "Additive Bases from Primitive Dyck Words: Regular Underapproximations,
Motzkin Coding, and Digit Lifting", arXiv:2607.23521 (v1), https://arxiv.org/abs/2607.23521.
Original paper copyright (c) 2026 Takayuki Kuriyama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2607_23521.Prerequisites.NumberTheory.AsymptoticBasis.DigitLifting
public import Papers.arxiv_2607_23521.MotzkinCoding
public import Papers.arxiv_2607_23521.FiniteCertificates
import Mathlib.Tactic.FinCases

/-!
# Motzkin Word Enumeration and Five-Summand Covering by the Full Family

This module formalizes the complete enumeration of two-coloured Motzkin words of lengths `0`, `1`,
`2`, and `3`, the exact generation characterizations of `LSet`, `HSet`, `Pset ∩ [0, 212]`,
`Pset ∩ [0, 211]`, and `NpDPos ∩ Iio 100`, the seed interval `[215, 1046] ⊆ 5 • Pset`, and the
sharp five-summand covering theorem `[215, ∞) ⊆ 5 • Pset` and `[212, ∞) ⊆ boundedSumset 5 Pset`
(`arXiv:2607.23521v1`). All declarations live in `namespace Papers.arxiv_2607_23521`.

## Main declarations

- `motzkin_length_zero_iff`, `motzkin_length_one_iff`, `motzkin_length_two_iff`,
  `motzkin_length_three_iff`: complete classification of two-coloured Motzkin words of lengths
  `0`, `1`, `2`, and `3`.
- `motzkinWordsLeTwo`, `motzkinWordsLeTwo_def`, `mem_motzkinWordsLeTwo_iff`,
  `card_motzkinWordsLeTwo`, `motzkinWordsLenThree`, `motzkinWordsLenThree_def`,
  `mem_motzkinWordsLenThree_iff`, `card_motzkinWordsLenThree`: finite-set packaging and exact
  counts `1 + 2 + 5 = 8` and `5 + 5 + 4 = 14`.
- `inGeneration_one_iff`, `inGeneration_two_iff`, `inGeneration_three_iff`,
  `LSet_eq_generations_le_three`, `LSet_subset_Pset`, `inGeneration_four_iff`,
  `HSet_eq_generation_four`, `HSet_subset_Pset`, `genLower_four`,
  `Pset_inter_Icc_212_eq_LSet`, `Pset_inter_Icc_211_eq_LSet`, `NpDPos_inter_Iio_100_eq`:
  exact characterizations of `LSet`, `HSet`, small elements of `Pset`, and positive primitive
  Dyck numbers below `100`.
- `notMem_boundedSumset_five_LSet_209_210_211`, `Icc_215_1046_subset_five_Pset`,
  `Icc_215_864_subset_five_Pset`: finite-certificate bridges to `boundedSumset 5 LSet` and
  `5 • Pset`.
- `Ici_215_subset_five_Pset`, `mem_four_Pset_212_213_214`,
  `Ici_212_subset_boundedSumset_five_Pset`, `mem_boundedSumset_Pset_iff_LSet_of_le_212`,
  `mem_boundedSumset_Pset_iff_LSet_of_le_211`, `notMem_boundedSumset_five_Pset_209_210_211`:
  five-summand tail covering by `Pset` via base-`4` digit lifting and lower-endpoint sharpness.

## Source correspondence

- `primitive_dyck_tkuriyama_arxiv.tex` (`arXiv:2607.23521v1`):
  - Section 4.2 (lines 850–968): `motzkin_length_zero_iff`, `motzkin_length_one_iff`,
    `motzkin_length_two_iff`, `motzkin_length_three_iff`, `motzkinWordsLeTwo`,
    `card_motzkinWordsLeTwo`, `motzkinWordsLenThree`, `card_motzkinWordsLenThree`,
    `\eqref{eq:L-def}` (`LSet_eq_generations_le_three`, `LSet_subset_Pset`), `\eqref{eq:H-def}`
    (`HSet_eq_generation_four`, `HSet_subset_Pset`), `genLower_four`,
    `Pset_inter_Icc_212_eq_LSet`, and `\eqref{eq:P-small}` (`Pset_inter_Icc_211_eq_LSet`).
  - Section 4.2,  (`\eqref{eq:finite-interval-certificate}`,
    `\eqref{eq:finite-five-lower-certificate}`, `\eqref{eq:fiveP-seed}`, lines 970–1000):
    `notMem_boundedSumset_five_LSet_209_210_211`, `Icc_215_1046_subset_five_Pset`.
  - Section 4.2,  (lines 1002–1043): `Icc_215_864_subset_five_Pset`,
    `Ici_215_subset_five_Pset`, `mem_four_Pset_212_213_214`,
    `Ici_212_subset_boundedSumset_five_Pset`, `mem_boundedSumset_Pset_iff_LSet_of_le_211`, and
    `notMem_boundedSumset_five_Pset_209_210_211`.
  - Section 5, proof of  (lines 1138–1141):
    `NpDPos_inter_Iio_100_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23521

open scoped Pointwise

/-! ### 1. Complete Enumeration of Small Two-Coloured Motzkin Words -/

/-- The unique two-coloured Motzkin word of length `0` is the empty word `[]`. -/
theorem motzkin_length_zero_iff {w : List (Fin 4)} (hlen : w.length = 0) :
    w ∈ motzkinLanguage ↔ w = [] := by
  have hw : w = [] := List.length_eq_zero_iff.mp hlen
  subst hw
  simp

/-- The two-coloured Motzkin words of length `1` are precisely `[1]` and `[2]`. -/
theorem motzkin_length_one_iff {w : List (Fin 4)} (hlen : w.length = 1) :
    w ∈ motzkinLanguage ↔ w = [1] ∨ w = [2] := by
  rcases w with _ | ⟨a, _ | _⟩
  · simp at hlen
  · fin_cases a
    · simp
    · simp
    · simp
    · refine ⟨fun hw ↦ ?_, by simp⟩
      have htot := (mem_motzkinLanguage_iff.mp hw).2
      simp at htot
  · simp at hlen

private lemma three_cons_one_mem_motzkinLanguage_iff (b : Fin 4) :
    [(3 : Fin 4), b] ∈ motzkinLanguage ↔ b = 0 := by
  rw [mem_motzkinLanguage_iff_prefixHeights]
  fin_cases b <;> decide

private lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a <;> decide

/-- The two-coloured Motzkin words of length `2` are precisely `[1, 1]`, `[1, 2]`, `[2, 1]`,
`[2, 2]`, and `[3, 0]`. -/
theorem motzkin_length_two_iff {w : List (Fin 4)} (hlen : w.length = 2) :
    w ∈ motzkinLanguage ↔
      w = [1, 1] ∨ w = [1, 2] ∨ w = [2, 1] ∨ w = [2, 2] ∨ w = [3, 0] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rcases fin4_cases a with rfl | rfl | rfl | rfl
    · simp
    · rw [cons_one_mem_motzkinLanguage_iff, motzkin_length_one_iff rfl]
      simp
    · rw [cons_two_mem_motzkinLanguage_iff, motzkin_length_one_iff rfl]
      simp
    · rw [three_cons_one_mem_motzkinLanguage_iff]
      simp
  · simp at hlen

private lemma three_cons_two_mem_motzkinLanguage_iff (b c : Fin 4) :
    [(3 : Fin 4), b, c] ∈ motzkinLanguage ↔
      (b = 0 ∧ c = 1) ∨ (b = 0 ∧ c = 2) ∨ (b = 1 ∧ c = 0) ∨ (b = 2 ∧ c = 0) := by
  rw [mem_motzkinLanguage_iff_prefixHeights]
  fin_cases b <;> fin_cases c <;> decide

/-- The two-coloured Motzkin words of length `3` are precisely the `14` words obtained by
prepending `1` or `2` to a length-`2` Motzkin word or prepending `3` to `01`, `02`, `10`, `20`. -/
theorem motzkin_length_three_iff {w : List (Fin 4)} (hlen : w.length = 3) :
    w ∈ motzkinLanguage ↔
      w ∈ ({[1, 1, 1], [1, 1, 2], [1, 2, 1], [1, 2, 2], [1, 3, 0],
            [2, 1, 1], [2, 1, 2], [2, 2, 1], [2, 2, 2], [2, 3, 0],
            [3, 0, 1], [3, 0, 2], [3, 1, 0], [3, 2, 0]} : Set (List (Fin 4))) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rcases fin4_cases a with rfl | rfl | rfl | rfl
    · simp
    · rw [cons_one_mem_motzkinLanguage_iff, motzkin_length_two_iff rfl]
      simp
    · rw [cons_two_mem_motzkinLanguage_iff, motzkin_length_two_iff rfl]
      simp
    · rw [three_cons_two_mem_motzkinLanguage_iff]
      simp
  · simp at hlen

/-- Explicit `Finset` of all two-coloured Motzkin words of length at most `2`. -/
def motzkinWordsLeTwo : Finset (List (Fin 4)) :=
  {[], [1], [2], [1, 1], [1, 2], [2, 1], [2, 2], [3, 0]}

/-- Definitional equality for `motzkinWordsLeTwo`. -/
theorem motzkinWordsLeTwo_def :
    motzkinWordsLeTwo = {[], [1], [2], [1, 1], [1, 2], [2, 1], [2, 2], [3, 0]} :=
  rfl

/-- `motzkinWordsLeTwo` consists precisely of the two-coloured Motzkin words of length at most
`2`. -/
theorem mem_motzkinWordsLeTwo_iff {w : List (Fin 4)} :
    w ∈ motzkinWordsLeTwo ↔ w ∈ motzkinLanguage ∧ w.length ≤ 2 := by
  constructor
  · intro hw
    rw [motzkinWordsLeTwo_def] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(motzkin_length_zero_iff rfl).mpr rfl, by decide⟩
    · exact ⟨(motzkin_length_one_iff rfl).mpr (Or.inl rfl), by decide⟩
    · exact ⟨(motzkin_length_one_iff rfl).mpr (Or.inr rfl), by decide⟩
    · exact ⟨(motzkin_length_two_iff rfl).mpr (Or.inl rfl), by decide⟩
    · exact ⟨(motzkin_length_two_iff rfl).mpr (Or.inr (Or.inl rfl)), by decide⟩
    · exact ⟨(motzkin_length_two_iff rfl).mpr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
    · exact ⟨(motzkin_length_two_iff rfl).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by decide⟩
    · exact ⟨(motzkin_length_two_iff rfl).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by decide⟩
  · rintro ⟨hw, hle⟩
    rw [motzkinWordsLeTwo_def]
    have hcases : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [motzkin_length_zero_iff h0] at hw
      subst hw
      simp
    · rw [motzkin_length_one_iff h1] at hw
      rcases hw with rfl | rfl <;> simp
    · rw [motzkin_length_two_iff h2] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp

/-- There are exactly `1 + 2 + 5 = 8` two-coloured Motzkin words of length at most `2`. -/
theorem card_motzkinWordsLeTwo : motzkinWordsLeTwo.card = 8 := by
  decide

/-- Explicit `Finset` of all two-coloured Motzkin words of length `3`. -/
def motzkinWordsLenThree : Finset (List (Fin 4)) :=
  {[1, 1, 1], [1, 1, 2], [1, 2, 1], [1, 2, 2], [1, 3, 0],
   [2, 1, 1], [2, 1, 2], [2, 2, 1], [2, 2, 2], [2, 3, 0],
   [3, 0, 1], [3, 0, 2], [3, 1, 0], [3, 2, 0]}

/-- Definitional equality for `motzkinWordsLenThree`. -/
theorem motzkinWordsLenThree_def :
    motzkinWordsLenThree =
      {[1, 1, 1], [1, 1, 2], [1, 2, 1], [1, 2, 2], [1, 3, 0],
       [2, 1, 1], [2, 1, 2], [2, 2, 1], [2, 2, 2], [2, 3, 0],
       [3, 0, 1], [3, 0, 2], [3, 1, 0], [3, 2, 0]} :=
  rfl

/-- `motzkinWordsLenThree` consists precisely of the two-coloured Motzkin words of length `3`. -/
theorem mem_motzkinWordsLenThree_iff {w : List (Fin 4)} :
    w ∈ motzkinWordsLenThree ↔ w ∈ motzkinLanguage ∧ w.length = 3 := by
  constructor
  · intro hw
    rw [motzkinWordsLenThree_def] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
      exact ⟨(motzkin_length_three_iff rfl).mpr (by simp), rfl⟩
  · rintro ⟨hw, hlen⟩
    have hmem := (motzkin_length_three_iff hlen).mp hw
    rw [motzkinWordsLenThree_def]
    simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hmem

/-- There are exactly `5 + 5 + 4 = 14` two-coloured Motzkin words of length `3`. -/
theorem card_motzkinWordsLenThree : motzkinWordsLenThree.card = 14 := by
  decide

/-! ### 2. Exact Characterizations of `LSet`, `HSet`, Small `Pset`, and `NpDPos ∩ Iio 100` -/

/-- Generation `1` of `Pset` consists solely of `3`. -/
theorem inGeneration_one_iff {p : ℕ} : inGeneration 1 p ↔ p = 3 := by
  rw [inGeneration_iff]
  simp only [le_refl, true_and, show 1 - 1 = 0 by rfl]
  constructor
  · rintro ⟨w, hw, hlen, rfl⟩
    rw [(motzkin_length_zero_iff hlen).mp hw]
    decide
  · rintro rfl
    exact ⟨[], nil_mem_motzkinLanguage, rfl, by decide⟩

/-- Generation `2` of `Pset` consists precisely of `13` and `14`. -/
theorem inGeneration_two_iff {p : ℕ} : inGeneration 2 p ↔ p = 13 ∨ p = 14 := by
  rw [inGeneration_iff]
  simp only [show 1 ≤ 2 by decide, true_and, show 2 - 1 = 1 by rfl]
  constructor
  · rintro ⟨w, hw, hlen, rfl⟩
    rcases (motzkin_length_one_iff hlen).mp hw with rfl | rfl <;> decide
  · rintro (rfl | rfl)
    · exact ⟨[1], (motzkin_length_one_iff rfl).mpr (Or.inl rfl), rfl, by decide⟩
    · exact ⟨[2], (motzkin_length_one_iff rfl).mpr (Or.inr rfl), rfl, by decide⟩

/-- Generation `3` of `Pset` consists precisely of `53`, `54`, `57`, `58`, and `60`. -/
theorem inGeneration_three_iff {p : ℕ} :
    inGeneration 3 p ↔ p = 53 ∨ p = 54 ∨ p = 57 ∨ p = 58 ∨ p = 60 := by
  rw [inGeneration_iff]
  simp only [show 1 ≤ 3 by decide, true_and, show 3 - 1 = 2 by rfl]
  constructor
  · rintro ⟨w, hw, hlen, rfl⟩
    rcases (motzkin_length_two_iff hlen).mp hw with rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨[1, 1], (motzkin_length_two_iff rfl).mpr (Or.inl rfl), rfl, by decide⟩
    · exact ⟨[1, 2], (motzkin_length_two_iff rfl).mpr (Or.inr (Or.inl rfl)), rfl, by decide⟩
    · exact ⟨[2, 1], (motzkin_length_two_iff rfl).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl,
        by decide⟩
    · exact ⟨[2, 2], (motzkin_length_two_iff rfl).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        rfl, by decide⟩
    · exact ⟨[3, 0], (motzkin_length_two_iff rfl).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        rfl, by decide⟩

/-- `LSet` is exactly the union of generations `1`, `2`, and `3` of `Pset`. -/
theorem LSet_eq_generations_le_three :
    LSet = {p : ℕ | inGeneration 1 p ∨ inGeneration 2 p ∨ inGeneration 3 p} := by
  ext p
  simp only [mem_LSet, Set.mem_ofPred_eq, inGeneration_one_iff, inGeneration_two_iff,
    inGeneration_three_iff]
  tauto

/-- Every element of `LSet` belongs to `Pset`. -/
theorem LSet_subset_Pset : LSet ⊆ Pset := by
  intro p hp
  rw [LSet_eq_generations_le_three] at hp
  rcases hp with h | h | h <;> exact h.1

/-- Generation `4` of `Pset` coincides precisely with `HSet`. -/
theorem inGeneration_four_iff {p : ℕ} : inGeneration 4 p ↔ p ∈ HSet := by
  rw [inGeneration_iff]
  simp only [show 1 ≤ 4 by decide, true_and, show 4 - 1 = 3 by rfl]
  constructor
  · rintro ⟨w, hw, hlen, rfl⟩
    have hmem := (motzkin_length_three_iff hlen).mp hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
      exact mem_HSet.mpr (by decide)
  · intro hp
    rw [mem_HSet] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact ⟨[1, 1, 1], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[1, 1, 2], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[1, 2, 1], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[1, 2, 2], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[1, 3, 0], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[2, 1, 1], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[2, 1, 2], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[2, 2, 1], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[2, 2, 2], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[2, 3, 0], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[3, 0, 1], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[3, 0, 2], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[3, 1, 0], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩
    · exact ⟨[3, 2, 0], (motzkin_length_three_iff rfl).mpr (by simp), rfl, by decide⟩

/-- `HSet` is exactly the whole of generation `4` of `Pset`. -/
theorem HSet_eq_generation_four : HSet = {p : ℕ | inGeneration 4 p} := by
  ext p
  exact inGeneration_four_iff.symm

/-- Every element of `HSet` belongs to `Pset`. -/
theorem HSet_subset_Pset : HSet ⊆ Pset := by
  intro p hp
  rw [HSet_eq_generation_four] at hp
  exact hp.1

/-- The minimum element of generation `4` is `genLower 4 = 213`. -/
theorem genLower_four : genLower 4 = 213 := by
  decide

private lemma genLower_mono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    genLower d₁ ≤ genLower d₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (genLower_strictMono hd₁ hlt).le

/-- Every element of `Pset` at most `212` belongs to `LSet`, so `Pset ∩ Set.Icc 0 212 = LSet`. -/
theorem Pset_inter_Icc_212_eq_LSet : Pset ∩ Set.Icc 0 212 = LSet := by
  ext p
  constructor
  · rintro ⟨hp, _, hp212⟩
    set d : ℕ := (quadDigits p).length
    have hgen : inGeneration d p := ⟨hp, rfl⟩
    have hd1 : 1 ≤ d := (inGeneration_iff.mp hgen).1
    have hd3 : d ≤ 3 := by
      by_contra hlt
      have hd4 : 4 ≤ d := by omega
      have hlo : genLower d ≤ p := (generation_bounds hd1 hgen).1
      have h213 : 213 ≤ genLower d := by
        rw [← genLower_four]
        exact genLower_mono (by decide : 1 ≤ 4) hd4
      omega
    rw [LSet_eq_generations_le_three]
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · exact Or.inl (h1 ▸ hgen)
    · exact Or.inr (Or.inl (h2 ▸ hgen))
    · exact Or.inr (Or.inr (h3 ▸ hgen))
  · intro hp
    refine ⟨LSet_subset_Pset hp, Nat.zero_le p, ?_⟩
    rw [mem_LSet] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Restricting `Pset` to `[0, 211]` yields exactly `LSet`. -/
theorem Pset_inter_Icc_211_eq_LSet : Pset ∩ Set.Icc 0 211 = LSet := by
  ext p
  constructor
  · rintro ⟨hp, h0, hp211⟩
    rw [← Pset_inter_Icc_212_eq_LSet]
    exact ⟨hp, h0, by omega⟩
  · intro hp
    refine ⟨LSet_subset_Pset hp, Nat.zero_le p, ?_⟩
    rw [mem_LSet] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The positive primitive Dyck numbers strictly below `100` are precisely `{2, 12, 52, 56}`. -/
theorem NpDPos_inter_Iio_100_eq : NpDPos ∩ Set.Iio 100 = NpDSmallSet := by
  ext n
  simp only [Set.mem_inter_iff, Set.mem_Iio, mem_NpDSmallSet]
  constructor
  · rintro ⟨hnPos, hn100⟩
    by_cases hn2 : n = 2
    · exact Or.inl hn2
    · obtain ⟨p, rfl⟩ := dvd_four_of_mem_NpDPos_of_ne_two hnPos hn2
      have hge12 : 12 ≤ 4 * p := twelve_le_of_mem_NpDPos_of_ne_two hnPos hn2
      have hpP : p ∈ Pset := mem_Pset_iff.mpr ⟨NpDPos_subset_NpD hnPos, hge12⟩
      have hpL : p ∈ LSet := by
        rw [← Pset_inter_Icc_212_eq_LSet]
        exact ⟨hpP, Nat.zero_le p, by omega⟩
      rw [mem_LSet] at hpL
      rcases hpL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨two_mem_NpDPos, by decide⟩
    · have h3 : 3 ∈ Pset := LSet_subset_Pset (mem_LSet.mpr (Or.inl rfl))
      exact ⟨mem_NpDPos_of_mem_NpD_of_pos (mem_Pset_iff.mp h3).1 (by decide), by decide⟩
    · have h13 : 13 ∈ Pset := LSet_subset_Pset (mem_LSet.mpr (Or.inr (Or.inl rfl)))
      exact ⟨mem_NpDPos_of_mem_NpD_of_pos (mem_Pset_iff.mp h13).1 (by decide), by decide⟩
    · have h14 : 14 ∈ Pset := LSet_subset_Pset (mem_LSet.mpr (Or.inr (Or.inr (Or.inl rfl))))
      exact ⟨mem_NpDPos_of_mem_NpD_of_pos (mem_Pset_iff.mp h14).1 (by decide), by decide⟩

/-! ### 3. Finite Certificate Bridge and Seed Interval for `5 • Pset` -/

/-- None of `209`, `210`, or `211` belongs to `boundedSumset 5 LSet`. -/
theorem notMem_boundedSumset_five_LSet_209_210_211 :
    209 ∉ boundedSumset 5 LSet ∧
    210 ∉ boundedSumset 5 LSet ∧
    211 ∉ boundedSumset 5 LSet :=
  notMem_five_L_209_210_211

private lemma add_nsmul_subset_five_Pset {a b : ℕ} (hab : a + b = 5)
    {X Y : Set ℕ} (hX : X ⊆ Pset) (hY : Y ⊆ Pset) :
    a • X + b • Y ⊆ 5 • Pset := by
  rw [← hab, add_nsmul]
  exact Set.add_subset_add (Set.nsmul_subset_nsmul_left hX) (Set.nsmul_subset_nsmul_left hY)

/-- Combining the five overlapping finite interval certificates yields
`[215, 1046] ⊆ 5 • Pset`. -/
theorem Icc_215_1046_subset_five_Pset : Set.Icc 215 1046 ⊆ 5 • Pset := by
  intro n hn
  rw [Set.mem_Icc] at hn
  by_cases h1 : n ≤ 254
  · exact Set.nsmul_subset_nsmul_left LSet_subset_Pset (Icc_215_254_subset_five_L ⟨hn.1, h1⟩)
  · by_cases h2 : n ≤ 486
    · have hsub : HSet + 4 • LSet ⊆ 5 • Pset := by
        simpa only [one_nsmul] using
          add_nsmul_subset_five_Pset (a := 1) (b := 4) rfl HSet_subset_Pset LSet_subset_Pset
      exact hsub (Icc_245_486_subset_H_add_four_L ⟨by omega, h2⟩)
    · by_cases h3 : n ≤ 674
      · have hsub : 2 • HSet + 3 • LSet ⊆ 5 • Pset :=
          add_nsmul_subset_five_Pset (a := 2) (b := 3) rfl HSet_subset_Pset LSet_subset_Pset
        exact hsub (Icc_439_674_subset_two_H_add_three_L ⟨by omega, h3⟩)
      · by_cases h4 : n ≤ 862
        · have hsub : 3 • HSet + 2 • LSet ⊆ 5 • Pset :=
            add_nsmul_subset_five_Pset (a := 3) (b := 2) rfl HSet_subset_Pset LSet_subset_Pset
          exact hsub (Icc_645_862_subset_three_H_add_two_L ⟨by omega, h4⟩)
        · have hsub : 4 • HSet + LSet ⊆ 5 • Pset := by
            simpa only [one_nsmul] using
              add_nsmul_subset_five_Pset (a := 4) (b := 1) rfl HSet_subset_Pset LSet_subset_Pset
          exact hsub (Icc_855_1046_subset_four_H_add_L ⟨by omega, hn.2⟩)

/-- In particular, the digit-lifting seed interval `[215, 864]` lies in `5 • Pset`. -/
theorem Icc_215_864_subset_five_Pset : Set.Icc 215 864 ⊆ 5 • Pset :=
  (Set.Icc_subset_Icc_right (by decide : 864 ≤ 1046)).trans Icc_215_1046_subset_five_Pset

/-! ### 4. Five-Summand Covering by `Pset` and Lower-Endpoint Sharpness -/

/-- Every integer `n ≥ 215` is a sum of exactly five elements of `Pset`. -/
theorem Ici_215_subset_five_Pset : Set.Ici 215 ⊆ 5 • Pset :=
  Set.Ici_subset_nsmul_four_of_Icc_subset (k := 5) (M := 215)
    (by decide) (by decide) Pset_digit_closure Icc_215_864_subset_five_Pset

private lemma add_four_mem_four_nsmul {X : Set ℕ} {a b c d : ℕ}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) :
    a + b + c + d ∈ 4 • X := by
  have h1 : a + b ∈ 2 • X := by
    rw [two_nsmul]
    exact Set.add_mem_add ha hb
  have h2 : c + d ∈ 2 • X := by
    rw [two_nsmul]
    exact Set.add_mem_add hc hd
  rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, show a + b + c + d = (a + b) + (c + d) by omega]
  exact Set.add_mem_add h1 h2

/-- Explicit four-summand representations of `212`, `213`, and `214` in `4 • Pset` using
`53, 54 ∈ Pset`. -/
theorem mem_four_Pset_212_213_214 :
    212 ∈ 4 • Pset ∧ 213 ∈ 4 • Pset ∧ 214 ∈ 4 • Pset := by
  have h53 : 53 ∈ Pset := LSet_subset_Pset (mem_LSet.mpr (by decide))
  have h54 : 54 ∈ Pset := LSet_subset_Pset (mem_LSet.mpr (by decide))
  refine ⟨?_, ?_, ?_⟩
  · simpa [show 53 + 53 + 53 + 53 = 212 by decide] using
      add_four_mem_four_nsmul h53 h53 h53 h53
  · simpa [show 53 + 53 + 53 + 54 = 213 by decide] using
      add_four_mem_four_nsmul h53 h53 h53 h54
  · simpa [show 53 + 53 + 54 + 54 = 214 by decide] using
      add_four_mem_four_nsmul h53 h53 h54 h54

/-- Every integer `n ≥ 212` is a sum of at most five elements of `Pset`. -/
theorem Ici_212_subset_boundedSumset_five_Pset : Set.Ici 212 ⊆ boundedSumset 5 Pset := by
  intro n hn
  rw [Set.mem_Ici] at hn
  by_cases h215 : 215 ≤ n
  · exact nsmul_subset_boundedSumset le_rfl Pset (Ici_215_subset_five_Pset h215)
  · have hcases : n = 212 ∨ n = 213 ∨ n = 214 := by omega
    obtain ⟨h212, h213, h214⟩ := mem_four_Pset_212_213_214
    rcases hcases with rfl | rfl | rfl
    · exact nsmul_subset_boundedSumset (by decide : 4 ≤ 5) Pset h212
    · exact nsmul_subset_boundedSumset (by decide : 4 ≤ 5) Pset h213
    · exact nsmul_subset_boundedSumset (by decide : 4 ≤ 5) Pset h214

/-- For any `n ≤ 212`, membership in `boundedSumset k Pset` agrees with membership in
`boundedSumset k LSet`, since every element of `Pset` at most `212` lies in `LSet`. -/
theorem mem_boundedSumset_Pset_iff_LSet_of_le_212 {k n : ℕ} (hn : n ≤ 212) :
    n ∈ boundedSumset k Pset ↔ n ∈ boundedSumset k LSet := by
  constructor
  · intro hmem
    obtain ⟨j, hjk, x, hx, hsum⟩ := mem_boundedSumset_iff_exists_fin_sum.mp hmem
    refine mem_boundedSumset_iff_exists_fin_sum.mpr ⟨j, hjk, x, fun i ↦ ?_, hsum⟩
    have hle : x i ≤ n := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [← Pset_inter_Icc_212_eq_LSet]
    exact ⟨hx i, Nat.zero_le _, hle.trans hn⟩
  · exact fun hmem ↦ boundedSumset_subset_of_subset k LSet_subset_Pset hmem

/-- For any `n ≤ 211`, membership in `boundedSumset k Pset` agrees with membership in
`boundedSumset k LSet`. -/
theorem mem_boundedSumset_Pset_iff_LSet_of_le_211 {k n : ℕ} (hn : n ≤ 211) :
    n ∈ boundedSumset k Pset ↔ n ∈ boundedSumset k LSet :=
  mem_boundedSumset_Pset_iff_LSet_of_le_212 (hn.trans (by decide : 211 ≤ 212))

/-- Lower-endpoint sharpness for the five-summand covering: none of `209`, `210`, or `211`
belongs to `boundedSumset 5 Pset`. -/
theorem notMem_boundedSumset_five_Pset_209_210_211 :
    209 ∉ boundedSumset 5 Pset ∧
    210 ∉ boundedSumset 5 Pset ∧
    211 ∉ boundedSumset 5 Pset := by
  obtain ⟨h209, h210, h211⟩ := notMem_boundedSumset_five_LSet_209_210_211
  exact ⟨by rwa [mem_boundedSumset_Pset_iff_LSet_of_le_211 (by decide)],
    by rwa [mem_boundedSumset_Pset_iff_LSet_of_le_211 (by decide)],
    by rwa [mem_boundedSumset_Pset_iff_LSet_of_le_211 (by decide)]⟩

end Papers.arxiv_2607_23521
