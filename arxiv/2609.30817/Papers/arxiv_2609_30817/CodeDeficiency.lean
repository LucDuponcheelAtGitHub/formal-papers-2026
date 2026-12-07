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

public import Papers.arxiv_2609_30817.CycleCompression
public import Papers.arxiv_2609_30817.ExtractionDescent
import Papers.arxiv_2609_30817.KraftDeficiency

/-!
# Short Deficient Words in Compressed Suffix Automata (`arXiv:2609.30817v2`)

Relates the mass of cycle-compressed matrices to suffix-automaton scalar weights (`mass_sandwich`,
`compressed_mass_eq_scalar`), establishes upper and full-word formulas for finite future
coefficients (`compressed_coefficient_eq_of_full_words`, `compressed_coefficient_le`), and proves
the existence and conditional-expectation construction of a short word (`|v| ≤ 2 * k - 1`) of
deficient compressed mass (`short_deficient_code_word`, `constructive_short_deficient_code_word`,
`complete_of_no_deficient_length`).

## Main declarations

* `Papers.arxiv_2609_30817.mass_sandwich`
* `Papers.arxiv_2609_30817.CodeAutomaton.compressedRow`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressedRow_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressedRow_apply`
* `Papers.arxiv_2609_30817.CodeAutomaton.compressedColumn`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressedColumn_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressedColumn_apply`
* `Papers.arxiv_2609_30817.CodeAutomaton.letterTransition`,
  `Papers.arxiv_2609_30817.CodeAutomaton.letterTransition_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.letterTransition_apply`
* `Papers.arxiv_2609_30817.CodeAutomaton.wordMatrix_letterTransition`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_mass_eq_scalar`
* `Papers.arxiv_2609_30817.CodeAutomaton.compressed_coefficient_eq_of_full_words`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_coefficient_le`,
  `Papers.arxiv_2609_30817.CodeAutomaton.short_deficient_code_word`,
  `Papers.arxiv_2609_30817.CodeAutomaton.constructive_short_deficient_code_word`,
  `Papers.arxiv_2609_30817.CodeAutomaton.complete_of_no_deficient_length`

## Source correspondence

* `code-bounds-proof.tex` (`\eqref{eq:weighted-counts}`,
  , and `\eqref{eq:short-deficiency}` in Subsection
  , together with  and
  in Section ).
* `anc/proof/Proof/CodeDeficiency.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

open scoped BigOperators

/-- Matrix mass of a triple product `H * B * L` expressed as a sum over middle indices pairing
row sums of `H` with `B`-weighted column sums of `L`. -/
theorem mass_sandwich {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℕ) (B : Matrix κ κ ℕ) (L : Matrix κ ι ℕ) :
    mass (H * B * L) = ∑ s, (∑ i, H i s) * (∑ t, B s t * ∑ j, L t j) := by
  simp only [mass_def, Matrix.mul_apply]
  calc
    (∑ i, ∑ j, ∑ t, (∑ s, H i s * B s t) * L t j) =
        ∑ i, ∑ t, (∑ s, H i s * B s t) * (∑ j, L t j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ s, H i s * (∑ t, B s t * ∑ j, L t j) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]

namespace CodeAutomaton

open Target

section ScalarBridge

variable {α : Type*} [DecidableEq α]

/-- Initial row weight vector `x = 1ᵀ * H` on suffix states obtained by summing the right
compression matrix `cycleRight` over cycle coordinates. -/
def compressedRow (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : State C → ℕ :=
  fun s => ∑ i, cycleRight C a k r hpow i s

/-- Definitional unfolding of `compressedRow`. -/
theorem compressedRow_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    compressedRow C a k r hpow = fun s => ∑ i, cycleRight C a k r hpow i s := rfl

/-- Entrywise evaluation of `compressedRow`. -/
theorem compressedRow_apply (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (s : State C) :
    compressedRow C a k r hpow s = ∑ i, cycleRight C a k r hpow i s := rfl

/-- Terminal column weight vector `y = L₀ * 1` on suffix states obtained by summing the left
compression matrix `cycleLeft` over cycle coordinates. -/
def compressedColumn (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : State C → ℕ :=
  fun s => ∑ j, cycleLeft C a k r hpow s j

/-- Definitional unfolding of `compressedColumn`. -/
theorem compressedColumn_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    compressedColumn C a k r hpow = fun s => ∑ j, cycleLeft C a k r hpow s j := rfl

/-- Entrywise evaluation of `compressedColumn`. -/
theorem compressedColumn_apply (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (s : State C) :
    compressedColumn C a k r hpow s = ∑ j, cycleLeft C a k r hpow s j := rfl

/-- Single-letter transition matrix of the suffix automaton for `C`. -/
def letterTransition (C : Finset (List α)) (a : α) : Matrix (State C) (State C) ℕ :=
  transition C [a]

/-- Definitional unfolding of `letterTransition`. -/
theorem letterTransition_def (C : Finset (List α)) (a : α) :
    letterTransition C a = transition C [a] := rfl

/-- Entrywise evaluation of `letterTransition`. -/
theorem letterTransition_apply (C : Finset (List α)) (a : α) (s t : State C) :
    letterTransition C a s t = transition C [a] s t := rfl

/-- The `PrefixExtraction.wordMatrix` induced by `letterTransition C` agrees with `transition C`. -/
theorem wordMatrix_letterTransition (C : Finset (List α)) (w : List α) :
    PrefixExtraction.wordMatrix (letterTransition C) w = transition C w := by
  induction w with
  | nil => simp [PrefixExtraction.wordMatrix_nil, transition_nil]
  | cons a w ih =>
    rw [PrefixExtraction.wordMatrix_cons, ih, letterTransition_def]
    exact (transition_append C [a] w).symm

/-- The compressed mass of `w` equals the scalar pairing of running `compressedRow` along `w`
against `compressedColumn`. -/
theorem compressed_mass_eq_scalar (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) :
    mass (compressed C a k r hpow w) =
      PrefixExtraction.scalar
        (PrefixExtraction.run (letterTransition C)
          (compressedRow C a k r hpow) w)
        (compressedColumn C a k r hpow) := by
  rw [PrefixExtraction.run_eq_vecMul_wordMatrix, wordMatrix_letterTransition,
    PrefixExtraction.scalar_def]
  change mass (compressed C a k r hpow w) =
    Matrix.vecMul (compressedRow C a k r hpow) (transition C w) ⬝ᵥ
      compressedColumn C a k r hpow
  rw [← Matrix.dotProduct_mulVec, compressedRow_def, compressedColumn_def,
    compressed_def, mass_sandwich]
  simp only [dotProduct, Matrix.mulVec]

end ScalarBridge

section ShortDeficiency

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Full compressed mass on every word of length `n` gives the full scalar future coefficient
`(r + 1) * |α| ^ n`. -/
theorem compressed_coefficient_eq_of_full_words (C : Finset (List α)) (a : α)
    (k r n : ℕ) (hpow : List.replicate (r + 1) a ∈ C)
    (hfull : ∀ w : List α, w.length = n → mass (compressed C a k r hpow w) = r + 1) :
    PrefixExtraction.scalar (compressedRow C a k r hpow)
      (PrefixExtraction.future (letterTransition C) (compressedColumn C a k r hpow) n) =
        (r + 1) * Fintype.card α ^ n := by
  rw [PrefixExtraction.scalar_future_eq_sum_words]
  calc
    (∑ w : Fin n → α, PrefixExtraction.scalar
      (PrefixExtraction.run (letterTransition C) (compressedRow C a k r hpow) (List.ofFn w))
      (compressedColumn C a k r hpow)) = ∑ _w : Fin n → α, (r + 1) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← compressed_mass_eq_scalar C a k r hpow]
      exact hfull _ (by simp)
    _ = (r + 1) * Fintype.card α ^ n := by simp [Nat.mul_comm]

/-- Every scalar future coefficient of a uniquely decipherable code is bounded above by
`(r + 1) * |α| ^ n`. -/
theorem compressed_coefficient_le (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r n : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) :
    PrefixExtraction.scalar (compressedRow C a k r hpow)
      (PrefixExtraction.future (letterTransition C) (compressedColumn C a k r hpow) n) ≤
        (r + 1) * Fintype.card α ^ n := by
  rw [PrefixExtraction.scalar_future_eq_sum_words]
  calc
    (∑ w : Fin n → α, PrefixExtraction.scalar
      (PrefixExtraction.run (letterTransition C) (compressedRow C a k r hpow) (List.ofFn w))
      (compressedColumn C a k r hpow)) ≤ ∑ _w : Fin n → α, (r + 1) := by
      apply Finset.sum_le_sum
      intro w _
      rw [← compressed_mass_eq_scalar C a k r hpow]
      exact compressed_mass_le C hcode a k r hk hpow hbound _
    _ = (r + 1) * Fintype.card α ^ n := by simp [Nat.mul_comm]

omit [Fintype α] in
/-- Every incomplete finite uniquely decipherable code admitting `a ^ (r + 1) ∈ C` has a word of
length at most `2 * k - 1` with compressed mass strictly below `r + 1`. -/
theorem short_deficient_code_word [Finite α] (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hincomplete : ∃ z, ¬ Completable C z) :
    ∃ v, v.length ≤ 2 * k - 1 ∧ mass (compressed C a k r hpow v) < r + 1 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  by_contra hn
  have hfullWords : ∀ w : List α, w.length ≤ 2 * k - 1 →
      mass (compressed C a k r hpow w) = r + 1 := by
    intro w hw
    have hupper := compressed_mass_le C hcode a k r hk hpow hbound w
    have hnot : ¬ mass (compressed C a k r hpow w) < r + 1 :=
      fun hlt => hn ⟨w, hw, hlt⟩
    omega
  have hfullCoefficients : ∀ n ≤ 2 * k - 1,
      PrefixExtraction.scalar (compressedRow C a k r hpow)
        (PrefixExtraction.future (letterTransition C) (compressedColumn C a k r hpow) n) =
          (r + 1) * Fintype.card α ^ n := by
    intro n hn
    apply compressed_coefficient_eq_of_full_words C a k r n hpow
    intro w hw
    exact hfullWords w (by omega)
  have hcomplete := KraftDeficiency.complete_of_full_coefficients C hcode k (r + 1) hk
    (by omega) hpos hbound (Fintype.card_pos_iff.mpr ⟨a⟩)
    (compressedRow C a k r hpow) (compressedColumn C a k r hpow) hfullCoefficients
  obtain ⟨z, hz⟩ := hincomplete
  exact hz (hcomplete z)

/-- Algorithmic extraction of a short word with deficient compressed mass: scans lengths below
`2 * k` and uses conditional expectations to select the letters of the returned word. -/
theorem constructive_short_deficient_code_word [LinearOrder α]
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hincomplete : ∃ z, ¬ Completable C z) :
    let B := letterTransition C
    let x := compressedRow C a k r hpow
    let y := compressedColumn C a k r hpow
    ∃ h : ∃ n < 2 * k,
        PrefixExtraction.scalar x (PrefixExtraction.future B y n) <
          (r + 1) * Fintype.card α ^ n,
      let v := PrefixExtraction.extractFromRange B x y (r + 1) (2 * k) h
      v.length ≤ 2 * k - 1 ∧ mass (compressed C a k r hpow v) < r + 1 := by
  let B := letterTransition C
  let x := compressedRow C a k r hpow
  let y := compressedColumn C a k r hpow
  obtain ⟨v₀, hvlen, hv₀⟩ :=
    short_deficient_code_word C hcode a k r hk hpow hpos hbound hincomplete
  have hsbound : ∀ w, PrefixExtraction.scalar
      (PrefixExtraction.run B x w) y ≤ r + 1 := by
    intro w
    rw [← compressed_mass_eq_scalar C a k r hpow]
    exact compressed_mass_le C hcode a k r hk hpow hbound w
  have hsv₀ : PrefixExtraction.scalar
      (PrefixExtraction.run B x v₀) y < r + 1 := by
    rwa [← compressed_mass_eq_scalar C a k r hpow]
  have hagg := PrefixExtraction.aggregate_lt_of_deficient B x y (r + 1) v₀ hsbound hsv₀
  have hvlt : v₀.length < 2 * k := by omega
  have hlength : ∃ n < 2 * k,
      PrefixExtraction.scalar x (PrefixExtraction.future B y n) <
        (r + 1) * Fintype.card α ^ n := ⟨v₀.length, hvlt, hagg⟩
  refine ⟨hlength, ?_⟩
  dsimp only
  have hvl := PrefixExtraction.extractFromRange_length B x y (r + 1) (2 * k) hlength
  have hvc := PrefixExtraction.extractFromRange_correct B x y (r + 1) (2 * k) hlength
  have hvlt' : (PrefixExtraction.extractFromRange
      (letterTransition C) (compressedRow C a k r hpow)
      (compressedColumn C a k r hpow) (r + 1) (2 * k) hlength).length < 2 * k := by
    simpa [B, x, y] using hvl
  refine ⟨by omega, ?_⟩
  rw [compressed_mass_eq_scalar]
  simpa [B, x, y] using hvc

/-- If the finite coefficient scan up to length `2 * k - 1` finds no deficient length, then `C` is
factor-complete. -/
theorem complete_of_no_deficient_length
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hfull : ∀ n < 2 * k,
      (r + 1) * Fintype.card α ^ n ≤
        PrefixExtraction.scalar (compressedRow C a k r hpow)
          (PrefixExtraction.future (letterTransition C)
            (compressedColumn C a k r hpow) n)) :
    ∀ w, Completable C w := by
  apply KraftDeficiency.complete_of_full_coefficients C hcode k (r + 1) hk (by omega)
    hpos hbound (Fintype.card_pos_iff.mpr ⟨a⟩)
    (compressedRow C a k r hpow) (compressedColumn C a k r hpow)
  intro n hn
  exact Nat.le_antisymm (compressed_coefficient_le C hcode a k r n hk hpow hbound)
    (hfull n (by omega))

end ShortDeficiency

end CodeAutomaton

end Papers.arxiv_2609_30817
