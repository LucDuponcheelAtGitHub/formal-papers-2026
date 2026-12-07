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

public import Papers.arxiv_2609_30817.FlowerAutomaton
public import Papers.arxiv_2609_30817.CodeDeficiency

/-!
# Cycle Compression on the Literal Flower Automaton (`arXiv:2609.30817v2`)

Exact cycle compression on the literal flower automaton transported through the suffix quotient
(`projection`, `quotientMatrix`). Proves entrywise equality `compressed_eq_suffix` between literal
flower compressed matrices and suffix-automaton compressed matrices, transfers `compressed_mass_le`,
`compressed_rotations_sum`, and `short_deficient_word`, and establishes the scalar-weight bridge
(`compressed_mass_eq_scalar`, `coefficient_eq_sum_masses`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.FlowerAutomaton.cycleState`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cycleState_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.projection_cycleState`
* `Papers.arxiv_2609_30817.FlowerAutomaton.cycleLeft`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cycleLeft_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cycleLeft_apply`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cycleLeft_quotient`
* `Papers.arxiv_2609_30817.FlowerAutomaton.cycleRight`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cycleRight_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cycleRight_apply`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cycleRight_quotient`
* `Papers.arxiv_2609_30817.FlowerAutomaton.compressed`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.compressed_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.compressed_eq_suffix`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cycleRight_mul_cycleLeft`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.compressed_mass_le`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.compressed_rotations_sum`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.short_deficient_word`
* `Papers.arxiv_2609_30817.FlowerAutomaton.letterTransition`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.letterTransition_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.letterTransition_apply`
* `Papers.arxiv_2609_30817.FlowerAutomaton.compressedRow`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.compressedRow_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.compressedRow_apply`
* `Papers.arxiv_2609_30817.FlowerAutomaton.compressedColumn`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.compressedColumn_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.compressedColumn_apply`
* `Papers.arxiv_2609_30817.FlowerAutomaton.wordMatrix_letterTransition`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.compressed_mass_eq_scalar`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.coefficient_eq_sum_masses`

## Source correspondence

* `code-bounds-proof.tex` (,
  , `\eqref{eq:HL}`, `\eqref{eq:compressed}`, ,
  `\eqref{eq:weighted-counts}`, and ).
* `anc/proof/Proof/FlowerCompression.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace FlowerAutomaton

open scoped BigOperators
open Target

section CycleEmbedding

/-- Embeds `Fin (r + 1)` onto the pure-letter cycle petal states of the literal flower automaton
when `List.replicate (r + 1) a ∈ C`, placing the root at index `0`. -/
def cycleState {α : Type*} (C : Finset (List α)) (a : α) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (i : Fin (r + 1)) : State C :=
  if hi : i.val = 0 then none else
    some ⟨⟨List.replicate (r + 1) a, hpow⟩,
      ⟨r - i.val, by simp only [List.length_replicate]; have := i.isLt; omega⟩⟩

/-- Definitional unfolding of `cycleState`. -/
theorem cycleState_def {α : Type*} (C : Finset (List α)) (a : α) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (i : Fin (r + 1)) :
    cycleState C a r hpow i =
      if hi : i.val = 0 then none else
        some ⟨⟨List.replicate (r + 1) a, hpow⟩,
          ⟨r - i.val, by simp only [List.length_replicate]; have := i.isLt; omega⟩⟩ := rfl

end CycleEmbedding

section QuotientCompression

variable {α : Type*} [DecidableEq α]

/-- Quotient projection sends each literal cycle state `cycleState C a r hpow i` to the
corresponding suffix-automaton cycle state `CodeAutomaton.cycleState C a r hpow i`. -/
@[simp] theorem projection_cycleState (C : Finset (List α)) (a : α) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (i : Fin (r + 1)) :
    projection C (cycleState C a r hpow i) = CodeAutomaton.cycleState C a r hpow i := by
  apply Subtype.ext
  rw [projection_val, CodeAutomaton.cycleState_val, cycleState_def]
  split_ifs with hi
  · simp [hi]
  · simp only [remainder_some, List.drop_replicate]
    congr 1
    have := i.isLt
    omega

/-- Left compression matrix `L₀` on the literal flower automaton, lifted from the suffix quotient.
-/
def cycleLeft (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : Matrix (State C) (Fin (r + 1)) ℕ :=
  fun s i => CodeAutomaton.cycleLeft C a k r hpow (projection C s) i

/-- Definitional unfolding of `cycleLeft`. -/
theorem cycleLeft_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cycleLeft C a k r hpow =
      fun s i => CodeAutomaton.cycleLeft C a k r hpow (projection C s) i := rfl

/-- Entrywise evaluation of `cycleLeft`. -/
theorem cycleLeft_apply (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (s : State C) (i : Fin (r + 1)) :
    cycleLeft C a k r hpow s i =
      CodeAutomaton.cycleLeft C a k r hpow (projection C s) i := rfl

/-- Right compression matrix `H` on the literal flower automaton, defined directly by path counts
along the long pure power `a ^ (2 * k * (r + 1))` from `cycleState`. -/
def cycleRight (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : Matrix (Fin (r + 1)) (State C) ℕ :=
  fun i s => transition C (List.replicate (CodeAutomaton.longPowerLength k r) a)
    (cycleState C a r hpow i) s

/-- Definitional unfolding of `cycleRight`. -/
theorem cycleRight_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cycleRight C a k r hpow =
      fun i s => transition C (List.replicate (CodeAutomaton.longPowerLength k r) a)
        (cycleState C a r hpow i) s := rfl

/-- Entrywise evaluation of `cycleRight`. -/
theorem cycleRight_apply (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (i : Fin (r + 1)) (s : State C) :
    cycleRight C a k r hpow i s =
      transition C (List.replicate (CodeAutomaton.longPowerLength k r) a)
        (cycleState C a r hpow i) s := rfl

/-- `cycleLeft` factors through the quotient intertwining matrix `quotientMatrix C`. -/
theorem cycleLeft_quotient (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cycleLeft C a k r hpow = quotientMatrix C * CodeAutomaton.cycleLeft C a k r hpow := by
  ext s i
  rw [cycleLeft_apply, Matrix.mul_apply]
  simp only [quotientMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Right-multiplying `cycleRight` by `quotientMatrix C` recovers `CodeAutomaton.cycleRight`. -/
theorem cycleRight_quotient (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cycleRight C a k r hpow * quotientMatrix C = CodeAutomaton.cycleRight C a k r hpow := by
  ext i t
  rw [Matrix.mul_apply]
  simp_rw [cycleRight_apply, transition_apply, quotientMatrix_apply]
  change (∑ q, ways C _ (cycleState C a r hpow i) q *
    if projection C q = t then 1 else 0) = _
  rw [aggregate_paths]
  have hp := projection_val C (cycleState C a r hpow i)
  rw [projection_cycleState, CodeAutomaton.cycleState_val] at hp
  rw [CodeAutomaton.cycleRight_apply, CodeAutomaton.transition_apply,
    CodeAutomaton.cycleState_val, hp]

/-- Cycle-compressed transition matrix `H * B_w * L₀` on the literal flower automaton. -/
def compressed (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
  cycleRight C a k r hpow * transition C w * cycleLeft C a k r hpow

/-- Definitional unfolding of `compressed`. -/
theorem compressed_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) :
    compressed C a k r hpow w =
      cycleRight C a k r hpow * transition C w * cycleLeft C a k r hpow := rfl

/-- Exact entrywise refinement: literal flower compressed matrices coincide with suffix-automaton
compressed matrices for every word `w`. -/
theorem compressed_eq_suffix (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) :
    compressed C a k r hpow w = CodeAutomaton.compressed C a k r hpow w := by
  rw [compressed_def, CodeAutomaton.compressed_def, cycleLeft_quotient]
  calc
    cycleRight C a k r hpow * transition C w *
        (quotientMatrix C * CodeAutomaton.cycleLeft C a k r hpow) =
      cycleRight C a k r hpow * (transition C w * quotientMatrix C) *
        CodeAutomaton.cycleLeft C a k r hpow := by simp only [Matrix.mul_assoc]
    _ = cycleRight C a k r hpow * (quotientMatrix C * CodeAutomaton.transition C w) *
        CodeAutomaton.cycleLeft C a k r hpow := by rw [transition_quotient]
    _ = CodeAutomaton.cycleRight C a k r hpow * CodeAutomaton.transition C w *
        CodeAutomaton.cycleLeft C a k r hpow := by
      rw [← Matrix.mul_assoc, cycleRight_quotient]

/-- `cycleRight` is a left inverse to `cycleLeft` on the literal flower automaton. -/
theorem cycleRight_mul_cycleLeft (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ C) :
    cycleRight C a k r hpow * cycleLeft C a k r hpow = 1 := by
  rw [cycleLeft_quotient, ← Matrix.mul_assoc, cycleRight_quotient]
  exact CodeAutomaton.cycleRight_mul_cycleLeft C hcode a k r hpow

/-- Every compressed literal flower matrix of a code has mass at most `r + 1`. -/
theorem compressed_mass_le (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) (w : List α) :
    mass (compressed C a k r hpow w) ≤ r + 1 := by
  rw [compressed_eq_suffix]
  exact CodeAutomaton.compressed_mass_le C hcode a k r hk hpow hbound w

/-- Summing compressed literal flower matrices over `r + 1` consecutive shifts yields `allOnes`.
-/
theorem compressed_rotations_sum (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ C) (p : ℕ) :
    (∑ i : Fin (r + 1), compressed C a k r hpow (List.replicate (p + i.val) a)) = allOnes := by
  simp only [compressed_eq_suffix]
  exact CodeAutomaton.compressed_rotations_sum C hcode a k r hpow p

/-- Every incomplete finite uniquely decipherable code admitting `a ^ (r + 1) ∈ C` has a short
word (`|v| ≤ 2 * k - 1`) of deficient literal-flower compressed mass. -/
theorem short_deficient_word [Finite α] (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hincomplete : ∃ z, ¬ Completable C z) :
    ∃ v, v.length ≤ 2 * k - 1 ∧ mass (compressed C a k r hpow v) < r + 1 := by
  simp only [compressed_eq_suffix]
  exact CodeAutomaton.short_deficient_code_word C hcode a k r hk hpow hpos hbound hincomplete

/-- Single-letter transition matrix of the literal flower automaton for `C`. -/
def letterTransition (C : Finset (List α)) (a : α) : Matrix (State C) (State C) ℕ :=
  transition C [a]

/-- Definitional unfolding of `letterTransition`. -/
theorem letterTransition_def (C : Finset (List α)) (a : α) :
    letterTransition C a = transition C [a] := rfl

/-- Entrywise evaluation of `letterTransition`. -/
theorem letterTransition_apply (C : Finset (List α)) (a : α) (s t : State C) :
    letterTransition C a s t = transition C [a] s t := rfl

/-- Initial row weight vector `1ᵀ * H` on literal flower states. -/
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

/-- Terminal column weight vector `L₀ * 1` on literal flower states. -/
def compressedColumn (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : State C → ℕ :=
  fun s => ∑ i, cycleLeft C a k r hpow s i

/-- Definitional unfolding of `compressedColumn`. -/
theorem compressedColumn_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    compressedColumn C a k r hpow = fun s => ∑ i, cycleLeft C a k r hpow s i := rfl

/-- Entrywise evaluation of `compressedColumn`. -/
theorem compressedColumn_apply (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (s : State C) :
    compressedColumn C a k r hpow s = ∑ i, cycleLeft C a k r hpow s i := rfl

/-- The `PrefixExtraction.wordMatrix` induced by `letterTransition C` agrees with `transition C`.
-/
theorem wordMatrix_letterTransition (C : Finset (List α)) (w : List α) :
    PrefixExtraction.wordMatrix (letterTransition C) w = transition C w := by
  induction w with
  | nil => simp [PrefixExtraction.wordMatrix_nil, transition_nil]
  | cons a w ih =>
    rw [PrefixExtraction.wordMatrix_cons, ih, letterTransition_def]
    exact (transition_append C [a] w).symm

/-- The literal flower compressed mass of `w` equals the scalar pairing of running
`compressedRow` along `w` against `compressedColumn`. -/
theorem compressed_mass_eq_scalar (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) :
    mass (compressed C a k r hpow w) =
      PrefixExtraction.scalar
        (PrefixExtraction.run (letterTransition C) (compressedRow C a k r hpow) w)
        (compressedColumn C a k r hpow) := by
  rw [PrefixExtraction.run_eq_vecMul_wordMatrix, wordMatrix_letterTransition,
    PrefixExtraction.scalar_def]
  change mass (compressed C a k r hpow w) =
    Matrix.vecMul (compressedRow C a k r hpow) (transition C w) ⬝ᵥ
      compressedColumn C a k r hpow
  rw [← Matrix.dotProduct_mulVec, compressedRow_def, compressedColumn_def,
    compressed_def, mass_sandwich]
  simp only [dotProduct, Matrix.mulVec]

/-- The length-`n` future scalar pairing equals the sum of literal-flower compressed masses over
all words of length `n`. -/
theorem coefficient_eq_sum_masses [Fintype α]
    (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (n : ℕ) :
    PrefixExtraction.scalar (compressedRow C a k r hpow)
      (PrefixExtraction.future (letterTransition C) (compressedColumn C a k r hpow) n) =
      ∑ w : Fin n → α, mass (compressed C a k r hpow (List.ofFn w)) := by
  rw [PrefixExtraction.scalar_future_eq_sum_words]
  apply Finset.sum_congr rfl
  intro w _
  exact (compressed_mass_eq_scalar C a k r hpow (List.ofFn w)).symm

end QuotientCompression

end FlowerAutomaton

end Papers.arxiv_2609_30817
