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

public import Papers.arxiv_2609_30817.CostCodeData
public import Papers.arxiv_2609_30817.CodeDeficiency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stored-Matrix Cycle Compression and Rotation Construction (`arXiv:2609.30817v2`)

Cost-accounted kernels for cycle-coordinate projection (`rowW`, `columnW`), cycle submatrix
extraction (`submatrixW`), compressed word-matrix evaluation (`compressedW`), and rotation matrix
tabulation (`rotationsW`) over `Work`, together with functional refinement
(`compressedW_mass_eq_scalar` via `mass_sandwich`) and explicit polynomial work bounds.

## Main declarations

* `Papers.arxiv_2609_30817.CostCompression.indexW`,
  `Papers.arxiv_2609_30817.CostCompression.indexW_def`
* `Papers.arxiv_2609_30817.CostCompression.rowW`,
  `Papers.arxiv_2609_30817.CostCompression.rowW_def`,
  `Papers.arxiv_2609_30817.CostCompression.rowW_value`,
  `Papers.arxiv_2609_30817.CostCompression.columnW`,
  `Papers.arxiv_2609_30817.CostCompression.columnW_def`,
  `Papers.arxiv_2609_30817.CostCompression.columnW_value`,
  `Papers.arxiv_2609_30817.CostCompression.marginalBudget`,
  `Papers.arxiv_2609_30817.CostCompression.marginalBudget_def`,
  `Papers.arxiv_2609_30817.CostCompression.rowW_cost_le`,
  `Papers.arxiv_2609_30817.CostCompression.columnW_cost_le`,
  `Papers.arxiv_2609_30817.CostCompression.rowW_entry_le`,
  `Papers.arxiv_2609_30817.CostCompression.columnW_entry_le`
* `Papers.arxiv_2609_30817.CostCompression.submatrixW`,
  `Papers.arxiv_2609_30817.CostCompression.submatrixW_def`,
  `Papers.arxiv_2609_30817.CostCompression.submatrixW_value`,
  `Papers.arxiv_2609_30817.CostCompression.submatrixBudget`,
  `Papers.arxiv_2609_30817.CostCompression.submatrixBudget_def`,
  `Papers.arxiv_2609_30817.CostCompression.submatrixW_cost_le`
* `Papers.arxiv_2609_30817.CostCompression.wordMatrix_append`,
  `Papers.arxiv_2609_30817.CostCompression.compressedW`,
  `Papers.arxiv_2609_30817.CostCompression.compressedW_def`,
  `Papers.arxiv_2609_30817.CostCompression.compressedW_value`,
  `Papers.arxiv_2609_30817.CostCompression.compressedBudget`,
  `Papers.arxiv_2609_30817.CostCompression.compressedBudget_def`,
  `Papers.arxiv_2609_30817.CostCompression.compressedW_cost_le`,
  `Papers.arxiv_2609_30817.CostCompression.compressedW_mass_eq_scalar`
* `Papers.arxiv_2609_30817.CostCompression.replicateW`,
  `Papers.arxiv_2609_30817.CostCompression.replicateW_def`,
  `Papers.arxiv_2609_30817.CostCompression.replicateW_value`,
  `Papers.arxiv_2609_30817.CostCompression.replicateW_cost_le`
* `Papers.arxiv_2609_30817.CostCompression.rotationW`,
  `Papers.arxiv_2609_30817.CostCompression.rotationW_def`,
  `Papers.arxiv_2609_30817.CostCompression.rotationsW`,
  `Papers.arxiv_2609_30817.CostCompression.rotationsW_def`,
  `Papers.arxiv_2609_30817.CostCompression.rotationW_value`,
  `Papers.arxiv_2609_30817.CostCompression.rotationsW_value`,
  `Papers.arxiv_2609_30817.CostCompression.rotationBudget`,
  `Papers.arxiv_2609_30817.CostCompression.rotationBudget_def`,
  `Papers.arxiv_2609_30817.CostCompression.rotationW_cost_le`,
  `Papers.arxiv_2609_30817.CostCompression.rotationsW_cost_le`
* `Papers.arxiv_2609_30817.CostCompression.marginalPolynomial`,
  `Papers.arxiv_2609_30817.CostCompression.marginalPolynomial_def`,
  `Papers.arxiv_2609_30817.CostCompression.submatrixPolynomial`,
  `Papers.arxiv_2609_30817.CostCompression.submatrixPolynomial_def`,
  `Papers.arxiv_2609_30817.CostCompression.compressedPolynomial`,
  `Papers.arxiv_2609_30817.CostCompression.compressedPolynomial_def`,
  `Papers.arxiv_2609_30817.CostCompression.rotationPolynomial`,
  `Papers.arxiv_2609_30817.CostCompression.rotationPolynomial_def`,
  `Papers.arxiv_2609_30817.CostCompression.marginalBudget_polynomial`,
  `Papers.arxiv_2609_30817.CostCompression.submatrixBudget_polynomial`,
  `Papers.arxiv_2609_30817.CostCompression.compressedBudget_polynomial`,
  `Papers.arxiv_2609_30817.CostCompression.rotationBudget_polynomial`

## Source correspondence

* `code-bounds-proof.tex` (`\eqref{eq:compressed}`,
  `\eqref{eq:rotations}`, `\eqref{eq:weighted-counts}`, and compressed matrix construction in
  Section 3, `thm:algorithm`, and ).
* `anc/proof/Proof/CostCompression.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostCompression

open CostModel CostCodeData
open scoped BigOperators

/-- Read a stored cycle-state index, charging its bounded binary size. -/
def indexW {n r : ℕ} (cycle : Vector (Fin n) r) (i : Fin r) : Work (Fin n) :=
  ⟨cycle[i.val], 1 + Nat.size r + Nat.size n⟩

/-- Definitional unfolding of `indexW`. -/
theorem indexW_def {n r : ℕ} (cycle : Vector (Fin n) r) (i : Fin r) :
    indexW cycle i = ⟨cycle[i.val], 1 + Nat.size r + Nat.size n⟩ := rfl

/-- Sum the cycle-indexed rows of stored matrix `P` into an `n`-vector. -/
def rowW {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r) : Work (Vec n) :=
  tabulate n (fun j ↦
    let terms := tabulate r (fun i ↦ bind (indexW cycle i) (fun q ↦ getMatW P q j))
    let result := sumW terms.value.toList
    ⟨result.value, terms.cost + result.cost⟩)

/-- Definitional unfolding of `rowW`. -/
theorem rowW_def {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r) :
    rowW P cycle =
      tabulate n (fun j ↦
        let terms := tabulate r (fun i ↦ bind (indexW cycle i) (fun q ↦ getMatW P q j))
        let result := sumW terms.value.toList
        ⟨result.value, terms.cost + result.cost⟩) := rfl

/-- Sum the cycle-indexed columns of stored matrix `P` into an `n`-vector. -/
def columnW {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r) : Work (Vec n) :=
  tabulate n (fun j ↦
    let terms := tabulate r (fun i ↦ bind (indexW cycle i) (fun q ↦ getMatW P j q))
    let result := sumW terms.value.toList
    ⟨result.value, terms.cost + result.cost⟩)

/-- Definitional unfolding of `columnW`. -/
theorem columnW_def {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r) :
    columnW P cycle =
      tabulate n (fun j ↦
        let terms := tabulate r (fun i ↦ bind (indexW cycle i) (fun q ↦ getMatW P j q))
        let result := sumW terms.value.toList
        ⟨result.value, terms.cost + result.cost⟩) := rfl

/-- Entrywise evaluation of `rowW P cycle`. -/
@[simp] theorem rowW_value {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r) (j : Fin n) :
    vecDenote (rowW P cycle).value j = ∑ i : Fin r, matDenote P cycle[i.val] j := by
  rw [vecDenote_def, rowW_def]
  simp only [tabulate_value, sumW_value]
  rw [tabulate_def]
  simp only [Vector.toList_map, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, bind_value, indexW_def, getMatW_value]

/-- Entrywise evaluation of `columnW P cycle`. -/
@[simp] theorem columnW_value {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r) (j : Fin n) :
    vecDenote (columnW P cycle).value j = ∑ i : Fin r, matDenote P j cycle[i.val] := by
  rw [vecDenote_def, columnW_def]
  simp only [tabulate_value, sumW_value]
  rw [tabulate_def]
  simp only [Vector.toList_map, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, bind_value, indexW_def, getMatW_value]

/-- Register-work budget for computing `rowW` or `columnW`. -/
def marginalBudget (n r : ℕ) : ℕ :=
  n * (r * (5 + Nat.size r + 3 * Nat.size n) + 1 + r * (2 + 2 * Nat.size r) + 1)

/-- Definitional unfolding of `marginalBudget`. -/
theorem marginalBudget_def (n r : ℕ) :
    marginalBudget n r =
      n * (r * (5 + Nat.size r + 3 * Nat.size n) + 1 + r * (2 + 2 * Nat.size r) + 1) := rfl

private theorem marginal_kernel_cost {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r)
    (hP : ∀ i j, matDenote P i j ≤ 1) (j : Fin n) (transpose : Bool) :
    (let terms := tabulate r (fun i ↦ bind (indexW cycle i) (fun q ↦
      if transpose then getMatW P j q else getMatW P q j))
     let result := sumW terms.value.toList
     terms.cost + result.cost) ≤
        r * (5 + Nat.size r + 3 * Nat.size n) + 1 + r * (2 + 2 * Nat.size r) := by
  let f : Fin r → Work ℕ := fun i ↦ bind (indexW cycle i) (fun q ↦
    if transpose then getMatW P j q else getMatW P q j)
  have hf : ∀ i, (f i).value ≤ 1 := by
    intro i
    cases transpose
    · simpa only [f, bind_value, indexW_def, Bool.false_eq_true, ↓reduceIte, getMatW_value]
        using hP cycle[i.val] j
    · simpa only [f, bind_value, indexW_def, ↓reduceIte, getMatW_value]
        using hP j cycle[i.val]
  have hfc : ∀ i, (f i).cost ≤ 4 + Nat.size r + 3 * Nat.size n := by
    intro i
    have h1 := getMatW_cost_le P j cycle[i.val] 1 (hP _ _)
    have h2 := getMatW_cost_le P cycle[i.val] j 1 (hP _ _)
    cases transpose
    · simp only [f, bind_cost, indexW_def, Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.size_one] at h2
      omega
    · simp only [f, bind_cost, indexW_def, ↓reduceIte]
      simp only [Nat.size_one] at h1
      omega
  have ht := tabulate_cost_le r f (4 + Nat.size r + 3 * Nat.size n) hfc
  have hv : ∀ a ∈ (tabulate r f).value.toList, a ≤ 1 := by
    intro a ha
    have hl : (tabulate r f).value.toList = List.ofFn (fun i ↦ (f i).value) := by
      rw [tabulate_def]
      simp only [Vector.toList_map, Vector.toList_ofFn, List.map_ofFn]
      rfl
    rw [hl, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact hf i
  have hs := sumW_cost_le (tabulate r f).value.toList 1 r hv (by simp)
  simp only [Vector.length_toList, mul_one] at hs
  change (tabulate r f).cost + (sumW (tabulate r f).value.toList).cost ≤ _
  nlinarith

/-- Register-work bound for `rowW P cycle` when entries of `P` are binary. -/
theorem rowW_cost_le {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r)
    (hP : ∀ i j, matDenote P i j ≤ 1) :
    (rowW P cycle).cost ≤ marginalBudget n r := by
  rw [rowW_def, marginalBudget_def]
  apply tabulate_cost_le
  intro j
  exact marginal_kernel_cost P cycle hP j false

/-- Register-work bound for `columnW P cycle` when entries of `P` are binary. -/
theorem columnW_cost_le {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r)
    (hP : ∀ i j, matDenote P i j ≤ 1) :
    (columnW P cycle).cost ≤ marginalBudget n r := by
  rw [columnW_def, marginalBudget_def]
  apply tabulate_cost_le
  intro j
  exact marginal_kernel_cost P cycle hP j true

/-- Entrywise upper bound `r` on `(rowW P cycle).value` when `P` is binary. -/
theorem rowW_entry_le {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r)
    (hP : ∀ i j, matDenote P i j ≤ 1) (j : Fin n) :
    vecDenote (rowW P cycle).value j ≤ r := by
  rw [rowW_value]
  calc
    (∑ i : Fin r, matDenote P cycle[i.val] j) ≤ ∑ _i : Fin r, 1 :=
      Finset.sum_le_sum (fun i _ ↦ hP _ _)
    _ = r := by simp

/-- Entrywise upper bound `r` on `(columnW P cycle).value` when `P` is binary. -/
theorem columnW_entry_le {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r)
    (hP : ∀ i j, matDenote P i j ≤ 1) (j : Fin n) :
    vecDenote (columnW P cycle).value j ≤ r := by
  rw [columnW_value]
  calc
    (∑ i : Fin r, matDenote P j cycle[i.val]) ≤ ∑ _i : Fin r, 1 :=
      Finset.sum_le_sum (fun i _ ↦ hP _ _)
    _ = r := by simp

/-- Extract the `r × r` submatrix of `P` indexed by `cycle`. -/
def submatrixW {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r) : Work (Mat r) :=
  tabulate r (fun i ↦ tabulate r (fun j ↦
    bind (indexW cycle i) (fun qi ↦
      bind (indexW cycle j) (fun qj ↦ getMatW P qi qj))))

/-- Definitional unfolding of `submatrixW`. -/
theorem submatrixW_def {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r) :
    submatrixW P cycle =
      tabulate r (fun i ↦ tabulate r (fun j ↦
        bind (indexW cycle i) (fun qi ↦
          bind (indexW cycle j) (fun qj ↦ getMatW P qi qj)))) := rfl

/-- Entrywise evaluation of `submatrixW P cycle`. -/
@[simp] theorem submatrixW_value {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r)
    (i j : Fin r) :
    matDenote (submatrixW P cycle).value i j = matDenote P cycle[i.val] cycle[j.val] := by
  simp [matDenote_def, submatrixW_def, tabulate_value, bind_value, indexW_def, getMatW_value]

/-- Register-work budget for extracting an `r × r` submatrix from a binary `n × n` matrix. -/
def submatrixBudget (n r : ℕ) : ℕ :=
  r * (r * ((5 + 2 * Nat.size r + 4 * Nat.size n) + 1) + 1)

/-- Definitional unfolding of `submatrixBudget`. -/
theorem submatrixBudget_def (n r : ℕ) :
    submatrixBudget n r = r * (r * ((5 + 2 * Nat.size r + 4 * Nat.size n) + 1) + 1) := rfl

/-- Register-work bound for `submatrixW P cycle` when entries of `P` are binary. -/
theorem submatrixW_cost_le {n r : ℕ} (P : Mat n) (cycle : Vector (Fin n) r)
    (hP : ∀ i j, matDenote P i j ≤ 1) :
    (submatrixW P cycle).cost ≤ submatrixBudget n r := by
  rw [submatrixW_def, submatrixBudget_def]
  apply tabulate_cost_le
  intro i
  apply tabulate_cost_le
  intro j
  have hh := getMatW_cost_le P cycle[i.val] cycle[j.val] 1 (hP _ _)
  simp only [bind_cost, indexW_def]
  simp only [Nat.size_one] at hh
  omega

/-- Word transition matrices are multiplicative under list concatenation. -/
theorem wordMatrix_append {α : Type*} {n : ℕ} (B : α → Matrix (Fin n) (Fin n) ℕ)
    (u v : List α) :
    PrefixExtraction.wordMatrix B (u ++ v) =
      PrefixExtraction.wordMatrix B u * PrefixExtraction.wordMatrix B v := by
  induction u with
  | nil => simp [PrefixExtraction.wordMatrix_nil]
  | cons a u ih => simp [PrefixExtraction.wordMatrix_cons, ih, Matrix.mul_assoc]

/-- Evaluate the compressed `r × r` stored matrix for word `w` from stored letter matrices `B`,
idempotent padding matrix `P`, and cycle coordinates `cycle`. -/
def compressedW {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (w : List (Fin d)) : Work (Mat r) :=
  let word := wordW B w
  let left := matMulW P word.value
  let right := matMulW left.value P
  let result := submatrixW right.value cycle
  ⟨result.value, word.cost + left.cost + right.cost + result.cost⟩

/-- Definitional unfolding of `compressedW`. -/
theorem compressedW_def {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (w : List (Fin d)) :
    compressedW B P cycle w =
      let word := wordW B w
      let left := matMulW P word.value
      let right := matMulW left.value P
      let result := submatrixW right.value cycle
      ⟨result.value, word.cost + left.cost + right.cost + result.cost⟩ := rfl

/-- Entrywise denotation of `(compressedW B P cycle w).value`. -/
@[simp] theorem compressedW_value {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (w : List (Fin d)) (i j : Fin r) :
    matDenote (compressedW B P cycle w).value i j =
      (matDenote P * PrefixExtraction.wordMatrix (denoteLetters B) w * matDenote P)
        cycle[i.val] cycle[j.val] := by
  simp [compressedW_def, submatrixW_value, matMulW_value, wordW_value]

/-- Register-work budget for `compressedW` on words of length `length`. -/
def compressedBudget (n d r length : ℕ) : ℕ :=
  n * (n * (2 + 2 * Nat.size n) + 1) + length * (2 + Nat.size d + binaryMultiplyBudget n) +
    2 * binaryMultiplyBudget n + submatrixBudget n r

/-- Definitional unfolding of `compressedBudget`. -/
theorem compressedBudget_def (n d r length : ℕ) :
    compressedBudget n d r length =
      n * (n * (2 + 2 * Nat.size n) + 1) + length * (2 + Nat.size d + binaryMultiplyBudget n) +
        2 * binaryMultiplyBudget n + submatrixBudget n r := rfl

/-- Register-work bound for `compressedW B P cycle w` when all stored word products are binary. -/
theorem compressedW_cost_le {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (w padding : List (Fin d))
    (hP : matDenote P = PrefixExtraction.wordMatrix (denoteLetters B) padding)
    (hB : ∀ w i j, PrefixExtraction.wordMatrix (denoteLetters B) w i j ≤ 1) :
    (compressedW B P cycle w).cost ≤ compressedBudget n d r w.length := by
  have hP1 : ∀ i j, matDenote P i j ≤ 1 := by simpa [hP] using hB padding
  have hw1 : ∀ i j, matDenote (wordW B w).value i j ≤ 1 := by simpa using hB w
  have hleft : matDenote (matMulW P (wordW B w).value).value =
      PrefixExtraction.wordMatrix (denoteLetters B) (padding ++ w) := by
    simp [hP, wordMatrix_append]
  have hl1 : ∀ i j, matDenote (matMulW P (wordW B w).value).value i j ≤ 1 := by
    simpa [hleft] using hB (padding ++ w)
  have hright : matDenote (matMulW (matMulW P (wordW B w).value).value P).value =
      PrefixExtraction.wordMatrix (denoteLetters B) ((padding ++ w) ++ padding) := by
    simp only [matMulW_value, wordW_value, hP, wordMatrix_append]
  have hr1 : ∀ i j,
      matDenote (matMulW (matMulW P (wordW B w).value).value P).value i j ≤ 1 := by
    simpa [hright] using hB ((padding ++ w) ++ padding)
  have hc1 := binaryMultiply_cost P (wordW B w).value hP1 hw1
  have hc2 := binaryMultiply_cost (matMulW P (wordW B w).value).value P hl1 hP1
  have hc3 := submatrixW_cost_le (matMulW (matMulW P (wordW B w).value).value P).value cycle hr1
  have hcw := wordW_cost B hB w
  rw [compressedW_def, compressedBudget_def]
  dsimp only
  omega

/-- Matrix mass of `(compressedW B P cycle w).value` equals the scalar pairing of running `rowW`
along `w` against `columnW`. -/
theorem compressedW_mass_eq_scalar {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (w : List (Fin d)) :
    mass (matDenote (compressedW B P cycle w).value) =
      PrefixExtraction.scalar
        (PrefixExtraction.run (denoteLetters B) (vecDenote (rowW P cycle).value) w)
        (vecDenote (columnW P cycle).value) := by
  let H : Matrix (Fin r) (Fin n) ℕ := fun i j ↦ matDenote P cycle[i.val] j
  let L : Matrix (Fin n) (Fin r) ℕ := fun i j ↦ matDenote P i cycle[j.val]
  have hm : matDenote (compressedW B P cycle w).value =
      H * PrefixExtraction.wordMatrix (denoteLetters B) w * L := by
    funext i j
    simp only [compressedW_value, Matrix.mul_apply]
    rfl
  rw [PrefixExtraction.run_eq_vecMul_wordMatrix, PrefixExtraction.scalar_def]
  change mass (matDenote (compressedW B P cycle w).value) =
    Matrix.vecMul (vecDenote (rowW P cycle).value)
      (PrefixExtraction.wordMatrix (denoteLetters B) w) ⬝ᵥ
        vecDenote (columnW P cycle).value
  rw [← Matrix.dotProduct_mulVec, hm, mass_sandwich]
  simp only [dotProduct, Matrix.mulVec, rowW_value, columnW_value, H, L]

/-- Replicate `a` `m` times, charging list construction and counter bit size at each step. -/
def replicateW {α : Type*} (a : α) : ℕ → Work (List α)
  | 0 => ⟨[], 1⟩
  | m + 1 =>
    let tail := replicateW a m
    ⟨a :: tail.value, 1 + Nat.size (m + 1) + tail.cost⟩

/-- Definitional unfolding of `replicateW`. -/
theorem replicateW_def {α : Type*} (a : α) (m : ℕ) :
    replicateW a m =
      match m with
      | 0 => ⟨[], 1⟩
      | m + 1 =>
        let tail := replicateW a m
        ⟨a :: tail.value, 1 + Nat.size (m + 1) + tail.cost⟩ := by
  cases m <;> rfl

/-- Value returned by `replicateW a m`. -/
@[simp] theorem replicateW_value {α : Type*} (a : α) (m : ℕ) :
    (replicateW a m).value = List.replicate m a := by
  induction m with
  | zero => rfl
  | succ m ih => simp [replicateW, ih, List.replicate_succ]

/-- Register-work bound for `replicateW a m`. -/
theorem replicateW_cost_le {α : Type*} (a : α) (m : ℕ) :
    (replicateW a m).cost ≤ (m + 1) * (1 + Nat.size m) := by
  induction m with
  | zero => simp [replicateW]
  | succ m ih =>
    have hs := Nat.size_le_size (Nat.le_succ m)
    have hm := Nat.mul_le_mul_left (m + 1) (Nat.add_le_add_left hs 1)
    simp only [replicateW]
    nlinarith

/-- Compute the `i`-th compressed rotation matrix `compressedW B P cycle (a ^ (p + i))`. -/
def rotationW {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (a : Fin d) (p : ℕ) (i : Fin r) : Work (Mat r) :=
  bind (natAdd p i.val) (fun length ↦
    bind (replicateW a length) (compressedW B P cycle))

/-- Definitional unfolding of `rotationW`. -/
theorem rotationW_def {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (a : Fin d) (p : ℕ) (i : Fin r) :
    rotationW B P cycle a p i =
      bind (natAdd p i.val) (fun length ↦
        bind (replicateW a length) (compressedW B P cycle)) := rfl

/-- Tabulate all `r` compressed rotation matrices for shifts `p, ..., p + r - 1`. -/
def rotationsW {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (a : Fin d) (p : ℕ) : Work (Vector (Mat r) r) :=
  tabulate r (rotationW B P cycle a p)

/-- Definitional unfolding of `rotationsW`. -/
theorem rotationsW_def {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (a : Fin d) (p : ℕ) :
    rotationsW B P cycle a p = tabulate r (rotationW B P cycle a p) := rfl

/-- Value returned by `rotationW B P cycle a p i`. -/
@[simp] theorem rotationW_value {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (a : Fin d) (p : ℕ) (i : Fin r) :
    (rotationW B P cycle a p i).value =
      (compressedW B P cycle (List.replicate (p + i.val) a)).value := by
  simp [rotationW_def]

/-- Entry `i` of `(rotationsW B P cycle a p).value`. -/
@[simp] theorem rotationsW_value {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (a : Fin d) (p : ℕ) (i : Fin r) :
    (rotationsW B P cycle a p).value[i.val] =
      (compressedW B P cycle (List.replicate (p + i.val) a)).value := by
  simp [rotationsW_def]

/-- Register-work budget for computing a single rotation matrix via `rotationW`. -/
def rotationBudget (n d r p : ℕ) : ℕ :=
  1 + Nat.size p + Nat.size r + (p + r + 1) * (1 + Nat.size (p + r)) +
    compressedBudget n d r (p + r)

/-- Definitional unfolding of `rotationBudget`. -/
theorem rotationBudget_def (n d r p : ℕ) :
    rotationBudget n d r p =
      1 + Nat.size p + Nat.size r + (p + r + 1) * (1 + Nat.size (p + r)) +
        compressedBudget n d r (p + r) := rfl

/-- Register-work bound for `rotationW B P cycle a p i`. -/
theorem rotationW_cost_le {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (a : Fin d) (p : ℕ) (i : Fin r)
    (padding : List (Fin d))
    (hP : matDenote P = PrefixExtraction.wordMatrix (denoteLetters B) padding)
    (hB : ∀ w i j, PrefixExtraction.wordMatrix (denoteLetters B) w i j ≤ 1) :
    (rotationW B P cycle a p i).cost ≤ rotationBudget n d r p := by
  have hi : i.val ≤ r := i.isLt.le
  have hlen : p + i.val ≤ p + r := Nat.add_le_add_left hi p
  have hc := compressedW_cost_le B P cycle (List.replicate (p + i.val) a) padding hP hB
  simp only [List.length_replicate] at hc
  have hcm : compressedBudget n d r (p + i.val) ≤ compressedBudget n d r (p + r) := by
    rw [compressedBudget_def, compressedBudget_def]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _) _) _
  have hr := replicateW_cost_le a (p + i.val)
  have hrm : (p + i.val + 1) * (1 + Nat.size (p + i.val)) ≤
      (p + r + 1) * (1 + Nat.size (p + r)) :=
    Nat.mul_le_mul (Nat.add_le_add_right hlen 1)
      (Nat.add_le_add_left (Nat.size_le_size hlen) 1)
  have his := Nat.size_le_size hi
  rw [rotationW_def, rotationBudget_def]
  simp only [bind_cost, natAdd_cost, natAdd_value, replicateW_value]
  omega

/-- Register-work bound for `rotationsW B P cycle a p`. -/
theorem rotationsW_cost_le {n d r : ℕ} (B : Vector (Mat n) d) (P : Mat n)
    (cycle : Vector (Fin n) r) (a : Fin d) (p : ℕ) (padding : List (Fin d))
    (hP : matDenote P = PrefixExtraction.wordMatrix (denoteLetters B) padding)
    (hB : ∀ w i j, PrefixExtraction.wordMatrix (denoteLetters B) w i j ≤ 1) :
    (rotationsW B P cycle a p).cost ≤ r * (rotationBudget n d r p + 1) := by
  rw [rotationsW_def]
  apply tabulate_cost_le
  intro i
  exact rotationW_cost_le B P cycle a p i padding hP hB

/-- Polynomial upper bound on `marginalBudget n r`. -/
def marginalPolynomial (n r : ℕ) : ℕ :=
  n * (r * (5 + r + 3 * n) + 1 + r * (2 + 2 * r) + 1)

/-- Definitional unfolding of `marginalPolynomial`. -/
theorem marginalPolynomial_def (n r : ℕ) :
    marginalPolynomial n r =
      n * (r * (5 + r + 3 * n) + 1 + r * (2 + 2 * r) + 1) := rfl

/-- Polynomial upper bound on `submatrixBudget n r`. -/
def submatrixPolynomial (n r : ℕ) : ℕ :=
  r * (r * ((5 + 2 * r + 4 * n) + 1) + 1)

/-- Definitional unfolding of `submatrixPolynomial`. -/
theorem submatrixPolynomial_def (n r : ℕ) :
    submatrixPolynomial n r = r * (r * ((5 + 2 * r + 4 * n) + 1) + 1) := rfl

/-- Polynomial upper bound on `compressedBudget n d r length`. -/
def compressedPolynomial (n d r length : ℕ) : ℕ :=
  n * (n * (2 + 2 * n) + 1) + length * (2 + d + matrixMulPolynomial n 1) +
    2 * matrixMulPolynomial n 1 + submatrixPolynomial n r

/-- Definitional unfolding of `compressedPolynomial`. -/
theorem compressedPolynomial_def (n d r length : ℕ) :
    compressedPolynomial n d r length =
      n * (n * (2 + 2 * n) + 1) + length * (2 + d + matrixMulPolynomial n 1) +
        2 * matrixMulPolynomial n 1 + submatrixPolynomial n r := rfl

/-- Polynomial upper bound on `rotationBudget n d r p`. -/
def rotationPolynomial (n d r p : ℕ) : ℕ :=
  1 + p + r + (p + r + 1) * (1 + (p + r)) + compressedPolynomial n d r (p + r)

/-- Definitional unfolding of `rotationPolynomial`. -/
theorem rotationPolynomial_def (n d r p : ℕ) :
    rotationPolynomial n d r p =
      1 + p + r + (p + r + 1) * (1 + (p + r)) + compressedPolynomial n d r (p + r) := rfl

/-- `marginalBudget n r` is bounded by `marginalPolynomial n r`. -/
theorem marginalBudget_polynomial (n r : ℕ) :
    marginalBudget n r ≤ marginalPolynomial n r := by
  have hn := size_le_self n
  have hr := size_le_self r
  rw [marginalBudget_def, marginalPolynomial_def]
  gcongr

/-- `submatrixBudget n r` is bounded by `submatrixPolynomial n r`. -/
theorem submatrixBudget_polynomial (n r : ℕ) :
    submatrixBudget n r ≤ submatrixPolynomial n r := by
  have hn := size_le_self n
  have hr := size_le_self r
  rw [submatrixBudget_def, submatrixPolynomial_def]
  gcongr

/-- `compressedBudget n d r length` is bounded by `compressedPolynomial n d r length`. -/
theorem compressedBudget_polynomial (n d r length : ℕ) :
    compressedBudget n d r length ≤ compressedPolynomial n d r length := by
  have hn := size_le_self n
  have hd := size_le_self d
  have hm : binaryMultiplyBudget n ≤ matrixMulPolynomial n 1 := by
    rw [binaryMultiplyBudget_def]
    exact matrixMulBudget_polynomial n 1 1 (by simp)
  have hs := submatrixBudget_polynomial n r
  rw [compressedBudget_def, compressedPolynomial_def]
  gcongr

/-- `rotationBudget n d r p` is bounded by `rotationPolynomial n d r p`. -/
theorem rotationBudget_polynomial (n d r p : ℕ) :
    rotationBudget n d r p ≤ rotationPolynomial n d r p := by
  have hp := size_le_self p
  have hr := size_le_self r
  have hpr := size_le_self (p + r)
  have hc := compressedBudget_polynomial n d r (p + r)
  rw [rotationBudget_def, rotationPolynomial_def]
  gcongr

end CostCompression

end Papers.arxiv_2609_30817
