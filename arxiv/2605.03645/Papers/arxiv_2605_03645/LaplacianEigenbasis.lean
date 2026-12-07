module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James L. Borg, Irene Sciriha, Zoia Sherman,
   "A Note on the Laplacian Eigenvectors of Threshold Graphs", arXiv:2605.03645,
   https://arxiv.org/abs/2605.03645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03645.AntiregularGraphs
public import Papers.arxiv_2605_03645.ConjugateSpectrum

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard Orthogonal Laplacian Eigenbasis for Threshold Graphs

Formalization of the universal standard orthogonal Laplacian eigenbasis $B_n$, the antiregular
Laplacian spectrum, uniqueness of the primitive integer eigenbasis for antiregular graphs, and
the simultaneous eigenbasis characterization of threshold graphs from Borg, Sciriha, and Sherman
(`arXiv:2605.03645v2`).

## Main declarations

* `Papers.arxiv_2605_03645.standardLaplacianEigvecInt`,
  `Papers.arxiv_2605_03645.standardLaplacianEigvec`,
  `Papers.arxiv_2605_03645.standardLaplacianBasisMatrix`,
  `Papers.arxiv_2605_03645.standardLaplacianBasis`,
  `Papers.arxiv_2605_03645.isUnit_det_standardLaplacianBasisMatrix`
* `Papers.arxiv_2605_03645.bcsLaplacianEigenvalue`,
  `Papers.arxiv_2605_03645.mulVec_standardLaplacianEigvec_thresholdSeqGraph`,
  `Papers.arxiv_2605_03645.laplacianSpectrumMultiset_thresholdSeqGraph`
* `Papers.arxiv_2605_03645.laplacianSpectrumMultiset_antiregularGraph`,
  `Papers.arxiv_2605_03645.unique_primitive_integer_eigenbasis_antiregular`,
  `Papers.arxiv_2605_03645.isThresholdGraph_iff_exists_standardLaplacianEigenbasis`

## Source correspondence

* Section 3, Lemma 3.1 (`SpectralTechnqsNSGVertxLab.tex`, lines 353–355):
  `antiregular_bcsLaplacianEigenvalue_formula`,
  `injective_bcsLaplacianEigenvalue_antiregularBCS`,
  `laplacianSpectrumMultiset_antiregularGraph`
* Section 3, Theorem 3.2, Eq. (1), and Definition 3.3 (lines 358–390):
  `standardLaplacianEigvecInt`, `standardLaplacianEigvec`, `standardLaplacianBasisMatrix`,
  `standardLaplacianBasis`, `unique_primitive_integer_eigenbasis_antiregular`
* Section 3, Theorem 3.4 (lines 398–591):
  `bcsLaplacianEigenvalue`, `mulVec_standardLaplacianEigvec_thresholdSeqGraph`,
  `isThresholdGraph_iff_exists_standardLaplacianEigenbasis`

## Formalization Notes

* None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_03645

open SimpleGraph

/-! ### Standard Orthogonal Laplacian Eigenbasis -/

section StandardEigenbasis

/-- The `j`-th column vector (`0 ≤ j < n`) of the standard orthogonal Laplacian eigenbasis
matrix `B_n` over `ℤ`: column `0` is the all-ones vector, and column `j` (`0 < j`) has `-1` in
rows `< j`, `j` in row `j`, and `0` in rows `> j`. -/
@[expose, nolint defsWithUnderscore]
def standardLaplacianEigvecInt (n : ℕ) (j : Fin n) : Fin n → ℤ := fun i ↦
  if j.val = 0 then 1
  else if i.val < j.val then -1
  else if i.val = j.val then (j.val : ℤ)
  else 0

/-- Real-valued `j`-th column vector of the standard orthogonal Laplacian eigenbasis `B_n`. -/
@[expose, nolint defsWithUnderscore]
def standardLaplacianEigvec (n : ℕ) (j : Fin n) : Fin n → ℝ := fun i ↦
  (standardLaplacianEigvecInt n j i : ℝ)

/-- The `n × n` matrix `B_n` whose columns are the standard orthogonal Laplacian basis vectors
`standardLaplacianEigvec n j`. -/
@[expose, nolint defsWithUnderscore]
def standardLaplacianBasisMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ standardLaplacianEigvec n j i

/-- Pointwise evaluation of `standardLaplacianEigvecInt`. -/
@[simp, grind =]
lemma standardLaplacianEigvecInt_apply (n : ℕ) (j i : Fin n) :
    standardLaplacianEigvecInt n j i =
      if j.val = 0 then 1
      else if i.val < j.val then -1
      else if i.val = j.val then (j.val : ℤ)
      else 0 := rfl

/-- Pointwise evaluation of `standardLaplacianEigvec`. -/
@[simp, grind =]
lemma standardLaplacianEigvec_apply (n : ℕ) (j i : Fin n) :
    standardLaplacianEigvec n j i = (standardLaplacianEigvecInt n j i : ℝ) := rfl

/-- Entry evaluation of `standardLaplacianBasisMatrix`. -/
@[simp, grind =]
lemma standardLaplacianBasisMatrix_apply (n : ℕ) (i j : Fin n) :
    standardLaplacianBasisMatrix n i j = standardLaplacianEigvec n j i := rfl

/-- Column `0` of `standardLaplacianEigvec` is the all-ones vector `1`. -/
theorem standardLaplacianEigvec_zero {n : ℕ} (hn : 0 < n) :
    standardLaplacianEigvec n ⟨0, hn⟩ = 1 := by
  ext i; simp

/-- Every integer column of `B_n` is primitive (its entries have greatest common divisor `1`). -/
theorem gcd_standardLaplacianEigvecInt_eq_one (n : ℕ) (j : Fin n) :
    Finset.univ.gcd (fun i : Fin n ↦ (standardLaplacianEigvecInt n j i).natAbs) = 1 := by
  have hdvd : Finset.univ.gcd (fun i : Fin n ↦ (standardLaplacianEigvecInt n j i).natAbs) ∣
      (standardLaplacianEigvecInt n j ⟨0, j.pos⟩).natAbs :=
    Finset.gcd_dvd (Finset.mem_univ _)
  have h0 : (standardLaplacianEigvecInt n j ⟨0, j.pos⟩).natAbs = 1 := by
    simp only [standardLaplacianEigvecInt_apply]; split_ifs <;> simp <;> omega
  rw [h0] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

private lemma card_filter_lt {n : ℕ} (b : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < b.val).card = b.val := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < b.val).card =
      (Finset.univ : Finset (Fin b.val)).card :=
    Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.val, k.isLt.trans b.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Distinct columns of `standardLaplacianEigvecInt` are orthogonal over `ℤ`. -/
theorem dotProduct_standardLaplacianEigvecInt_eq_zero {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    dotProduct (standardLaplacianEigvecInt n j) (standardLaplacianEigvecInt n k) = 0 := by
  suffices hlt : ∀ {a b : Fin n}, a < b →
      dotProduct (standardLaplacianEigvecInt n a) (standardLaplacianEigvecInt n b) = 0 by
    rcases lt_trichotomy j k with h | rfl | h
    · exact hlt h
    · exact absurd rfl hjk
    · rw [dotProduct_comm]; exact hlt h
  intro a b hab
  have hb0 : b.val ≠ 0 := by have := Fin.lt_def.mp hab; omega
  have ha_lt : a.val < b.val := Fin.lt_def.mp hab
  by_cases ha0 : a.val = 0
  · have hterm : ∀ i : Fin n,
        standardLaplacianEigvecInt n a i * standardLaplacianEigvecInt n b i =
          (if i = b then (b.val : ℤ) else 0) -
            if i.val < b.val then 1 else 0 := fun i ↦ by
      simp only [standardLaplacianEigvecInt_apply, ha0, ↓reduceIte, hb0, Fin.ext_iff]
      split_ifs <;> omega
    simp only [dotProduct]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ b (fun _ ↦ (b.val : ℤ))]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hcard : (∑ i : Fin n, if i.val < b.val then (1 : ℤ) else 0) = (b.val : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_lt b
    linarith
  · have hterm : ∀ i : Fin n,
        standardLaplacianEigvecInt n a i * standardLaplacianEigvecInt n b i =
          (if i.val < a.val then 1 else 0) -
            if i = a then (a.val : ℤ) else 0 := fun i ↦ by
      simp only [standardLaplacianEigvecInt_apply, ha0, ↓reduceIte, hb0, Fin.ext_iff]
      split_ifs <;> omega
    simp only [dotProduct]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ a (fun _ ↦ (a.val : ℤ))]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hcard : (∑ i : Fin n, if i.val < a.val then (1 : ℤ) else 0) = (a.val : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_lt a
    linarith

/-- Distinct columns of `standardLaplacianEigvec` are orthogonal over `ℝ`. -/
theorem dotProduct_standardLaplacianEigvec_eq_zero {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    dotProduct (standardLaplacianEigvec n j) (standardLaplacianEigvec n k) = 0 := by
  have hint := dotProduct_standardLaplacianEigvecInt_eq_zero hjk
  have hcast : ((dotProduct (standardLaplacianEigvecInt n j)
      (standardLaplacianEigvecInt n k) : ℤ) : ℝ) = 0 := by exact_mod_cast hint
  simpa [dotProduct, standardLaplacianEigvec_apply] using hcast

/-- Squared Euclidean norm of the `j`-th column of `standardLaplacianEigvec`: `n` when `j = 0`,
and `j * (j + 1)` when `0 < j`. -/
theorem dotProduct_standardLaplacianEigvec_self (n : ℕ) (j : Fin n) :
    dotProduct (standardLaplacianEigvec n j) (standardLaplacianEigvec n j) =
      if j.val = 0 then (n : ℝ) else (j.val : ℝ) * ((j.val : ℝ) + 1) := by
  simp only [dotProduct, standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply]
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · simp only [hj0, ↓reduceIte]
    have hterm : ∀ i : Fin n,
        ((if i.val < j.val then (-1 : ℤ) else if i.val = j.val then (j.val : ℤ) else 0 : ℤ) : ℝ) *
        ((if i.val < j.val then (-1 : ℤ) else if i.val = j.val then (j.val : ℤ) else 0 : ℤ) : ℝ) =
        (if i.val < j.val then 1 else 0) +
          if i = j then (j.val : ℝ) * (j.val : ℝ) else 0 := fun i ↦ by
      simp only [Fin.ext_iff]
      split_ifs with h1 h2 <;> first | omega | (push_cast; ring)
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j (fun _ ↦ (j.val : ℝ) * (j.val : ℝ))]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hcard : (∑ i : Fin n, if i.val < j.val then (1 : ℝ) else 0) = (j.val : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_lt j
    rw [hcard]; ring

/-- Every column of `standardLaplacianEigvec` has strictly positive squared norm. -/
theorem dotProduct_standardLaplacianEigvec_self_pos (n : ℕ) (j : Fin n) :
    0 < dotProduct (standardLaplacianEigvec n j) (standardLaplacianEigvec n j) := by
  rw [dotProduct_standardLaplacianEigvec_self]
  split_ifs with hj0
  · exact Nat.cast_pos.mpr j.pos
  · have hjpos : (0 : ℝ) < (j.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
    positivity

/-- The `n` columns of `B_n` are linearly independent over `ℝ`. -/
theorem linearIndependent_standardLaplacianEigvec (n : ℕ) :
    LinearIndependent ℝ (standardLaplacianEigvec n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hdot : dotProduct (∑ j : Fin n, c j • standardLaplacianEigvec n j)
      (standardLaplacianEigvec n k) = 0 := by
    rw [hc, zero_dotProduct]
  rw [sum_dotProduct] at hdot
  have hterm : ∀ j : Fin n,
      (c j • standardLaplacianEigvec n j) ⬝ᵥ standardLaplacianEigvec n k =
        if j = k then c k * (standardLaplacianEigvec n k ⬝ᵥ standardLaplacianEigvec n k)
        else 0 := fun j ↦ by
    rw [smul_dotProduct, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, dotProduct_standardLaplacianEigvec_eq_zero hjk]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq'] at hdot
  simp only [Finset.mem_univ, ↓reduceIte] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right
    (dotProduct_standardLaplacianEigvec_self_pos n k).ne'

/-- The standard orthogonal Laplacian eigenbasis `B_n` as a `Module.Basis (Fin n) ℝ (Fin n → ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def standardLaplacianBasis (n : ℕ) : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  Module.Basis.mk (linearIndependent_standardLaplacianEigvec n)
    (LinearIndependent.span_eq_top_of_card_eq_finrank'
      (linearIndependent_standardLaplacianEigvec n) (by simp)).ge

@[simp] lemma standardLaplacianBasis_apply (n : ℕ) (j : Fin n) :
    standardLaplacianBasis n j = standardLaplacianEigvec n j :=
  Module.Basis.mk_apply _ _ j

/-- The matrix `standardLaplacianBasisMatrix n` has unit determinant (is invertible over `ℝ`). -/
theorem isUnit_det_standardLaplacianBasisMatrix (n : ℕ) :
    IsUnit (standardLaplacianBasisMatrix n).det := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun j : Fin n ↦
    (dotProduct (standardLaplacianEigvec n j) (standardLaplacianEigvec n j))⁻¹
  refine Matrix.isUnit_det_of_left_inverse (B := D * (standardLaplacianBasisMatrix n)ᵀ) ?_
  ext j k
  simp only [Matrix.mul_apply, D, Matrix.diagonal_apply, Matrix.transpose_apply,
    standardLaplacianBasisMatrix_apply, Matrix.one_apply]
  have hsum : (∑ x : Fin n, (∑ y : Fin n,
      (if j = y then (dotProduct (standardLaplacianEigvec n j)
        (standardLaplacianEigvec n j))⁻¹ else 0) *
      standardLaplacianEigvec n y x) * standardLaplacianEigvec n k x) =
      (dotProduct (standardLaplacianEigvec n j) (standardLaplacianEigvec n j))⁻¹ *
        dotProduct (standardLaplacianEigvec n j) (standardLaplacianEigvec n k) := by
    have hrow : ∀ x : Fin n, (∑ y : Fin n,
        (if j = y then (dotProduct (standardLaplacianEigvec n j)
          (standardLaplacianEigvec n j))⁻¹ else 0) *
        standardLaplacianEigvec n y x) =
        (dotProduct (standardLaplacianEigvec n j) (standardLaplacianEigvec n j))⁻¹ *
          standardLaplacianEigvec n j x := fun x ↦ by
      rw [Finset.sum_eq_single j (fun y _ hyj ↦ by simp [Ne.symm hyj])
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
      simp
    simp_rw [hrow, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum]
  by_cases hjk : j = k
  · subst hjk
    simp [inv_mul_cancel₀ (dotProduct_standardLaplacianEigvec_self_pos n j).ne']
  · simp [hjk, dotProduct_standardLaplacianEigvec_eq_zero hjk]

end StandardEigenbasis

/-! ### Eigenvalues of Creation-Sequence Graphs and Antiregular Spectrum -/

section CreationAndAntiregularSpectrum

/-- The `j`-th eigenvalue (`0 ≤ j < n`) of `(SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ`
associated with `standardLaplacianEigvec n j`: `0` when `j = 0`, and
`degree j + (if b j then 1 else 0)` when `0 < j`. -/
@[expose, nolint defsWithUnderscore]
def bcsLaplacianEigenvalue {n : ℕ} (b : Fin n → Bool) (j : Fin n) : ℕ :=
  if j.val = 0 then 0 else (SimpleGraph.thresholdSeqGraph b).degree j + if b j then 1 else 0

/-- Definitional expansion of `bcsLaplacianEigenvalue`. -/
lemma bcsLaplacianEigenvalue_def {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    bcsLaplacianEigenvalue b j =
      if j.val = 0 then 0 else (SimpleGraph.thresholdSeqGraph b).degree j + if b j then 1 else 0 :=
  rfl

private lemma lapMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    (G.lapMatrix ℝ *ᵥ x) i =
      (G.degree i : ℝ) * x i - ∑ u : V, if G.Adj i u then x u else 0 := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply]
  have hterm : ∀ u : V,
      ((if i = u then (G.degree i : ℝ) else 0) - if G.Adj i u then (1 : ℝ) else 0) * x u =
        (if i = u then (G.degree i : ℝ) * x i else 0) - if G.Adj i u then x u else 0 := fun u ↦ by
    by_cases hiu : i = u
    · subst hiu; simp
    · simp only [hiu, ↓reduceIte, sub_eq_add_neg]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_sub_distrib,
    Finset.sum_ite_eq Finset.univ i (fun _ ↦ (G.degree i : ℝ) * x i)]
  simp

/-- Every column `standardLaplacianEigvec n j` of `B_n` is an eigenvector of
`(SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ` with eigenvalue `bcsLaplacianEigenvalue b j`. -/
theorem mulVec_standardLaplacianEigvec_thresholdSeqGraph {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    (SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ *ᵥ standardLaplacianEigvec n j =
      (bcsLaplacianEigenvalue b j : ℝ) • standardLaplacianEigvec n j := by
  let G := SimpleGraph.thresholdSeqGraph b
  by_cases hj0 : j.val = 0
  · have hj_eq : j = ⟨0, j.pos⟩ := Fin.ext hj0
    rw [hj_eq, standardLaplacianEigvec_zero j.pos, G.lapMatrix_mulVec_one_eq_zero (R := ℝ)]
    simp [bcsLaplacianEigenvalue_def]
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul, bcsLaplacianEigenvalue_def, hj0, ↓reduceIte,
      lapMatrix_mulVec_apply]
    have hadj_above : ∀ x y : Fin n, j.val < y.val → x.val ≤ j.val → (G.Adj x y ↔ G.Adj j y) :=
      fun x y hy hx ↦ by
      have hxy : x ≠ y := Fin.ne_of_lt (by omega)
      have hjy : j ≠ y := Fin.ne_of_lt hy
      simp only [G, SimpleGraph.thresholdSeqGraph_adj, hxy, hjy, ne_eq, not_false_eq_true,
        true_and]
      rw [max_eq_right (Fin.le_def.mpr (by omega)), max_eq_right (Fin.le_def.mpr hy.le)]
    have hadj_below : ∀ u : Fin n, u.val < j.val → (G.Adj u j ↔ b j = true) := fun u hu ↦ by
      have huj : u ≠ j := Fin.ne_of_lt hu
      simp only [G, SimpleGraph.thresholdSeqGraph_adj, huj, ne_eq, not_false_eq_true, true_and]
      rw [max_eq_right (Fin.le_def.mpr hu.le)]
    rcases lt_trichotomy i.val j.val with hilt | hieq | higt
    · have hij : i ≠ j := Fin.ne_of_lt hilt
      have hadj_ij : G.Adj i j ↔ b j = true := hadj_below i hilt
      have hxi : standardLaplacianEigvec n j i = -1 := by
        simp [standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply, hj0, hilt]
      have hx_sum : (∑ u : Fin n, if G.Adj i u then standardLaplacianEigvec n j u else 0) =
          -((Finset.univ.filter fun u : Fin n ↦ u.val < j.val ∧ G.Adj i u).card : ℝ) +
            if b j = true then (j.val : ℝ) else 0 := by
        have hsplit : ∀ u : Fin n,
            (if G.Adj i u then standardLaplacianEigvec n j u else 0) =
              (if u.val < j.val ∧ G.Adj i u then (-1 : ℝ) else 0) +
                if u = j ∧ b j = true then (j.val : ℝ) else 0 := fun u ↦ by
          by_cases huj : u = j
          · subst huj; simp [hadj_ij, standardLaplacianEigvec_apply,
              standardLaplacianEigvecInt_apply, hj0]
          · have hu_ne : u.val ≠ j.val := Fin.val_ne_of_ne huj
            by_cases hult : u.val < j.val
            · simp [huj, hult, standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply,
                hj0]
            · simp [huj, hult, hu_ne, standardLaplacianEigvec_apply,
                standardLaplacianEigvecInt_apply, hj0]
        rw [Finset.sum_congr rfl fun u _ ↦ hsplit u, Finset.sum_add_distrib, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_neg_one]
        have hite_j : (∑ u : Fin n, if u = j ∧ b j = true then (j.val : ℝ) else 0) =
            if b j = true then (j.val : ℝ) else 0 := by
          have : ∀ u : Fin n, (if u = j ∧ b j = true then (j.val : ℝ) else 0) =
              if u = j then (if b j = true then (j.val : ℝ) else 0) else 0 := fun u ↦ by
            by_cases huj : u = j <;> simp [huj]
          rw [Finset.sum_congr rfl fun u _ ↦ this u, Finset.sum_ite_eq']; simp
        rw [hite_j]
      have hdeg_i : (G.degree i : ℝ) =
          ((Finset.univ.filter fun u : Fin n ↦ u.val < j.val ∧ G.Adj i u).card : ℝ) +
            (if b j = true then 1 else 0) +
            ((Finset.univ.filter fun u : Fin n ↦ j.val < u.val ∧ G.Adj i u).card : ℝ) := by
        have hcard : G.degree i =
            (Finset.univ.filter fun u : Fin n ↦ u.val < j.val ∧ G.Adj i u).card +
              (if b j = true then 1 else 0) +
              (Finset.univ.filter fun u : Fin n ↦ j.val < u.val ∧ G.Adj i u).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub : G.neighborFinset i =
              (Finset.univ.filter fun u : Fin n ↦ u.val < j.val ∧ G.Adj i u) ∪
                ((if b j = true then {j} else ∅) ∪
                  (Finset.univ.filter fun u : Fin n ↦ j.val < u.val ∧ G.Adj i u)) := by
            ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]
            rcases lt_trichotomy u.val j.val with h1 | h2 | h3
            · have huj : u ≠ j := Fin.ne_of_lt h1
              by_cases hb : b j = true <;> simp [h1, huj, hb]
            · have huj : u = j := Fin.ext h2
              rw [huj]; by_cases hb : b j = true <;> simp [hb, hadj_ij]
            · have huj : u ≠ j := Fin.ne_of_gt h3
              by_cases hb : b j = true <;> simp [h3, huj, hb]
          rw [hsub, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
          · by_cases hb : b j = true <;> simp [hb, Nat.add_assoc]
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            simp only [Finset.mem_filter] at hu2
            by_cases hb : b j = true <;> simp [hb] at hu1; subst_vars; omega
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            simp only [Finset.mem_filter, Finset.mem_union] at hu1 hu2
            rcases hu2 with hu2 | hu2
            · by_cases hb : b j = true <;> simp [hb] at hu2; subst_vars; omega
            · omega
        exact_mod_cast hcard
      have hdeg_j : (G.degree j : ℝ) =
          (if b j = true then (j.val : ℝ) else 0) +
            ((Finset.univ.filter fun u : Fin n ↦ j.val < u.val ∧ G.Adj i u).card : ℝ) := by
        have hcard : G.degree j =
            (if b j = true then j.val else 0) +
              (Finset.univ.filter fun u : Fin n ↦ j.val < u.val ∧ G.Adj i u).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub : G.neighborFinset j =
              (if b j = true then Finset.univ.filter fun u : Fin n ↦ u.val < j.val else ∅) ∪
                (Finset.univ.filter fun u : Fin n ↦ j.val < u.val ∧ G.Adj i u) := by
            ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]
            rcases lt_trichotomy u.val j.val with h1 | h2 | h3
            · rw [SimpleGraph.adj_comm, hadj_below u h1]
              by_cases hb : b j = true <;> simp [hb] <;> omega
            · have huj : u = j := Fin.ext h2
              rw [huj]; by_cases hb : b j = true <;> simp [hb]
            · rw [← hadj_above i u h3 hilt.le]
              by_cases hb : b j = true <;> simp [h3, hb]; omega
          rw [hsub, Finset.card_union_of_disjoint]
          · by_cases hb : b j = true
            · simp only [hb, ↓reduceIte, Nat.add_right_cancel_iff]
              exact card_filter_lt j
            · simp [hb]
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            simp only [Finset.mem_filter] at hu2
            by_cases hb : b j = true <;> simp [hb] at hu1; omega
        exact_mod_cast hcard
      change (G.degree i : ℝ) * standardLaplacianEigvec n j i -
          (∑ u : Fin n, if G.Adj i u then standardLaplacianEigvec n j u else 0) =
        ((G.degree j + if b j = true then 1 else 0 : ℕ) : ℝ) * standardLaplacianEigvec n j i
      push_cast
      rw [hxi, hx_sum, hdeg_i, hdeg_j]
      by_cases hb : b j = true <;> simp only [hb, ↓reduceIte] <;> ring
    · have hij : i = j := Fin.ext hieq
      subst hij
      have hxi : standardLaplacianEigvec n i i = (i.val : ℝ) := by
        simp [standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply, hj0]
      have hx_sum : (∑ u : Fin n, if G.Adj i u then standardLaplacianEigvec n i u else 0) =
          -(if b i = true then (i.val : ℝ) else 0) := by
        have hsplit : ∀ u : Fin n,
            (if G.Adj i u then standardLaplacianEigvec n i u else 0) =
              if u.val < i.val ∧ b i = true then (-1 : ℝ) else 0 := fun u ↦ by
          rcases lt_trichotomy u.val i.val with h1 | h2 | h3
          · have hadj_iu : G.Adj i u ↔ b i = true :=
              (SimpleGraph.adj_comm G i u).trans (hadj_below u h1)
            by_cases hb : b i = true <;>
              simp [h1, hadj_iu, hb, standardLaplacianEigvec_apply,
                standardLaplacianEigvecInt_apply, hj0]
          · have hui : u = i := Fin.ext h2
            rw [hui]; simp
          · simp [show ¬ (u.val < i.val) by omega, show ¬ (u.val = i.val) by omega,
              standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply, hj0]
        rw [Finset.sum_congr rfl fun u _ ↦ hsplit u]
        by_cases hb : b i = true
        · simp only [hb, and_true, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, mul_neg_one, neg_inj]
          exact_mod_cast card_filter_lt i
        · simp [hb]
      rw [hxi, hx_sum]; push_cast; split_ifs <;> ring
    · have hxi : standardLaplacianEigvec n j i = 0 := by
        simp [standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply, hj0,
          show ¬ (i.val < j.val) by omega, show ¬ (i.val = j.val) by omega]
      have hx_sum : (∑ u : Fin n, if G.Adj i u then standardLaplacianEigvec n j u else 0) = 0 := by
        have hsplit : ∀ u : Fin n,
            (if G.Adj i u then standardLaplacianEigvec n j u else 0) =
              (if u.val < j.val ∧ G.Adj i j then (-1 : ℝ) else 0) +
                if u = j ∧ G.Adj i j then (j.val : ℝ) else 0 := fun u ↦ by
          by_cases huj : u = j
          · subst huj; simp [standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply, hj0]
          · by_cases hult : u.val < j.val
            · have hadj_eq : G.Adj i u ↔ G.Adj i j := by
                rw [SimpleGraph.adj_comm, hadj_above u i higt hult.le, SimpleGraph.adj_comm]
              simp [huj, hult, hadj_eq, standardLaplacianEigvec_apply,
                standardLaplacianEigvecInt_apply, hj0]
            · have hu_ne : u.val ≠ j.val := Fin.val_ne_of_ne huj
              simp [huj, hult, hu_ne, standardLaplacianEigvec_apply,
                standardLaplacianEigvecInt_apply, hj0]
        rw [Finset.sum_congr rfl fun u _ ↦ hsplit u, Finset.sum_add_distrib, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_neg_one]
        have hite_j : (∑ u : Fin n, if u = j ∧ G.Adj i j then (j.val : ℝ) else 0) =
            if G.Adj i j then (j.val : ℝ) else 0 := by
          have : ∀ u : Fin n, (if u = j ∧ G.Adj i j then (j.val : ℝ) else 0) =
              if u = j then (if G.Adj i j then (j.val : ℝ) else 0) else 0 := fun u ↦ by
            by_cases huj : u = j <;> simp [huj]
          rw [Finset.sum_congr rfl fun u _ ↦ this u, Finset.sum_ite_eq']; simp
        rw [hite_j]
        by_cases hadj : G.Adj i j
        · simp only [hadj, and_true, ↓reduceIte]
          rw [card_filter_lt j]; ring
        · simp [hadj]
      rw [hxi, hx_sum]; ring

end CreationAndAntiregularSpectrum

section CreationAndAntiregularSpectrumContinued

/-- The Laplacian spectrum multiset of `SimpleGraph.thresholdSeqGraph b` is the image of
`bcsLaplacianEigenvalue b` over `Fin n`. -/
theorem laplacianSpectrumMultiset_thresholdSeqGraph {n : ℕ} (b : Fin n → Bool) :
    laplacianSpectrumMultiset (SimpleGraph.thresholdSeqGraph b) =
      Finset.univ.val.map (fun j : Fin n ↦ (bcsLaplacianEigenvalue b j : ℝ)) := by
  let L := (SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ
  let B := standardLaplacianBasis n
  have hdiag : LinearMap.toMatrix B B L.mulVecLin =
      Matrix.diagonal (fun j : Fin n ↦ (bcsLaplacianEigenvalue b j : ℝ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, Matrix.diagonal_apply,
      standardLaplacianBasis_apply, mulVec_standardLaplacianEigvec_thresholdSeqGraph, map_smul,
      Finsupp.smul_apply, ← standardLaplacianBasis_apply n j, B.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have htoLin : Matrix.toLin (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) L = L.mulVecLin := by
    ext x i
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.basisFun_repr, Pi.single_apply]
  have hchar : L.charpoly =
      ∏ j ∈ Finset.univ, (Polynomial.X - Polynomial.C (bcsLaplacianEigenvalue b j : ℝ)) := by
    rw [← Matrix.charpoly_toLin L (Pi.basisFun ℝ (Fin n)), htoLin,
      ← LinearMap.charpoly_toMatrix L.mulVecLin B, hdiag, Matrix.charpoly_diagonal]
  have hmap : (Finset.univ.val.map fun j : Fin n ↦
      Polynomial.X - Polynomial.C (bcsLaplacianEigenvalue b j : ℝ)) =
      (Finset.univ.val.map fun j : Fin n ↦ (bcsLaplacianEigenvalue b j : ℝ)).map
        fun a : ℝ ↦ Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [laplacianSpectrumMultiset_eq_roots_charpoly,
    show (SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ = L from rfl, hchar,
    Finset.prod_eq_multiset_prod, hmap, Polynomial.roots_multiset_prod_X_sub_C]

private lemma count_even_range (k : ℕ) :
    (Finset.univ.filter fun t : Fin k ↦ Even t.val).card = (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : (Finset.univ.filter fun t : Fin (m + 1) ↦ Even t.val).card =
        (Finset.univ.filter fun t : Fin m ↦ Even t.val).card +
          if Even m then 1 else 0 := by
      have hsub : (Finset.univ.filter fun t : Fin (m + 1) ↦ Even t.val) =
          (Finset.univ.filter fun t : Fin m ↦ Even t.val).map
            ⟨Fin.castSucc, Fin.castSucc_injective m⟩ ∪
          if Even m then {Fin.last m} else ∅ := by
        ext x; cases x using Fin.lastCases with
        | last => by_cases hm : Even m <;> simp [hm]
        | cast y => by_cases hm : Even m <;> simp [hm, Fin.castSucc_ne_last]
      rw [hsub, Finset.card_union_of_disjoint]
      · by_cases hm : Even m <;> simp [hm]
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk] at hx1
        rcases hx1 with ⟨y, _, rfl⟩
        by_cases hm : Even m <;> simp [hm, Fin.castSucc_ne_last] at hx2
    rw [hsplit, ih]
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · simp; omega
    · simp; omega

/-- Closed-form evaluation of `bcsLaplacianEigenvalue (antiregularBCS n) j` for `2 ≤ n`:
`0` if `j = 0`, `(n + j) / 2 + 1` if `0 < j` and `Even (n - 1 - j)`, and `(n - j) / 2` if `0 < j`
and `Odd (n - 1 - j)`. -/
theorem antiregular_bcsLaplacianEigenvalue_formula {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    bcsLaplacianEigenvalue (antiregularBCS n) j =
      if j.val = 0 then 0
      else if Even (n - 1 - j.val) then (n + j.val) / 2 + 1
      else (n - j.val) / 2 := by
  by_cases hj0 : j.val = 0
  · simp [bcsLaplacianEigenvalue_def, hj0]
  · simp only [bcsLaplacianEigenvalue_def, hj0, ↓reduceIte]
    let G := SimpleGraph.thresholdSeqGraph (antiregularBCS n)
    have hbitj : antiregularBCS n j = decide (Even (n - 1 - j.val)) := by
      rw [antiregularBCS_apply, show max j.val 1 = j.val by omega]
    have hdeg : G.degree j =
        (if Even (n - 1 - j.val) then j.val else 0) + (n - j.val) / 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset j =
          (if Even (n - 1 - j.val) then Finset.univ.filter fun u : Fin n ↦ u.val < j.val
            else ∅) ∪
          (Finset.univ.filter fun u : Fin n ↦ j.val < u.val ∧ Even (n - 1 - u.val)) := by
        ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, G, SimpleGraph.thresholdSeqGraph_adj]
        rcases lt_trichotomy u.val j.val with h1 | h2 | h3
        · have huj : u ≠ j := Fin.ne_of_lt h1
          have hjne : j ≠ u := huj.symm
          have hlt : u < j := h1
          rw [max_eq_left (Fin.le_def.mpr h1.le), hbitj]
          by_cases he : Even (n - 1 - j.val) <;> simp [hlt, hlt.not_gt, hjne, he]
        · have huj : u = j := Fin.ext h2
          rw [huj]; by_cases he : Even (n - 1 - j.val) <;> simp [he]
        · have huj : u ≠ j := Fin.ne_of_gt h3
          have hjne : j ≠ u := huj.symm
          rw [max_eq_right (Fin.le_def.mpr h3.le), antiregularBCS_apply,
            show max u.val 1 = u.val by omega]
          have := u.isLt
          by_cases he : Even (n - 1 - j.val) <;> simp [h3, hjne, he]; omega
      rw [hsub, Finset.card_union_of_disjoint]
      · have habove :
            (Finset.univ.filter fun u : Fin n ↦ j.val < u.val ∧ Even (n - 1 - u.val)).card =
            (n - j.val) / 2 := by
          have hbij :
              (Finset.univ.filter fun u : Fin n ↦ j.val < u.val ∧ Even (n - 1 - u.val)).card =
              (Finset.univ.filter fun t : Fin (n - 1 - j.val) ↦ Even t.val).card := by
            refine Finset.card_bij
              (fun u hu ↦ ⟨n - 1 - u.val, by
                have := (Finset.mem_filter.mp hu).2.1; omega⟩)
              (fun u hu ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2)
              (fun u₁ hu₁ u₂ hu₂ heq ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
                have := congrArg Fin.val heq; simp only at this; exact Fin.ext (by omega))
              (fun t ht ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                refine ⟨⟨n - 1 - t.val, by omega⟩, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨by omega, by convert ht using 2; omega⟩
                · exact Fin.ext (by simp; omega))
          rw [hbij, count_even_range]; omega
        rw [habove, Nat.add_right_cancel_iff]
        by_cases he : Even (n - 1 - j.val)
        · simp only [he, ↓reduceIte]
          exact card_filter_lt j
        · simp [he]
      · rw [Finset.disjoint_left]; intro u hu1 hu2
        simp only [Finset.mem_filter] at hu2
        by_cases he : Even (n - 1 - j.val) <;> simp [he] at hu1; omega
    rw [hdeg, hbitj]
    by_cases he : Even (n - 1 - j.val)
    · simp only [he, decide_true, ↓reduceIte]; omega
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- All `n` eigenvalues `bcsLaplacianEigenvalue (antiregularBCS n) j` (`j : Fin n`) of the
connected antiregular graph on `2 ≤ n` vertices are pairwise distinct. -/
theorem injective_bcsLaplacianEigenvalue_antiregularBCS {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (bcsLaplacianEigenvalue (antiregularBCS n)) := by
  intro j₁ j₂ heq
  rw [antiregular_bcsLaplacianEigenvalue_formula hn j₁,
    antiregular_bcsLaplacianEigenvalue_formula hn j₂] at heq
  have hd1 := Nat.div_add_mod (n + j₁.val) 2
  have hd2 := Nat.div_add_mod (n + j₂.val) 2
  have hd3 := Nat.div_add_mod (n - j₁.val) 2
  have hd4 := Nat.div_add_mod (n - j₂.val) 2
  by_cases h10 : j₁.val = 0 <;> by_cases h20 : j₂.val = 0
  · exact Fin.ext (h10.trans h20.symm)
  · simp only [h10, h20, ↓reduceIte] at heq
    by_cases he2 : Even (n - 1 - j₂.val)
    · simp only [he2, ↓reduceIte] at heq; rw [Nat.even_iff] at he2; omega
    · simp only [he2, ↓reduceIte] at heq; rw [Nat.not_even_iff_odd, Nat.odd_iff] at he2; omega
  · simp only [h10, h20, ↓reduceIte] at heq
    by_cases he1 : Even (n - 1 - j₁.val)
    · simp only [he1, ↓reduceIte] at heq; rw [Nat.even_iff] at he1; omega
    · simp only [he1, ↓reduceIte] at heq; rw [Nat.not_even_iff_odd, Nat.odd_iff] at he1; omega
  · simp only [h10, h20, ↓reduceIte] at heq
    by_cases he1 : Even (n - 1 - j₁.val) <;> by_cases he2 : Even (n - 1 - j₂.val)
    · simp only [he1, he2, ↓reduceIte] at heq
      rw [Nat.even_iff] at he1 he2; exact Fin.ext (by omega)
    · simp only [he1, he2, ↓reduceIte] at heq
      rw [Nat.even_iff] at he1; rw [Nat.not_even_iff_odd, Nat.odd_iff] at he2; omega
    · simp only [he1, he2, ↓reduceIte] at heq
      rw [Nat.not_even_iff_odd, Nat.odd_iff] at he1; rw [Nat.even_iff] at he2; omega
    · simp only [he1, he2, ↓reduceIte] at heq
      rw [Nat.not_even_iff_odd, Nat.odd_iff] at he1 he2; exact Fin.ext (by omega)

end CreationAndAntiregularSpectrumContinued

section AntiregularLemmaAndTheorem

/-- The Laplacian of the connected antiregular graph `antiregularGraph n hn` on `2 ≤ n` vertices
has `n` distinct integer eigenvalues `{0, 1, ..., n} \ {(n + 1) / 2}` (where
`(n + 1) / 2 = ⌈n / 2⌉`). -/
theorem laplacianSpectrumMultiset_antiregularGraph (n : ℕ) (hn : 2 ≤ n) :
    laplacianSpectrumMultiset (antiregularGraph n hn) =
      (((Finset.range (n + 1)).erase ((n + 1) / 2)).val.map (Nat.cast : ℕ → ℝ)) := by
  rw [iso_laplacianSpectrumMultiset_eq (antiregularGraphIsoSeq n hn),
    laplacianSpectrumMultiset_thresholdSeqGraph]
  have himg : Finset.univ.image (bcsLaplacianEigenvalue (antiregularBCS n)) =
      (Finset.range (n + 1)).erase ((n + 1) / 2) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      rw [antiregular_bcsLaplacianEigenvalue_formula hn j]
      by_cases hj0 : j.val = 0
      · simp [hj0]; omega
      · simp only [hj0, ↓reduceIte]
        split_ifs with he <;> refine ⟨by omega, by omega⟩
    · rintro ⟨hmne, hmlt⟩
      by_cases hm0 : m = 0
      · exact ⟨⟨0, by omega⟩, by simp [antiregular_bcsLaplacianEigenvalue_formula hn, hm0]⟩
      · by_cases hmlo : m < (n + 1) / 2
        · refine ⟨⟨n - 2 * m, by omega⟩, ?_⟩
          rw [antiregular_bcsLaplacianEigenvalue_formula hn]
          have hne0 : n - 2 * m ≠ 0 := by omega
          have hnot_even : ¬ Even (n - 1 - (n - 2 * m)) := by
            rw [Nat.not_even_iff_odd, Nat.odd_iff]; omega
          simp only [hne0, hnot_even, ↓reduceIte]; omega
        · refine ⟨⟨2 * m - n - 1, by omega⟩, ?_⟩
          rw [antiregular_bcsLaplacianEigenvalue_formula hn]
          have hne0 : 2 * m - n - 1 ≠ 0 := by omega
          have heven : Even (n - 1 - (2 * m - n - 1)) := by
            rw [Nat.even_iff]; omega
          simp only [hne0, heven, ↓reduceIte]; omega
  rw [← himg, Finset.image_val_of_injOn
    ((injective_bcsLaplacianEigenvalue_antiregularBCS hn).injOn), Multiset.map_map]
  rfl

/-- Up to sign, the columns of `standardLaplacianEigvecInt n` form the unique primitive integer
eigenbasis of `(SimpleGraph.thresholdSeqGraph (antiregularBCS n)).lapMatrix ℝ` associated with
the distinct eigenvalues `bcsLaplacianEigenvalue (antiregularBCS n) j` (`j : Fin n`). -/
theorem unique_primitive_integer_eigenbasis_antiregular {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → Fin n → ℤ)
    (hprim : ∀ j : Fin n, Finset.univ.gcd (fun i : Fin n ↦ (v j i).natAbs) = 1)
    (heig : ∀ j : Fin n,
      (SimpleGraph.thresholdSeqGraph (antiregularBCS n)).lapMatrix ℝ *ᵥ
        (fun i : Fin n ↦ (v j i : ℝ)) =
      (bcsLaplacianEigenvalue (antiregularBCS n) j : ℝ) •
        (fun i : Fin n ↦ (v j i : ℝ))) :
    ∀ j : Fin n, v j = standardLaplacianEigvecInt n j ∨ v j = -standardLaplacianEigvecInt n j := by
  intro j
  let L := (SimpleGraph.thresholdSeqGraph (antiregularBCS n)).lapMatrix ℝ
  let B := standardLaplacianBasis n
  let w : Fin n → ℝ := fun i ↦ (v j i : ℝ)
  have hB_apply : ∀ k : Fin n, B k = standardLaplacianEigvec n k := fun k ↦
    standardLaplacianBasis_apply n k
  have hw_exp : w = ∑ k : Fin n, (B.repr w k) • standardLaplacianEigvec n k := by
    conv_lhs => rw [← B.sum_repr w]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hB_apply]
  have hLw1 : L *ᵥ w =
      ∑ k : Fin n, (B.repr w k * (bcsLaplacianEigenvalue (antiregularBCS n) j : ℝ)) •
        standardLaplacianEigvec n k := by
    rw [heig j]
    change (bcsLaplacianEigenvalue (antiregularBCS n) j : ℝ) • w = _
    conv_lhs => rw [hw_exp]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
  have hLw2 : L *ᵥ w =
      ∑ k : Fin n, (B.repr w k * (bcsLaplacianEigenvalue (antiregularBCS n) k : ℝ)) •
        standardLaplacianEigvec n k := by
    conv_lhs => rw [hw_exp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, mulVec_standardLaplacianEigvec_thresholdSeqGraph, smul_smul]
  have hzero : ∑ k : Fin n,
      (B.repr w k * ((bcsLaplacianEigenvalue (antiregularBCS n) j : ℝ) -
        (bcsLaplacianEigenvalue (antiregularBCS n) k : ℝ))) •
      standardLaplacianEigvec n k = 0 := by
    have hdiff : L *ᵥ w - L *ᵥ w = 0 := sub_self _
    conv_lhs at hdiff => lhs; rw [hLw1]
    conv_lhs at hdiff => rhs; rw [hLw2]
    rw [← Finset.sum_sub_distrib] at hdiff
    simpa [sub_smul, mul_sub] using hdiff
  have hcoeff_zero : ∀ k : Fin n, k ≠ j → B.repr w k = 0 := fun k hkj ↦ by
    have hk := Fintype.linearIndependent_iff.mp (linearIndependent_standardLaplacianEigvec n) _
      hzero k
    have hmu_ne : (bcsLaplacianEigenvalue (antiregularBCS n) j : ℝ) ≠
        (bcsLaplacianEigenvalue (antiregularBCS n) k : ℝ) :=
      Nat.cast_injective.ne ((injective_bcsLaplacianEigenvalue_antiregularBCS hn).ne hkj.symm)
    exact (mul_eq_zero.mp hk).resolve_right (sub_ne_zero.mpr hmu_ne)
  have hw_single : w = (B.repr w j) • standardLaplacianEigvec n j := by
    conv_lhs => rw [hw_exp]
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
      (fun hj_mem ↦ absurd (Finset.mem_univ j) hj_mem)
    rw [hcoeff_zero k hkj, zero_smul]
  let d : ℤ := v j ⟨0, j.pos⟩ * standardLaplacianEigvecInt n j ⟨0, j.pos⟩
  have h0_sq : standardLaplacianEigvecInt n j ⟨0, j.pos⟩ *
      standardLaplacianEigvecInt n j ⟨0, j.pos⟩ = 1 := by
    by_cases hj0 : j.val = 0
    · simp [standardLaplacianEigvecInt_apply, hj0]
    · have h0lt : (0 : ℕ) < j.val := Nat.pos_of_ne_zero hj0
      simp [standardLaplacianEigvecInt_apply, hj0, h0lt]
  have hc_eq : B.repr w j = (d : ℝ) := by
    have h0 := congrFun hw_single ⟨0, j.pos⟩
    simp only [w, Pi.smul_apply, smul_eq_mul, standardLaplacianEigvec_apply] at h0
    have h0' : (v j ⟨0, j.pos⟩ : ℝ) * (standardLaplacianEigvecInt n j ⟨0, j.pos⟩ : ℝ) =
        B.repr w j * ((standardLaplacianEigvecInt n j ⟨0, j.pos⟩ : ℝ) *
          (standardLaplacianEigvecInt n j ⟨0, j.pos⟩ : ℝ)) := by
      rw [h0]; ring
    have h0_sqR : (standardLaplacianEigvecInt n j ⟨0, j.pos⟩ : ℝ) *
        (standardLaplacianEigvecInt n j ⟨0, j.pos⟩ : ℝ) = 1 := by exact_mod_cast h0_sq
    rw [h0_sqR, mul_one] at h0'
    push_cast [d]; exact h0'.symm
  have hv_eq : ∀ i : Fin n, v j i = d * standardLaplacianEigvecInt n j i := fun i ↦ by
    have hi := congrFun hw_single i
    simp only [w, Pi.smul_apply, smul_eq_mul, standardLaplacianEigvec_apply, hc_eq] at hi
    exact_mod_cast hi
  have hgcd : Finset.univ.gcd (fun i : Fin n ↦ (v j i).natAbs) = d.natAbs := by
    have hcongr : Finset.univ.gcd (fun i : Fin n ↦ (v j i).natAbs) =
        Finset.univ.gcd (fun i : Fin n ↦ d.natAbs * (standardLaplacianEigvecInt n j i).natAbs) := by
      refine Finset.gcd_congr rfl fun i _ ↦ ?_
      rw [hv_eq i, Int.natAbs_mul]
    rw [hcongr, Finset.gcd_mul_left, gcd_standardLaplacianEigvecInt_eq_one, mul_one]
    simp
  rw [hprim j] at hgcd
  rcases Int.natAbs_eq_iff.mp hgcd.symm with hd1 | hdm1
  · left; ext i; rw [hv_eq i, hd1]; simp
  · right; ext i; rw [hv_eq i, hdm1]; simp [standardLaplacianEigvecInt_apply]; split_ifs <;> ring

end AntiregularLemmaAndTheorem

/-! ### Simultaneous Standard Laplacian Eigenbasis Characterization -/

section SimultaneousEigenbasis

/-- If every column `standardLaplacianEigvec n j` of `B_n` is an eigenvector of `H.lapMatrix ℝ` for
a simple graph `H` on `Fin n`, then `H` equals `SimpleGraph.thresholdSeqGraph b` for the binary
sequence `b j := decide (H.Adj ⟨0, _⟩ j)` (`0 < j`). -/
theorem thresholdSeqGraph_of_forall_eigenvector_standardLaplacianEigvec {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (heig : ∀ j : Fin n, ∃ μ : ℝ,
      H.lapMatrix ℝ *ᵥ standardLaplacianEigvec n j = μ • standardLaplacianEigvec n j) :
    ∃ b : Fin n → Bool, H = SimpleGraph.thresholdSeqGraph b := by
  let b : Fin n → Bool := fun j ↦
    if hj : 0 < j.val then decide (H.Adj ⟨0, by omega⟩ j) else false
  refine ⟨b, ?_⟩
  have hrow : ∀ (j i : Fin n), 0 < j.val → j.val < i.val →
      (Finset.univ.filter fun u : Fin n ↦ u.val < j.val ∧ H.Adj i u).card =
        j.val * if H.Adj i j then 1 else 0 := by
    intro j i hj0 hij
    obtain ⟨μ, hμ⟩ := heig j
    have hi := congrFun hμ i
    have hxi : standardLaplacianEigvec n j i = 0 := by
      simp [standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply,
        show j.val ≠ 0 by omega, show ¬ (i.val < j.val) by omega, show i.val ≠ j.val by omega]
    simp only [lapMatrix_mulVec_apply, hxi, mul_zero, zero_sub, Pi.smul_apply, smul_eq_mul,
      neg_eq_zero] at hi
    have hsplit : ∀ u : Fin n,
        (if H.Adj i u then standardLaplacianEigvec n j u else 0) =
          (if u.val < j.val ∧ H.Adj i u then (-1 : ℝ) else 0) +
            if u = j ∧ H.Adj i j then (j.val : ℝ) else 0 := fun u ↦ by
      by_cases huj : u = j
      · subst huj
        simp [standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply,
          show u.val ≠ 0 by omega]
      · by_cases hult : u.val < j.val
        · simp [huj, hult, standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply,
            show j.val ≠ 0 by omega]
        · have hu_ne : u.val ≠ j.val := Fin.val_ne_of_ne huj
          simp [huj, hult, hu_ne, standardLaplacianEigvec_apply, standardLaplacianEigvecInt_apply,
            show j.val ≠ 0 by omega]
    rw [Finset.sum_congr rfl fun u _ ↦ hsplit u, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one] at hi
    have hite_j : (∑ u : Fin n, if u = j ∧ H.Adj i j then (j.val : ℝ) else 0) =
        if H.Adj i j then (j.val : ℝ) else 0 := by
      have : ∀ u : Fin n, (if u = j ∧ H.Adj i j then (j.val : ℝ) else 0) =
          if u = j then (if H.Adj i j then (j.val : ℝ) else 0) else 0 := fun u ↦ by
        by_cases huj : u = j <;> simp [huj]
      rw [Finset.sum_congr rfl fun u _ ↦ this u, Finset.sum_ite_eq']; simp
    rw [hite_j] at hi
    have hreal : ((Finset.univ.filter fun u : Fin n ↦ u.val < j.val ∧ H.Adj i u).card : ℝ) =
        (j.val : ℝ) * if H.Adj i j then 1 else 0 := by
      by_cases hadj : H.Adj i j <;>
        simp only [hadj, ↓reduceIte, mul_one, mul_zero] at hi ⊢ <;> linarith
    by_cases hadj : H.Adj i j
    · simp only [hadj, ↓reduceIte, mul_one] at hreal ⊢
      exact Nat.cast_injective hreal
    · simp only [hadj, ↓reduceIte, mul_zero] at hreal ⊢
      exact Nat.cast_eq_zero.mp hreal
  have htwins : ∀ (j i : Fin n), 0 < j.val → j.val < i.val →
      (H.Adj j i ↔ H.Adj ⟨0, j.pos⟩ i) :=
    fun j i hj0 hij ↦ by
      have hc := hrow j i hj0 hij
      have hsub : (Finset.univ.filter fun u : Fin n ↦ u.val < j.val ∧ H.Adj i u) ⊆
          Finset.univ.filter fun u : Fin n ↦ u.val < j.val := by
        intro u hu; simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.1⟩
      have hcard_all : (Finset.univ.filter fun u : Fin n ↦ u.val < j.val).card = j.val :=
        card_filter_lt j
      rw [SimpleGraph.adj_comm]
      by_cases hadj : H.Adj i j
      · simp only [hadj, ↓reduceIte, mul_one, true_iff] at hc ⊢
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hmem : (⟨0, j.pos⟩ : Fin n) ∈
            Finset.univ.filter fun u : Fin n ↦ u.val < j.val :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
        rw [← heq] at hmem
        exact (H.adj_comm _ _).mp (Finset.mem_filter.mp hmem).2.2
      · simp only [hadj, ↓reduceIte, mul_zero, false_iff] at hc ⊢
        rw [Finset.card_eq_zero] at hc
        intro h0
        have hmem : (⟨0, j.pos⟩ : Fin n) ∈
            Finset.univ.filter fun u : Fin n ↦ u.val < j.val ∧ H.Adj i u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, (H.adj_comm _ _).mp h0⟩
        rw [hc] at hmem
        exact Finset.notMem_empty _ hmem
  ext u v
  rw [SimpleGraph.thresholdSeqGraph_adj]
  refine ⟨fun huv ↦ ?_, fun ⟨hne, hb⟩ ↦ ?_⟩
  · have hne : u ≠ v := H.ne_of_adj huv
    refine ⟨hne, ?_⟩
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · have hvpos : 0 < v.val := by omega
      rw [max_eq_right (Fin.le_def.mpr hlt.le)]
      simp only [b, hvpos, ↓reduceDIte, decide_eq_true_eq]
      by_cases hu0 : u.val = 0
      · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
        rwa [← hu_eq]
      · exact (htwins u v (Nat.pos_of_ne_zero hu0) hlt).mp huv
    · exact absurd (Fin.ext heq) hne
    · have hupos : 0 < u.val := by omega
      rw [max_eq_left (Fin.le_def.mpr hgt.le)]
      simp only [b, hupos, ↓reduceDIte, decide_eq_true_eq]
      rw [SimpleGraph.adj_comm] at huv
      by_cases hv0 : v.val = 0
      · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
        rwa [← hv_eq]
      · exact (htwins v u (Nat.pos_of_ne_zero hv0) hgt).mp huv
  · rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · have hvpos : 0 < v.val := by omega
      rw [max_eq_right (Fin.le_def.mpr hlt.le)] at hb
      simp only [b, hvpos, ↓reduceDIte, decide_eq_true_eq] at hb
      by_cases hu0 : u.val = 0
      · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
        rwa [hu_eq]
      · exact (htwins u v (Nat.pos_of_ne_zero hu0) hlt).mpr hb
    · exact absurd (Fin.ext heq) hne
    · have hupos : 0 < u.val := by omega
      rw [max_eq_left (Fin.le_def.mpr hgt.le)] at hb
      simp only [b, hupos, ↓reduceDIte, decide_eq_true_eq] at hb
      rw [SimpleGraph.adj_comm]
      by_cases hv0 : v.val = 0
      · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
        rwa [hv_eq]
      · exact (htwins v u (Nat.pos_of_ne_zero hv0) hgt).mpr hb

/-- A finite simple graph `G` is a threshold graph if and only if for some vertex labelling
`σ : Fin (Fintype.card V) ≃ V`, every column of the standard orthogonal Laplacian eigenbasis `B_n`
is an eigenvector of `(G.comap σ).lapMatrix ℝ`. -/
theorem isThresholdGraph_iff_exists_standardLaplacianEigenbasis {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsThresholdGraph ↔
      ∃ σ : Fin (Fintype.card V) ≃ V,
        ∀ j : Fin (Fintype.card V), ∃ μ : ℝ,
          (G.comap σ).lapMatrix ℝ *ᵥ standardLaplacianEigvec (Fintype.card V) j =
            μ • standardLaplacianEigvec (Fintype.card V) j := by
  refine ⟨fun hG ↦ ?_, fun ⟨σ, heig⟩ ↦ ?_⟩
  · obtain ⟨b, _, ⟨e⟩⟩ := IsThresholdGraph.exists_iso_bcs hG
    refine ⟨e.toEquiv.symm, fun j ↦ ⟨(bcsLaplacianEigenvalue b j : ℝ), ?_⟩⟩
    have hgraph : G.comap e.toEquiv.symm = SimpleGraph.thresholdSeqGraph b := by
      ext u v; exact e.symm.map_rel_iff
    have hlap : (G.comap e.toEquiv.symm).lapMatrix ℝ =
        (SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ := by
      congr!
    rw [hlap]
    exact mulVec_standardLaplacianEigvec_thresholdSeqGraph b j
  · obtain ⟨b, hgraph⟩ := thresholdSeqGraph_of_forall_eigenvector_standardLaplacianEigvec
      (G.comap σ) heig
    have hiso : G ≃g SimpleGraph.thresholdSeqGraph b :=
      { toEquiv := σ.symm
        map_rel_iff' := fun {u v} ↦ by
          change (SimpleGraph.thresholdSeqGraph b).Adj (σ.symm u) (σ.symm v) ↔ G.Adj u v
          rw [← hgraph]; simp [SimpleGraph.comap_adj] }
    exact hiso.isThresholdGraph_iff.mpr (SimpleGraph.isThresholdGraph_thresholdSeqGraph b)

end SimultaneousEigenbasis

end Papers.arxiv_2605_03645
