module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Fernando Fernández Espinosa, Maritza Liliana Arciniegas Torres, and Camilo Andrés Acevedo
Cadena, "On Some Properties of Matrices with Entries Defined by Products of k-Fibonacci and
k-Lucas Numbers", arXiv:2601.12644 (v2), https://arxiv.org/abs/2601.12644. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2601_12644.General

/-!
# Generic Case: Fibonacci--Lucas Matrices of Michel Bataille

This file formalizes Section 3 of `arXiv:2601.12644v2`, studying Michel
Bataille's `n × n` matrix family `A_n` (Problem B1360) whose diagonal entries are
`F_{2i - 1} * L_{2i}` and whose off-diagonal entries are `F_{2j} * L_{2j - 1}`, together with its
row-reduced form `Ā_n`, associated directed multigraph `G_{A_n}`, determinant, trace,
characteristic polynomial, eigenvalues, spectral radius, energy, powers, and inverse.

## Main declarations

* **Definitions**: `Papers.arxiv_2601_12644.batailleOffVecNat`,
  `Papers.arxiv_2601_12644.batailleOffVec`, `Papers.arxiv_2601_12644.batailleMatrixNat`,
  `Papers.arxiv_2601_12644.batailleMatrix`, `Papers.arxiv_2601_12644.batailleRankOne`,
  `Papers.arxiv_2601_12644.batailleGraph`, `Papers.arxiv_2601_12644.batailleReducedMatrix`,
  `Papers.arxiv_2601_12644.batailleEigenvalue₂`,
  `Papers.arxiv_2601_12644.batailleEigenvalue₂_def`.
* **Equivalences with `k = 1`**: `Papers.arxiv_2601_12644.batailleOffVecNat_eq_fibLucasOffVecNat`,
  `Papers.arxiv_2601_12644.batailleOffVec_eq_fibLucasOffVec`,
  `Papers.arxiv_2601_12644.batailleMatrixNat_eq_fibLucasMatrixNat`,
  `Papers.arxiv_2601_12644.batailleMatrix_eq_fibLucasMatrix`,
  `Papers.arxiv_2601_12644.batailleRankOne_eq_fibLucasRankOne`,
  `Papers.arxiv_2601_12644.batailleGraph_adjMatrix`,
  `Papers.arxiv_2601_12644.batailleEigenvalue₂_eq_fibLucasEigenvalue₂`.
* **Determinant**: `Papers.arxiv_2601_12644.batailleReducedMatrix_det_eq`,
  `Papers.arxiv_2601_12644.five_mul_batailleReducedMatrix_det_eq`,
  `Papers.arxiv_2601_12644.batailleReducedMatrix_det`,
  `Papers.arxiv_2601_12644.five_mul_batailleMatrix_det_eq`,
  `Papers.arxiv_2601_12644.batailleMatrix_det`,
  `Papers.arxiv_2601_12644.batailleMatrix_det_examples`.
* **Trace**: `Papers.arxiv_2601_12644.batailleMatrix_trace_eq_sum`,
  `Papers.arxiv_2601_12644.batailleMatrix_trace`,
  `Papers.arxiv_2601_12644.batailleMatrix_trace_eq_div_five`,
  `Papers.arxiv_2601_12644.batailleMatrix_trace_examples`.
* **Characteristic polynomial, spectrum, spectral radius, and energy**:
  `Papers.arxiv_2601_12644.batailleMatrix_det_sub_smul`,
  `Papers.arxiv_2601_12644.batailleMatrix_charpoly`,
  `Papers.arxiv_2601_12644.batailleMatrix_rootMultiplicity_two`,
  `Papers.arxiv_2601_12644.batailleMatrix_rootMultiplicity_eigenvalue₂`,
  `Papers.arxiv_2601_12644.batailleMatrix_two_ne_eigenvalue₂`,
  `Papers.arxiv_2601_12644.mem_spectrum_batailleMatrix_iff`,
  `Papers.arxiv_2601_12644.spectrum_batailleMatrix_eq`,
  `Papers.arxiv_2601_12644.batailleEigenvalue₂_examples`,
  `Papers.arxiv_2601_12644.batailleMatrix_realSpectralRadius`,
  `Papers.arxiv_2601_12644.batailleMatrix_realSpectralRadius_eq`,
  `Papers.arxiv_2601_12644.batailleGraph_spectralRadius`,
  `Papers.arxiv_2601_12644.batailleGraph_energy`,
  `Papers.arxiv_2601_12644.batailleGraph_energy_eq_trace`.
* **Powers and inverse (`k = 1` specialization)**:
  `Papers.arxiv_2601_12644.batailleMatrix_pow`,
  `Papers.arxiv_2601_12644.isUnit_batailleMatrix`,
  `Papers.arxiv_2601_12644.batailleMatrix_inv`.

## Source correspondence

Formalizes Section 3 of `main.tex`
(`arXiv:2601.12644v2`):
* Definition of `A_n` (lines 405–413): `batailleMatrixNat`, `batailleMatrix`.
* Row-reduced matrix `Ā_n` and determinant (Section 3.1, lines 416–559):
  `batailleReducedMatrix`, `batailleReducedMatrix_det_eq`,
  `five_mul_batailleReducedMatrix_det_eq`, `batailleReducedMatrix_det`,
  `five_mul_batailleMatrix_det_eq`, `batailleMatrix_det`, `batailleMatrix_det_examples`.
* Trace (Section 3.2, lines 561–596):
  `batailleMatrix_trace_eq_sum`, `batailleMatrix_trace`, `batailleMatrix_trace_eq_div_five`,
  `batailleMatrix_trace_examples`.
* Characteristic polynomial (Section 3.3, line 604, repaired):
  `batailleMatrix_det_sub_smul`, `batailleMatrix_charpoly`.
* Eigenvalues, spectral radius, and graph energy (`\label{eigen}` and corollaries, lines
  803–885): `batailleEigenvalue₂`, `mem_spectrum_batailleMatrix_iff`,
  `spectrum_batailleMatrix_eq`, `batailleMatrix_rootMultiplicity_two`,
  `batailleMatrix_rootMultiplicity_eigenvalue₂`, `batailleEigenvalue₂_examples`,
  `batailleMatrix_realSpectralRadius`, `batailleMatrix_realSpectralRadius_eq`,
  `batailleGraph_spectralRadius`, `batailleGraph_energy`, `batailleGraph_energy_eq_trace`.
* Powers and inverse referenced at line 886: `batailleMatrix_pow`, `isUnit_batailleMatrix`,
  `batailleMatrix_inv`.

## Formalization Notes

* In Section 3.3 (`\label{charp}`, line 604), the stated formula omits grouping parentheses around
  the negated sum, writing `λ - ∑_{i=1}^{n-1} F_{2i} L_{2i-1} + F_{2n-1} L_{2n}` instead of
  `λ - (∑_{i=1}^{n-1} F_{2i} L_{2i-1} + F_{2n-1} L_{2n})`. `batailleMatrix_det_sub_smul`
  formalizes the repaired formula matching the proof at `n = 2` (line 625). See `Errata.lean` and
  `README.md#formalization-notes` for the concrete counterexample.
-/

public section

namespace Papers.arxiv_2601_12644

/-! ### 1. Definitions and Specialization Bridge (`k = 1`) -/

section Definitions

/-- Natural-number off-diagonal column-weight vector `v_j = F_{2j} * L_{2j - 1}`
(with `1`-based index `j.val + 1`) for Bataille's matrix `A_n`. -/
def batailleOffVecNat (n : ℕ) : Fin n → ℕ :=
  fun j ↦ Nat.fib (2 * (j.val + 1)) * Nat.lucas (2 * (j.val + 1) - 1)

/-- Definitional expansion of `batailleOffVecNat`. -/
theorem batailleOffVecNat_def (n : ℕ) :
    batailleOffVecNat n = fun j ↦ Nat.fib (2 * (j.val + 1)) * Nat.lucas (2 * (j.val + 1) - 1) := by
  rfl

/-- Entrywise evaluation of `batailleOffVecNat`. -/
@[simp, grind =]
theorem batailleOffVecNat_apply (n : ℕ) (j : Fin n) :
    batailleOffVecNat n j = Nat.fib (2 * (j.val + 1)) * Nat.lucas (2 * (j.val + 1) - 1) := by
  rfl

/-- `batailleOffVecNat n` agrees with `fibLucasOffVecNat 1 n`. -/
theorem batailleOffVecNat_eq_fibLucasOffVecNat (n : ℕ) :
    batailleOffVecNat n = fibLucasOffVecNat 1 n := by
  ext j
  simp [batailleOffVecNat_apply, fibLucasOffVecNat_apply]

/-- Off-diagonal column-weight vector `v_j = F_{2j} * L_{2j - 1}` cast into a semiring `R`. -/
def batailleOffVec (R : Type*) [Semiring R] (n : ℕ) : Fin n → R :=
  fun j ↦ (batailleOffVecNat n j : R)

/-- Definitional expansion of `batailleOffVec`. -/
theorem batailleOffVec_def (R : Type*) [Semiring R] (n : ℕ) :
    batailleOffVec R n = fun j ↦ (batailleOffVecNat n j : R) := by
  rfl

/-- Entrywise evaluation of `batailleOffVec`. -/
@[simp, grind =]
theorem batailleOffVec_apply (R : Type*) [Semiring R] (n : ℕ) (j : Fin n) :
    batailleOffVec R n j = (batailleOffVecNat n j : R) := by
  rfl

/-- `batailleOffVec R n` agrees with `fibLucasOffVec R 1 n`. -/
theorem batailleOffVec_eq_fibLucasOffVec (R : Type*) [Semiring R] (n : ℕ) :
    batailleOffVec R n = fibLucasOffVec R 1 n := by
  ext j
  simp

/-- Natural-number `n × n` Bataille matrix `A_n`, with diagonal entries `F_{2i - 1} * L_{2i}`
and off-diagonal entries `F_{2j} * L_{2j - 1}`. -/
def batailleMatrixNat (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦
    if i = j then Nat.fib (2 * (i.val + 1) - 1) * Nat.lucas (2 * (i.val + 1))
    else Nat.fib (2 * (j.val + 1)) * Nat.lucas (2 * (j.val + 1) - 1)

/-- Definitional expansion of `batailleMatrixNat`. -/
theorem batailleMatrixNat_def (n : ℕ) :
    batailleMatrixNat n =
      Matrix.of fun i j ↦
        if i = j then Nat.fib (2 * (i.val + 1) - 1) * Nat.lucas (2 * (i.val + 1))
        else Nat.fib (2 * (j.val + 1)) * Nat.lucas (2 * (j.val + 1) - 1) := by
  rfl

/-- Entrywise evaluation of `batailleMatrixNat`. -/
@[simp, grind =]
theorem batailleMatrixNat_apply (n : ℕ) (i j : Fin n) :
    batailleMatrixNat n i j =
      if i = j then Nat.fib (2 * (i.val + 1) - 1) * Nat.lucas (2 * (i.val + 1))
      else Nat.fib (2 * (j.val + 1)) * Nat.lucas (2 * (j.val + 1) - 1) := by
  rfl

/-- `batailleMatrixNat n` agrees with `fibLucasMatrixNat 1 n`. -/
theorem batailleMatrixNat_eq_fibLucasMatrixNat (n : ℕ) :
    batailleMatrixNat n = fibLucasMatrixNat 1 n := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Bataille's `n × n` matrix `A_n` with entries cast into a semiring `R`. -/
def batailleMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  (batailleMatrixNat n).map (Nat.cast : ℕ → R)

/-- Definitional expansion of `batailleMatrix`. -/
theorem batailleMatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    batailleMatrix R n = (batailleMatrixNat n).map (Nat.cast : ℕ → R) := by
  rfl

/-- Entrywise evaluation of `batailleMatrix`. -/
@[simp, grind =]
theorem batailleMatrix_apply (R : Type*) [Semiring R] (n : ℕ) (i j : Fin n) :
    batailleMatrix R n i j = (batailleMatrixNat n i j : R) := by
  rfl

/-- `batailleMatrix R n` coincides with `fibLucasMatrix R 1 n`. -/
theorem batailleMatrix_eq_fibLucasMatrix (R : Type*) [Semiring R] (n : ℕ) :
    batailleMatrix R n = fibLucasMatrix R 1 n := by
  rw [batailleMatrix_def, fibLucasMatrix_def, batailleMatrixNat_eq_fibLucasMatrixNat]

/-- Rank-one matrix `P_n = 1 * v^T` in the decomposition `A_n = P_n + 2 * I_n`. -/
def batailleRankOne (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.vecMulVec (fun _ ↦ (1 : R)) (batailleOffVec R n)

/-- Definitional expansion of `batailleRankOne`. -/
theorem batailleRankOne_def (R : Type*) [Semiring R] (n : ℕ) :
    batailleRankOne R n = Matrix.vecMulVec (fun _ ↦ (1 : R)) (batailleOffVec R n) := by
  rfl

/-- `batailleRankOne R n` agrees with `fibLucasRankOne R 1 n`. -/
theorem batailleRankOne_eq_fibLucasRankOne (R : Type*) [Semiring R] (n : ℕ) :
    batailleRankOne R n = fibLucasRankOne R 1 n := by
  rw [batailleRankOne_def, fibLucasRankOne_def, batailleOffVec_eq_fibLucasOffVec]

/-- The directed multigraph `G_{A_n}` whose adjacency matrix is `A_n`. -/
def batailleGraph (n : ℕ) :
    DirectedMultigraph (Fin n) (Σ p : Fin n × Fin n, Fin (batailleMatrixNat n p.1 p.2)) :=
  dirMultigraphOfNatMatrix (batailleMatrixNat n)

/-- Definitional expansion of `batailleGraph`. -/
theorem batailleGraph_def (n : ℕ) :
    batailleGraph n = dirMultigraphOfNatMatrix (batailleMatrixNat n) := by
  rfl

/-- Over any semiring `R`, the adjacency matrix of `batailleGraph n` equals
`batailleMatrix R n`. -/
@[simp, grind =]
theorem batailleGraph_adjMatrix (R : Type*) [Semiring R] (n : ℕ) :
    dirMultigraphAdjMatrix R (batailleGraph n) = batailleMatrix R n := by
  rw [batailleGraph_def, dirMultigraphAdjMatrix_ofNatMatrix, batailleMatrix_def]

/-- Row-reduced matrix `Ā_n` obtained from `A_n` by subtracting the first row from each
subsequent row. -/
def batailleReducedMatrix (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i.val = 0 then
      if j.val = 0 then ((Nat.fib 1 * Nat.lucas 2 : ℕ) : R)
      else ((Nat.fib (2 * (j.val + 1)) * Nat.lucas (2 * (j.val + 1) - 1) : ℕ) : R)
    else
      if j.val = 0 then (-2 : R)
      else if i = j then (2 : R)
      else 0

/-- Definitional expansion of `batailleReducedMatrix`. -/
theorem batailleReducedMatrix_def (R : Type*) [Ring R] (n : ℕ) :
    batailleReducedMatrix R n =
      Matrix.of fun i j ↦
        if i.val = 0 then
          if j.val = 0 then ((Nat.fib 1 * Nat.lucas 2 : ℕ) : R)
          else ((Nat.fib (2 * (j.val + 1)) * Nat.lucas (2 * (j.val + 1) - 1) : ℕ) : R)
        else
          if j.val = 0 then (-2 : R)
          else if i = j then (2 : R)
          else 0 := by
  rfl

/-- Entrywise evaluation of `batailleReducedMatrix`. -/
@[simp, grind =]
theorem batailleReducedMatrix_apply (R : Type*) [Ring R] (n : ℕ) (i j : Fin n) :
    batailleReducedMatrix R n i j =
      if i.val = 0 then
        if j.val = 0 then ((Nat.fib 1 * Nat.lucas 2 : ℕ) : R)
        else ((Nat.fib (2 * (j.val + 1)) * Nat.lucas (2 * (j.val + 1) - 1) : ℕ) : R)
      else
        if j.val = 0 then (-2 : R)
        else if i = j then (2 : R)
        else 0 := by
  rfl

/-- Closed-form simple eigenvalue `λ₂ = (F_{4n + 3} - F_{4n - 1} - 5n + 9) / 5` of `A_n` over
a field `K`. -/
def batailleEigenvalue₂ (K : Type*) [Field K] (n : ℕ) : K :=
  ((Nat.fib (4 * n + 3) : K) - (Nat.fib (4 * n - 1) : K) - 5 * (n : K) + 9) / 5

/-- Definitional expansion of `batailleEigenvalue₂`. -/
theorem batailleEigenvalue₂_def (K : Type*) [Field K] (n : ℕ) :
    batailleEigenvalue₂ K n =
      ((Nat.fib (4 * n + 3) : K) - (Nat.fib (4 * n - 1) : K) - 5 * (n : K) + 9) / 5 := by
  rfl

private lemma natFib_five_cast (R : Type*) [Semiring R] : (Nat.fib 5 : R) = 5 := by
  have h : Nat.fib 5 = 5 := by
    rw [← kFib_one_eq_fib, kFib_five]
    norm_num
  rw [h]
  norm_num

private lemma kLucas_one_four_cast (R : Type*) [Semiring R] : (kLucas 1 4 : R) = 7 := by
  rw [kLucas_four]
  norm_num

/-- Over a characteristic-zero field `K`, `batailleEigenvalue₂ K n` coincides with
`fibLucasEigenvalue₂ K 1 n`. -/
theorem batailleEigenvalue₂_eq_fibLucasEigenvalue₂ {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    batailleEigenvalue₂ K n = fibLucasEigenvalue₂ K 1 n := by
  rw [batailleEigenvalue₂_def, fibLucasEigenvalue₂_def]
  simp only [kFib_one_eq_fib]
  rw [natFib_five_cast, kLucas_one_four_cast]
  ring

end Definitions

/-! ### 2. Row-Reduced Matrix and Determinant (Section 3.1) -/

section Determinant

/-- The row-reduced matrix `Ā_n` has the same determinant as `A_n` over any commutative ring
`R`. -/
theorem batailleReducedMatrix_det_eq {R : Type*} [CommRing R] (n : ℕ) :
    (batailleReducedMatrix R n).det = (batailleMatrix R n).det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.det_isEmpty]
  · let z : Fin n := ⟨0, hn⟩
    let E : Matrix (Fin n) (Fin n) R :=
      Matrix.of fun i j ↦ if i = j then 1 else if j = z then -1 else 0
    have hE_lower : E.IsLowerTriangular := by
      intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have hjz : j ≠ z := by
        intro h
        subst h
        exact Nat.not_lt_zero i.val hij
      simp [E, hne, hjz]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular E hE_lower]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [E]
    have hmul : E * batailleMatrix R n = batailleReducedMatrix R n := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hiz : i = z
      · have hzero : ∀ k ∈ Finset.univ, k ≠ i → E i k * batailleMatrix R n k j = 0 := by
          intro k _ hki
          have hkz : k ≠ z := by rwa [hiz] at hki
          simp [E, hki.symm, hkz]
        rw [Finset.sum_eq_single i hzero (fun h ↦ absurd (Finset.mem_univ i) h)]
        subst hiz
        have hEi : E z z = 1 := by simp [E]
        rw [hEi, one_mul]
        by_cases hjz : j = z
        · subst hjz
          simp [z]
        · have hj0 : j.val ≠ 0 := fun h ↦ hjz (Fin.ext h)
          have hzj : z ≠ j := fun h ↦ hjz h.symm
          simp [z, hj0, hzj]
      · have hhi0 : i.val ≠ 0 := by
          intro h
          exact hiz (Fin.ext h)
        have hsum :
            ∑ k : Fin n, E i k * batailleMatrix R n k j =
              E i i * batailleMatrix R n i j + E i z * batailleMatrix R n z j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨Ne.symm hiz, Finset.mem_univ z⟩)]
          have hrem :
              ∑ k ∈ (Finset.univ.erase i).erase z, E i k * batailleMatrix R n k j = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkz : k ≠ z := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [E, hki.symm, hkz]
          rw [hrem, add_zero]
        have hEii : E i i = 1 := by simp [E]
        have hEiz : E i z = -1 := by simp [E, hiz]
        rw [hsum, hEii, hEiz, one_mul, neg_one_mul, ← sub_eq_add_neg]
        by_cases hjz : j = z
        · subst hjz
          have hzval : z.val = 0 := rfl
          have h12 : (Nat.fib 1 * Nat.lucas 2 : R) = 3 := by
            norm_num [Nat.lucas_two]
          have h21 : (Nat.fib 2 * Nat.lucas 1 : R) = 1 := by
            norm_num [Nat.fib_two, Nat.lucas_one]
          rw [batailleReducedMatrix_apply, ite_eq_right hhi0, ite_eq_left hzval,
            batailleMatrix_apply, batailleMatrixNat_apply, ite_eq_right hiz,
            batailleMatrix_apply, batailleMatrixNat_apply, ite_eq_left rfl, hzval]
          push_cast
          rw [h21, h12]
          norm_num
        · have hj0 : j.val ≠ 0 := by
            intro h
            exact hjz (Fin.ext h)
          by_cases hij : i = j
          · subst hij
            have hdiff := fib_mul_lucas_sub_fib_mul_lucas (R := R) i.val
            have hz_ne_i : z ≠ i := fun h ↦ hiz h.symm
            have hidx1 : 2 * (i.val + 1) - 1 = 2 * i.val + 1 := by omega
            have hidx2 : 2 * (i.val + 1) = 2 * i.val + 2 := by omega
            rw [batailleReducedMatrix_apply, ite_eq_right hhi0, ite_eq_right hhi0,
              ite_eq_left rfl, batailleMatrix_apply, batailleMatrixNat_apply, ite_eq_left rfl,
              batailleMatrix_apply, batailleMatrixNat_apply, ite_eq_right hz_ne_i,
              hidx1, hidx2]
            push_cast
            exact hdiff
          · have hz_ne_j : z ≠ j := fun h ↦ hjz h.symm
            simp [hhi0, hj0, hij, hz_ne_j]
    rw [← hmul, Matrix.det_mul, hE_det, one_mul]

/-- Division-free determinant identity for `A_n` over any commutative ring `R` when `n ≥ 1`:
`5 * det(A_n) = 2 ^ (n - 1) * (L_{4n + 1} + 9 - 5n)`. -/
theorem five_mul_batailleMatrix_det_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    5 * (batailleMatrix R n).det =
      (2 : R) ^ (n - 1) * ((Nat.lucas (4 * n + 1) : R) + 9 - 5 * (n : R)) := by
  rw [batailleMatrix_eq_fibLucasMatrix, fibLucasMatrix_det_eq_mul_sum 1 hn]
  have hL : (Nat.lucas (4 * n + 1) : R) =
      (Nat.fib (4 * n + 3) : R) - (Nat.fib (4 * n - 1) : R) := by
    have h := lucas_eq_fib_add_two_sub_fib_sub_two (R := R) (m := 4 * n + 1) (by omega)
    simpa [show 4 * n + 1 + 2 = 4 * n + 3 by omega,
      show 4 * n + 1 - 2 = 4 * n - 1 by omega] using h
  have hmul :
      ((kLucas 1 4 : R) - 2) *
          ((∑ j ∈ Finset.Icc 1 n,
              ((kFib 1 (2 * j) * kLucas 1 (2 * j - 1) : ℕ) : R)) + 1 + (n : R)) =
        (kFib 1 (4 * n + 3) : R) - (kFib 1 (4 * n - 1) : R) + (kFib 1 5 : R) - 1 :=
    mul_sum_kFib_mul_kLucas_add (R := R) 1 hn
  simp only [kFib_one_eq_fib] at hmul
  rw [natFib_five_cast, kLucas_one_four_cast] at hmul
  have hsum5 :
      5 * ∑ j ∈ Finset.Icc 1 n, ((kFib 1 (2 * j) * kLucas 1 (2 * j - 1) : ℕ) : R) =
        (Nat.fib (4 * n + 3) : R) - (Nat.fib (4 * n - 1) : R) - 1 - 5 * (n : R) := by
    simp only [kFib_one_eq_fib]
    linear_combination hmul
  calc
    5 * ((2 : R) ^ (n - 1) *
        (2 + ∑ j ∈ Finset.Icc 1 n, ((kFib 1 (2 * j) * kLucas 1 (2 * j - 1) : ℕ) : R)))
      = (2 : R) ^ (n - 1) *
          (10 + 5 * ∑ j ∈ Finset.Icc 1 n,
            ((kFib 1 (2 * j) * kLucas 1 (2 * j - 1) : ℕ) : R)) := by ring
    _ = (2 : R) ^ (n - 1) *
          (10 + ((Nat.fib (4 * n + 3) : R) - (Nat.fib (4 * n - 1) : R) - 1 - 5 * (n : R))) := by
        rw [hsum5]
    _ = (2 : R) ^ (n - 1) * ((Nat.lucas (4 * n + 1) : R) + 9 - 5 * (n : R)) := by
        rw [hL]
        ring

/-- Closed-form determinant of `A_n` over any characteristic-zero field `K` for `n ≥ 1`:
`det(A_n) = 2 ^ (n - 1) * (L_{4n + 1} + 9 - 5n) / 5`. -/
theorem batailleMatrix_det {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (batailleMatrix K n).det =
      (2 : K) ^ (n - 1) * ((Nat.lucas (4 * n + 1) : K) + 9 - 5 * (n : K)) / 5 := by
  have h5 : (5 : K) ≠ 0 := by norm_num
  rw [eq_div_iff h5, mul_comm]
  exact five_mul_batailleMatrix_det_eq hn

/-- Division-free determinant identity for the row-reduced matrix `Ā_n` over any commutative ring
`R` when `n ≥ 1`. -/
theorem five_mul_batailleReducedMatrix_det_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    5 * (batailleReducedMatrix R n).det =
      (2 : R) ^ (n - 1) * ((Nat.lucas (4 * n + 1) : R) + 9 - 5 * (n : R)) := by
  rw [batailleReducedMatrix_det_eq]
  exact five_mul_batailleMatrix_det_eq hn

/-- Closed-form determinant of the row-reduced matrix `Ā_n` over any characteristic-zero field `K`
for `n ≥ 1`. -/
theorem batailleReducedMatrix_det {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (batailleReducedMatrix K n).det =
      (2 : K) ^ (n - 1) * ((Nat.lucas (4 * n + 1) : K) + 9 - 5 * (n : K)) / 5 := by
  rw [batailleReducedMatrix_det_eq]
  exact batailleMatrix_det hn

end Determinant

/-! ### 3. Trace (Section 3.2) -/

section Trace

/-- Direct trace sum for `A_n` over any semiring `R`. -/
theorem batailleMatrix_trace_eq_sum (R : Type*) [Semiring R] (n : ℕ) :
    (batailleMatrix R n).trace =
      ∑ j ∈ Finset.Icc 1 n, ((Nat.fib (2 * j - 1) * Nat.lucas (2 * j) : ℕ) : R) := by
  rw [batailleMatrix_eq_fibLucasMatrix, fibLucasMatrix_trace_eq_sum]
  simp only [kFib_one_eq_fib, kLucas_one_eq_lucas]

/-- Closed-form trace of `A_n` over any characteristic-zero field `K` for `n ≥ 1`:
`Tr(A_n) = (F_{4n + 3} - F_{4n - 1} + 4) / 5 + n - 1`. -/
theorem batailleMatrix_trace {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (batailleMatrix K n).trace =
      ((Nat.fib (4 * n + 3) : K) - (Nat.fib (4 * n - 1) : K) + 4) / 5 + (n : K) - 1 := by
  rw [batailleMatrix_eq_fibLucasMatrix, fibLucasMatrix_trace le_rfl hn]
  simp only [kFib_one_eq_fib]
  rw [natFib_five_cast, kLucas_one_four_cast]
  ring

/-- Combined-fraction trace formula for `A_n` over `K` when `n ≥ 1`:
`Tr(A_n) = (F_{4n + 3} - F_{4n - 1} + 5n - 1) / 5`. -/
theorem batailleMatrix_trace_eq_div_five {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (batailleMatrix K n).trace =
      ((Nat.fib (4 * n + 3) : K) - (Nat.fib (4 * n - 1) : K) + 5 * (n : K) - 1) / 5 := by
  rw [batailleMatrix_trace hn]
  ring

end Trace

/-! ### 4. Characteristic Polynomial, Spectrum, Spectral Radius, and Energy (Section 3.3) -/

section SpectrumAndEnergy

/-- Repaired characteristic-pencil determinant formula for `A_n` over any commutative ring `R`
for `n ≥ 1`:
`det(A_n - lam * I_n)
  = -(2 - lam)^(n - 1) * (lam - (∑_{i=1}^{n-1} F_{2i} L_{2i-1} + F_{2n-1} L_{2n}))`.
-/
theorem batailleMatrix_det_sub_smul {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (lam : R) :
    (batailleMatrix R n - lam • (1 : Matrix (Fin n) (Fin n) R)).det =
      -(2 - lam) ^ (n - 1) *
        (lam -
          ((∑ i ∈ Finset.Icc 1 (n - 1), (Nat.fib (2 * i) : R) * (Nat.lucas (2 * i - 1) : R)) +
            (Nat.fib (2 * n - 1) : R) * (Nat.lucas (2 * n) : R))) := by
  rw [batailleMatrix_eq_fibLucasMatrix, fibLucasMatrix_det_sub_smul 1 hn,
    sum_fib_mul_lucas_add_eq_ring (R := R) hn]
  simp only [kFib_one_eq_fib, kLucas_one_eq_lucas, Nat.cast_mul]

/-- Characteristic polynomial of `A_n` over any commutative ring `R` for `n ≥ 1`. -/
theorem batailleMatrix_charpoly {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (batailleMatrix R n).charpoly =
      (Polynomial.X - Polynomial.C (2 : R)) ^ (n - 1) *
        (Polynomial.X -
          Polynomial.C
            ((∑ i ∈ Finset.Icc 1 (n - 1), (Nat.fib (2 * i) : R) * (Nat.lucas (2 * i - 1) : R)) +
              (Nat.fib (2 * n - 1) : R) * (Nat.lucas (2 * n) : R))) := by
  rw [batailleMatrix_eq_fibLucasMatrix, fibLucasMatrix_charpoly 1 hn,
    sum_fib_mul_lucas_add_eq_ring (R := R) hn]
  simp only [kFib_one_eq_fib, kLucas_one_eq_lucas, Nat.cast_mul]

/-- Algebraic multiplicity of `2` as a root of `(batailleMatrix K n).charpoly` is `n - 1`. -/
theorem batailleMatrix_rootMultiplicity_two {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    Polynomial.rootMultiplicity (2 : K) (batailleMatrix K n).charpoly = n - 1 := by
  rw [batailleMatrix_eq_fibLucasMatrix]
  exact fibLucasMatrix_rootMultiplicity_two le_rfl hn

/-- Algebraic multiplicity of `batailleEigenvalue₂ K n` as a root of `(batailleMatrix K n).charpoly`
is `1`. -/
theorem batailleMatrix_rootMultiplicity_eigenvalue₂ {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    Polynomial.rootMultiplicity (batailleEigenvalue₂ K n) (batailleMatrix K n).charpoly = 1 := by
  rw [batailleMatrix_eq_fibLucasMatrix, batailleEigenvalue₂_eq_fibLucasEigenvalue₂]
  exact fibLucasMatrix_rootMultiplicity_eigenvalue₂ le_rfl hn

/-- The eigenvalue `2` is distinct from `batailleEigenvalue₂ K n` for `n ≥ 1`. -/
theorem batailleMatrix_two_ne_eigenvalue₂ {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    (2 : K) ≠ batailleEigenvalue₂ K n := by
  rw [batailleEigenvalue₂_eq_fibLucasEigenvalue₂]
  exact fibLucasMatrix_two_ne_eigenvalue₂ le_rfl hn

/-- For `n ≥ 2`, the eigenvalues (spectrum over `K`) of `A_n` are precisely `2` and
`batailleEigenvalue₂ K n`. -/
theorem mem_spectrum_batailleMatrix_iff {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    (μ : K) :
    μ ∈ spectrum K (batailleMatrix K n) ↔ μ = 2 ∨ μ = batailleEigenvalue₂ K n := by
  rw [batailleMatrix_eq_fibLucasMatrix, batailleEigenvalue₂_eq_fibLucasEigenvalue₂]
  exact mem_spectrum_fibLucasMatrix_iff le_rfl hn μ

/-- Set equality characterizing the spectrum of `A_n` for `n ≥ 2`. -/
theorem spectrum_batailleMatrix_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    spectrum K (batailleMatrix K n) = {2, batailleEigenvalue₂ K n} := by
  ext μ
  simp [mem_spectrum_batailleMatrix_iff hn]

/-- Real spectral radius of `A_n` for `n ≥ 1`. -/
theorem batailleMatrix_realSpectralRadius {n : ℕ} (hn : 1 ≤ n) :
    (batailleMatrix ℝ n).realSpectralRadius = batailleEigenvalue₂ ℝ n := by
  rw [batailleMatrix_eq_fibLucasMatrix, batailleEigenvalue₂_eq_fibLucasEigenvalue₂]
  exact fibLucasMatrix_realSpectralRadius le_rfl hn

/-- Closed-form real spectral radius of `A_n` for `n ≥ 2`:
`realSpectralRadius(A_n) = (F_{4n + 3} - F_{4n - 1} - 5n + 9) / 5`. -/
theorem batailleMatrix_realSpectralRadius_eq {n : ℕ} (hn : 2 ≤ n) :
    (batailleMatrix ℝ n).realSpectralRadius =
      ((Nat.fib (4 * n + 3) : ℝ) - (Nat.fib (4 * n - 1) : ℝ) - 5 * (n : ℝ) + 9) / 5 := by
  rw [batailleMatrix_realSpectralRadius (by omega : 1 ≤ n), batailleEigenvalue₂_def]

/-- Spectral radius of `G_{A_n}` for `n ≥ 2`:
`dirMultigraphSpectralRadius(G_{A_n}) = (F_{4n + 3} - F_{4n - 1} - 5n + 9) / 5`. -/
theorem batailleGraph_spectralRadius {n : ℕ} (hn : 2 ≤ n) :
    dirMultigraphSpectralRadius (batailleGraph n) =
      ((Nat.fib (4 * n + 3) : ℝ) - (Nat.fib (4 * n - 1) : ℝ) - 5 * (n : ℝ) + 9) / 5 := by
  rw [batailleGraph_def, dirMultigraphSpectralRadius_ofNatMatrix, ← batailleMatrix_def,
    batailleMatrix_realSpectralRadius_eq hn]

/-- Graph energy of `G_{A_n}` for `n ≥ 1`:
`dirMultigraphEnergy(G_{A_n}) = (F_{4n + 3} - F_{4n - 1} + 5n - 1) / 5`. -/
theorem batailleGraph_energy {n : ℕ} (hn : 1 ≤ n) :
    dirMultigraphEnergy (batailleGraph n) =
      ((Nat.fib (4 * n + 3) : ℝ) - (Nat.fib (4 * n - 1) : ℝ) + 5 * (n : ℝ) - 1) / 5 := by
  rw [batailleGraph_def, batailleMatrixNat_eq_fibLucasMatrixNat, ← fibLucasGraph_def,
    fibLucasGraph_energy le_rfl hn]
  simp only [kFib_one_eq_fib]
  rw [natFib_five_cast, kLucas_one_four_cast]
  ring

/-- The energy of `G_{A_n}` coincides with `Tr(A_n)`. -/
theorem batailleGraph_energy_eq_trace {n : ℕ} (hn : 1 ≤ n) :
    dirMultigraphEnergy (batailleGraph n) = (batailleMatrix ℝ n).trace := by
  rw [batailleGraph_energy hn, batailleMatrix_trace_eq_div_five hn]

end SpectrumAndEnergy

/-! ### 5. Powers and Inverse (`k = 1` Specialization) -/

section PowersAndInverse

/-- Closed-form matrix power formula for `A_n ^ m` over any characteristic-zero field `K` when
`n ≥ 1`. -/
theorem batailleMatrix_pow {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (batailleMatrix K n) ^ m =
      (2 : K) ^ m • (1 : Matrix (Fin n) (Fin n) K) +
        ((batailleEigenvalue₂ K n ^ m - (2 : K) ^ m) / (batailleEigenvalue₂ K n - 2)) •
          batailleRankOne K n := by
  rw [batailleMatrix_eq_fibLucasMatrix, batailleEigenvalue₂_eq_fibLucasEigenvalue₂,
    batailleRankOne_eq_fibLucasRankOne]
  exact fibLucasMatrix_pow le_rfl hn m

/-- Invertibility of `A_n` over any characteristic-zero field `K` when `n ≥ 1`. -/
theorem isUnit_batailleMatrix {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (batailleMatrix K n) := by
  rw [batailleMatrix_eq_fibLucasMatrix]
  exact isUnit_fibLucasMatrix le_rfl hn

/-- Closed-form Sherman--Morrison inverse of `A_n` over any characteristic-zero field `K` when
`n ≥ 1`: `A_n⁻¹ = (1 / 2) • I_n - (1 / (2 * λ₂)) • 1 * v^T`. -/
theorem batailleMatrix_inv {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (batailleMatrix K n)⁻¹ =
      (2 : K)⁻¹ • (1 : Matrix (Fin n) (Fin n) K) -
        (2 * batailleEigenvalue₂ K n)⁻¹ • batailleRankOne K n := by
  rw [batailleMatrix_eq_fibLucasMatrix, batailleEigenvalue₂_eq_fibLucasEigenvalue₂,
    batailleRankOne_eq_fibLucasRankOne]
  exact fibLucasMatrix_inv le_rfl hn

end PowersAndInverse

/-! ### 6. Concrete Numerical Sequence Checks (Section 3 Remarks) -/

section ConcreteChecks

private lemma fib_seq_vals :
    Nat.fib 3 = 2 ∧ Nat.fib 7 = 13 ∧ Nat.fib 11 = 89 ∧ Nat.fib 15 = 610 ∧
      Nat.fib 19 = 4181 ∧ Nat.fib 23 = 28657 ∧ Nat.fib 27 = 196418 := by
  have f0 : Nat.fib 0 = 0 := Nat.fib_zero
  have f1 : Nat.fib 1 = 1 := Nat.fib_one
  have f2 : Nat.fib 2 = 1 := Nat.fib_two
  have f3 : Nat.fib 3 = 2 := by rw [Nat.fib_add_two, f1, f2]
  have f4 : Nat.fib 4 = 3 := by rw [Nat.fib_add_two, f2, f3]
  have f5 : Nat.fib 5 = 5 := by rw [Nat.fib_add_two, f3, f4]
  have f6 : Nat.fib 6 = 8 := by rw [Nat.fib_add_two, f4, f5]
  have f7 : Nat.fib 7 = 13 := by rw [Nat.fib_add_two, f5, f6]
  have f8 : Nat.fib 8 = 21 := by rw [Nat.fib_add_two, f6, f7]
  have f9 : Nat.fib 9 = 34 := by rw [Nat.fib_add_two, f7, f8]
  have f10 : Nat.fib 10 = 55 := by rw [Nat.fib_add_two, f8, f9]
  have f11 : Nat.fib 11 = 89 := by rw [Nat.fib_add_two, f9, f10]
  have f12 : Nat.fib 12 = 144 := by rw [Nat.fib_add_two, f10, f11]
  have f13 : Nat.fib 13 = 233 := by rw [Nat.fib_add_two, f11, f12]
  have f14 : Nat.fib 14 = 377 := by rw [Nat.fib_add_two, f12, f13]
  have f15 : Nat.fib 15 = 610 := by rw [Nat.fib_add_two, f13, f14]
  have f16 : Nat.fib 16 = 987 := by rw [Nat.fib_add_two, f14, f15]
  have f17 : Nat.fib 17 = 1597 := by rw [Nat.fib_add_two, f15, f16]
  have f18 : Nat.fib 18 = 2584 := by rw [Nat.fib_add_two, f16, f17]
  have f19 : Nat.fib 19 = 4181 := by rw [Nat.fib_add_two, f17, f18]
  have f20 : Nat.fib 20 = 6765 := by rw [Nat.fib_add_two, f18, f19]
  have f21 : Nat.fib 21 = 10946 := by rw [Nat.fib_add_two, f19, f20]
  have f22 : Nat.fib 22 = 17711 := by rw [Nat.fib_add_two, f20, f21]
  have f23 : Nat.fib 23 = 28657 := by rw [Nat.fib_add_two, f21, f22]
  have f24 : Nat.fib 24 = 46368 := by rw [Nat.fib_add_two, f22, f23]
  have f25 : Nat.fib 25 = 75025 := by rw [Nat.fib_add_two, f23, f24]
  have f26 : Nat.fib 26 = 121393 := by rw [Nat.fib_add_two, f24, f25]
  have f27 : Nat.fib 27 = 196418 := by rw [Nat.fib_add_two, f25, f26]
  exact ⟨f3, f7, f11, f15, f19, f23, f27⟩

private lemma lucas_det_vals :
    Nat.lucas 5 = 11 ∧ Nat.lucas 9 = 76 ∧ Nat.lucas 13 = 521 ∧
      Nat.lucas 17 = 3571 ∧ Nat.lucas 21 = 24476 := by
  have l0 : Nat.lucas 0 = 2 := Nat.lucas_zero
  have l1 : Nat.lucas 1 = 1 := Nat.lucas_one
  have l2 : Nat.lucas 2 = 3 := Nat.lucas_two
  have l3 : Nat.lucas 3 = 4 := by rw [Nat.lucas_add_two, l1, l2]
  have l4 : Nat.lucas 4 = 7 := by rw [Nat.lucas_add_two, l2, l3]
  have l5 : Nat.lucas 5 = 11 := by rw [Nat.lucas_add_two, l3, l4]
  have l6 : Nat.lucas 6 = 18 := by rw [Nat.lucas_add_two, l4, l5]
  have l7 : Nat.lucas 7 = 29 := by rw [Nat.lucas_add_two, l5, l6]
  have l8 : Nat.lucas 8 = 47 := by rw [Nat.lucas_add_two, l6, l7]
  have l9 : Nat.lucas 9 = 76 := by rw [Nat.lucas_add_two, l7, l8]
  have l10 : Nat.lucas 10 = 123 := by rw [Nat.lucas_add_two, l8, l9]
  have l11 : Nat.lucas 11 = 199 := by rw [Nat.lucas_add_two, l9, l10]
  have l12 : Nat.lucas 12 = 322 := by rw [Nat.lucas_add_two, l10, l11]
  have l13 : Nat.lucas 13 = 521 := by rw [Nat.lucas_add_two, l11, l12]
  have l14 : Nat.lucas 14 = 843 := by rw [Nat.lucas_add_two, l12, l13]
  have l15 : Nat.lucas 15 = 1364 := by rw [Nat.lucas_add_two, l13, l14]
  have l16 : Nat.lucas 16 = 2207 := by rw [Nat.lucas_add_two, l14, l15]
  have l17 : Nat.lucas 17 = 3571 := by rw [Nat.lucas_add_two, l15, l16]
  have l18 : Nat.lucas 18 = 5778 := by rw [Nat.lucas_add_two, l16, l17]
  have l19 : Nat.lucas 19 = 9349 := by rw [Nat.lucas_add_two, l17, l18]
  have l20 : Nat.lucas 20 = 15127 := by rw [Nat.lucas_add_two, l18, l19]
  have l21 : Nat.lucas 21 = 24476 := by rw [Nat.lucas_add_two, l19, l20]
  exact ⟨l5, l9, l13, l17, l21⟩

/-- Concrete determinant sequence for `A_n` (`n = 1..5`): `3, 30, 412, 5696, 78272`. -/
theorem batailleMatrix_det_examples :
    (batailleMatrix ℚ 1).det = 3 ∧ (batailleMatrix ℚ 2).det = 30 ∧
      (batailleMatrix ℚ 3).det = 412 ∧ (batailleMatrix ℚ 4).det = 5696 ∧
      (batailleMatrix ℚ 5).det = 78272 := by
  have ⟨l5, l9, l13, l17, l21⟩ := lucas_det_vals
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [batailleMatrix_det (by omega), l5]; norm_num
  · rw [batailleMatrix_det (by omega), l9]; norm_num
  · rw [batailleMatrix_det (by omega), l13]; norm_num
  · rw [batailleMatrix_det (by omega), l17]; norm_num
  · rw [batailleMatrix_det (by omega), l21]; norm_num

/-- Concrete trace sequence for `A_n` (`n = 1..6`): `3, 17, 107, 718, 4900, 33558`. -/
theorem batailleMatrix_trace_examples :
    (batailleMatrix ℚ 1).trace = 3 ∧ (batailleMatrix ℚ 2).trace = 17 ∧
      (batailleMatrix ℚ 3).trace = 107 ∧ (batailleMatrix ℚ 4).trace = 718 ∧
      (batailleMatrix ℚ 5).trace = 4900 ∧ (batailleMatrix ℚ 6).trace = 33558 := by
  have ⟨f3, f7, f11, f15, f19, f23, f27⟩ := fib_seq_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [batailleMatrix_trace (by omega), f7, f3]; norm_num
  · rw [batailleMatrix_trace (by omega), f11, f7]; norm_num
  · rw [batailleMatrix_trace (by omega), f15, f11]; norm_num
  · rw [batailleMatrix_trace (by omega), f19, f15]; norm_num
  · rw [batailleMatrix_trace (by omega), f23, f19]; norm_num
  · rw [batailleMatrix_trace (by omega), f27, f23]; norm_num

/-- Concrete simple-eigenvalue sequence for `A_n` (`n = 1..6`):
`3, 15, 103, 712, 4892, 33548`. -/
theorem batailleEigenvalue₂_examples :
    batailleEigenvalue₂ ℚ 1 = 3 ∧ batailleEigenvalue₂ ℚ 2 = 15 ∧
      batailleEigenvalue₂ ℚ 3 = 103 ∧ batailleEigenvalue₂ ℚ 4 = 712 ∧
      batailleEigenvalue₂ ℚ 5 = 4892 ∧ batailleEigenvalue₂ ℚ 6 = 33548 := by
  have ⟨f3, f7, f11, f15, f19, f23, f27⟩ := fib_seq_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [batailleEigenvalue₂_def, f7, f3]; norm_num
  · rw [batailleEigenvalue₂_def, f11, f7]; norm_num
  · rw [batailleEigenvalue₂_def, f15, f11]; norm_num
  · rw [batailleEigenvalue₂_def, f19, f15]; norm_num
  · rw [batailleEigenvalue₂_def, f23, f19]; norm_num
  · rw [batailleEigenvalue₂_def, f27, f23]; norm_num

end ConcreteChecks

end Papers.arxiv_2601_12644
