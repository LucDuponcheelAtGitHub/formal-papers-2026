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

public import Papers.arxiv_2601_12644.Preliminaries
public import Papers.arxiv_2601_12644.RankOneMatrix

/-!
# General Case: Matrices with Products of `k`-Fibonacci and `k`-Lucas Numbers

This file formalizes Section 4 of `arXiv:2601.12644v2`, studying the
`n × n` matrix family `A_{k, n}` whose diagonal entries are `F_{k, 2i - 1} * L_{k, 2i}` and
whose off-diagonal entries are `F_{k, 2j} * L_{k, 2j - 1}`, together with its associated
directed multigraph `G_{A_{k, n}}`.

## Main declarations

* **Definitions**: `Papers.arxiv_2601_12644.fibLucasOffVecNat`,
  `Papers.arxiv_2601_12644.fibLucasOffVec`, `Papers.arxiv_2601_12644.fibLucasMatrixNat`,
  `Papers.arxiv_2601_12644.fibLucasMatrix`, `Papers.arxiv_2601_12644.fibLucasRankOne`,
  `Papers.arxiv_2601_12644.fibLucasGraph`, `Papers.arxiv_2601_12644.fibLucasEigenvalue₂`.
* **Decomposition**: `Papers.arxiv_2601_12644.fibLucasMatrix_eq_two_smul_one_add_vecMulVec`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_eq_rankOne_add_two_smul_one`.
* **Determinant**: `Papers.arxiv_2601_12644.fibLucasMatrix_det_eq_mul_sum`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_det`.
* **Trace**: `Papers.arxiv_2601_12644.fibLucasMatrix_trace_eq_sum`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_trace`.
* **Spectrum, spectral radius, and energy**:
  `Papers.arxiv_2601_12644.fibLucasMatrix_charpoly`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_charpoly_field`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_det_sub_smul`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_rootMultiplicity_two`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_rootMultiplicity_eigenvalue₂`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_two_ne_eigenvalue₂`,
  `Papers.arxiv_2601_12644.mem_spectrum_fibLucasMatrix_iff`,
  `Papers.arxiv_2601_12644.spectrum_fibLucasMatrix_eq`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_realSpectralRadius`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_realSpectralRadius_eq`,
  `Papers.arxiv_2601_12644.fibLucasGraph_spectralRadius`,
  `Papers.arxiv_2601_12644.fibLucasGraph_energy`,
  `Papers.arxiv_2601_12644.fibLucasGraph_energy_eq_trace`.
* **Powers**: `Papers.arxiv_2601_12644.fibLucasRankOne_pow`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_pow_ring`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_pow`.
* **Inverse**: `Papers.arxiv_2601_12644.isUnit_fibLucasMatrix`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_inv`,
  `Papers.arxiv_2601_12644.fibLucasMatrix_mul_inv`,
  `Papers.arxiv_2601_12644.inv_mul_fibLucasMatrix`.

* **Concrete numerical checks**: `Papers.arxiv_2601_12644.det_kTwo_examples`,
  `Papers.arxiv_2601_12644.det_nOne_examples`, `Papers.arxiv_2601_12644.det_table_examples`,
  `Papers.arxiv_2601_12644.trace_kTwo_examples`, `Papers.arxiv_2601_12644.trace_table_examples`,
  `Papers.arxiv_2601_12644.eigenvalue₂_kTwo_examples`,
  `Papers.arxiv_2601_12644.eigenvalue₂_table_examples`.

## Source correspondence

Formalizes Section 4 of `main.tex`
(`arXiv:2601.12644v2`):
* Definition of `A_{k, n}` (lines 893–900): `fibLucasMatrixNat`, `fibLucasMatrix`.
* Determinant (`\label{detgen}`, Table 1 at lines 949–962): `fibLucasMatrix_det_eq_mul_sum`,
  `fibLucasMatrix_det`, `det_kTwo_examples`, `det_nOne_examples`, `det_table_examples`.
* Trace (`\label{tracegen}`, Table 1 at lines 1022–1035): `fibLucasMatrix_trace_eq_sum`,
  `fibLucasMatrix_trace`, `trace_kTwo_examples`, `trace_table_examples`.
* Eigenvalues, spectral radius, and graph energy (`\label{eigegen}`, Table 1 at lines 1110–1122,
  and corollaries, lines 1042–1150; note the source text writes `G_{A_n}` on line 1141 for
  `G_{A_{k, n}}`): `fibLucasEigenvalue₂`, `fibLucasGraph`, `mem_spectrum_fibLucasMatrix_iff`,
  `spectrum_fibLucasMatrix_eq`, `fibLucasMatrix_rootMultiplicity_two`,
  `fibLucasMatrix_rootMultiplicity_eigenvalue₂`, `fibLucasMatrix_realSpectralRadius`,
  `fibLucasMatrix_realSpectralRadius_eq`, `fibLucasGraph_spectralRadius`, `fibLucasGraph_energy`,
  `fibLucasGraph_energy_eq_trace`, `eigenvalue₂_kTwo_examples`, `eigenvalue₂_table_examples`.
* Powers (`\label{decomp}`, lines 1157–1235):
  `fibLucasMatrix_eq_rankOne_add_two_smul_one`, `fibLucasRankOne_pow`, `fibLucasMatrix_pow`.
* Inverse:
  `isUnit_fibLucasMatrix`, `fibLucasMatrix_inv`.

## Formalization Notes

* In Section 4.4 (line 1203), the displayed powers formula omits the `+` sign between
  `2^m I_n` and `((λ₂^m - 2^m) / (λ₂ - 2)) · 1 · v^T`; `fibLucasMatrix_pow` formalizes the
  repaired formula matching line 1232 of the proof. See `Errata.lean` and
  `README.md#formalization-notes` for a
  concrete counterexample.
-/

public section

namespace Papers.arxiv_2601_12644

/-! ### 1. Definitions and Basic Entrywise API -/

section Definitions

/-- Natural-number off-diagonal column-weight vector `v_j = F_{k, 2j} * L_{k, 2j - 1}`
(with `1`-based index `j.val + 1`) for the `k`-Fibonacci--`k`-Lucas matrix `A_{k, n}`. -/
def fibLucasOffVecNat (k n : ℕ) : Fin n → ℕ :=
  fun j ↦ kFib k (2 * (j.val + 1)) * kLucas k (2 * (j.val + 1) - 1)

/-- Definitional expansion of `fibLucasOffVecNat`. -/
theorem fibLucasOffVecNat_def (k n : ℕ) :
    fibLucasOffVecNat k n =
      fun j ↦ kFib k (2 * (j.val + 1)) * kLucas k (2 * (j.val + 1) - 1) := by
  rfl

/-- Entrywise evaluation of `fibLucasOffVecNat`. -/
@[simp, grind =]
theorem fibLucasOffVecNat_apply (k n : ℕ) (j : Fin n) :
    fibLucasOffVecNat k n j = kFib k (2 * (j.val + 1)) * kLucas k (2 * (j.val + 1) - 1) := by
  rfl

/-- Off-diagonal column-weight vector `v_j = F_{k, 2j} * L_{k, 2j - 1}` cast into a semiring
`R`. -/
def fibLucasOffVec (R : Type*) [Semiring R] (k n : ℕ) : Fin n → R :=
  fun j ↦ (fibLucasOffVecNat k n j : R)

/-- Definitional expansion of `fibLucasOffVec`. -/
theorem fibLucasOffVec_def (R : Type*) [Semiring R] (k n : ℕ) :
    fibLucasOffVec R k n = fun j ↦ (fibLucasOffVecNat k n j : R) := by
  rfl

/-- Entrywise evaluation of `fibLucasOffVec`. -/
@[simp, grind =]
theorem fibLucasOffVec_apply (R : Type*) [Semiring R] (k n : ℕ) (j : Fin n) :
    fibLucasOffVec R k n j = (fibLucasOffVecNat k n j : R) := by
  rfl

/-- Natural-number `n × n` `k`-Fibonacci--`k`-Lucas matrix `A_{k, n}`, with diagonal entries
`F_{k, 2i - 1} * L_{k, 2i}` and off-diagonal entries `F_{k, 2j} * L_{k, 2j - 1}`. -/
def fibLucasMatrixNat (k n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦
    if i = j then kFib k (2 * (i.val + 1) - 1) * kLucas k (2 * (i.val + 1))
    else kFib k (2 * (j.val + 1)) * kLucas k (2 * (j.val + 1) - 1)

/-- Definitional expansion of `fibLucasMatrixNat`. -/
theorem fibLucasMatrixNat_def (k n : ℕ) :
    fibLucasMatrixNat k n =
      Matrix.of fun i j ↦
        if i = j then kFib k (2 * (i.val + 1) - 1) * kLucas k (2 * (i.val + 1))
        else kFib k (2 * (j.val + 1)) * kLucas k (2 * (j.val + 1) - 1) := by
  rfl

/-- Entrywise evaluation of `fibLucasMatrixNat`. -/
@[simp, grind =]
theorem fibLucasMatrixNat_apply (k n : ℕ) (i j : Fin n) :
    fibLucasMatrixNat k n i j =
      if i = j then kFib k (2 * (i.val + 1) - 1) * kLucas k (2 * (i.val + 1))
      else kFib k (2 * (j.val + 1)) * kLucas k (2 * (j.val + 1) - 1) := by
  rfl

/-- The `n × n` `k`-Fibonacci--`k`-Lucas matrix `A_{k, n}` with entries cast into a semiring
`R`. -/
def fibLucasMatrix (R : Type*) [Semiring R] (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  (fibLucasMatrixNat k n).map (Nat.cast : ℕ → R)

/-- Definitional expansion of `fibLucasMatrix`. -/
theorem fibLucasMatrix_def (R : Type*) [Semiring R] (k n : ℕ) :
    fibLucasMatrix R k n = (fibLucasMatrixNat k n).map (Nat.cast : ℕ → R) := by
  rfl

/-- Entrywise evaluation of `fibLucasMatrix`. -/
@[simp, grind =]
theorem fibLucasMatrix_apply (R : Type*) [Semiring R] (k n : ℕ) (i j : Fin n) :
    fibLucasMatrix R k n i j = (fibLucasMatrixNat k n i j : R) := by
  rfl

/-- Diagonal entry formula for `fibLucasMatrix`. -/
theorem fibLucasMatrix_apply_diag (R : Type*) [Semiring R] (k n : ℕ) (i : Fin n) :
    fibLucasMatrix R k n i i =
      ((kFib k (2 * (i.val + 1) - 1) * kLucas k (2 * (i.val + 1)) : ℕ) : R) := by
  simp

/-- Off-diagonal entry formula for `fibLucasMatrix`. -/
theorem fibLucasMatrix_apply_ne (R : Type*) [Semiring R] (k n : ℕ) {i j : Fin n}
    (hij : i ≠ j) :
    fibLucasMatrix R k n i j = fibLucasOffVec R k n j := by
  simp [hij]

/-- Mapping `fibLucasMatrix R k n` along a semiring homomorphism yields `fibLucasMatrix S k n`. -/
theorem map_fibLucasMatrix {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k n : ℕ) :
    (fibLucasMatrix R k n).map f = fibLucasMatrix S k n := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Rank-one matrix `P = 1 * v^T` in the decomposition `A_{k, n} = P + 2 * I_n`. -/
def fibLucasRankOne (R : Type*) [Semiring R] (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.vecMulVec (fun _ ↦ (1 : R)) (fibLucasOffVec R k n)

/-- Definitional expansion of `fibLucasRankOne`. -/
theorem fibLucasRankOne_def (R : Type*) [Semiring R] (k n : ℕ) :
    fibLucasRankOne R k n = Matrix.vecMulVec (fun _ ↦ (1 : R)) (fibLucasOffVec R k n) := by
  rfl

/-- Entrywise evaluation of `fibLucasRankOne`. -/
@[simp, grind =]
theorem fibLucasRankOne_apply (R : Type*) [Semiring R] (k n : ℕ) (i j : Fin n) :
    fibLucasRankOne R k n i j = fibLucasOffVec R k n j := by
  simp [fibLucasRankOne_def, Matrix.vecMulVec_apply]

/-- The directed multigraph `G_{A_{k, n}}` whose adjacency matrix is `A_{k, n}`. -/
def fibLucasGraph (k n : ℕ) :
    DirectedMultigraph (Fin n) (Σ p : Fin n × Fin n, Fin (fibLucasMatrixNat k n p.1 p.2)) :=
  dirMultigraphOfNatMatrix (fibLucasMatrixNat k n)

/-- Definitional expansion of `fibLucasGraph`. -/
theorem fibLucasGraph_def (k n : ℕ) :
    fibLucasGraph k n = dirMultigraphOfNatMatrix (fibLucasMatrixNat k n) := by
  rfl

/-- Over any semiring `R`, the adjacency matrix of `fibLucasGraph k n` equals
`fibLucasMatrix R k n`. -/
@[simp, grind =]
theorem fibLucasGraph_adjMatrix (R : Type*) [Semiring R] (k n : ℕ) :
    dirMultigraphAdjMatrix R (fibLucasGraph k n) = fibLucasMatrix R k n := by
  rw [fibLucasGraph_def, dirMultigraphAdjMatrix_ofNatMatrix, fibLucasMatrix_def]

/-- Closed-form expression for the simple eigenvalue `λ₂` of `A_{k, n}` over a field `K`:
`(F_{k, 4n + 3} - F_{k, 4n - 1} + F_{k, 5} - 1) / (L_{k, 4} - 2) - n + 1`. -/
def fibLucasEigenvalue₂ (K : Type*) [Field K] (k n : ℕ) : K :=
  ((kFib k (4 * n + 3) : K) - (kFib k (4 * n - 1) : K) + (kFib k 5 : K) - 1) /
      ((kLucas k 4 : K) - 2) -
    (n : K) + 1

/-- Definitional expansion of `fibLucasEigenvalue₂`. -/
theorem fibLucasEigenvalue₂_def (K : Type*) [Field K] (k n : ℕ) :
    fibLucasEigenvalue₂ K k n =
      ((kFib k (4 * n + 3) : K) - (kFib k (4 * n - 1) : K) + (kFib k 5 : K) - 1) /
          ((kLucas k 4 : K) - 2) -
        (n : K) + 1 := by
  rfl

end Definitions

/-! ### 2. Dot-Product Identities and Rank-One Decomposition -/

section Decomposition

private lemma sum_fin_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ j : Fin n, g (j.val + 1) = ∑ j ∈ Finset.Icc 1 n, g j := by
  refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.val + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩)
    (fun a _ b _ h ↦ Fin.ext (Nat.succ.inj h)) ?_ (fun _ _ ↦ rfl)
  intro m hm
  have h1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hn : m ≤ n := (Finset.mem_Icc.mp hm).2
  refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

/-- The sum `v^T · 1` in `ℕ` equals `∑ j ∈ Icc 1 n, F_{k, 2j} * L_{k, 2j - 1}`. -/
theorem dotProduct_ones_fibLucasOffVecNat (k n : ℕ) :
    fibLucasOffVecNat k n ⬝ᵥ (fun _ : Fin n ↦ 1) =
      ∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) := by
  simp only [dotProduct, fibLucasOffVecNat_apply, mul_one]
  exact sum_fin_succ_eq_sum_Icc n (fun j ↦ kFib k (2 * j) * kLucas k (2 * j - 1))

/-- For `k ≥ 1` and `n ≥ 1`, `v^T · 1` is strictly positive in `ℕ`. -/
theorem dotProduct_ones_fibLucasOffVecNat_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    0 < fibLucasOffVecNat k n ⬝ᵥ (fun _ : Fin n ↦ 1) := by
  rw [dotProduct_ones_fibLucasOffVecNat]
  exact sum_kFib_mul_kLucas_pos hk hn

/-- Over any commutative semiring `R`, `v^T · 1` equals
`∑ j ∈ Icc 1 n, (F_{k, 2j} * L_{k, 2j - 1} : R)`. -/
theorem dotProduct_ones_fibLucasOffVec (R : Type*) [CommSemiring R] (k n : ℕ) :
    fibLucasOffVec R k n ⬝ᵥ (fun _ : Fin n ↦ (1 : R)) =
      ∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : R) := by
  simp only [dotProduct, fibLucasOffVec_apply, mul_one]
  have hcast :
      ∑ j : Fin n, (fibLucasOffVecNat k n j : R) =
        ((∑ j : Fin n, fibLucasOffVecNat k n j : ℕ) : R) :=
    (Nat.cast_sum _ _).symm
  rw [hcast]
  have hnat :
      ∑ j : Fin n, fibLucasOffVecNat k n j =
        ∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) := by
    simpa [dotProduct] using dotProduct_ones_fibLucasOffVecNat k n
  rw [hnat, Nat.cast_sum]

/-- Over a characteristic-zero field `K`, for `k ≥ 1` and `n ≥ 1`,
`2 + v^T · 1 = fibLucasEigenvalue₂ K k n`. -/
theorem two_add_dotProduct_ones_fibLucasOffVec_eq {K : Type*} [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (2 : K) + fibLucasOffVec K k n ⬝ᵥ (fun _ : Fin n ↦ (1 : K)) = fibLucasEigenvalue₂ K k n := by
  rw [dotProduct_ones_fibLucasOffVec, sum_kFib_mul_kLucas_eq hk hn, fibLucasEigenvalue₂_def]
  ring

/-- Over a characteristic-zero field `K`, for `k ≥ 1` and `n ≥ 1`, `v^T · 1 ≠ 0`. -/
theorem dotProduct_ones_fibLucasOffVec_ne_zero {K : Type*} [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    fibLucasOffVec K k n ⬝ᵥ (fun _ : Fin n ↦ (1 : K)) ≠ 0 := by
  rw [dotProduct_ones_fibLucasOffVec]
  have hpos : 0 < ∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) :=
    sum_kFib_mul_kLucas_pos hk hn
  have hcast :
      ((∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : K) =
        ∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : K) :=
    Nat.cast_sum _ _
  rw [← hcast]
  exact Nat.cast_ne_zero.mpr hpos.ne'

/-- Over `ℝ`, for `k ≥ 1` and `n ≥ 1`, `0 < v^T · 1`. -/
theorem dotProduct_ones_fibLucasOffVec_pos_real {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    0 < fibLucasOffVec ℝ k n ⬝ᵥ (fun _ : Fin n ↦ (1 : ℝ)) := by
  rw [dotProduct_ones_fibLucasOffVec]
  have hpos : 0 < ∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) :=
    sum_kFib_mul_kLucas_pos hk hn
  have hcast :
      ((∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : ℝ) :=
    Nat.cast_sum _ _
  rw [← hcast]
  exact Nat.cast_pos.mpr hpos

/-- Rank-one-plus-scalar decomposition `A_{k, n} = 2 * I_n + 1 * v^T` over any semiring `R`. -/
theorem fibLucasMatrix_eq_two_smul_one_add_vecMulVec (R : Type*) [Semiring R] (k n : ℕ) :
    fibLucasMatrix R k n =
      (2 : R) • (1 : Matrix (Fin n) (Fin n) R) +
        Matrix.vecMulVec (fun _ ↦ (1 : R)) (fibLucasOffVec R k n) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hid := kFib_two_mul_sub_one_mul_kLucas_two_mul_eq k (Nat.succ_pos i.val)
    have hcast :
        ((kFib k (2 * (i.val + 1) - 1) * kLucas k (2 * (i.val + 1)) : ℕ) : R) =
          (2 : R) + ((kFib k (2 * (i.val + 1)) * kLucas k (2 * (i.val + 1) - 1) : ℕ) : R) := by
      rw [hid, add_comm]
      push_cast
      rfl
    simpa [Matrix.vecMulVec_apply] using hcast
  · simp [hij, Matrix.vecMulVec_apply]

/-- Rank-one-plus-scalar decomposition `A_{k, n} = P + 2 * I_n` over any semiring `R`. -/
theorem fibLucasMatrix_eq_rankOne_add_two_smul_one (R : Type*) [Semiring R] (k n : ℕ) :
    fibLucasMatrix R k n =
      fibLucasRankOne R k n + (2 : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [fibLucasMatrix_eq_two_smul_one_add_vecMulVec, fibLucasRankOne_def, add_comm]

end Decomposition

/-! ### 3. Determinant and Trace -/

section DetAndTrace

/-- Division-free determinant identity for `A_{k, n}` over any commutative ring `R` when
`n ≥ 1`: `det(A_{k, n}) = 2 ^ (n - 1) * (2 + ∑ j ∈ Icc 1 n, F_{k, 2j} * L_{k, 2j - 1})`. -/
theorem fibLucasMatrix_det_eq_mul_sum {R : Type*} [CommRing R] (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (fibLucasMatrix R k n).det =
      (2 : R) ^ (n - 1) *
        (2 + ∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : R)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rw [fibLucasMatrix_eq_two_smul_one_add_vecMulVec, det_smul_one_add_vecMulVec,
    Fintype.card_fin, dotProduct_ones_fibLucasOffVec]

/-- Closed-form determinant of `A_{k, n}` over any characteristic-zero field `K` for `k ≥ 1`
and `n ≥ 1`. -/
theorem fibLucasMatrix_det {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (fibLucasMatrix K k n).det =
      (2 : K) ^ n *
        (1 + (1 / 2 : K) *
          (((kFib k (4 * n + 3) : K) - (kFib k (4 * n - 1) : K) + (kFib k 5 : K) - 1) /
              ((kLucas k 4 : K) - 2) -
            1 - (n : K))) := by
  rw [fibLucasMatrix_det_eq_mul_sum k hn, sum_kFib_mul_kLucas_eq hk hn]
  have hpow : (2 : K) ^ n = (2 : K) ^ (n - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_add, pow_one]
  rw [hpow]
  ring

/-- Direct trace sum for `A_{k, n}` over any semiring `R`. -/
theorem fibLucasMatrix_trace_eq_sum (R : Type*) [Semiring R] (k n : ℕ) :
    (fibLucasMatrix R k n).trace =
      ∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j - 1) * kLucas k (2 * j) : ℕ) : R) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, fibLucasMatrix_apply_diag]
  have hcast :
      ∑ j : Fin n, ((kFib k (2 * (j.val + 1) - 1) * kLucas k (2 * (j.val + 1)) : ℕ) : R) =
        ((∑ j : Fin n, kFib k (2 * (j.val + 1) - 1) * kLucas k (2 * (j.val + 1)) : ℕ) : R) :=
    (Nat.cast_sum _ _).symm
  rw [hcast, sum_fin_succ_eq_sum_Icc n (fun j ↦ kFib k (2 * j - 1) * kLucas k (2 * j)),
    Nat.cast_sum]

/-- Closed-form trace of `A_{k, n}` over any characteristic-zero field `K` for `k ≥ 1` and
`n ≥ 1`. -/
theorem fibLucasMatrix_trace {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (fibLucasMatrix K k n).trace =
      ((kFib k (4 * n + 3) : K) - (kFib k (4 * n - 1) : K) + (kFib k 5 : K) - 1) /
          ((kLucas k 4 : K) - 2) +
        (n : K) - 1 := by
  rw [fibLucasMatrix_trace_eq_sum, sum_kFib_two_mul_sub_one_mul_kLucas_eq hk hn]

end DetAndTrace

/-! ### 4. Characteristic Polynomial, Spectrum, Spectral Radius, and Graph Energy -/

section SpectrumAndEnergy

/-- Characteristic polynomial of `A_{k, n}` over any commutative ring `R` for `n ≥ 1`. -/
theorem fibLucasMatrix_charpoly {R : Type*} [CommRing R] (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (fibLucasMatrix R k n).charpoly =
      (Polynomial.X - Polynomial.C (2 : R)) ^ (n - 1) *
        (Polynomial.X -
          Polynomial.C (2 + ∑ j ∈ Finset.Icc 1 n,
            ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : R))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rw [fibLucasMatrix_eq_two_smul_one_add_vecMulVec, charpoly_smul_one_add_vecMulVec,
    Fintype.card_fin, dotProduct_ones_fibLucasOffVec]

/-- Closed-form characteristic polynomial of `A_{k, n}` over a characteristic-zero field `K` for
`k ≥ 1` and `n ≥ 1`, expressed in terms of `fibLucasEigenvalue₂ K k n`. -/
theorem fibLucasMatrix_charpoly_field {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (fibLucasMatrix K k n).charpoly =
      (Polynomial.X - Polynomial.C (2 : K)) ^ (n - 1) *
        (Polynomial.X - Polynomial.C (fibLucasEigenvalue₂ K k n)) := by
  rw [fibLucasMatrix_charpoly k hn, ← dotProduct_ones_fibLucasOffVec,
    two_add_dotProduct_ones_fibLucasOffVec_eq hk hn]

/-- Determinant of the characteristic pencil `A_{k, n} - lam • 1` over a commutative ring `R`
for `n ≥ 1`. -/
theorem fibLucasMatrix_det_sub_smul {R : Type*} [CommRing R] (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (lam : R) :
    (fibLucasMatrix R k n - lam • (1 : Matrix (Fin n) (Fin n) R)).det =
      -(2 - lam) ^ (n - 1) *
        (lam - (2 + ∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : R))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rw [fibLucasMatrix_eq_two_smul_one_add_vecMulVec, det_smul_one_add_vecMulVec_sub_smul,
    Fintype.card_fin, dotProduct_ones_fibLucasOffVec]

/-- Over a characteristic-zero field `K`, for `k ≥ 1` and `n ≥ 1`, the eigenvalue `2` is
strictly distinct from `fibLucasEigenvalue₂ K k n`. -/
theorem fibLucasMatrix_two_ne_eigenvalue₂ {K : Type*} [Field K] [CharZero K] {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (2 : K) ≠ fibLucasEigenvalue₂ K k n := by
  rw [← two_add_dotProduct_ones_fibLucasOffVec_eq hk hn]
  intro h
  exact dotProduct_ones_fibLucasOffVec_ne_zero hk hn (by linear_combination -h)

/-- Over `ℝ`, for `k ≥ 1` and `n ≥ 1`, `0 < fibLucasEigenvalue₂ ℝ k n`. -/
theorem fibLucasMatrix_eigenvalue₂_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    0 < fibLucasEigenvalue₂ ℝ k n := by
  rw [← two_add_dotProduct_ones_fibLucasOffVec_eq hk hn]
  have hpos := dotProduct_ones_fibLucasOffVec_pos_real hk hn
  linarith

/-- Over any characteristic-zero field `K`, for `k ≥ 1` and `n ≥ 1`,
`fibLucasEigenvalue₂ K k n ≠ 0`. -/
theorem fibLucasMatrix_eigenvalue₂_ne_zero {K : Type*} [Field K] [CharZero K] {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    fibLucasEigenvalue₂ K k n ≠ 0 := by
  rw [← two_add_dotProduct_ones_fibLucasOffVec_eq hk hn]
  have hpos : 0 < 2 + ∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) := by
    omega
  have hcast :
      ((2 + ∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : K) =
        2 + fibLucasOffVec K k n ⬝ᵥ (fun _ ↦ 1) := by
    rw [dotProduct_ones_fibLucasOffVec]
    push_cast
    rfl
  rw [← hcast]
  exact Nat.cast_ne_zero.mpr hpos.ne'

/-- Algebraic multiplicity of `2` as a root of `(fibLucasMatrix K k n).charpoly` is `n - 1`. -/
theorem fibLucasMatrix_rootMultiplicity_two {K : Type*} [Field K] [CharZero K] {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Polynomial.rootMultiplicity (2 : K) (fibLucasMatrix K k n).charpoly = n - 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hne := dotProduct_ones_fibLucasOffVec_ne_zero (K := K) hk hn
  rw [fibLucasMatrix_eq_two_smul_one_add_vecMulVec,
    rootMultiplicity_left_charpoly_smul_one_add_vecMulVec (2 : K) hne, Fintype.card_fin]

/-- Algebraic multiplicity of `fibLucasEigenvalue₂ K k n` as a root of
`(fibLucasMatrix K k n).charpoly` is `1`. -/
theorem fibLucasMatrix_rootMultiplicity_eigenvalue₂ {K : Type*} [Field K] [CharZero K] {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Polynomial.rootMultiplicity (fibLucasEigenvalue₂ K k n)
      (fibLucasMatrix K k n).charpoly = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hne := dotProduct_ones_fibLucasOffVec_ne_zero (K := K) hk hn
  rw [← two_add_dotProduct_ones_fibLucasOffVec_eq hk hn,
    fibLucasMatrix_eq_two_smul_one_add_vecMulVec,
    rootMultiplicity_right_charpoly_smul_one_add_vecMulVec (2 : K) hne]

/-- For `k ≥ 1` and `n ≥ 2`, the eigenvalues (spectrum over `K`) of `A_{k, n}` are precisely
`2` and `fibLucasEigenvalue₂ K k n`. -/
theorem mem_spectrum_fibLucasMatrix_iff {K : Type*} [Field K] [CharZero K] {k n : ℕ}
    (hk : 1 ≤ k) (hn : 2 ≤ n) (μ : K) :
    μ ∈ spectrum K (fibLucasMatrix K k n) ↔ μ = 2 ∨ μ = fibLucasEigenvalue₂ K k n := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [← two_add_dotProduct_ones_fibLucasOffVec_eq hk (by omega : 1 ≤ n),
    fibLucasMatrix_eq_two_smul_one_add_vecMulVec]
  exact mem_spectrum_smul_one_add_vecMulVec_iff hcard (2 : K) _ _ μ

/-- Set equality characterizing the spectrum of `A_{k, n}` for `k ≥ 1` and `n ≥ 2`. -/
theorem spectrum_fibLucasMatrix_eq {K : Type*} [Field K] [CharZero K] {k n : ℕ}
    (hk : 1 ≤ k) (hn : 2 ≤ n) :
    spectrum K (fibLucasMatrix K k n) = {2, fibLucasEigenvalue₂ K k n} := by
  ext μ
  simp [mem_spectrum_fibLucasMatrix_iff hk hn]

/-- Real spectral radius of `A_{k, n}` for `k ≥ 1` and `n ≥ 1`. -/
theorem fibLucasMatrix_realSpectralRadius {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (fibLucasMatrix ℝ k n).realSpectralRadius = fibLucasEigenvalue₂ ℝ k n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hpos := dotProduct_ones_fibLucasOffVec_pos_real hk hn
  rw [← two_add_dotProduct_ones_fibLucasOffVec_eq hk hn,
    fibLucasMatrix_eq_two_smul_one_add_vecMulVec]
  exact realSpectralRadius_smul_one_add_vecMulVec (by norm_num) hpos.le

/-- Closed-form real spectral radius of `A_{k, n}` for `k ≥ 1` and `n ≥ 2`. -/
theorem fibLucasMatrix_realSpectralRadius_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (fibLucasMatrix ℝ k n).realSpectralRadius =
      ((kFib k (4 * n + 3) : ℝ) - (kFib k (4 * n - 1) : ℝ) + (kFib k 5 : ℝ) - 1) /
          ((kLucas k 4 : ℝ) - 2) -
        (n : ℝ) + 1 := by
  rw [fibLucasMatrix_realSpectralRadius hk (by omega : 1 ≤ n), fibLucasEigenvalue₂_def]

/-- Spectral radius of the directed multigraph `G_{A_{k, n}}` for `k ≥ 1` and `n ≥ 2`, matching
the closed-form expression `fibLucasEigenvalue₂ ℝ k n`. -/
theorem fibLucasGraph_spectralRadius {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    dirMultigraphSpectralRadius (fibLucasGraph k n) =
      ((kFib k (4 * n + 3) : ℝ) - (kFib k (4 * n - 1) : ℝ) + (kFib k 5 : ℝ) - 1) /
          ((kLucas k 4 : ℝ) - 2) -
        (n : ℝ) + 1 := by
  rw [fibLucasGraph_def, dirMultigraphSpectralRadius_ofNatMatrix, ← fibLucasMatrix_def,
    fibLucasMatrix_realSpectralRadius_eq hk hn]

/-- Graph energy of `G_{A_{k, n}}` for `k ≥ 1` and `n ≥ 1`:
`energy(G_{A_{k, n}}) = (F_{k, 4n + 3} - F_{k, 4n - 1} + F_{k, 5} - 1) / (L_{k, 4} - 2) + n - 1`.
-/
theorem fibLucasGraph_energy {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dirMultigraphEnergy (fibLucasGraph k n) =
      ((kFib k (4 * n + 3) : ℝ) - (kFib k (4 * n - 1) : ℝ) + (kFib k 5 : ℝ) - 1) /
          ((kLucas k 4 : ℝ) - 2) +
        (n : ℝ) - 1 := by
  have hsplit : (fibLucasMatrix ℝ k n).charpoly.Splits := by
    rw [fibLucasMatrix_eq_two_smul_one_add_vecMulVec]
    exact splits_charpoly_smul_one_add_vecMulVec (2 : ℝ) _ _
  have hpos := dotProduct_ones_fibLucasOffVec_pos_real hk hn
  rw [fibLucasGraph_def, dirMultigraphEnergy_ofNatMatrix_eq_charpolyEnergy _ hsplit,
    ← fibLucasMatrix_def, fibLucasMatrix_eq_two_smul_one_add_vecMulVec,
    charpolyEnergy_smul_one_add_vecMulVec (by norm_num) hpos.le, Fintype.card_fin,
    dotProduct_ones_fibLucasOffVec, sum_kFib_mul_kLucas_eq hk hn]
  ring

/-- The energy of the directed multigraph `G_{A_{k, n}}` coincides with `Tr(A_{k, n})`. -/
theorem fibLucasGraph_energy_eq_trace {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dirMultigraphEnergy (fibLucasGraph k n) = (fibLucasMatrix ℝ k n).trace := by
  rw [fibLucasGraph_energy hk hn, fibLucasMatrix_trace hk hn]

end SpectrumAndEnergy

/-! ### 5. Powers and Inverse -/

section PowersAndInverse

/-- Rank-one power formula for `P = fibLucasRankOne R k n` over any commutative semiring `R`:
for `m ≥ 1`, `P ^ m = (v^T · 1) ^ (m - 1) • P`. -/
theorem fibLucasRankOne_pow {R : Type*} [CommSemiring R] (k n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (fibLucasRankOne R k n) ^ m =
      (∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : R)) ^ (m - 1) •
        fibLucasRankOne R k n := by
  rw [fibLucasRankOne_def, vecMulVec_pow_of_pos _ _ hm, dotProduct_ones_fibLucasOffVec]

/-- Division-free geometric-sum formula for all natural powers `(fibLucasMatrix R k n) ^ m` over
any commutative semiring `R`. -/
theorem fibLucasMatrix_pow_ring {R : Type*} [CommSemiring R] (k n m : ℕ) :
    (fibLucasMatrix R k n) ^ m =
      (2 : R) ^ m • (1 : Matrix (Fin n) (Fin n) R) +
        (∑ i ∈ Finset.range m,
          (2 + ∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : R)) ^ i *
            (2 : R) ^ (m - 1 - i)) •
          fibLucasRankOne R k n := by
  rw [fibLucasMatrix_eq_two_smul_one_add_vecMulVec, smul_one_add_vecMulVec_pow,
    dotProduct_ones_fibLucasOffVec, fibLucasRankOne_def]

/-- Closed-form matrix power formula over any characteristic-zero field `K` for `k ≥ 1`, `n ≥ 1`,
and `m : ℕ`:
`A_{k, n} ^ m = 2 ^ m • I_n + ((λ₂ ^ m - 2 ^ m) / (λ₂ - 2)) • P`. -/
theorem fibLucasMatrix_pow {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) (m : ℕ) :
    (fibLucasMatrix K k n) ^ m =
      (2 : K) ^ m • (1 : Matrix (Fin n) (Fin n) K) +
        ((fibLucasEigenvalue₂ K k n ^ m - (2 : K) ^ m) / (fibLucasEigenvalue₂ K k n - 2)) •
          fibLucasRankOne K k n := by
  have hne := dotProduct_ones_fibLucasOffVec_ne_zero (K := K) hk hn
  have hlam : fibLucasEigenvalue₂ K k n =
      (2 : K) + fibLucasOffVec K k n ⬝ᵥ (fun _ ↦ (1 : K)) :=
    (two_add_dotProduct_ones_fibLucasOffVec_eq hk hn).symm
  rw [fibLucasMatrix_eq_two_smul_one_add_vecMulVec, smul_one_add_vecMulVec_pow_eq_div _ hne,
    hlam, add_sub_cancel_left, fibLucasRankOne_def]

/-- Invertibility of `A_{k, n}` over any characteristic-zero field `K` for `k ≥ 1` and
`n ≥ 1`. -/
theorem isUnit_fibLucasMatrix {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    IsUnit (fibLucasMatrix K k n) := by
  have hc : (2 : K) ≠ 0 := by norm_num
  have hlam : (2 : K) + fibLucasOffVec K k n ⬝ᵥ (fun _ ↦ (1 : K)) ≠ 0 := by
    rw [two_add_dotProduct_ones_fibLucasOffVec_eq hk hn]
    exact fibLucasMatrix_eigenvalue₂_ne_zero hk hn
  rw [fibLucasMatrix_eq_two_smul_one_add_vecMulVec]
  exact isUnit_smul_one_add_vecMulVec hc hlam

/-- Closed-form Sherman--Morrison inverse of `A_{k, n}` over any characteristic-zero field `K` for
`k ≥ 1` and `n ≥ 1`:
`A_{k, n}⁻¹ = (1 / 2) • I_n - (1 / (2 * λ₂)) • 1 * v^T`. -/
theorem fibLucasMatrix_inv {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (fibLucasMatrix K k n)⁻¹ =
      (2 : K)⁻¹ • (1 : Matrix (Fin n) (Fin n) K) -
        (2 * fibLucasEigenvalue₂ K k n)⁻¹ • fibLucasRankOne K k n := by
  have hc : (2 : K) ≠ 0 := by norm_num
  have hlam : (2 : K) + fibLucasOffVec K k n ⬝ᵥ (fun _ ↦ (1 : K)) ≠ 0 := by
    rw [two_add_dotProduct_ones_fibLucasOffVec_eq hk hn]
    exact fibLucasMatrix_eigenvalue₂_ne_zero hk hn
  rw [fibLucasMatrix_eq_two_smul_one_add_vecMulVec, inv_smul_one_add_vecMulVec hc hlam,
    two_add_dotProduct_ones_fibLucasOffVec_eq hk hn, fibLucasRankOne_def]

/-- Right inverse identity `A_{k, n} * A_{k, n}⁻¹ = 1` over a characteristic-zero field `K`. -/
theorem fibLucasMatrix_mul_inv {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    fibLucasMatrix K k n * (fibLucasMatrix K k n)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fibLucasMatrix hk hn))

/-- Left inverse identity `A_{k, n}⁻¹ * A_{k, n} = 1` over a characteristic-zero field `K`. -/
theorem inv_mul_fibLucasMatrix {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (fibLucasMatrix K k n)⁻¹ * fibLucasMatrix K k n = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fibLucasMatrix hk hn))

end PowersAndInverse

/-! ### 6. Concrete Numerical Table Checks (Section 4 Tables) -/

section ConcreteChecks

private def fibPair (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := fibPair k n
    (p.2, k * p.2 + p.1)

private lemma fibPair_eq (k n : ℕ) : fibPair k n = (kFib k n, kFib k (n + 1)) := by
  induction n with
  | zero => simp [fibPair]
  | succ n ih => simp [fibPair, ih, kFib_add_two]

private def lucasPair (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2, k)
  | n + 1 =>
    let p := lucasPair k n
    (p.2, k * p.2 + p.1)

private lemma lucasPair_eq (k n : ℕ) : lucasPair k n = (kLucas k n, kLucas k (n + 1)) := by
  induction n with
  | zero => simp [lucasPair]
  | succ n ih => simp [lucasPair, ih, kLucas_add_two]

private def offSumFast (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    offSumFast k n + (fibPair k (2 * (n + 1))).1 * (lucasPair k (2 * (n + 1) - 1)).1

private lemma offSumFast_eq (k n : ℕ) :
    offSumFast k n = ∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) := by
  induction n with
  | zero => simp [offSumFast]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [offSumFast, ih, hIcc, Finset.sum_insert (by simp), add_comm]
    simp [congrArg Prod.fst (fibPair_eq k _), congrArg Prod.fst (lucasPair_eq k _)]

private lemma fibLucasMatrix_det_eq_offSum (k n : ℕ) (hn : 1 ≤ n) :
    (fibLucasMatrix ℚ k n).det = ((2 ^ (n - 1) * (2 + offSumFast k n) : ℕ) : ℚ) := by
  rw [fibLucasMatrix_det_eq_mul_sum k hn]
  have hcast :
      ∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : ℚ) =
        ((∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : ℚ) :=
    (Nat.cast_sum _ _).symm
  rw [hcast, ← offSumFast_eq]
  push_cast
  rfl

private lemma fibLucasMatrix_trace_eq_offSum (k n : ℕ) :
    (fibLucasMatrix ℚ k n).trace = ((2 * n + offSumFast k n : ℕ) : ℚ) := by
  rw [fibLucasMatrix_trace_eq_sum]
  have hsum :
      ∑ j ∈ Finset.Icc 1 n, kFib k (2 * j - 1) * kLucas k (2 * j) =
        ∑ j ∈ Finset.Icc 1 n, (kFib k (2 * j) * kLucas k (2 * j - 1) + 2) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact kFib_two_mul_sub_one_mul_kLucas_two_mul_eq k (Finset.mem_Icc.mp hj).1
  have hsum' :
      ∑ j ∈ Finset.Icc 1 n, kFib k (2 * j - 1) * kLucas k (2 * j) =
        2 * n + offSumFast k n := by
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      smul_eq_mul, offSumFast_eq, add_comm, mul_comm n 2]
  have hcast :
      ∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j - 1) * kLucas k (2 * j) : ℕ) : ℚ) =
        ((∑ j ∈ Finset.Icc 1 n, kFib k (2 * j - 1) * kLucas k (2 * j) : ℕ) : ℚ) :=
    (Nat.cast_sum _ _).symm
  rw [hcast, hsum']

private lemma fibLucasEigenvalue₂_eq_offSum {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    fibLucasEigenvalue₂ ℚ k n = ((2 + offSumFast k n : ℕ) : ℚ) := by
  rw [← two_add_dotProduct_ones_fibLucasOffVec_eq hk hn, dotProduct_ones_fibLucasOffVec]
  have hcast :
      ∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : ℚ) =
        ((∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : ℚ) :=
    (Nat.cast_sum _ _).symm
  rw [hcast, ← offSumFast_eq]
  push_cast
  rfl

/-- Complete Section 4.1 Table 1 determinant check (`main.tex:949-962`) across `k = 2..6`. -/
theorem det_table_examples :
    [1, 2, 3, 4, 5, 6, 7].map (fun n ↦ (fibLucasMatrix ℚ 2 n).det) =
        [6, 348, 23656, 1607504, 109216736, 7420311232, 504144305280] ∧
      [1, 2, 3, 4, 5, 6, 7].map (fun n ↦ (fibLucasMatrix ℚ 3 n).det) =
        [11, 2398, 570716, 135821824, 32323315136, 7692405726592, 1830663269698880] ∧
      [1, 2, 3, 4, 5, 6].map (fun n ↦ (fibLucasMatrix ℚ 4 n).det) =
        [18, 10980, 7071112, 4553754896, 2932589879072, 1888569667134016] ∧
      [1, 2, 3, 4, 5, 6].map (fun n ↦ (fibLucasMatrix ℚ 5 n).det) =
        [27, 37854, 55039708, 80027590016, 116359895748032, 169186968307348864] ∧
      [1, 2, 3, 4, 5, 6].map (fun n ↦ (fibLucasMatrix ℚ 6 n).det) =
        [38, 106780, 307953512, 888137513296, 2561387356578272, 7387037583821822656] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    rw [fibLucasMatrix_det_eq_offSum _ _ (by omega)]
    norm_cast

/-- Table 1 determinant check for `k = 2, n = 1, 2, 3`: `6, 348, 23656`. -/
theorem det_kTwo_examples :
    (fibLucasMatrix ℚ 2 1).det = 6 ∧
      (fibLucasMatrix ℚ 2 2).det = 348 ∧
      (fibLucasMatrix ℚ 2 3).det = 23656 := by
  have h := det_table_examples.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Table 1 determinant check at `n = 1` for `k = 3, 4, 5, 6`: `11, 18, 27, 38`. -/
theorem det_nOne_examples :
    (fibLucasMatrix ℚ 3 1).det = 11 ∧ (fibLucasMatrix ℚ 4 1).det = 18 ∧
      (fibLucasMatrix ℚ 5 1).det = 27 ∧ (fibLucasMatrix ℚ 6 1).det = 38 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [fibLucasMatrix_det_eq_offSum _ _ le_rfl]
      norm_cast

/-- Complete Section 4.2 Table 1 trace check (`main.tex:1022-1035`) across `k = 2..6`. -/
theorem trace_table_examples :
    [1, 2, 3, 4, 5, 6, 7].map (fun n ↦ (fibLucasMatrix ℚ 2 n).trace) =
        [6, 176, 5918, 200944, 6826054, 231884736, 7877254782] ∧
      [1, 2, 3, 4, 5, 6, 7].map (fun n ↦ (fibLucasMatrix ℚ 3 n).trace) =
        [11, 1201, 142683, 16977734, 2020207204, 240387678966, 28604113589057] ∧
      [1, 2, 3, 4, 5, 6].map (fun n ↦ (fibLucasMatrix ℚ 4 n).trace) =
        [18, 5492, 1767782, 569219368, 183286867450, 59017802097948] ∧
      [1, 2, 3, 4, 5, 6].map (fun n ↦ (fibLucasMatrix ℚ 5 n).trace) =
        [27, 18929, 13759931, 10003448758, 7272493484260, 5287092759604662] ∧
      [1, 2, 3, 4, 5].map (fun n ↦ (fibLucasMatrix ℚ 6 n).trace) =
        [38, 53392, 76988382, 111017189168, 160086709786150] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    rw [fibLucasMatrix_trace_eq_offSum]
    norm_cast

/-- Table 1 trace check for `k = 2, n = 1, 2, 3`: `6, 176, 5918`. -/
theorem trace_kTwo_examples :
    (fibLucasMatrix ℚ 2 1).trace = 6 ∧
      (fibLucasMatrix ℚ 2 2).trace = 176 ∧
      (fibLucasMatrix ℚ 2 3).trace = 5918 := by
  have h := trace_table_examples.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Complete Section 4.3 Table 1 simple-eigenvalue check (`main.tex:1110-1122`) across
`k = 2..6`. -/
theorem eigenvalue₂_table_examples :
    [1, 2, 3, 4, 5, 6, 7].map (fun n ↦ fibLucasEigenvalue₂ ℚ 2 n) =
        [6, 174, 5914, 200938, 6826046, 231884726, 7877254770] ∧
      [1, 2, 3, 4, 5, 6, 7].map (fun n ↦ fibLucasEigenvalue₂ ℚ 3 n) =
        [11, 1199, 142679, 16977728, 2020207196, 240387678956, 28604113589045] ∧
      [1, 2, 3, 4, 5, 6].map (fun n ↦ fibLucasEigenvalue₂ ℚ 4 n) =
        [18, 5490, 1767778, 569219362, 183286867442, 59017802097938] ∧
      [1, 2, 3, 4, 5, 6].map (fun n ↦ fibLucasEigenvalue₂ ℚ 5 n) =
        [27, 18927, 13759927, 10003448752, 7272493484252, 5287092759604652] ∧
      [1, 2, 3, 4, 5].map (fun n ↦ fibLucasEigenvalue₂ ℚ 6 n) =
        [38, 53390, 76988378, 111017189162, 160086709786142] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    rw [fibLucasEigenvalue₂_eq_offSum (by omega) (by omega)]
    norm_cast

/-- Table 1 simple-eigenvalue check for `k = 2, n = 1, 2, 3`: `6, 174, 5914`. -/
theorem eigenvalue₂_kTwo_examples :
    fibLucasEigenvalue₂ ℚ 2 1 = 6 ∧
      fibLucasEigenvalue₂ ℚ 2 2 = 174 ∧
      fibLucasEigenvalue₂ ℚ 2 3 = 5914 := by
  have h := eigenvalue₂_table_examples.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end ConcreteChecks

end Papers.arxiv_2601_12644
