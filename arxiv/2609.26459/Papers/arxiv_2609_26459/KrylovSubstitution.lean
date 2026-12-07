module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Operator-Substitution Invariance, Constructive Arnoldi/Lanczos, and Rayleigh--Ritz Residuals

Exact-arithmetic operator-substitution invariance for Krylov eigensolvers, constructive matrix-free
Arnoldi/Lanczos iterations, non-breakdown from distinct eigenvalues, and Rayleigh--Ritz residual
identities:

1. **Operator-substitution invariance**: Pointwise equality `∀ v, T₁ v = T₂ v` preserves powers,
   polynomials, `krylovSubspace`, and `krylovSubmodule`; equality with `A.toEuclideanLin` identifies
   them with matrix powers/polynomials. `IsMatvecArnoldi` is substitution-invariant and matches
   `Matrix.IsArnoldiDecomp` when `∀ v, mv v = A *ᵥ v`.
2. **Constructive Arnoldi/Lanczos & non-breakdown**: Gram--Schmidt recursion (`arnoldiBasis`,
   `arnoldiResidualVec`, `arnoldiSubdiag`, `arnoldiHessenberg`, `arnoldiQ`, `arnoldiH`,
   `arnoldiBreakdownStep`) is substitution-invariant, yields orthonormal bases and
   `Matrix.IsArnoldiDecomp`, reduces to symmetric tridiagonal three-term Lanczos recurrences under
   symmetry, and avoids prior breakdown whenever Krylov iterates are linearly independent (in
   particular when `A` has `k` distinct eigenvalues).
3. **Rayleigh--Ritz residuals**: Exact formula `‖WithLp.toLp 2 (A *ᵥ (Q *ᵥ y) - θ • (Q *ᵥ y))‖ =
   |h_sub| * |y ⟨k - 1, _⟩| * ‖q_next‖`, Ritz substitution invariance (`IsHermitian.eigenvalues₀`),
   and a `Fin 3` symmetric Toeplitz witness.

## Main declarations

- `end_pow_apply_congr`, `end_aeval_apply_congr`, `end_krylovSubspace_congr`,
  `end_krylovSubmodule_congr`, `end_pow_apply_eq_toEuclideanLin`,
  `end_aeval_apply_eq_toEuclideanLin`, `end_krylovSubspace_eq_toEuclideanLin`,
  `end_krylovSubmodule_eq_toEuclideanLin`.
- `iterate_congr`, `iterate_eq_pow_mulVec`, `IsMatvecArnoldi`, `isMatvecArnoldi_congr`,
  `isMatvecArnoldi_iff_isArnoldiDecomp`, `arnoldiBasis`, `arnoldiResidualVec`, `arnoldiSubdiag`,
  `arnoldiHessenberg`, `arnoldiQ`, `arnoldiH`, `arnoldiBreakdownStep`, `arnoldiBasis_congr`,
  `arnoldiSubdiag_congr`, `arnoldiHessenberg_congr`, `arnoldiBreakdownStep_congr`,
  `arnoldiQ_transpose_mul_self`, `arnoldiQ_transpose_mulVec_next`, `isMatvecArnoldi_arnoldi`,
  `isArnoldiDecomp_arnoldi`, `arnoldiH_isSymm_of_isSymmetric`,
  `arnoldiH_tridiagonal_of_isSymmetric`, `arnoldiH_isSymm_and_tridiagonal_of_isSymm`,
  `lanczos_three_term_recurrence`, `arnoldiSubdiag_ne_zero_of_linearIndependent_iterate`,
  `arnoldiSubdiag_ne_zero_of_distinct_eigenvalues`.
- `isArnoldiDecomp_ritzVec_sub_smul_eq`, `isArnoldiDecomp_norm_ritzVec_sub_smul_eq`,
  `isArnoldiDecomp_mulVec_ritzVec_eq_of_subdiag_eq_zero`, `norm_mulVec_of_transpose_mul_self`,
  `ritz_substitution_invariant`, `symmetric_ritz_substitution_invariant`, `topRitzBasisMatrix`,
  `topRitzBasisMatrix_transpose_mul_self`, `matvecCols`, `iterate_matvecCols_congr`,
  `iterate_matvecCols_eq_pow_mul`, `range_iterate_matvecCols_congr`,
  `range_iterate_matvecCols_eq_pow_mul`, `symmetric_galerkin_subspace_ritz_invariant`,
  `exists_fin_three_symmetric_krylov_substitution_witness`.

## Source correspondence

- `fft_kld.tex`: Sections 1–4 (`lines 94–98`, `131–136`, Section 2 `147–158`, Section 3
  `319–326`, Section 4 `496–506`, `517–521`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix Polynomial
open scoped Matrix

/-! ### 1. Exact-arithmetic operator-substitution invariance -/

section EndInvariance

section Semiring
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
/-- If `∀ v, T₁ v = T₂ v`, their powers agree at every `v₀`. -/
theorem end_pow_apply_congr {T₁ T₂ : Module.End R M} (h : ∀ v, T₁ v = T₂ v) (j : ℕ) (v₀ : M) :
    (T₁ ^ j) v₀ = (T₂ ^ j) v₀ := by rw [LinearMap.ext h]
/-- Pointwise-equal endomorphisms generate identical order-`k` Krylov subspaces. -/
theorem end_krylovSubspace_congr {T₁ T₂ : Module.End R M} (h : ∀ v, T₁ v = T₂ v) (v₀ : M)
    (k : ℕ) : T₁.krylovSubspace v₀ k = T₂.krylovSubspace v₀ k := by rw [LinearMap.ext h]
/-- Pointwise-equal endomorphisms generate identical Krylov orbit submodules. -/
theorem end_krylovSubmodule_congr {T₁ T₂ : Module.End R M} (h : ∀ v, T₁ v = T₂ v) (v₀ : M) :
    T₁.krylovSubmodule v₀ = T₂.krylovSubmodule v₀ := by rw [LinearMap.ext h]
end Semiring

section CommSemiring
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
/-- Over a commutative semiring, pointwise-equal endomorphisms evaluate polynomials identically. -/
theorem end_aeval_apply_congr {T₁ T₂ : Module.End R M} (h : ∀ v, T₁ v = T₂ v) (p : R[X])
    (v₀ : M) : aeval T₁ p v₀ = aeval T₂ p v₀ := by rw [LinearMap.ext h]
end CommSemiring

section Euclidean
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- If `∀ v, T v = A.toEuclideanLin v`, `(T ^ j) v₀ = WithLp.toLp 2 ((A ^ j) *ᵥ v₀.ofLp)`. -/
theorem end_pow_apply_eq_toEuclideanLin {T : Module.End ℝ (EuclideanSpace ℝ I)} {A : Matrix I I ℝ}
    (h : ∀ v, T v = A.toEuclideanLin v) (j : ℕ) (v₀ : EuclideanSpace ℝ I) :
    (T ^ j) v₀ = WithLp.toLp 2 ((A ^ j) *ᵥ v₀.ofLp) := by
  rw [LinearMap.ext h]
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', ← Matrix.mulVec_mulVec]; rfl
/-- If `∀ v, T v = A.toEuclideanLin v`,
`aeval T p v₀ = WithLp.toLp 2 ((aeval A p) *ᵥ v₀.ofLp)`. -/
theorem end_aeval_apply_eq_toEuclideanLin {T : Module.End ℝ (EuclideanSpace ℝ I)} {A : Matrix I I ℝ}
    (h : ∀ v, T v = A.toEuclideanLin v) (p : ℝ[X]) (v₀ : EuclideanSpace ℝ I) :
    aeval T p v₀ = WithLp.toLp 2 ((aeval A p) *ᵥ v₀.ofLp) := by
  rw [LinearMap.ext h, Matrix.aeval_toEuclideanLin_eq]; rfl
/-- If `∀ v, T v = A.toEuclideanLin v`, `T.krylovSubspace v₀ k` agrees with `A.toEuclideanLin`. -/
theorem end_krylovSubspace_eq_toEuclideanLin {T : Module.End ℝ (EuclideanSpace ℝ I)}
    {A : Matrix I I ℝ} (h : ∀ v, T v = A.toEuclideanLin v) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    T.krylovSubspace v₀ k = Module.End.krylovSubspace A.toEuclideanLin v₀ k :=
  end_krylovSubspace_congr h v₀ k
/-- If `∀ v, T v = A.toEuclideanLin v`, `T.krylovSubmodule v₀` agrees with `A.toEuclideanLin`. -/
theorem end_krylovSubmodule_eq_toEuclideanLin {T : Module.End ℝ (EuclideanSpace ℝ I)}
    {A : Matrix I I ℝ} (h : ∀ v, T v = A.toEuclideanLin v) (v₀ : EuclideanSpace ℝ I) :
    T.krylovSubmodule v₀ = Module.End.krylovSubmodule A.toEuclideanLin v₀ :=
  end_krylovSubmodule_congr h v₀
end Euclidean
end EndInvariance
open scoped InnerProductSpace
section MatvecArnoldi
variable {I : Type*}
/-- Pointwise-equal matrix-vector maps produce identical iterated sequences `mv^[j] v₀`. -/
theorem iterate_congr {mv₁ mv₂ : (I → ℝ) → (I → ℝ)} (h : ∀ v, mv₁ v = mv₂ v) (j : ℕ)
    (v₀ : I → ℝ) : mv₁^[j] v₀ = mv₂^[j] v₀ := by rw [funext h]
/-- If `∀ v, mv v = A *ᵥ v`, then `mv^[j] v₀ = (A ^ j) *ᵥ v₀`. -/
theorem iterate_eq_pow_mulVec [Fintype I] [DecidableEq I] {mv : (I → ℝ) → (I → ℝ)}
    {A : Matrix I I ℝ} (h : ∀ v, mv v = A *ᵥ v) (j : ℕ) (v₀ : I → ℝ) :
    mv^[j] v₀ = (A ^ j) *ᵥ v₀ := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, h, pow_succ', ← mulVec_mulVec]

variable [Fintype I]
/-- Matrix-free `k`-step Arnoldi decomposition defined solely via `mv : (I → ℝ) → (I → ℝ)`. -/
@[expose] def IsMatvecArnoldi (mv : (I → ℝ) → (I → ℝ)) {k : ℕ} (Q : Matrix I (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (h_sub : ℝ) (q_next : EuclideanSpace ℝ I) : Prop :=
  Qᵀ * Q = 1 ∧ Qᵀ *ᵥ q_next.ofLp = 0 ∧ (‖q_next‖ = 0 ∨ ‖q_next‖ = 1) ∧
    H.IsUpperHessenberg ∧ ∀ j : Fin k, mv (fun i ↦ Q i j) =
      (fun i ↦ (Q * H) i j) + if (j : ℕ) + 1 = k then h_sub • q_next.ofLp else 0
/-- Definitional expansion of `Matrix.IsMatvecArnoldi`. -/
theorem isMatvecArnoldi_def (mv : (I → ℝ) → (I → ℝ)) {k : ℕ} (Q : Matrix I (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (h_sub : ℝ) (q_next : EuclideanSpace ℝ I) :
    IsMatvecArnoldi mv Q H h_sub q_next ↔ Qᵀ * Q = 1 ∧ Qᵀ *ᵥ q_next.ofLp = 0 ∧
      (‖q_next‖ = 0 ∨ ‖q_next‖ = 1) ∧ H.IsUpperHessenberg ∧ ∀ j : Fin k, mv (fun i ↦ Q i j) =
        (fun i ↦ (Q * H) i j) + if (j : ℕ) + 1 = k then h_sub • q_next.ofLp else 0 := Iff.rfl
@[grind =] theorem isMatvecArnoldi_iff {mv : (I → ℝ) → (I → ℝ)} {k : ℕ}
    {Q : Matrix I (Fin k) ℝ} {H : Matrix (Fin k) (Fin k) ℝ} {h_sub : ℝ}
    {q_next : EuclideanSpace ℝ I} :
    IsMatvecArnoldi mv Q H h_sub q_next ↔ Qᵀ * Q = 1 ∧ Qᵀ *ᵥ q_next.ofLp = 0 ∧
      (‖q_next‖ = 0 ∨ ‖q_next‖ = 1) ∧ H.IsUpperHessenberg ∧ ∀ j : Fin k, mv (fun i ↦ Q i j) =
        (fun i ↦ (Q * H) i j) + if (j : ℕ) + 1 = k then h_sub • q_next.ofLp else 0 := Iff.rfl
/-- **Operator-substitution invariance for Arnoldi decompositions**. -/
theorem isMatvecArnoldi_congr {mv₁ mv₂ : (I → ℝ) → (I → ℝ)} (hmv : ∀ v, mv₁ v = mv₂ v)
    {k : ℕ} {Q : Matrix I (Fin k) ℝ} {H : Matrix (Fin k) (Fin k) ℝ} {h_sub : ℝ}
    {q_next : EuclideanSpace ℝ I} :
    IsMatvecArnoldi mv₁ Q H h_sub q_next ↔ IsMatvecArnoldi mv₂ Q H h_sub q_next := by
  simp only [isMatvecArnoldi_iff, hmv]
/-- **Equivalence of matrix-free and dense Arnoldi decompositions** whenever
`∀ v, mv v = A *ᵥ v`. -/
theorem isMatvecArnoldi_iff_isArnoldiDecomp [DecidableEq I] {mv : (I → ℝ) → (I → ℝ)}
    {A : Matrix I I ℝ} (hmv : ∀ v, mv v = A *ᵥ v) {k : ℕ} {Q : Matrix I (Fin k) ℝ}
    {H : Matrix (Fin k) (Fin k) ℝ} {h_sub : ℝ} {q_next : EuclideanSpace ℝ I} :
    IsMatvecArnoldi mv Q H h_sub q_next ↔ A.IsArnoldiDecomp Q H h_sub q_next := by
  rw [isMatvecArnoldi_iff, isArnoldiDecomp_iff]
  have hQconj : Qᴴ = Qᵀ := by ext i j; simp
  have horth : Qᵀ *ᵥ q_next.ofLp = 0 ↔ Qᴴ.toEuclideanLin q_next = 0 := by
    rw [hQconj]; exact ⟨fun h0 ↦ WithLp.ofLp_injective 2 (by simpa [toLpLin_apply] using h0),
      fun h0 ↦ by simpa [toLpLin_apply] using congr_arg (WithLp.ofLp (p := 2)) h0⟩
  have hmul : (∀ j : Fin k, mv (fun i ↦ Q i j) =
        (fun i ↦ (Q * H) i j) + if (j : ℕ) + 1 = k then h_sub • q_next.ofLp else 0) ↔
      A * Q = Q * H + Matrix.of fun i (j : Fin k) ↦
        if (j : ℕ) + 1 = k then h_sub * q_next.ofLp i else 0 :=
    ⟨fun hcol ↦ by
      ext i j; have hji := congr_fun (hcol j) i; rw [hmv] at hji
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, mulVec, dotProduct,
        Pi.add_apply] at hji ⊢; rw [hji]; split_ifs <;> simp [Pi.smul_apply, smul_eq_mul],
     fun hmat j ↦ by
      ext i; have hij := congr_fun (congr_fun hmat i) j; rw [hmv]
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, mulVec, dotProduct,
        Pi.add_apply] at hij ⊢; rw [hij]; split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]⟩
  rw [← horth, hQconj, ← hmul]
end MatvecArnoldi

/-! ### 2. Constructive matrix-free Arnoldi and Lanczos iteration -/

section ConstructiveArnoldi
variable {I : Type*} [Fintype I]

/-- Constructive Gram--Schmidt Arnoldi basis `q_0, q_1, ...` driven by `mv` and `v₀`. -/
@[expose] noncomputable def arnoldiBasis (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) : ℕ → EuclideanSpace ℝ I
  | 0 => ‖v₀‖⁻¹ • v₀
  | j + 1 =>
    let qj := arnoldiBasis mv v₀ j
    let w := mv qj - (Finset.range (j + 1)).attach.sum fun i ↦
      ⟪mv qj, arnoldiBasis mv v₀ i.1⟫_ℝ • arnoldiBasis mv v₀ i.1
    ‖w‖⁻¹ • w
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self j
  · exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp i.2))
@[simp, grind =] theorem arnoldiBasis_zero (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) : arnoldiBasis mv v₀ 0 = ‖v₀‖⁻¹ • v₀ := by rw [arnoldiBasis]
/-- Unnormalized Gram--Schmidt residual vector `w_j` at step `j` of `Matrix.arnoldiBasis`. -/
@[expose] noncomputable def arnoldiResidualVec (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (j : ℕ) : EuclideanSpace ℝ I :=
  mv (arnoldiBasis mv v₀ j) - ∑ i ∈ Finset.range (j + 1),
    ⟪mv (arnoldiBasis mv v₀ j), arnoldiBasis mv v₀ i⟫_ℝ • arnoldiBasis mv v₀ i
/-- Definitional expansion of `Matrix.arnoldiResidualVec`. -/
theorem arnoldiResidualVec_def (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (j : ℕ) :
    arnoldiResidualVec mv v₀ j = mv (arnoldiBasis mv v₀ j) - ∑ i ∈ Finset.range (j + 1),
      ⟪mv (arnoldiBasis mv v₀ j), arnoldiBasis mv v₀ i⟫_ℝ • arnoldiBasis mv v₀ i := rfl
@[simp, grind =] theorem arnoldiBasis_succ (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (j : ℕ) :
    arnoldiBasis mv v₀ (j + 1) = ‖arnoldiResidualVec mv v₀ j‖⁻¹ • arnoldiResidualVec mv v₀ j := by
  conv_lhs => rw [arnoldiBasis]
  simp only [arnoldiResidualVec_def, Finset.sum_attach (Finset.range (j + 1))
    (fun i ↦ ⟪mv (arnoldiBasis mv v₀ j), arnoldiBasis mv v₀ i⟫_ℝ • arnoldiBasis mv v₀ i)]
/-- Subdiagonal norm `h_{j+1, j} = ‖w_j‖` at step `j` of Arnoldi. -/
@[expose] noncomputable def arnoldiSubdiag (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (j : ℕ) : ℝ := ‖arnoldiResidualVec mv v₀ j‖
/-- Definitional expansion of `Matrix.arnoldiSubdiag`. -/
theorem arnoldiSubdiag_def (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (j : ℕ) :
    arnoldiSubdiag mv v₀ j = ‖arnoldiResidualVec mv v₀ j‖ := rfl
/-- Upper-Hessenberg entry `h_{i, j}` generated by constructive Arnoldi. -/
@[expose] noncomputable def arnoldiHessenberg (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (i j : ℕ) : ℝ :=
  if i ≤ j then ⟪mv (arnoldiBasis mv v₀ j), arnoldiBasis mv v₀ i⟫_ℝ
  else if i = j + 1 then arnoldiSubdiag mv v₀ j else 0
/-- Definitional expansion of `Matrix.arnoldiHessenberg`. -/
theorem arnoldiHessenberg_def (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (i j : ℕ) : arnoldiHessenberg mv v₀ i j = if i ≤ j then
      ⟪mv (arnoldiBasis mv v₀ j), arnoldiBasis mv v₀ i⟫_ℝ
      else if i = j + 1 then arnoldiSubdiag mv v₀ j else 0 := rfl
@[simp, grind =] theorem arnoldiHessenberg_of_le (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) {i j : ℕ} (hij : i ≤ j) :
    arnoldiHessenberg mv v₀ i j = ⟪mv (arnoldiBasis mv v₀ j), arnoldiBasis mv v₀ i⟫_ℝ := by
  simp [arnoldiHessenberg_def, hij]
@[simp, grind =] theorem arnoldiHessenberg_succ_self (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (j : ℕ) :
    arnoldiHessenberg mv v₀ (j + 1) j = arnoldiSubdiag mv v₀ j := by simp [arnoldiHessenberg_def]
@[simp, grind =] theorem arnoldiHessenberg_of_succ_lt (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) {i j : ℕ} (hij : j + 1 < i) : arnoldiHessenberg mv v₀ i j = 0 := by
  simp [arnoldiHessenberg_def, show ¬ i ≤ j by omega, show i ≠ j + 1 by omega]
/-- The `I × Fin k` matrix `Q_k` whose columns are `q_0, ..., q_{k-1}`. -/
@[expose] noncomputable def arnoldiQ (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) : Matrix I (Fin k) ℝ :=
  Matrix.of fun (i : I) (j : Fin k) ↦ arnoldiBasis mv v₀ j i
/-- Definitional expansion of `Matrix.arnoldiQ`. -/
theorem arnoldiQ_def (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    arnoldiQ mv v₀ k = Matrix.of fun (i : I) (j : Fin k) ↦ arnoldiBasis mv v₀ j i := rfl
@[simp, grind =] theorem arnoldiQ_apply (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) (i : I) (j : Fin k) :
    arnoldiQ mv v₀ k i j = arnoldiBasis mv v₀ j i := rfl
/-- The `Fin k × Fin k` upper-Hessenberg Ritz matrix `H_k` generated by `k` steps of Arnoldi. -/
@[expose] noncomputable def arnoldiH (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun (i j : Fin k) ↦ arnoldiHessenberg mv v₀ i j
/-- Definitional expansion of `Matrix.arnoldiH`. -/
theorem arnoldiH_def (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    arnoldiH mv v₀ k = Matrix.of fun (i j : Fin k) ↦ arnoldiHessenberg mv v₀ i j := rfl
@[simp, grind =] theorem arnoldiH_apply (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) (i j : Fin k) :
    arnoldiH mv v₀ k i j = arnoldiHessenberg mv v₀ i j := rfl

private lemma mv_arnoldiBasis_eq_sum_add (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (j : ℕ) :
    mv (arnoldiBasis mv v₀ j) = (∑ i ∈ Finset.range (j + 1),
      ⟪mv (arnoldiBasis mv v₀ j), arnoldiBasis mv v₀ i⟫_ℝ • arnoldiBasis mv v₀ i) +
      arnoldiSubdiag mv v₀ j • arnoldiBasis mv v₀ (j + 1) := by
  have hsmul :
      arnoldiSubdiag mv v₀ j • arnoldiBasis mv v₀ (j + 1) = arnoldiResidualVec mv v₀ j := by
    rw [arnoldiSubdiag_def, arnoldiBasis_succ]
    by_cases hw : arnoldiResidualVec mv v₀ j = 0
    · simp [hw]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
  rw [hsmul, arnoldiResidualVec_def, add_sub_cancel]

private lemma inner_arnoldiResidualVec_eq_zero (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) {k₀ m r : ℕ} (hkr : k₀ ≤ r) (hrm : r ≤ m)
    (hzero : ∀ i < k₀, arnoldiBasis mv v₀ i = 0)
    (horth : ∀ a, k₀ ≤ a → a ≤ m → ∀ b, k₀ ≤ b → b ≤ m →
      ⟪arnoldiBasis mv v₀ a, arnoldiBasis mv v₀ b⟫_ℝ = if a = b then 1 else 0) :
    ⟪arnoldiResidualVec mv v₀ m, arnoldiBasis mv v₀ r⟫_ℝ = 0 := by
  rw [arnoldiResidualVec_def, inner_sub_left, sum_inner]
  have hterm : ∑ i ∈ Finset.range (m + 1),
      ⟪⟪mv (arnoldiBasis mv v₀ m), arnoldiBasis mv v₀ i⟫_ℝ • arnoldiBasis mv v₀ i,
        arnoldiBasis mv v₀ r⟫_ℝ = ∑ i ∈ Finset.range (m + 1),
      if i = r then ⟪mv (arnoldiBasis mv v₀ m), arnoldiBasis mv v₀ r⟫_ℝ else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [real_inner_smul_left]
      by_cases hik : i < k₀
      · simp [hzero i hik, show i ≠ r by omega]
      · rw [horth i (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) r hkr hrm]
        split_ifs with heq <;> simp [heq]
  rw [hterm, Finset.sum_ite_eq']; simp [Nat.lt_succ_of_le hrm]

private lemma arnoldiBasis_orthonormal_from (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (k₀ : ℕ) (hk₀ : ‖arnoldiBasis mv v₀ k₀‖ = 1)
    (hzero : ∀ i < k₀, arnoldiBasis mv v₀ i = 0) {n : ℕ} (hkn : k₀ ≤ n)
    (hnd : ∀ j < n, arnoldiSubdiag mv v₀ j ≠ 0) :
    (∀ i, k₀ ≤ i → i ≤ n → ‖arnoldiBasis mv v₀ i‖ = 1) ∧
    (∀ a, k₀ ≤ a → a ≤ n → ∀ b, k₀ ≤ b → b ≤ n →
      ⟪arnoldiBasis mv v₀ a, arnoldiBasis mv v₀ b⟫_ℝ = if a = b then 1 else 0) := by
  induction n, hkn using Nat.le_induction with
  | base =>
    exact ⟨fun i _ _ ↦ by rw [show i = k₀ by omega]; exact hk₀,
      fun a _ _ b _ _ ↦ by
        rw [show a = k₀ by omega, show b = k₀ by omega, real_inner_self_eq_norm_sq, hk₀, one_pow]
        simp⟩
  | succ n hkn ih =>
    have ih' := ih fun j hj ↦ hnd j (Nat.lt_succ_of_lt hj)
    have hnorm_succ : ‖arnoldiBasis mv v₀ (n + 1)‖ = 1 := by
      rw [arnoldiBasis_succ, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (hnd n (Nat.lt_succ_self n))
    refine ⟨fun i hi1 hi2 ↦ (eq_or_lt_of_le hi2).elim (fun h ↦ h ▸ hnorm_succ)
        fun h ↦ ih'.1 i hi1 (Nat.le_of_lt_succ h), fun a ha1 ha2 b hb1 hb2 ↦ ?_⟩
    rcases eq_or_lt_of_le ha2 with rfl | ha_lt <;> rcases eq_or_lt_of_le hb2 with rfl | hb_lt
    · rw [real_inner_self_eq_norm_sq, hnorm_succ, one_pow,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), arnoldiBasis_succ,
        real_inner_smul_left,
        inner_arnoldiResidualVec_eq_zero mv v₀ hb1 (Nat.le_of_lt_succ hb_lt) hzero ih'.2,
        mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), real_inner_comm, arnoldiBasis_succ,
        real_inner_smul_left,
        inner_arnoldiResidualVec_eq_zero mv v₀ ha1 (Nat.le_of_lt_succ ha_lt) hzero ih'.2,
        mul_zero]
    · exact ih'.2 a ha1 (Nat.le_of_lt_succ ha_lt) b hb1 (Nat.le_of_lt_succ hb_lt)

private lemma arnoldiBasis_orthonormal_zero (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {n : ℕ}
    (hnd : ∀ j < n, arnoldiSubdiag mv v₀ j ≠ 0) :
    (∀ i ≤ n, ‖arnoldiBasis mv v₀ i‖ = 1) ∧ (∀ a ≤ n, ∀ b ≤ n,
      ⟪arnoldiBasis mv v₀ a, arnoldiBasis mv v₀ b⟫_ℝ = if a = b then 1 else 0) := by
  have h0 : ‖arnoldiBasis mv v₀ 0‖ = 1 := by
    rw [arnoldiBasis_zero, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hres := arnoldiBasis_orthonormal_from mv v₀ 0 h0 (fun _ hi ↦ by omega) (Nat.zero_le n) hnd
  exact ⟨fun i hi ↦ hres.1 i (Nat.zero_le i) hi,
    fun a ha b hb ↦ hres.2 a (Nat.zero_le a) ha b (Nat.zero_le b) hb⟩
private lemma false_of_orthonormal_card_succ {f : Fin (Fintype.card I + 1) → EuclideanSpace ℝ I}
    (hn : ∀ i, ‖f i‖ = 1) (ho : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) : False := by
  have hle := (Orthonormal.linearIndependent ⟨hn, ho⟩).fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace] at hle; omega
private lemma exists_arnoldiSubdiag_eq_zero_of_ne_zero
    (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I) {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) :
    ∃ j < Fintype.card I, arnoldiSubdiag mv v₀ j = 0 := by
  by_contra hnone; push Not at hnone
  have haux := arnoldiBasis_orthonormal_zero mv hv₀ hnone
  exact false_of_orthonormal_card_succ (fun i ↦ haux.1 i (Nat.le_of_lt_succ i.isLt))
    fun i j hij ↦ by
      rw [haux.2 i (Nat.le_of_lt_succ i.isLt) j (Nat.le_of_lt_succ j.isLt)]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.val_ne_of_ne hij h)
/-- On finite-dimensional `EuclideanSpace ℝ I`, Arnoldi always breaks down by `Fintype.card I`. -/
theorem exists_arnoldiSubdiag_eq_zero (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) : ∃ j ≤ Fintype.card I, arnoldiSubdiag mv v₀ j = 0 := by
  by_cases hv₀ : v₀ = 0
  · subst hv₀; by_contra hnone; push Not at hnone
    have h1 : ‖arnoldiBasis mv 0 1‖ = 1 := by
      rw [arnoldiBasis_succ, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (hnone 0 (Nat.zero_le _))
    have hzero : ∀ i < 1, arnoldiBasis mv 0 i = 0 := fun i hi ↦ by
      rw [show i = 0 by omega, arnoldiBasis_zero, smul_zero]
    have haux := arnoldiBasis_orthonormal_from mv 0 1 h1 hzero (by omega)
      (fun j hj ↦ hnone j (Nat.le_of_lt_succ hj))
    exact false_of_orthonormal_card_succ (fun i ↦ haux.1 (i + 1) (by omega) (by omega))
      fun i j hij ↦ by
        rw [haux.2 (i + 1) (by omega) (by omega) (j + 1) (by omega) (by omega)]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hij (Fin.ext (by omega)))
  · obtain ⟨j, hj, hsub⟩ := exists_arnoldiSubdiag_eq_zero_of_ne_zero mv hv₀; exact ⟨j, hj.le, hsub⟩

/-- The exact breakdown step: the least index `j` where `arnoldiSubdiag mv v₀ j = 0`. -/
@[expose] noncomputable def arnoldiBreakdownStep (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) : ℕ := by
  classical
  exact Nat.find (exists_arnoldiSubdiag_eq_zero mv v₀)
/-- Definitional expansion of `Matrix.arnoldiBreakdownStep`. -/
theorem arnoldiBreakdownStep_def (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) : arnoldiBreakdownStep mv v₀ = by
      classical
      exact Nat.find (exists_arnoldiSubdiag_eq_zero mv v₀) := rfl
/-- At `arnoldiBreakdownStep mv v₀`, the Arnoldi subdiagonal norm vanishes. -/
theorem arnoldiSubdiag_arnoldiBreakdownStep (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) : arnoldiSubdiag mv v₀ (arnoldiBreakdownStep mv v₀) = 0 := by
  classical
  exact (Nat.find_spec (exists_arnoldiSubdiag_eq_zero mv v₀)).2
/-- Prior to `arnoldiBreakdownStep mv v₀`, every Arnoldi subdiagonal entry is nonzero. -/
theorem arnoldiSubdiag_ne_zero_of_lt_breakdown (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) {j : ℕ} (hj : j < arnoldiBreakdownStep mv v₀) :
    arnoldiSubdiag mv v₀ j ≠ 0 := by
  classical
  have hle := (Nat.find_spec (exists_arnoldiSubdiag_eq_zero mv v₀)).1
  exact fun h0 ↦ Nat.find_min (exists_arnoldiSubdiag_eq_zero mv v₀) hj ⟨hj.le.trans hle, h0⟩
/-- The breakdown step is at most `Fintype.card I`. -/
theorem arnoldiBreakdownStep_le_card (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) : arnoldiBreakdownStep mv v₀ ≤ Fintype.card I := by
  classical
  exact (Nat.find_spec (exists_arnoldiSubdiag_eq_zero mv v₀)).1
/-- Any breakdown step `j` bounds `arnoldiBreakdownStep mv v₀ ≤ j`. -/
theorem arnoldiBreakdownStep_le_of_eq_zero (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) {j : ℕ} (hsub : arnoldiSubdiag mv v₀ j = 0) :
    arnoldiBreakdownStep mv v₀ ≤ j := by
  by_contra hlt; push Not at hlt; exact arnoldiSubdiag_ne_zero_of_lt_breakdown mv v₀ hlt hsub
/-- When `v₀ ≠ 0`, the breakdown step is strictly less than `Fintype.card I`. -/
theorem arnoldiBreakdownStep_lt_card_of_ne_zero (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) : arnoldiBreakdownStep mv v₀ < Fintype.card I := by
  obtain ⟨j, hj, hsub⟩ := exists_arnoldiSubdiag_eq_zero_of_ne_zero mv hv₀
  exact (arnoldiBreakdownStep_le_of_eq_zero mv v₀ hsub).trans_lt hj

/-- **Substitution invariance of `arnoldiBasis`**. -/
theorem arnoldiBasis_congr {mv₁ mv₂ : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (h : ∀ v, mv₁ v = mv₂ v) (v₀ : EuclideanSpace ℝ I) :
    arnoldiBasis mv₁ v₀ = arnoldiBasis mv₂ v₀ := by
  funext j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp only [arnoldiBasis_zero]
    | succ j =>
      simp only [arnoldiBasis_succ, arnoldiResidualVec_def]
      have hqj := ih j (Nat.lt_succ_self j)
      rw [Finset.sum_congr rfl (fun i hi ↦ by
        rw [hqj, ih i (Nat.lt_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))), h]), hqj, h]
/-- **Substitution invariance of `arnoldiSubdiag`**. -/
theorem arnoldiSubdiag_congr {mv₁ mv₂ : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (h : ∀ v, mv₁ v = mv₂ v) (v₀ : EuclideanSpace ℝ I) :
    arnoldiSubdiag mv₁ v₀ = arnoldiSubdiag mv₂ v₀ := by
  funext j; simp only [arnoldiSubdiag_def, arnoldiResidualVec_def, arnoldiBasis_congr h v₀, h]
/-- **Substitution invariance of `arnoldiHessenberg`**. -/
theorem arnoldiHessenberg_congr {mv₁ mv₂ : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (h : ∀ v, mv₁ v = mv₂ v) (v₀ : EuclideanSpace ℝ I) :
    arnoldiHessenberg mv₁ v₀ = arnoldiHessenberg mv₂ v₀ := by
  funext i j
  simp only [arnoldiHessenberg_def, arnoldiBasis_congr h v₀, arnoldiSubdiag_congr h v₀, h]
/-- **Substitution invariance of `arnoldiQ`**. -/
theorem arnoldiQ_congr {mv₁ mv₂ : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (h : ∀ v, mv₁ v = mv₂ v) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    arnoldiQ mv₁ v₀ k = arnoldiQ mv₂ v₀ k := by
  ext i j; simp only [arnoldiQ_apply, arnoldiBasis_congr h v₀]
/-- **Substitution invariance of `arnoldiH`**. -/
theorem arnoldiH_congr {mv₁ mv₂ : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (h : ∀ v, mv₁ v = mv₂ v) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    arnoldiH mv₁ v₀ k = arnoldiH mv₂ v₀ k := by
  ext i j; simp only [arnoldiH_apply, arnoldiHessenberg_congr h v₀]
/-- **Substitution invariance of the exact breakdown step**. -/
theorem arnoldiBreakdownStep_congr {mv₁ mv₂ : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (h : ∀ v, mv₁ v = mv₂ v) (v₀ : EuclideanSpace ℝ I) :
    arnoldiBreakdownStep mv₁ v₀ = arnoldiBreakdownStep mv₂ v₀ := by
  have hsub := arnoldiSubdiag_congr h v₀
  exact le_antisymm (arnoldiBreakdownStep_le_of_eq_zero _ _
      (by rw [hsub]; exact arnoldiSubdiag_arnoldiBreakdownStep mv₂ v₀))
    (arnoldiBreakdownStep_le_of_eq_zero _ _
      (by rw [← hsub]; exact arnoldiSubdiag_arnoldiBreakdownStep mv₁ v₀))
/-- **Orthonormality of constructive Arnoldi basis**: when `v₀ ≠ 0` and steps `j + 1 < k` have
not broken down, `(arnoldiQ mv v₀ k)ᵀ * arnoldiQ mv v₀ k = 1`. -/
theorem arnoldiQ_transpose_mul_self (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k : ℕ}
    (hnd : ∀ j, j + 1 < k → arnoldiSubdiag mv v₀ j ≠ 0) :
    (arnoldiQ mv v₀ k)ᵀ * arnoldiQ mv v₀ k = 1 := by
  ext a b; cases k with
  | zero => exact Fin.elim0 a
  | succ k =>
    have horth := (arnoldiBasis_orthonormal_zero mv hv₀ (fun j hj ↦ hnd j (Nat.succ_lt_succ hj))).2
    rw [Matrix.mul_apply, Matrix.one_apply, show (∑ i : I, (arnoldiQ mv v₀ (k + 1))ᵀ a i *
        arnoldiQ mv v₀ (k + 1) i b) = ⟪arnoldiBasis mv v₀ a, arnoldiBasis mv v₀ b⟫_ℝ from by
      simp only [transpose_apply, arnoldiQ_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, mul_comm], horth a (Nat.le_of_lt_succ a.isLt) b (Nat.le_of_lt_succ b.isLt)]
    split_ifs with h1 h2 h2 <;> first | rfl | exact False.elim (h2 (Fin.ext h1)) |
      exact False.elim (h1 (congr_arg Fin.val h2))
/-- **Orthogonality of the next Arnoldi vector**: when `v₀ ≠ 0` and steps `j + 1 < k` have not
broken down, `(arnoldiQ mv v₀ k)ᵀ *ᵥ (arnoldiBasis mv v₀ k).ofLp = 0`. -/
theorem arnoldiQ_transpose_mulVec_next (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k : ℕ}
    (hnd : ∀ j, j + 1 < k → arnoldiSubdiag mv v₀ j ≠ 0) :
    (arnoldiQ mv v₀ k)ᵀ *ᵥ (arnoldiBasis mv v₀ k).ofLp = 0 := by
  ext a; cases k with
  | zero => exact Fin.elim0 a
  | succ k =>
    have horth := (arnoldiBasis_orthonormal_zero mv hv₀ (fun j hj ↦ hnd j (Nat.succ_lt_succ hj))).2
    have hw := inner_arnoldiResidualVec_eq_zero mv v₀ (Nat.zero_le a) (Nat.le_of_lt_succ a.isLt)
      (fun _ hi ↦ by omega) (fun a _ ha b _ hb ↦ horth a ha b hb)
    simp only [mulVec, dotProduct, transpose_apply, arnoldiQ_apply, Pi.zero_apply]
    rw [show (∑ i : I, arnoldiBasis mv v₀ a i * (arnoldiBasis mv v₀ (k + 1)).ofLp i) =
        ⟪arnoldiBasis mv v₀ (k + 1), arnoldiBasis mv v₀ a⟫_ℝ from by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial], arnoldiBasis_succ,
      real_inner_smul_left, hw, mul_zero]
/-- `arnoldiH mv v₀ k` is upper Hessenberg for every `k : ℕ`. -/
theorem arnoldiH_isUpperHessenberg (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) : (arnoldiH mv v₀ k).IsUpperHessenberg := by
  rw [isUpperHessenberg_fin_iff]; intro i j hij
  rw [arnoldiH_apply, arnoldiHessenberg_of_succ_lt mv v₀ hij]

private lemma arnoldiQ_mul_arnoldiH_col (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (v₀ : EuclideanSpace ℝ I) {k : ℕ} (j : Fin k) (i : I) :
    (arnoldiQ mv v₀ k * arnoldiH mv v₀ k) i j = (∑ r ∈ Finset.range (j + 1),
      ⟪mv (arnoldiBasis mv v₀ j), arnoldiBasis mv v₀ r⟫_ℝ * arnoldiBasis mv v₀ r i) +
      if (j : ℕ) + 1 < k then arnoldiSubdiag mv v₀ j * arnoldiBasis mv v₀ (j + 1) i else 0 := by
  rw [Matrix.mul_apply]; simp_rw [arnoldiQ_apply, arnoldiH_apply]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦
    (arnoldiBasis mv v₀ r).ofLp i * arnoldiHessenberg mv v₀ r j) k]
  conv_lhs => arg 1; rw [show k = (j : ℕ) + 1 + (k - ((j : ℕ) + 1)) by omega]
  rw [Finset.sum_range_add, Finset.sum_congr rfl fun r hr ↦ by
    rw [arnoldiHessenberg_of_le mv v₀ (Nat.le_of_lt_succ (Finset.mem_range.mp hr)), mul_comm]]
  congr 1; by_cases hlt : (j : ℕ) + 1 < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
      show k - ((j : ℕ) + 1) = (k - ((j : ℕ) + 2)) + 1 by omega, Finset.sum_range_succ',
      Finset.sum_eq_zero (fun x _ ↦ by
        rw [arnoldiHessenberg_of_succ_lt mv v₀ (by omega), mul_zero]),
      zero_add, add_zero, arnoldiHessenberg_succ_self, mul_comm]
  · simp [hlt, show k - ((j : ℕ) + 1) = 0 by omega]

/-- **Constructive matrix-free Arnoldi relation**: for `0 < k`, `v₀ ≠ 0`, and non-breakdown at
prior steps `j + 1 < k`, the constructive iteration satisfies `Matrix.IsMatvecArnoldi`. -/
theorem isMatvecArnoldi_arnoldi (mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k : ℕ} (hk : 0 < k)
    (hnd : ∀ j, j + 1 < k → arnoldiSubdiag mv v₀ j ≠ 0) :
    IsMatvecArnoldi (fun x ↦ (mv (WithLp.toLp 2 x)).ofLp) (arnoldiQ mv v₀ k) (arnoldiH mv v₀ k)
      (arnoldiSubdiag mv v₀ (k - 1)) (arnoldiBasis mv v₀ k) := by
  rw [isMatvecArnoldi_iff]
  refine ⟨arnoldiQ_transpose_mul_self mv hv₀ hnd, arnoldiQ_transpose_mulVec_next mv hv₀ hnd, ?_,
    arnoldiH_isUpperHessenberg mv v₀ k, fun j ↦ ?_⟩
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rw [arnoldiBasis_succ]
    by_cases hw : arnoldiResidualVec mv v₀ k' = 0
    · left; simp [hw]
    · right; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · rw [show (fun i ↦ arnoldiQ mv v₀ k i j) = (arnoldiBasis mv v₀ j).ofLp from rfl,
      show WithLp.toLp 2 (arnoldiBasis mv v₀ j).ofLp = arnoldiBasis mv v₀ j from rfl,
      mv_arnoldiBasis_eq_sum_add mv v₀ j]; ext i
    rw [Pi.add_apply, PiLp.add_apply, arnoldiQ_mul_arnoldiH_col mv v₀ j i, show
      (∑ r ∈ Finset.range ((j : ℕ) + 1),
          ⟪mv (arnoldiBasis mv v₀ j), arnoldiBasis mv v₀ r⟫_ℝ • arnoldiBasis mv v₀ r).ofLp i =
        ∑ r ∈ Finset.range ((j : ℕ) + 1),
          ⟪mv (arnoldiBasis mv v₀ j), arnoldiBasis mv v₀ r⟫_ℝ * arnoldiBasis mv v₀ r i
      from by simp [smul_eq_mul], PiLp.smul_apply, smul_eq_mul, add_assoc]; congr 1
    by_cases hj1 : (j : ℕ) + 1 = k
    · have hj_sub : (j : ℕ) = k - 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj1)), zero_add, hj1, hj_sub]
      simp [smul_eq_mul]
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hj1 h)), Pi.zero_apply, add_zero]
/-- **Constructive Arnoldi decomposition**: when `mv` agrees pointwise with `A.toEuclideanLin`,
`0 < k`, `v₀ ≠ 0`, and prior steps `j + 1 < k` have not broken down, constructive Arnoldi yields
`Matrix.IsArnoldiDecomp A`. -/
theorem isArnoldiDecomp_arnoldi [DecidableEq I] {mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {A : Matrix I I ℝ} (hmv : ∀ v, mv v = A.toEuclideanLin v) {v₀ : EuclideanSpace ℝ I}
    (hv₀ : v₀ ≠ 0) {k : ℕ} (hk : 0 < k) (hnd : ∀ j, j + 1 < k → arnoldiSubdiag mv v₀ j ≠ 0) :
    A.IsArnoldiDecomp (arnoldiQ mv v₀ k) (arnoldiH mv v₀ k)
      (arnoldiSubdiag mv v₀ (k - 1)) (arnoldiBasis mv v₀ k) :=
  (isMatvecArnoldi_iff_isArnoldiDecomp (mv := fun x ↦ (mv (WithLp.toLp 2 x)).ofLp)
    (fun x ↦ by rw [hmv]; rfl)).mp (isMatvecArnoldi_arnoldi mv hv₀ hk hnd)

/-! ### Lanczos symmetry reduction -/

private lemma inner_arnoldiBasis_succ_le_eq {L : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}
    (hL : L.IsSymmetric) {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {i m : ℕ}
    (him : i ≤ m) (hnd : ∀ r < m + 1, arnoldiSubdiag L v₀ r ≠ 0) :
    ⟪L (arnoldiBasis L v₀ (m + 1)), arnoldiBasis L v₀ i⟫_ℝ =
      if i = m then arnoldiSubdiag L v₀ m else 0 := by
  have horth := (arnoldiBasis_orthonormal_zero L hv₀ hnd).2
  rw [real_inner_comm, ← hL (arnoldiBasis L v₀ i) (arnoldiBasis L v₀ (m + 1)),
    mv_arnoldiBasis_eq_sum_add L v₀ i, inner_add_left, sum_inner, real_inner_smul_left,
    Finset.sum_eq_zero (fun r hr ↦ by
      have hmem := Finset.mem_range.mp hr
      rw [real_inner_smul_left, horth r (by omega) (m + 1) le_rfl,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero]),
    zero_add, horth (i + 1) (by omega) (m + 1) le_rfl]
  split_ifs with h1 h2 h2
  · simp [h2]
  · omega
  · omega
  · simp

private lemma arnoldiHessenberg_symm_of_lt {L : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}
    (hL : L.IsSymmetric) {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {i j : ℕ}
    (hij : i < j) (hnd : ∀ r < j, arnoldiSubdiag L v₀ r ≠ 0) :
    arnoldiHessenberg L v₀ i j = arnoldiHessenberg L v₀ j i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have him : i ≤ m := Nat.lt_succ_iff.mp hij
  rw [arnoldiHessenberg_of_le L v₀ hij.le, inner_arnoldiBasis_succ_le_eq hL hv₀ him hnd]
  rcases eq_or_lt_of_le him with rfl | hlt
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), arnoldiHessenberg_succ_self]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      arnoldiHessenberg_of_succ_lt L v₀ (Nat.succ_lt_succ hlt)]
/-- **Lanczos symmetry of `arnoldiH`**: when `L` is symmetric, `v₀ ≠ 0`, and prior steps
`j + 1 < k` have not broken down, `arnoldiH L v₀ k` is symmetric (`H.IsSymm`). -/
theorem arnoldiH_isSymm_of_isSymmetric {L : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}
    (hL : L.IsSymmetric) {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k : ℕ}
    (hnd : ∀ j, j + 1 < k → arnoldiSubdiag L v₀ j ≠ 0) : (arnoldiH L v₀ k).IsSymm := by
  ext i j; rw [transpose_apply, arnoldiH_apply, arnoldiH_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · exact (arnoldiHessenberg_symm_of_lt hL hv₀ hij
      fun r hr ↦ hnd r (Nat.lt_of_le_of_lt hr j.isLt)).symm
  · simp [Fin.ext hij]
  · exact arnoldiHessenberg_symm_of_lt hL hv₀ hij fun r hr ↦ hnd r (Nat.lt_of_le_of_lt hr i.isLt)
/-- **Lanczos tridiagonality of `arnoldiH`**: when `L` is symmetric, `v₀ ≠ 0`, and prior steps
`j + 1 < k` have not broken down, `|i - j| > 1 → arnoldiH L v₀ k i j = 0`. -/
theorem arnoldiH_tridiagonal_of_isSymmetric {L : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}
    (hL : L.IsSymmetric) {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k : ℕ}
    (hnd : ∀ j, j + 1 < k → arnoldiSubdiag L v₀ j ≠ 0) :
    ∀ i j : Fin k, 1 < ((i : ℤ) - (j : ℤ)).natAbs → arnoldiH L v₀ k i j = 0 := by
  intro i j hij
  have hsymm := arnoldiH_isSymm_of_isSymmetric hL hv₀ hnd
  rcases (by omega : (j : ℕ) + 1 < (i : ℕ) ∨ (i : ℕ) + 1 < (j : ℕ)) with hji | hij'
  · exact (isUpperHessenberg_fin_iff.mp (arnoldiH_isUpperHessenberg L v₀ k)) i j hji
  · rw [← hsymm.apply i j]
    exact (isUpperHessenberg_fin_iff.mp (arnoldiH_isUpperHessenberg L v₀ k)) j i hij'
/-- **Matrix-based Lanczos symmetry and tridiagonality**: if `A.IsSymm` and
`∀ v, mv v = A.toEuclideanLin v`, `arnoldiH mv v₀ k` is symmetric and tridiagonal. -/
theorem arnoldiH_isSymm_and_tridiagonal_of_isSymm [DecidableEq I]
    {mv : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {A : Matrix I I ℝ} (hAsymm : A.IsSymm)
    (hmv : ∀ v, mv v = A.toEuclideanLin v) {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k : ℕ}
    (hnd : ∀ j, j + 1 < k → arnoldiSubdiag mv v₀ j ≠ 0) :
    (arnoldiH mv v₀ k).IsSymm ∧
      ∀ i j : Fin k, 1 < ((i : ℤ) - (j : ℤ)).natAbs → arnoldiH mv v₀ k i j = 0 := by
  have hL : A.toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hAsymm)
  have hnd' : ∀ j, j + 1 < k → arnoldiSubdiag A.toEuclideanLin v₀ j ≠ 0 := by
    rw [← arnoldiSubdiag_congr hmv v₀]; exact hnd
  rw [arnoldiH_congr hmv v₀ k]
  exact ⟨arnoldiH_isSymm_of_isSymmetric hL hv₀ hnd',
    arnoldiH_tridiagonal_of_isSymmetric hL hv₀ hnd'⟩
/-- **Three-term Lanczos recurrence**: when `L` is symmetric, `v₀ ≠ 0`, and steps `r < m + 1` have
not broken down, Arnoldi collapses to
`L q_{m+1} = β_m • q_m + α_{m+1} • q_{m+1} + β_{m+1} • q_{m+2}`. -/
theorem lanczos_three_term_recurrence {L : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}
    (hL : L.IsSymmetric) {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) (m : ℕ)
    (hnd : ∀ r < m + 1, arnoldiSubdiag L v₀ r ≠ 0) :
    arnoldiResidualVec L v₀ (m + 1) = L (arnoldiBasis L v₀ (m + 1)) -
        arnoldiHessenberg L v₀ (m + 1) (m + 1) • arnoldiBasis L v₀ (m + 1) -
        arnoldiSubdiag L v₀ m • arnoldiBasis L v₀ m ∧
    L (arnoldiBasis L v₀ (m + 1)) = arnoldiSubdiag L v₀ m • arnoldiBasis L v₀ m +
        arnoldiHessenberg L v₀ (m + 1) (m + 1) • arnoldiBasis L v₀ (m + 1) +
        arnoldiSubdiag L v₀ (m + 1) • arnoldiBasis L v₀ (m + 2) := by
  have hsum : (∑ i ∈ Finset.range (m + 2),
        ⟪L (arnoldiBasis L v₀ (m + 1)), arnoldiBasis L v₀ i⟫_ℝ • arnoldiBasis L v₀ i) =
      arnoldiSubdiag L v₀ m • arnoldiBasis L v₀ m +
        arnoldiHessenberg L v₀ (m + 1) (m + 1) • arnoldiBasis L v₀ (m + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
      have hlt : i < m := Finset.mem_range.mp hi
      rw [inner_arnoldiBasis_succ_le_eq hL hv₀ hlt.le hnd,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt.ne h)), zero_smul]),
      zero_add, inner_arnoldiBasis_succ_le_eq hL hv₀ le_rfl hnd,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), arnoldiHessenberg_of_le L v₀ le_rfl]
  refine ⟨by rw [arnoldiResidualVec_def, hsum]; abel, ?_⟩
  have hrec := mv_arnoldiBasis_eq_sum_add L v₀ (m + 1); rwa [hsum] at hrec
end ConstructiveArnoldi
/-! ### 3. Rayleigh--Ritz values, Ritz vectors, eigenpair residuals, and `Fin 3` witness -/
section RayleighRitz
variable {I : Type*} [Fintype I]

/-- **Exact Ritz residual vector factorization**: in any `k`-step Arnoldi decomposition (`0 < k`),
for any eigenpair `(θ, y)` of `H`, `A *ᵥ (Q *ᵥ y) - θ • (Q *ᵥ y) = (h_sub * y_{k-1}) • q_next`. -/
theorem isArnoldiDecomp_ritzVec_sub_smul_eq [DecidableEq I] {A : Matrix I I ℝ} {k : ℕ}
    (hk : 0 < k) {Q : Matrix I (Fin k) ℝ} {H : Matrix (Fin k) (Fin k) ℝ} {h_sub : ℝ}
    {q_next : EuclideanSpace ℝ I} (h : A.IsArnoldiDecomp Q H h_sub q_next)
    {θ : ℝ} {y : Fin k → ℝ} (hy : H *ᵥ y = θ • y) :
    A *ᵥ (Q *ᵥ y) - θ • (Q *ᵥ y) = (h_sub * y ⟨k - 1, Nat.sub_lt hk one_pos⟩) • q_next.ofLp := by
  have hAQ := (isArnoldiDecomp_iff.mp h).2.2.2.2
  rw [show A *ᵥ (Q *ᵥ y) = Q *ᵥ (θ • y) + (Matrix.of fun i (j : Fin k) ↦
      if (j : ℕ) + 1 = k then h_sub * q_next.ofLp i else 0) *ᵥ y
    from by rw [mulVec_mulVec, hAQ, add_mulVec, ← mulVec_mulVec, hy],
    show (Matrix.of fun i (j : Fin k) ↦
      if (j : ℕ) + 1 = k then h_sub * q_next.ofLp i else 0) *ᵥ y =
      (h_sub * y ⟨k - 1, Nat.sub_lt hk one_pos⟩) • q_next.ofLp from by
      ext i; simp only [mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      let j₀ : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
        simp [show (j : ℕ) + 1 ≠ k from fun heq ↦ hj (Fin.ext (by dsimp [j₀]; omega))])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀)))]
      simp [j₀, show k - 1 + 1 = k by omega]; ring,
    mulVec_smul, add_sub_cancel_left]
/-- **Exact Rayleigh--Ritz eigenpair residual norm identity**: in any `k`-step Arnoldi decomposition
(`0 < k`), every eigenpair `(θ, y)` of `H` satisfies
`‖WithLp.toLp 2 (A *ᵥ (Q *ᵥ y) - θ • (Q *ᵥ y))‖ = |h_sub| * |y ⟨k - 1, _⟩| * ‖q_next‖`. -/
theorem isArnoldiDecomp_norm_ritzVec_sub_smul_eq [DecidableEq I] {A : Matrix I I ℝ} {k : ℕ}
    (hk : 0 < k) {Q : Matrix I (Fin k) ℝ} {H : Matrix (Fin k) (Fin k) ℝ} {h_sub : ℝ}
    {q_next : EuclideanSpace ℝ I} (h : A.IsArnoldiDecomp Q H h_sub q_next)
    {θ : ℝ} {y : Fin k → ℝ} (hy : H *ᵥ y = θ • y) :
    ‖WithLp.toLp 2 (A *ᵥ (Q *ᵥ y) - θ • (Q *ᵥ y))‖ =
      |h_sub| * |y ⟨k - 1, Nat.sub_lt hk one_pos⟩| * ‖q_next‖ := by
  rw [show WithLp.toLp 2 (A *ᵥ (Q *ᵥ y) - θ • (Q *ᵥ y)) =
      (h_sub * y ⟨k - 1, Nat.sub_lt hk one_pos⟩) • q_next
    from WithLp.ofLp_injective 2 (isArnoldiDecomp_ritzVec_sub_smul_eq hk h hy), norm_smul,
    Real.norm_eq_abs, abs_mul]
/-- **Exact eigenvector on Arnoldi breakdown**: if `h_sub = 0`, `(θ, Q *ᵥ y)` is exact for `A`. -/
theorem isArnoldiDecomp_mulVec_ritzVec_eq_of_subdiag_eq_zero [DecidableEq I] {A : Matrix I I ℝ}
    {k : ℕ} (hk : 0 < k) {Q : Matrix I (Fin k) ℝ} {H : Matrix (Fin k) (Fin k) ℝ} {h_sub : ℝ}
    {q_next : EuclideanSpace ℝ I} (h : A.IsArnoldiDecomp Q H h_sub q_next) (hh : h_sub = 0)
    {θ : ℝ} {y : Fin k → ℝ} (hy : H *ᵥ y = θ • y) : A *ᵥ (Q *ᵥ y) = θ • (Q *ᵥ y) := by
  have hres := isArnoldiDecomp_ritzVec_sub_smul_eq hk h hy; rw [hh, zero_mul, zero_smul] at hres
  exact sub_eq_zero.mp hres
/-- Orthonormal columns `Qᵀ * Q = 1` preserve the Euclidean norm of Ritz vectors `Q *ᵥ y`. -/
theorem norm_mulVec_of_transpose_mul_self {k : ℕ} {Q : Matrix I (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) (y : Fin k → ℝ) : ‖WithLp.toLp 2 (Q *ᵥ y)‖ = ‖WithLp.toLp 2 y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [show (∑ i : I, (Q *ᵥ y) i * (Q *ᵥ y) i) = y ⬝ᵥ ((Qᵀ * Q) *ᵥ y) from by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl, hQ, one_mulVec]; rfl
/-- **Operator-substitution invariance for general Ritz pairs**: two operators `mv₁, mv₂` agreeing
with `A *ᵥ ·` produce identical Ritz matrices `H_k`, Ritz vectors, and residual vectors/norms. -/
theorem ritz_substitution_invariant {mv₁ mv₂ : (I → ℝ) → (I → ℝ)} {A : Matrix I I ℝ}
    (hmv₁ : ∀ v, mv₁ v = A *ᵥ v) (hmv₂ : ∀ v, mv₂ v = A *ᵥ v)
    {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k : ℕ} (hk : 0 < k)
    (hnd : ∀ j, j + 1 < k → arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (mv₁ v.ofLp)) v₀ j ≠ 0)
    {θ : ℝ} {y : Fin k → ℝ}
    (hy : arnoldiH (fun v ↦ WithLp.toLp 2 (mv₁ v.ofLp)) v₀ k *ᵥ y = θ • y) :
    let L₁ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv₁ v.ofLp)
    let L₂ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv₂ v.ofLp)
    arnoldiH L₁ v₀ k = arnoldiH L₂ v₀ k ∧ arnoldiQ L₁ v₀ k *ᵥ y = arnoldiQ L₂ v₀ k *ᵥ y ∧
      mv₁ (arnoldiQ L₁ v₀ k *ᵥ y) - θ • (arnoldiQ L₁ v₀ k *ᵥ y) =
        mv₂ (arnoldiQ L₂ v₀ k *ᵥ y) - θ • (arnoldiQ L₂ v₀ k *ᵥ y) ∧
      ‖WithLp.toLp 2 (mv₁ (arnoldiQ L₁ v₀ k *ᵥ y) - θ • (arnoldiQ L₁ v₀ k *ᵥ y))‖ =
        |arnoldiSubdiag L₁ v₀ (k - 1)| * |y ⟨k - 1, Nat.sub_lt hk one_pos⟩| *
          ‖arnoldiBasis L₁ v₀ k‖ := by
  classical
  intro L₁ L₂
  have heq : ∀ v, L₁ v = L₂ v := fun v ↦
    WithLp.ofLp_injective 2 (by change mv₁ v.ofLp = mv₂ v.ofLp; rw [hmv₁, hmv₂])
  have hQ := arnoldiQ_congr heq v₀ k
  refine ⟨arnoldiH_congr heq v₀ k, by rw [hQ], by rw [hQ, hmv₁, hmv₂], ?_⟩
  rw [hmv₁]
  exact isArnoldiDecomp_norm_ritzVec_sub_smul_eq hk (isArnoldiDecomp_arnoldi (mv := L₁) (A := A)
    (fun v ↦ WithLp.ofLp_injective 2 (by change mv₁ v.ofLp = A *ᵥ v.ofLp; exact hmv₁ v.ofLp))
    hv₀ hk hnd) hy

private lemma isHermitian_eigenvalues₀_eq_of_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H₁ H₂ : Matrix n n ℝ} (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) (heq : H₁ = H₂) :
    h1.eigenvalues₀ = h2.eigenvalues₀ := by subst heq; rfl
private lemma isHermitian_eigenvectorBasis_eq_of_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H₁ H₂ : Matrix n n ℝ} (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) (heq : H₁ = H₂) :
    h1.eigenvectorBasis = h2.eigenvectorBasis := by subst heq; rfl

/-- **Symmetric Lanczos Rayleigh--Ritz substitution invariance**: when `A.IsSymm` and
`∀ v, mv₁ v = A *ᵥ v` and `∀ v, mv₂ v = A *ᵥ v`, both operators produce identical Hermitian Ritz
matrices `H_k`, sorted Ritz values (`IsHermitian.eigenvalues₀`), Ritz vectors, and residuals. -/
theorem symmetric_ritz_substitution_invariant {mv₁ mv₂ : (I → ℝ) → (I → ℝ)} {A : Matrix I I ℝ}
    (hAsymm : A.IsSymm) (hmv₁ : ∀ v, mv₁ v = A *ᵥ v) (hmv₂ : ∀ v, mv₂ v = A *ᵥ v)
    {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k : ℕ} (hk : 0 < k)
    (hnd : ∀ j, j + 1 < k → arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (mv₁ v.ofLp)) v₀ j ≠ 0) :
    let L₁ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv₁ v.ofLp)
    let L₂ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv₂ v.ofLp)
    let H₁ := arnoldiH L₁ v₀ k
    let H₂ := arnoldiH L₂ v₀ k
    H₁ = H₂ ∧ H₁.IsHermitian ∧ H₂.IsHermitian ∧
      ∀ (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian),
        hH₁.eigenvalues₀ = hH₂.eigenvalues₀ ∧
        ∀ i : Fin k,
          arnoldiQ L₁ v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i) =
            arnoldiQ L₂ v₀ k *ᵥ ⇑(hH₂.eigenvectorBasis i) ∧
          mv₁ (arnoldiQ L₁ v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i)) -
              hH₁.eigenvalues i • (arnoldiQ L₁ v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i)) =
            mv₂ (arnoldiQ L₂ v₀ k *ᵥ ⇑(hH₂.eigenvectorBasis i)) -
              hH₂.eigenvalues i • (arnoldiQ L₂ v₀ k *ᵥ ⇑(hH₂.eigenvectorBasis i)) ∧
          ‖WithLp.toLp 2 (mv₁ (arnoldiQ L₁ v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i)) -
              hH₁.eigenvalues i • (arnoldiQ L₁ v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i)))‖ =
            |arnoldiSubdiag L₁ v₀ (k - 1)| *
              |(hH₁.eigenvectorBasis i) ⟨k - 1, Nat.sub_lt hk one_pos⟩| *
              ‖arnoldiBasis L₁ v₀ k‖ := by
  classical
  intro L₁ L₂ H₁ H₂
  have heq : ∀ v, L₁ v = L₂ v := fun v ↦
    WithLp.ofLp_injective 2 (by change mv₁ v.ofLp = mv₂ v.ofLp; rw [hmv₁, hmv₂])
  have hH_eq := arnoldiH_congr heq v₀ k; have hQ_eq := arnoldiQ_congr heq v₀ k
  have hL1_lin : ∀ v, L₁ v = A.toEuclideanLin v := fun v ↦
    WithLp.ofLp_injective 2 (by change mv₁ v.ofLp = A *ᵥ v.ofLp; exact hmv₁ v.ofLp)
  have hH₁_herm : H₁.IsHermitian := isHermitian_iff_isSymm.mpr
    (arnoldiH_isSymm_and_tridiagonal_of_isSymm hAsymm hL1_lin hv₀ hnd).1
  have hH₂_herm : H₂.IsHermitian := by
    change (arnoldiH L₂ v₀ k).IsHermitian; rw [← hH_eq]; exact hH₁_herm
  refine ⟨hH_eq, hH₁_herm, hH₂_herm, fun hH₁ hH₂ ↦ ⟨isHermitian_eigenvalues₀_eq_of_eq hH₁ hH₂
      hH_eq, fun i ↦ ?_⟩⟩
  have heig_eq : hH₁.eigenvalues i = hH₂.eigenvalues i := by
    simp only [IsHermitian.eigenvalues, isHermitian_eigenvalues₀_eq_of_eq hH₁ hH₂ hH_eq]
  have hritz : arnoldiQ L₁ v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i) =
      arnoldiQ L₂ v₀ k *ᵥ ⇑(hH₂.eigenvectorBasis i) := by
    rw [hQ_eq, isHermitian_eigenvectorBasis_eq_of_eq hH₁ hH₂ hH_eq]
  refine ⟨hritz, by rw [hmv₁, hmv₂, hritz, heig_eq], ?_⟩
  rw [hmv₁]
  exact isArnoldiDecomp_norm_ritzVec_sub_smul_eq hk (isArnoldiDecomp_arnoldi hL1_lin hv₀ hk hnd)
    (hH₁.mulVec_eigenvectorBasis i)

end RayleighRitz

section TopRitzBasis

/-- Matrix `Matrix I (Fin m) ℝ` whose columns are the top `m ≤ k` Ritz vectors
`Q *ᵥ (hH.eigenvectorBasis (e i))` extracted from a `k`-column matrix `Q` and a symmetric Ritz
matrix `H`. -/
@[expose] noncomputable def topRitzBasisMatrix {I : Type*} {k : ℕ} (Q : Matrix I (Fin k) ℝ)
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian) (m : ℕ) (hm : m ≤ k) :
    Matrix I (Fin m) ℝ :=
  let e : Fin (Fintype.card (Fin k)) ≃ Fin k :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  Matrix.of fun p (i : Fin m) ↦
    (Q *ᵥ ⇑(hH.eigenvectorBasis (e ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hm⟩))) p

theorem topRitzBasisMatrix_def {I : Type*} {k : ℕ} (Q : Matrix I (Fin k) ℝ)
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian) (m : ℕ) (hm : m ≤ k) :
    topRitzBasisMatrix Q hH m hm =
      let e : Fin (Fintype.card (Fin k)) ≃ Fin k :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
      Matrix.of fun p (i : Fin m) ↦
        (Q *ᵥ ⇑(hH.eigenvectorBasis
          (e ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hm⟩))) p := rfl

@[simp, grind =] theorem topRitzBasisMatrix_apply {I : Type*} {k : ℕ} (Q : Matrix I (Fin k) ℝ)
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian) (m : ℕ) (hm : m ≤ k) (p : I)
    (i : Fin m) :
    topRitzBasisMatrix Q hH m hm p i =
      (Q *ᵥ ⇑(hH.eigenvectorBasis
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))))
          ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hm⟩))) p := rfl

/-- When `Qᵀ * Q = 1`, the top-`m` Ritz vectors form an orthonormal-column matrix `Q_mᵀ * Q_m = 1`.
-/
theorem topRitzBasisMatrix_transpose_mul_self {I : Type*} [Fintype I] {k : ℕ}
    {Q : Matrix I (Fin k) ℝ} (hQ : Qᵀ * Q = 1) {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsHermitian) (m : ℕ) (hm : m ≤ k) :
    (topRitzBasisMatrix Q hH m hm)ᵀ * topRitzBasisMatrix Q hH m hm = 1 := by
  classical
  let e : Fin (Fintype.card (Fin k)) ≃ Fin k :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  let V : Matrix (Fin k) (Fin m) ℝ := Matrix.of fun r (i : Fin m) ↦
    (hH.eigenvectorBasis (e ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hm⟩)) r
  have hfact : topRitzBasisMatrix Q hH m hm = Q * V := by
    ext p i
    rw [topRitzBasisMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rfl
  have hV : Vᵀ * V = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    let ia : Fin k := e ⟨a.1, by rw [Fintype.card_fin]; exact a.2.trans_le hm⟩
    let ib : Fin k := e ⟨b.1, by rw [Fintype.card_fin]; exact b.2.trans_le hm⟩
    have hinner : (∑ r : Fin k, Vᵀ a r * V r b) =
        ⟪hH.eigenvectorBasis ia, hH.eigenvectorBasis ib⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; apply Fin.ext
      have := congrArg Fin.val (e.injective h1); simpa using this
    · exfalso; apply h1; subst h2; rfl
    · rfl
  rw [hfact, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q V, hQ, Matrix.one_mul,
    hV]

end TopRitzBasis

section SubspaceIteration

/-- Columnwise application of a matrix-free matvec operator `mv : (I → ℝ) → (I → ℝ)` to a
matrix `X : Matrix I J ℝ`, giving `(mv X_{·, j})_i`. -/
@[expose] def matvecCols {I J : Type*} (mv : (I → ℝ) → (I → ℝ)) (X : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ mv (fun i' ↦ X i' j) i

theorem matvecCols_def {I J : Type*} (mv : (I → ℝ) → (I → ℝ)) (X : Matrix I J ℝ) :
    matvecCols mv X = Matrix.of fun i j ↦ mv (fun i' ↦ X i' j) i := rfl

@[simp, grind =] theorem matvecCols_apply {I J : Type*} (mv : (I → ℝ) → (I → ℝ))
    (X : Matrix I J ℝ) (i : I) (j : J) : matvecCols mv X i j = mv (fun i' ↦ X i' j) i := rfl

/-- Pointwise-equal matvec maps agree columnwise on every matrix `X`. -/
theorem matvecCols_congr {I J : Type*} {mv₁ mv₂ : (I → ℝ) → (I → ℝ)} (h : ∀ v, mv₁ v = mv₂ v)
    (X : Matrix I J ℝ) : matvecCols mv₁ X = matvecCols mv₂ X := by
  ext i j; simp [h]

/-- When `∀ v, mv v = A *ᵥ v`, `matvecCols mv X` equals the matrix product `A * X`. -/
theorem matvecCols_eq_mul {I J : Type*} [Fintype I] {mv : (I → ℝ) → (I → ℝ)} {A : Matrix I I ℝ}
    (hmv : ∀ v, mv v = A *ᵥ v) (X : Matrix I J ℝ) : matvecCols mv X = A * X := by
  ext i j; rw [matvecCols_apply, hmv, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Pointwise-equal matvec operators produce identical `q`-step subspace iterations
`(matvecCols mv)^[q] X` from any starting matrix `X`. -/
theorem iterate_matvecCols_congr {I J : Type*} {mv₁ mv₂ : (I → ℝ) → (I → ℝ)}
    (h : ∀ v, mv₁ v = mv₂ v) (q : ℕ) (X : Matrix I J ℝ) :
    (matvecCols mv₁)^[q] X = (matvecCols mv₂)^[q] X := by
  rw [funext (matvecCols_congr h)]

/-- When `∀ v, mv v = A *ᵥ v`, `q`-step matrix-free subspace iteration computes `A ^ q * X`. -/
theorem iterate_matvecCols_eq_pow_mul {I J : Type*} [Fintype I] [DecidableEq I]
    {mv : (I → ℝ) → (I → ℝ)} {A : Matrix I I ℝ} (hmv : ∀ v, mv v = A *ᵥ v) (q : ℕ)
    (X : Matrix I J ℝ) : (matvecCols mv)^[q] X = A ^ q * X := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih, matvecCols_eq_mul hmv, ← Matrix.mul_assoc, pow_succ']

/-- Matrix-free subspace iteration generates identical Euclidean range subspaces
`LinearMap.range ((matvecCols mv)^[q] Ω).toEuclideanLin` under operator substitution. -/
theorem range_iterate_matvecCols_congr {I : Type*} {r : ℕ} {mv₁ mv₂ : (I → ℝ) → (I → ℝ)}
    (h : ∀ v, mv₁ v = mv₂ v) (q : ℕ) (Ω : Matrix I (Fin r) ℝ) :
    LinearMap.range ((matvecCols mv₁)^[q] Ω).toEuclideanLin =
      LinearMap.range ((matvecCols mv₂)^[q] Ω).toEuclideanLin := by
  rw [iterate_matvecCols_congr h q Ω]

/-- When `∀ v, mv v = A *ᵥ v`, the iterated range agrees with `LinearMap.range (A ^ q * Ω)`. -/
theorem range_iterate_matvecCols_eq_pow_mul {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}
    {mv : (I → ℝ) → (I → ℝ)} {A : Matrix I I ℝ} (hmv : ∀ v, mv v = A *ᵥ v) (q : ℕ)
    (Ω : Matrix I (Fin r) ℝ) :
    LinearMap.range ((matvecCols mv)^[q] Ω).toEuclideanLin =
      LinearMap.range (A ^ q * Ω).toEuclideanLin := by
  rw [iterate_matvecCols_eq_pow_mul hmv q Ω]

/-- **Matrix-free randomized / subspace-iteration Galerkin invariance**
(`arXiv:2609.26459`, lines 131--136, 517--521): for any basis matrix `Q : Matrix I (Fin r) ℝ`,
pointwise-equal operators `mv₁, mv₂` agreeing with symmetric `A` yield identical compressed
symmetric matrices `B := Qᵀ * matvecCols mv Q = Qᵀ * A * Q`, identical sorted Ritz values,
identical lifted Ritz vectors `Q *ᵥ u_i`, and identical operator residuals. -/
theorem symmetric_galerkin_subspace_ritz_invariant {I : Type*} [Fintype I]
    {mv₁ mv₂ : (I → ℝ) → (I → ℝ)} {A : Matrix I I ℝ} (hAsymm : A.IsSymm)
    (hmv₁ : ∀ v, mv₁ v = A *ᵥ v) (hmv₂ : ∀ v, mv₂ v = A *ᵥ v) {r : ℕ} (Q : Matrix I (Fin r) ℝ) :
    let B₁ := Qᵀ * matvecCols mv₁ Q
    let B₂ := Qᵀ * matvecCols mv₂ Q
    B₁ = B₂ ∧ B₁ = Qᵀ * A * Q ∧ B₁.IsSymm ∧ B₁.IsHermitian ∧ B₂.IsHermitian ∧
      ∀ (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian),
        hB₁.eigenvalues₀ = hB₂.eigenvalues₀ ∧
        ∀ i : Fin r,
          Q *ᵥ ⇑(hB₁.eigenvectorBasis i) = Q *ᵥ ⇑(hB₂.eigenvectorBasis i) ∧
          mv₁ (Q *ᵥ ⇑(hB₁.eigenvectorBasis i)) -
              hB₁.eigenvalues i • (Q *ᵥ ⇑(hB₁.eigenvectorBasis i)) =
            mv₂ (Q *ᵥ ⇑(hB₂.eigenvectorBasis i)) -
              hB₂.eigenvalues i • (Q *ᵥ ⇑(hB₂.eigenvectorBasis i)) ∧
          mv₁ (Q *ᵥ ⇑(hB₁.eigenvectorBasis i)) -
              hB₁.eigenvalues i • (Q *ᵥ ⇑(hB₁.eigenvectorBasis i)) =
            A *ᵥ (Q *ᵥ ⇑(hB₁.eigenvectorBasis i)) -
              hB₁.eigenvalues i • (Q *ᵥ ⇑(hB₁.eigenvectorBasis i)) := by
  classical
  intro B₁ B₂
  have hB1 : B₁ = Qᵀ * A * Q := by simp only [B₁, matvecCols_eq_mul hmv₁, Matrix.mul_assoc]
  have hB2 : B₂ = Qᵀ * A * Q := by simp only [B₂, matvecCols_eq_mul hmv₂, Matrix.mul_assoc]
  have hBeq : B₁ = B₂ := hB1.trans hB2.symm
  have hBsymm : B₁.IsSymm := by
    rw [IsSymm, hB1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hAsymm.eq, Matrix.mul_assoc]
  have hB1herm : B₁.IsHermitian := isHermitian_iff_isSymm.mpr hBsymm
  have hB2herm : B₂.IsHermitian := by rw [← hBeq]; exact hB1herm
  refine ⟨hBeq, hB1, hBsymm, hB1herm, hB2herm, fun hB₁ hB₂ ↦
    ⟨isHermitian_eigenvalues₀_eq_of_eq hB₁ hB₂ hBeq, fun i ↦ ?_⟩⟩
  have heig_eq : hB₁.eigenvalues i = hB₂.eigenvalues i := by
    simp only [IsHermitian.eigenvalues, isHermitian_eigenvalues₀_eq_of_eq hB₁ hB₂ hBeq]
  have hvec_eq : Q *ᵥ ⇑(hB₁.eigenvectorBasis i) = Q *ᵥ ⇑(hB₂.eigenvectorBasis i) := by
    rw [isHermitian_eigenvectorBasis_eq_of_eq hB₁ hB₂ hBeq]
  exact ⟨hvec_eq, by rw [hmv₁, hmv₂, hvec_eq, heig_eq], by rw [hmv₁]⟩

end SubspaceIteration

section FinThreeWitness
variable {I : Type*} [Fintype I]

private lemma inner_fin3_single (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x.ofLp j := by
  simp [PiLp.inner_apply, RCLike.inner_apply]

private lemma fin3_arnoldi_steps {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hL0 : L (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![2, 1, 0])
    (hL1 : L (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![1, 2, 1])
    (hL2 : L (EuclideanSpace.single 2 1) = WithLp.toLp 2 ![0, 1, 2]) :
    let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    arnoldiBasis L v₀ 0 = EuclideanSpace.single 0 1 ∧
      arnoldiBasis L v₀ 1 = EuclideanSpace.single 1 1 ∧
      arnoldiBasis L v₀ 2 = EuclideanSpace.single 2 1 ∧ arnoldiBasis L v₀ 3 = 0 ∧
      arnoldiSubdiag L v₀ 0 = 1 ∧ arnoldiSubdiag L v₀ 1 = 1 ∧ arnoldiSubdiag L v₀ 2 = 0 := by
  dsimp only; let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hq0 : arnoldiBasis L v₀ 0 = EuclideanSpace.single 0 1 := by
    rw [arnoldiBasis_zero, show ‖v₀‖ = 1 by simp [v₀], inv_one, one_smul]
  have hw0 : arnoldiResidualVec L v₀ 0 = EuclideanSpace.single 1 1 := WithLp.ofLp_injective 2 (by
    rw [arnoldiResidualVec_def, Finset.sum_range_one, hq0, hL0, inner_fin3_single]
    ext i; fin_cases i <;> norm_num)
  have hsub0 : arnoldiSubdiag L v₀ 0 = 1 := by simp [arnoldiSubdiag_def, hw0]
  have hq1 : arnoldiBasis L v₀ 1 = EuclideanSpace.single 1 1 := by rw [arnoldiBasis_succ, hw0]; simp
  have hw1 : arnoldiResidualVec L v₀ 1 = EuclideanSpace.single 2 1 := WithLp.ofLp_injective 2 (by
    rw [arnoldiResidualVec_def, Finset.sum_range_succ, Finset.sum_range_one, hq0, hq1,
      hL1, inner_fin3_single, inner_fin3_single]; ext i; fin_cases i <;> norm_num)
  have hsub1 : arnoldiSubdiag L v₀ 1 = 1 := by simp [arnoldiSubdiag_def, hw1]
  have hq2 : arnoldiBasis L v₀ 2 = EuclideanSpace.single 2 1 := by rw [arnoldiBasis_succ, hw1]; simp
  have hw2 : arnoldiResidualVec L v₀ 2 = 0 := WithLp.ofLp_injective 2 (by
    rw [arnoldiResidualVec_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hq0, hq1, hq2, hL2, inner_fin3_single, inner_fin3_single, inner_fin3_single]
    ext i; fin_cases i <;> norm_num)
  exact ⟨hq0, hq1, hq2, by rw [arnoldiBasis_succ, hw2, smul_zero], hsub0, hsub1,
    by rw [arnoldiSubdiag_def, hw2, norm_zero]⟩

private lemma fin3_arnoldiH_eq {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hL0 : L (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![2, 1, 0])
    (hL1 : L (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![1, 2, 1])
    (hL2 : L (EuclideanSpace.single 2 1) = WithLp.toLp 2 ![0, 1, 2]) :
    arnoldiH L (EuclideanSpace.single 0 1) 2 = Matrix.of ![![2, 1], ![1, 2]] ∧
    arnoldiH L (EuclideanSpace.single 0 1) 3 = Matrix.of ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]] := by
  obtain ⟨hq0, hq1, hq2, -, hsub0, hsub1, -⟩ := fin3_arnoldi_steps hL0 hL1 hL2
  have hH3 : arnoldiH L (EuclideanSpace.single 0 1) 3 =
      Matrix.of ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [-arnoldiBasis_succ, -arnoldiBasis_zero,
      arnoldiH_apply, hq0, hq1, hq2, hL0, hL1, hL2, inner_fin3_single, hsub0, hsub1]
  refine ⟨by
    ext i j; have hij := congr_fun (congr_fun hH3 i.castSucc) j.castSucc
    fin_cases i <;> fin_cases j <;> simpa [arnoldiH_apply] using hij, hH3⟩

/-- **Concrete `Fin 3` symmetric Toeplitz witness**: for the symmetric tridiagonal matrix
`A = Matrix.of ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]]`, initial vector `e₀`, and Toeplitz stencil
`mv_toep`, verifies `arnoldiBasis`, tridiagonal symmetric `arnoldiH`, breakdown step `2`, Ritz
residuals at `k = 2` and `k = 3`, and full substitution invariance. -/
theorem exists_fin_three_symmetric_krylov_substitution_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]]
    let mv_dense : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v ↦ A *ᵥ v
    let mv_toep : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v i ↦
      if i = 0 then 2 * v 0 + v 1 else if i = 1 then v 0 + 2 * v 1 + v 2 else v 1 + 2 * v 2
    let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let L₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun v ↦ WithLp.toLp 2 (mv_dense v.ofLp)
    let L₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun v ↦ WithLp.toLp 2 (mv_toep v.ofLp)
    A.IsSymm ∧ (∀ v, mv_toep v = A *ᵥ v) ∧
      arnoldiBasis L₁ v₀ 0 = EuclideanSpace.single 0 1 ∧
      arnoldiBasis L₁ v₀ 1 = EuclideanSpace.single 1 1 ∧
      arnoldiBasis L₁ v₀ 2 = EuclideanSpace.single 2 1 ∧ arnoldiBasis L₁ v₀ 3 = 0 ∧
      arnoldiSubdiag L₁ v₀ 0 = 1 ∧ arnoldiSubdiag L₁ v₀ 1 = 1 ∧ arnoldiSubdiag L₁ v₀ 2 = 0 ∧
      arnoldiBreakdownStep L₁ v₀ = 2 ∧ (arnoldiH L₁ v₀ 3).IsSymm ∧
      (∀ i j : Fin 3, 1 < ((i : ℤ) - (j : ℤ)).natAbs → arnoldiH L₁ v₀ 3 i j = 0) ∧
      arnoldiH L₁ v₀ 3 = A ∧
      ‖WithLp.toLp 2 (A *ᵥ (arnoldiQ L₁ v₀ 2 *ᵥ ![1, 1]) -
        (3 : ℝ) • (arnoldiQ L₁ v₀ 2 *ᵥ ![1, 1]))‖ = 1 ∧
      A *ᵥ (arnoldiQ L₁ v₀ 3 *ᵥ ![1, 0, -1]) = (2 : ℝ) • (arnoldiQ L₁ v₀ 3 *ᵥ ![1, 0, -1]) ∧
      (arnoldiBasis L₁ v₀ = arnoldiBasis L₂ v₀ ∧
        arnoldiHessenberg L₁ v₀ = arnoldiHessenberg L₂ v₀ ∧
        arnoldiSubdiag L₁ v₀ = arnoldiSubdiag L₂ v₀ ∧
        arnoldiBreakdownStep L₁ v₀ = arnoldiBreakdownStep L₂ v₀ ∧
        ∀ (hH₁ : (arnoldiH L₁ v₀ 3).IsHermitian) (hH₂ : (arnoldiH L₂ v₀ 3).IsHermitian),
          hH₁.eigenvalues₀ = hH₂.eigenvalues₀) := by
  intro A mv_dense mv_toep v₀ L₁ L₂
  have hAsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hmv_eq : ∀ v, mv_toep v = A *ᵥ v := fun v ↦ by
    ext i; fin_cases i <;> simp [mv_toep, A, mulVec, dotProduct, Fin.sum_univ_three]
  have hL_eq : ∀ v, L₁ v = L₂ v := fun v ↦ WithLp.ofLp_injective 2 (hmv_eq v.ofLp).symm
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hc := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0; simp [v₀] at hc
  have hL0 : L₁ (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![2, 1, 0] := WithLp.ofLp_injective 2
    (by ext i; fin_cases i <;> simp [L₁, mv_dense, A, dotProduct, Fin.sum_univ_three])
  have hL1 : L₁ (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![1, 2, 1] := WithLp.ofLp_injective 2
    (by ext i; fin_cases i <;> simp [L₁, mv_dense, A, dotProduct, Fin.sum_univ_three])
  have hL2 : L₁ (EuclideanSpace.single 2 1) = WithLp.toLp 2 ![0, 1, 2] := WithLp.ofLp_injective 2
    (by ext i; fin_cases i <;> simp [L₁, mv_dense, A, dotProduct, Fin.sum_univ_three])
  obtain ⟨hq0, hq1, hq2, hq3, hsub0, hsub1, hsub2⟩ := fin3_arnoldi_steps hL0 hL1 hL2
  obtain ⟨hH2, hH3⟩ := fin3_arnoldiH_eq hL0 hL1 hL2
  have hbd : arnoldiBreakdownStep L₁ v₀ = 2 := by
    have hle := arnoldiBreakdownStep_le_of_eq_zero L₁ v₀ hsub2
    have h0 := arnoldiSubdiag_arnoldiBreakdownStep L₁ v₀
    interval_cases hstep : arnoldiBreakdownStep L₁ v₀ <;>
      first | (rw [hsub0] at h0; norm_num at h0) | (rw [hsub1] at h0; norm_num at h0) | rfl
  have hnd3 : ∀ j, j + 1 < 3 → arnoldiSubdiag L₁ v₀ j ≠ 0 := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      first | (rw [hsub0]; exact one_ne_zero) | (rw [hsub1]; exact one_ne_zero)
  have hnd2 : ∀ j, j + 1 < 2 → arnoldiSubdiag L₁ v₀ j ≠ 0 := fun j hj ↦ hnd3 j (by omega)
  have hL_eqA : ∀ v, L₁ v = A.toEuclideanLin v := fun _ ↦ rfl
  have hsymm_trid := arnoldiH_isSymm_and_tridiagonal_of_isSymm hAsymm hL_eqA hv₀_ne hnd3
  have hres2 : ‖WithLp.toLp 2 (A *ᵥ (arnoldiQ L₁ v₀ 2 *ᵥ ![1, 1]) -
      (3 : ℝ) • (arnoldiQ L₁ v₀ 2 *ᵥ ![1, 1]))‖ = 1 := by
    rw [isArnoldiDecomp_norm_ritzVec_sub_smul_eq (by decide)
      (isArnoldiDecomp_arnoldi hL_eqA hv₀_ne (by decide) hnd2)
      (by rw [hH2]; ext i; fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num), hsub1, hq2]; norm_num
  have hres3 : A *ᵥ (arnoldiQ L₁ v₀ 3 *ᵥ ![1, 0, -1]) =
      (2 : ℝ) • (arnoldiQ L₁ v₀ 3 *ᵥ ![1, 0, -1]) :=
    isArnoldiDecomp_mulVec_ritzVec_eq_of_subdiag_eq_zero (by decide)
      (isArnoldiDecomp_arnoldi hL_eqA hv₀_ne (by decide) hnd3) hsub2
      (by rw [hH3]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three])
  refine ⟨hAsymm, hmv_eq, hq0, hq1, hq2, hq3, hsub0, hsub1, hsub2, hbd, hsymm_trid.1,
    hsymm_trid.2, hH3, hres2, hres3, arnoldiBasis_congr hL_eq v₀, arnoldiHessenberg_congr hL_eq v₀,
    arnoldiSubdiag_congr hL_eq v₀, arnoldiBreakdownStep_congr hL_eq v₀, fun hH₁ hH₂ ↦
      isHermitian_eigenvalues₀_eq_of_eq hH₁ hH₂ (arnoldiH_congr hL_eq v₀ 3)⟩
end FinThreeWitness

/-! ### 4. Non-Breakdown Criterion from Distinct Eigenvalues -/

section NonBreakdown
variable {I : Type*} [Fintype I]

/-- If the first `k` Krylov iterates `L^[t] v₀` (`t : Fin k`) of a linear operator `L` are
linearly independent, Arnoldi does not break down before step `k - 1` (`j + 1 < k → h_{j+1,j} ≠ 0`).
-/
theorem arnoldiSubdiag_ne_zero_of_linearIndependent_iterate
    (L : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) {v₀ : EuclideanSpace ℝ I} {k : ℕ}
    (hlin : LinearIndependent ℝ (fun t : Fin k ↦ (L^[t.1]) v₀)) :
    ∀ j, j + 1 < k → arnoldiSubdiag L v₀ j ≠ 0 := by
  intro j hj hsub0
  let W : Submodule ℝ (EuclideanSpace ℝ I) :=
    Submodule.span ℝ (Set.range fun i : Fin (j + 1) ↦ arnoldiBasis L v₀ i)
  have hv₀_mem : v₀ ∈ W := by
    by_cases hv0 : v₀ = 0
    · subst hv0; exact W.zero_mem
    · have h0 : arnoldiBasis L v₀ 0 ∈ W :=
        Submodule.subset_span ⟨⟨0, Nat.succ_pos j⟩, rfl⟩
      have heq : v₀ = ‖v₀‖ • arnoldiBasis L v₀ 0 := by
        rw [arnoldiBasis_zero, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]
      rw [heq]; exact W.smul_mem _ h0
  have hWinv : ∀ x ∈ W, L x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      rw [mv_arnoldiBasis_eq_sum_add L v₀ i.1]
      refine W.add_mem (W.sum_mem fun r hr ↦ W.smul_mem _ ?_) ?_
      · exact Submodule.subset_span
          ⟨⟨r, by have := i.isLt; have := Finset.mem_range.mp hr; omega⟩, rfl⟩
      · by_cases hlt : i.1 < j
        · exact W.smul_mem _ (Submodule.subset_span ⟨⟨i.1 + 1, by omega⟩, rfl⟩)
        · have hieq : i.1 = j := by have := i.isLt; omega
          rw [hieq, hsub0, zero_smul]; exact W.zero_mem
    | zero => simp
    | add _ _ _ _ hx1 hx2 => rw [map_add]; exact W.add_mem hx1 hx2
    | smul c _ _ hx1 => rw [map_smul]; exact W.smul_mem _ hx1
  have hiter_mem : ∀ t : ℕ, (L^[t]) v₀ ∈ W := fun t ↦ by
    induction t with
    | zero => simpa using hv₀_mem
    | succ t ih => rw [Function.iterate_succ_apply']; exact hWinv _ ih
  have hle : Submodule.span ℝ (Set.range fun t : Fin k ↦ (L^[t.1]) v₀) ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact hiter_mem t.1
  have hrank : k ≤ j + 1 := by
    have h1 := finrank_span_eq_card hlin
    have h2 : Module.finrank ℝ W ≤ j + 1 :=
      (finrank_range_le_card (fun i : Fin (j + 1) ↦ arnoldiBasis L v₀ i)).trans_eq
        (Fintype.card_fin (j + 1))
    rw [Fintype.card_fin] at h1
    exact h1 ▸ (Submodule.finrank_mono hle).trans h2
  omega

/-- For any Hermitian matrix `A : Matrix I I ℝ` possessing `k` distinct eigenvalues (`k > 0`) at
indices `idx : Fin k → I`, the uniform eigenvector combination `v₀ = ∑ r, u_{idx r}` is nonzero
and avoids Arnoldi breakdown for all prior steps `j + 1 < k`. -/
theorem arnoldiSubdiag_ne_zero_of_distinct_eigenvalues [DecidableEq I] {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {k : ℕ} (hk : 0 < k) {idx : Fin k → I}
    (hidx : Function.Injective (fun r ↦ hA.eigenvalues (idx r))) :
    let v₀ : EuclideanSpace ℝ I := ∑ r : Fin k, hA.eigenvectorBasis (idx r)
    v₀ ≠ 0 ∧ ∀ j, j + 1 < k →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)) v₀ j ≠ 0 := by
  intro v₀
  have hidx_inj : Function.Injective idx := fun a b hab ↦ hidx (congrArg hA.eigenvalues hab)
  let w : Fin k → EuclideanSpace ℝ I := fun r ↦ hA.eigenvectorBasis (idx r)
  have hw_orth : Orthonormal ℝ w := hA.eigenvectorBasis.orthonormal.comp idx hidx_inj
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h1 : ⟪w ⟨0, hk⟩, v₀⟫_ℝ = 1 := by
      simp only [v₀, w, inner_sum, orthonormal_iff_ite.mp hw_orth, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [h0, inner_zero_right] at h1; exact zero_ne_one h1
  let μ : Fin k → ℝ := fun r ↦ hA.eigenvalues (idx r)
  have heig_lin : ∀ r : Fin k, A.toEuclideanLin (w r) = μ r • w r := fun r ↦
    WithLp.ofLp_injective 2 (hA.mulVec_eigenvectorBasis (idx r))
  have hiter : ∀ t : ℕ, (A.toEuclideanLin^[t]) v₀ = ∑ r : Fin k, (μ r ^ t) • w r := fun t ↦ by
    induction t with
    | zero => simp [v₀, w]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, heig_lin r, smul_smul, mul_comm, ← pow_succ']
  have hlin : LinearIndependent ℝ (fun t : Fin k ↦ (A.toEuclideanLin^[t.1]) v₀) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_w : ∑ r : Fin k, (∑ t : Fin k, c t * μ r ^ t.1) • w r = 0 := by
      calc ∑ r : Fin k, (∑ t : Fin k, c t * μ r ^ t.1) • w r
          = ∑ r : Fin k, ∑ t : Fin k, (c t * μ r ^ t.1) • w r :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_smul
        _ = ∑ t : Fin k, ∑ r : Fin k, c t • (μ r ^ t.1 • w r) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [smul_smul]
        _ = ∑ t : Fin k, c t • (A.toEuclideanLin^[t.1]) v₀ := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← Finset.smul_sum, hiter t.1]
        _ = 0 := hc
    have hcoeff_w : ∀ r : Fin k, ∑ t : Fin k, c t * μ r ^ t.1 = 0 :=
      (Fintype.linearIndependent_iff.mp hw_orth.linearIndependent) _ hsum_w
    let p : ℝ[X] := ∑ t : Fin k, Polynomial.C (c t) * Polynomial.X ^ t.1
    have hp_eval : ∀ r : Fin k, p.eval (μ r) = 0 := fun r ↦ by
      change (Polynomial.evalRingHom (μ r)) p = 0
      dsimp only [p]
      rw [map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, hcoeff_w r]
    have hp_zero : p = 0 := by
      by_contra hpne
      have hdeg : p.natDegree < k := by
        refine (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (n := k - 1) fun t _ ↦
          ?_).trans_lt (Nat.sub_lt hk one_pos)
        exact (Polynomial.natDegree_C_mul_X_pow_le (c t) t.1).trans (Nat.le_sub_one_of_lt t.isLt)
      have hsub : Finset.univ.image μ ⊆ p.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨r, _, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr (hp_eval r))
      have hcard : k ≤ p.roots.card := by
        have h1 : (Finset.univ.image μ).card = k := by
          rw [Finset.card_image_of_injective _ hidx, Finset.card_univ, Fintype.card_fin]
        calc k = (Finset.univ.image μ).card := h1.symm
          _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ p.roots.card := Multiset.toFinset_card_le _
      have hbd := Polynomial.card_roots' p
      omega
    intro t
    have hcoeff_p := congrArg (Polynomial.lcoeff ℝ t.1) hp_zero
    simp only [p, map_sum, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
      Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hcoeff_p
    exact hcoeff_p
  exact ⟨hv₀_ne, arnoldiSubdiag_ne_zero_of_linearIndependent_iterate A.toEuclideanLin hlin⟩

end NonBreakdown

end Papers.arxiv_2609_26459

