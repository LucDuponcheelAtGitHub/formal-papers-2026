module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2601_04407.TruncationTheory

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Exact Spectrum via Block-Tridiagonal Matrix Continued Fractions

Formalizes Theorem 6.6 and the scalar `P = 1` reduction of `arXiv:2601.04407v3`:

- General Hermitian block-tridiagonal matrices `blockTridiagMatrix` with variable block sizes
  `d : ℕ → ℕ`, diagonal blocks `A k`, superdiagonal blocks `B k`, and subdiagonal blocks `(B k)ᴴ`
  matching `\label{eq:block_recurrence}`.
- Matrix continued fraction Schur complement recursion `blockCFInvAt` and top-level inverse Green
  function `blockCFInv` (`G_{00}(E)⁻¹ = S_0(E)`).
- Determinant factorization (`det_blockTridiag_sub_scalar`), exact secular equation
  (`isEigenvalue_blockTridiag_iff_det_blockCFInv_zero`,
  `exists_eigenvector_blockTridiag_iff_det_blockCFInv_zero`), and `(0, 0)`-block resolvent
  identity (`blockTridiag_inv_topLeft_eq_blockCF`).
- Exact parity-sector realization of `H^{(N, P)}` (`paritySectorMatrix_reindex_eq_blockTridiag`,
  `truncatedHamiltonian_even_blockTridiag`, `truncatedHamiltonian_parity_secular_iff`) for both
  even (`p = 0`, `M = N / 2`, giving `K = M / P = N / (2P)`) and odd (`p = 1`) parity sectors,
  including remainder last blocks when `P ∤ M + 1`.
- Scalar `P = 1` reduction (`scalarCFInv`, `blockCFInv_finOne_eq_scalar`).
- Concrete `K = 1`, `2 × 2`-block non-vacuity and factor-ordering witness
  (`blockCF_nonHermitian_order_witness`).

## Formalization Notes

In `arXiv:2601.04407v3`, Eq. writes `B_k† [·]⁻¹ B_k` instead of
`B_k [·]⁻¹ B_k†`, which is required by the block recurrence `\label{eq:block_recurrence}`
(`A_k d_k + B_k d_{k+1} + B_{k-1}† d_{k-1} = E d_k`) and by block dimensions when the final
remainder block has size `< P`; it also omits the invertibility condition on the inner Schur
blocks `S_1(E), …, S_K(E)`. Both are made explicit in `blockCFInvAt`,
`det_blockTridiag_sub_scalar`, `isEigenvalue_blockTridiag_iff_det_blockCFInv_zero`, and
`truncatedHamiltonian_parity_secular_iff`, and `blockCF_nonHermitian_order_witness` exhibits a
concrete 2-block Hermitian matrix where the swapped product `B₀ᴴ S₁⁻¹ B₀` disagrees with the
exact Schur complement `B₀ S₁⁻¹ B₀ᴴ`.
-/

@[expose] public section

namespace Papers.arxiv_2601_04407

open Matrix

/-! ## Section 1: Block-Tridiagonal Matrices and Matrix Continued Fraction -/

/-- General block-tridiagonal matrix with `K + 1` blocks of sizes `d 0, …, d K`, diagonal blocks
`A k`, superdiagonal blocks `B k`, and subdiagonal blocks `(B k)ᴴ` matching Eq. (1547). -/
def blockTridiagMatrix (K : ℕ) {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) :
    Matrix ((k : Fin (K + 1)) × Fin (d k.1)) ((k : Fin (K + 1)) × Fin (d k.1)) ℂ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    if h : i.1 = j.1 then A i.1 a (Fin.cast (congrArg d h.symm) b)
    else if h1 : i.1 + 1 = j.1 then B i.1 a (Fin.cast (congrArg d h1.symm) b)
    else if h2 : j.1 + 1 = i.1 then (B j.1)ᴴ (Fin.cast (congrArg d h2.symm) a) b
    else 0

/-- A block-tridiagonal matrix with Hermitian diagonal blocks `A 0, …, A K` is Hermitian. -/
theorem isHermitian_blockTridiagMatrix (K : ℕ) {d : ℕ → ℕ}
    {A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ}
    (hA : ∀ k ≤ K, (A k).IsHermitian)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) :
    (blockTridiagMatrix K A B).IsHermitian := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [conjTranspose_apply, blockTridiagMatrix, Matrix.of_apply]
  by_cases hij : i.1 = j.1
  · obtain rfl : i = j := Fin.ext hij
    simpa [conjTranspose_apply] using congrFun (congrFun (hA i.1 (Nat.lt_succ_iff.mp i.2)) a) b
  · have hji : j.1 ≠ i.1 := Ne.symm hij
    by_cases h1 : i.1 + 1 = j.1
    · have h2 : ¬ j.1 + 1 = i.1 := by omega
      simp [hij, hji, h1, h2]
    · by_cases h2 : j.1 + 1 = i.1
      · simp [hij, hji, h1, h2]
      · simp [hij, hji, h1, h2]

/-- Matrix continued fraction Schur complements `S_k(E) = G_{k,k}(E)⁻¹` for `k = 0, …, K`,
defined backward by `S_K(E) = A_K - E I` and `S_k(E) = A_k - E I - B_k S_{k+1}(E)⁻¹ B_kᴴ`. -/
noncomputable def blockCFInvAt :
    (K : ℕ) → {d : ℕ → ℕ} →
    (∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ) →
    (∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) →
    ℂ → (k : ℕ) → Matrix (Fin (d k)) (Fin (d k)) ℂ
  | 0, _, A, _, E, k => A k - E • 1
  | K + 1, d, A, B, E, 0 =>
      A 0 - E • 1 -
        B 0 * (blockCFInvAt K (d := fun n ↦ d (n + 1))
          (fun i ↦ A (i + 1)) (fun i ↦ B (i + 1)) E 0)⁻¹ * (B 0)ᴴ
  | K + 1, d, A, B, E, k + 1 =>
      blockCFInvAt K (d := fun n ↦ d (n + 1))
        (fun i ↦ A (i + 1)) (fun i ↦ B (i + 1)) E k

@[simp]
theorem blockCFInvAt_zero_base {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) (E : ℂ) (k : ℕ) :
    blockCFInvAt 0 A B E k = A k - E • 1 :=
  rfl

@[simp]
theorem blockCFInvAt_succ_zero (K : ℕ) {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) (E : ℂ) :
    blockCFInvAt (K + 1) A B E 0 =
      A 0 - E • 1 -
        B 0 * (blockCFInvAt K (d := fun n ↦ d (n + 1))
          (fun i ↦ A (i + 1)) (fun i ↦ B (i + 1)) E 0)⁻¹ * (B 0)ᴴ :=
  rfl

@[simp]
theorem blockCFInvAt_succ_succ (K : ℕ) {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) (E : ℂ) (k : ℕ) :
    blockCFInvAt (K + 1) A B E (k + 1) =
      blockCFInvAt K (d := fun n ↦ d (n + 1)) (fun i ↦ A (i + 1)) (fun i ↦ B (i + 1)) E k :=
  rfl

/-- Top-level inverse Green function `G_{00}(E)⁻¹ = S_0(E)` of the matrix continued fraction. -/
noncomputable def blockCFInv (K : ℕ) {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ)
    (E : ℂ) : Matrix (Fin (d 0)) (Fin (d 0)) ℂ :=
  blockCFInvAt K A B E 0

theorem blockCFInv_def (K : ℕ) {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) (E : ℂ) :
    blockCFInv K A B E = blockCFInvAt K A B E 0 :=
  rfl

private def splitSigmaEquiv (K : ℕ) (d : ℕ → ℕ) :
    Fin (d 0) ⊕ ((k : Fin (K + 1)) × Fin (d (k.1 + 1))) ≃ (k : Fin (K + 2)) × Fin (d k.1) where
  toFun
    | Sum.inl a => ⟨⟨0, Nat.zero_lt_succ (K + 1)⟩, a⟩
    | Sum.inr ⟨k, a⟩ => ⟨k.succ, a⟩
  invFun := fun ⟨k, a⟩ ↦
    match k with
    | ⟨0, _⟩ => Sum.inl a
    | ⟨j + 1, hj⟩ => Sum.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, a⟩
  left_inv x := by cases x with | inl a => rfl | inr p => rfl
  right_inv := fun ⟨k, a⟩ ↦ by rcases k with ⟨_ | j, hj⟩ <;> rfl

private def topCouplingMatrix (K : ℕ) {d : ℕ → ℕ}
    (B0 : Matrix (Fin (d 0)) (Fin (d 1)) ℂ) :
    Matrix (Fin (d 0)) ((k : Fin (K + 1)) × Fin (d (k.1 + 1))) ℂ :=
  Matrix.of fun a ⟨k, b⟩ ↦ if h : k.1 = 0 then B0 a (Fin.cast (by simp [h]) b) else 0

private lemma topCoupling_mul_mul_conjTranspose (K : ℕ) {d : ℕ → ℕ}
    (B0 : Matrix (Fin (d 0)) (Fin (d 1)) ℂ)
    (X : Matrix ((k : Fin (K + 1)) × Fin (d (k.1 + 1)))
      ((k : Fin (K + 1)) × Fin (d (k.1 + 1))) ℂ) :
    topCouplingMatrix K B0 * X * (topCouplingMatrix K B0)ᴴ =
      B0 * (Matrix.of fun x y : Fin (d 1) ↦
        X ⟨⟨0, Nat.zero_lt_succ K⟩, x⟩ ⟨⟨0, Nat.zero_lt_succ K⟩, y⟩) * B0ᴴ := by
  ext a c
  simp only [Matrix.mul_apply, topCouplingMatrix, conjTranspose_apply, Matrix.of_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1))]
  · simp only [↓reduceDIte, Fin.cast_refl]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1))]
    · simp
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hk0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hk0]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma blockTridiag_sub_scalar_submatrix_split (K : ℕ) {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) (E : ℂ) :
    (blockTridiagMatrix (K + 1) A B - E • 1).submatrix
        (splitSigmaEquiv K d) (splitSigmaEquiv K d) =
      Matrix.fromBlocks (A 0 - E • 1) (topCouplingMatrix K (B 0)) (topCouplingMatrix K (B 0))ᴴ
        (blockTridiagMatrix K (d := fun n ↦ d (n + 1))
          (fun k ↦ A (k + 1)) (fun k ↦ B (k + 1)) - E • 1) := by
  let I := (k : Fin (K + 2)) × Fin (d k.1)
  let I' := (k : Fin (K + 1)) × Fin (d (k.1 + 1))
  let z : Fin (K + 2) := ⟨0, Nat.zero_lt_succ (K + 1)⟩
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp only [submatrix_apply, splitSigmaEquiv, Equiv.coe_fn_mk, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, blockTridiagMatrix, Matrix.of_apply, fromBlocks_apply₁₁,
        ↓reduceDIte, Fin.cast_refl]
      congr 2
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨z, a⟩ : I) ≠ ⟨z, b⟩ := fun h ↦ hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [one_apply_ne hne, one_apply_ne hab]
    | inr p =>
      rcases p with ⟨k, b⟩
      have hne : (0 : ℕ) ≠ k.succ.1 := by simp
      have h2 : ¬ k.succ.1 + 1 = 0 := by simp
      simp only [submatrix_apply, splitSigmaEquiv, Equiv.coe_fn_mk, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, blockTridiagMatrix, Matrix.of_apply, fromBlocks_apply₁₂,
        topCouplingMatrix]
      have h1_0 : (1 : Matrix I I ℂ) ⟨z, a⟩ ⟨k.succ, b⟩ = 0 := by
        rw [one_apply_ne]; intro h; exact hne (congrArg (fun q : I ↦ q.1.1) h)
      rw [h1_0, mul_zero, sub_zero]
      simp only [hne, h2, ↓reduceDIte]
      by_cases hk : k.1 = 0
      · have h1 : (0 : ℕ) + 1 = k.succ.1 := by simp [hk]
        simp only [h1, hk, ↓reduceDIte]
      · have h1 : ¬ (0 : ℕ) + 1 = k.succ.1 := by simp [hk]
        simp only [h1, hk, ↓reduceDIte]
  | inr p =>
    rcases p with ⟨i, a⟩
    cases y with
    | inl b =>
      have hne : i.succ.1 ≠ 0 := by simp
      have h1 : ¬ i.succ.1 + 1 = 0 := by simp
      simp only [submatrix_apply, splitSigmaEquiv, Equiv.coe_fn_mk, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, blockTridiagMatrix, Matrix.of_apply, fromBlocks_apply₂₁,
        conjTranspose_apply, topCouplingMatrix]
      have h1_0 : (1 : Matrix I I ℂ) ⟨i.succ, a⟩ ⟨z, b⟩ = 0 := by
        rw [one_apply_ne]; intro h; exact hne (congrArg (fun q : I ↦ q.1.1) h)
      rw [h1_0, mul_zero, sub_zero]
      simp only [hne, h1, ↓reduceDIte]
      by_cases hi : i.1 = 0
      · have h2 : (0 : ℕ) + 1 = i.succ.1 := by simp [hi]
        simp only [h2, hi, ↓reduceDIte]
      · have h2 : ¬ (0 : ℕ) + 1 = i.succ.1 := by simp [hi]
        simp only [h2, hi, ↓reduceDIte, star_zero]
    | inr q =>
      rcases q with ⟨j, b⟩
      simp only [submatrix_apply, splitSigmaEquiv, Equiv.coe_fn_mk, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, blockTridiagMatrix, Matrix.of_apply, fromBlocks_apply₂₂]
      have h1eq : (1 : Matrix I I ℂ) ⟨i.succ, a⟩ ⟨j.succ, b⟩ =
          (1 : Matrix I' I' ℂ) ⟨i, a⟩ ⟨j, b⟩ := by
        by_cases h : (⟨i, a⟩ : I') = ⟨j, b⟩
        · cases h; simp
        · have h' : (⟨i.succ, a⟩ : I) ≠ ⟨j.succ, b⟩ := by
            intro heq
            apply h
            rcases Sigma.mk.inj_iff.mp heq with ⟨hij, hab⟩
            exact Sigma.ext (Fin.succ_inj.mp hij) hab
          rw [one_apply_ne h', one_apply_ne h]
      rw [h1eq]
      congr 1
      by_cases hij : i.1 = j.1
      · have hij' : i.succ.1 = j.succ.1 := by simp [hij]
        simp only [hij, hij', ↓reduceDIte]; rfl
      · have hij' : i.succ.1 ≠ j.succ.1 := by simp [hij]
        simp only [hij, hij', ↓reduceDIte]
        by_cases h1 : i.1 + 1 = j.1
        · have h1' : i.succ.1 + 1 = j.succ.1 := by simp [h1]
          simp only [h1, h1', ↓reduceDIte]; rfl
        · have h1' : ¬ i.succ.1 + 1 = j.succ.1 := by simp [h1]
          simp only [h1, h1', ↓reduceDIte]
          by_cases h2 : j.1 + 1 = i.1
          · have h2' : j.succ.1 + 1 = i.succ.1 := by simp [h2]
            simp only [h2, h2', ↓reduceDIte]; rfl
          · have h2' : ¬ j.succ.1 + 1 = i.succ.1 := by simp [h2]
            simp only [h2, h2', ↓reduceDIte]

private theorem blockTridiag_schur_aux :
    ∀ (K : ℕ) {d : ℕ → ℕ}
      (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
      (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) (E : ℂ),
      (∀ j : Fin K, IsUnit (blockCFInvAt K A B E (j.1 + 1))) →
      (blockTridiagMatrix K A B - E • 1).det =
        (∏ j : Fin K, (blockCFInvAt K A B E (j.1 + 1)).det) * (blockCFInvAt K A B E 0).det ∧
      (IsUnit (blockCFInvAt K A B E 0) →
        IsUnit (blockTridiagMatrix K A B - E • 1) ∧
        ∀ a b : Fin (d 0),
          (blockTridiagMatrix K A B - E • 1)⁻¹
            ⟨⟨0, Nat.zero_lt_succ K⟩, a⟩ ⟨⟨0, Nat.zero_lt_succ K⟩, b⟩ =
            (blockCFInvAt K A B E 0)⁻¹ a b)
  | 0, d, A, B, E, _ => by
    let e0 : Fin (d 0) ≃ ((k : Fin 1) × Fin (d k.1)) :=
      { toFun := fun a ↦ ⟨⟨0, Nat.zero_lt_succ 0⟩, a⟩
        invFun := fun ⟨k, a⟩ ↦
          Fin.cast (congrArg d (Nat.lt_one_iff.mp k.2)) a
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨k, a⟩ ↦ by
          rcases k with ⟨_ | _, hk⟩
          · rfl
          · omega }
    have hsub : (blockTridiagMatrix 0 A B - E • 1).submatrix e0 e0 = blockCFInvAt 0 A B E 0 := by
      ext a b
      simp only [submatrix_apply, e0, Equiv.coe_fn_mk, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, blockTridiagMatrix, Matrix.of_apply, blockCFInvAt_zero_base, ↓reduceDIte,
        Fin.cast_refl]
      congr 2
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨⟨0, Nat.zero_lt_succ 0⟩, a⟩ : (k : Fin 1) × Fin (d k.1)) ≠
            ⟨⟨0, Nat.zero_lt_succ 0⟩, b⟩ := fun h ↦ hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [one_apply_ne hne, one_apply_ne hab]
    refine ⟨?_, fun hu ↦ ?_⟩
    · rw [Fin.prod_univ_zero, one_mul, ← hsub, Matrix.det_submatrix_equiv_self]
    · have huM : IsUnit (blockTridiagMatrix 0 A B - E • 1) := by
        rw [← Matrix.isUnit_submatrix_equiv e0 e0, hsub]; exact hu
      refine ⟨huM, fun a b ↦ ?_⟩
      have hinv := congrFun (congrFun (Matrix.inv_submatrix_equiv
        (blockTridiagMatrix 0 A B - E • 1) e0 e0) a) b
      rw [hsub] at hinv
      exact hinv.symm
  | K + 1, d, A, B, E, hinv => by
    let A' := fun k : ℕ ↦ A (k + 1)
    let B' := fun k : ℕ ↦ B (k + 1)
    have hinv' : ∀ j : Fin K, IsUnit (blockCFInvAt K (d := fun n ↦ d (n + 1)) A' B' E (j.1 + 1)) :=
      fun j ↦ hinv j.succ
    have hinv0' : IsUnit (blockCFInvAt K (d := fun n ↦ d (n + 1)) A' B' E 0) :=
      hinv ⟨0, Nat.zero_lt_succ K⟩
    obtain ⟨hdet', hres'⟩ := blockTridiag_schur_aux K (d := fun n ↦ d (n + 1)) A' B' E hinv'
    obtain ⟨hM'_unit, hM'_top⟩ := hres' hinv0'
    set M := blockTridiagMatrix (K + 1) A B - E • 1
    set M' := blockTridiagMatrix K (d := fun n ↦ d (n + 1)) A' B' - E • 1
    have hsplit := blockTridiag_sub_scalar_submatrix_split K A B E
    cases hM'_unit.nonempty_invertible
    have hschur : A 0 - E • 1 - topCouplingMatrix K (B 0) * ⅟M' * (topCouplingMatrix K (B 0))ᴴ =
        blockCFInvAt (K + 1) A B E 0 := by
      rw [Matrix.invOf_eq_nonsing_inv, topCoupling_mul_mul_conjTranspose]
      have htop : (Matrix.of fun x y : Fin (d 1) ↦
            M'⁻¹ ⟨⟨0, Nat.zero_lt_succ K⟩, x⟩ ⟨⟨0, Nat.zero_lt_succ K⟩, y⟩) =
          (blockCFInvAt K (d := fun n ↦ d (n + 1)) A' B' E 0)⁻¹ := by
        ext x y; exact hM'_top x y
      rw [htop]; rfl
    refine ⟨?_, fun hu0 ↦ ?_⟩
    · have hdet_split : M.det = (Matrix.fromBlocks (A 0 - E • 1) (topCouplingMatrix K (B 0))
          (topCouplingMatrix K (B 0))ᴴ M').det := by
        rw [← hsplit, Matrix.det_submatrix_equiv_self]
      rw [hdet_split, Matrix.det_fromBlocks₂₂, hschur, hdet', Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, blockCFInvAt_succ_succ]
      exact congrArg (· * _) (mul_comm _ _)
    · have hschur_unit : IsUnit (A 0 - E • 1 -
          topCouplingMatrix K (B 0) * ⅟M' * (topCouplingMatrix K (B 0))ᴴ) := by
        rwa [hschur]
      cases hschur_unit.nonempty_invertible
      let := Matrix.fromBlocks₂₂Invertible (A 0 - E • 1) (topCouplingMatrix K (B 0))
        (topCouplingMatrix K (B 0))ᴴ M'
      have huM : IsUnit M := by
        rw [← Matrix.isUnit_submatrix_equiv (splitSigmaEquiv K d) (splitSigmaEquiv K d), hsplit]
        exact isUnit_of_invertible _
      refine ⟨huM, fun a b ↦ ?_⟩
      have hinv_eq : M⁻¹.submatrix (splitSigmaEquiv K d) (splitSigmaEquiv K d) =
          (Matrix.fromBlocks (A 0 - E • 1) (topCouplingMatrix K (B 0))
            (topCouplingMatrix K (B 0))ᴴ M')⁻¹ := by
        rw [← hsplit, Matrix.inv_submatrix_equiv]
      have h11 := congrFun (congrFun hinv_eq (Sum.inl a)) (Sum.inl b)
      have hfb := Matrix.invOf_fromBlocks₂₂_eq (A 0 - E • 1) (topCouplingMatrix K (B 0))
        (topCouplingMatrix K (B 0))ᴴ M'
      rw [Matrix.invOf_eq_nonsing_inv] at hfb
      rw [hfb] at h11
      simp only [submatrix_apply, splitSigmaEquiv, Equiv.coe_fn_mk, fromBlocks_apply₁₁] at h11
      rw [Matrix.invOf_eq_nonsing_inv, hschur] at h11
      exact h11

/-- **Theorem 6.6(i): Determinant factorization** of a block-tridiagonal matrix via the matrix
continued fraction Schur complements `S_k(E) = blockCFInvAt K A B E k`. -/
theorem det_blockTridiag_sub_scalar (K : ℕ) {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) (E : ℂ)
    (hinv : ∀ j : Fin K, IsUnit (blockCFInvAt K A B E (j.1 + 1))) :
    (blockTridiagMatrix K A B - E • 1).det =
      (∏ j : Fin K, (blockCFInvAt K A B E (j.1 + 1)).det) * (blockCFInv K A B E).det :=
  (blockTridiag_schur_aux K A B E hinv).1

/-- **Theorem 6.6(ii): Exact secular equation** for a block-tridiagonal matrix: whenever all inner
Schur complements `S_1(E), …, S_K(E)` are invertible, `det(H - E I) = 0 ↔ det(S_0(E)) = 0`. -/
theorem isEigenvalue_blockTridiag_iff_det_blockCFInv_zero (K : ℕ) {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) (E : ℂ)
    (hinv : ∀ j : Fin K, IsUnit (blockCFInvAt K A B E (j.1 + 1))) :
    (blockTridiagMatrix K A B - E • 1).det = 0 ↔ (blockCFInv K A B E).det = 0 := by
  rw [det_blockTridiag_sub_scalar K A B E hinv, mul_eq_zero]
  have hprod : (∏ j : Fin K, (blockCFInvAt K A B E (j.1 + 1)).det) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      ((Matrix.isUnit_iff_isUnit_det _).mp (hinv j)).ne_zero
  exact ⟨fun h ↦ h.resolve_left hprod, Or.inr⟩

/-- **Theorem 6.6(ii')**: Eigenvector form of the secular equation: `E` is an eigenvalue of
`blockTridiagMatrix K A B` iff `det(G_{00}(E)⁻¹) = 0`, under inner-block invertibility. -/
theorem exists_eigenvector_blockTridiag_iff_det_blockCFInv_zero (K : ℕ) {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) (E : ℂ)
    (hinv : ∀ j : Fin K, IsUnit (blockCFInvAt K A B E (j.1 + 1))) :
    (∃ v ≠ 0, blockTridiagMatrix K A B *ᵥ v = E • v) ↔ (blockCFInv K A B E).det = 0 := by
  rw [← isEigenvalue_blockTridiag_iff_det_blockCFInv_zero K A B E hinv,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- **Theorem 6.6(iii): Block resolvent identity**: when all Schur complements `S_0(E), …, S_K(E)`
are invertible, the `(0, 0)` block of `(H - E I)⁻¹` equals `G_{00}(E) = S_0(E)⁻¹`. -/
theorem blockTridiag_inv_topLeft_eq_blockCF (K : ℕ) {d : ℕ → ℕ}
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (B : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℂ) (E : ℂ)
    (hinv : ∀ j : Fin K, IsUnit (blockCFInvAt K A B E (j.1 + 1)))
    (hinv0 : IsUnit (blockCFInv K A B E)) (a b : Fin (d 0)) :
    (blockTridiagMatrix K A B - E • 1)⁻¹
      ⟨⟨0, Nat.zero_lt_succ K⟩, a⟩ ⟨⟨0, Nat.zero_lt_succ K⟩, b⟩ =
      (blockCFInv K A B E)⁻¹ a b :=
  ((blockTridiag_schur_aux K A B E hinv).2 hinv0).2 a b

/-! ## Section 2: Parity-Sector Block Realization for `H^{(N, P)}` -/

/-- Block sizes for grouping `M + 1` parity-sector Fock states into blocks of size `P`, with
final remainder block of size `M % P + 1 ≤ P`. -/
def parityBlockSize (M P k : ℕ) : ℕ :=
  if k < M / P then P else M % P + 1

private lemma lt_of_lt_parityBlockSize {M P k a : ℕ} (hP : 0 < P)
    (ha : a < parityBlockSize M P k) : a < P := by
  unfold parityBlockSize at ha
  split_ifs at ha
  · exact ha
  · have := Nat.mod_lt M hP; omega

/-- Bijection between block-indexed states `(k, a)` and linear parity-sector indices `Fin (M + 1)`
for any positive block size `P > 0`. -/
def parityBlockEquiv (M : ℕ) {P : ℕ} (hP : 0 < P) :
    ((k : Fin (M / P + 1)) × Fin (parityBlockSize M P k.1)) ≃ Fin (M + 1) where
  toFun := fun ⟨k, a⟩ ↦ ⟨k.1 * P + a.1, by
    have ha := a.2
    unfold parityBlockSize at ha
    have hdiv : M / P * P + M % P = M := by rw [mul_comm]; exact Nat.div_add_mod M P
    split_ifs at ha with hk
    · have h1 : (k.1 + 1) * P ≤ M / P * P := Nat.mul_le_mul_right P hk
      have h2 : k.1 * P + P = (k.1 + 1) * P := by ring
      omega
    · have hk_eq : k.1 = M / P := by omega
      have hmul : k.1 * P = M / P * P := congrArg (· * P) hk_eq
      omega⟩
  invFun := fun r ↦ ⟨⟨r.1 / P, by
    have : r.1 / P ≤ M / P := Nat.div_le_div_right (by omega)
    omega⟩, ⟨r.1 % P, by
    unfold parityBlockSize
    split_ifs with hk
    · exact Nat.mod_lt r.1 hP
    · dsimp only at hk
      have hdiv_le : r.1 / P ≤ M / P := Nat.div_le_div_right (by omega)
      have hrq : r.1 / P = M / P := by omega
      have h1 : P * (r.1 / P) + r.1 % P = r.1 := Nat.div_add_mod r.1 P
      have h2 : P * (M / P) + M % P = M := Nat.div_add_mod M P
      rw [hrq] at h1
      omega⟩⟩
  left_inv := fun ⟨k, a⟩ ↦ by
    have haP : a.1 < P := lt_of_lt_parityBlockSize hP a.2
    have hq : (k.1 * P + a.1) / P = k.1 := by
      rw [mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt haP, add_zero]
    have hr : (k.1 * P + a.1) % P = a.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt haP]
    refine Sigma.ext (Fin.ext hq) ?_
    exact (Fin.heq_ext_iff (by dsimp; rw [hq])).mpr hr
  right_inv := fun r ↦ Fin.ext <| by
    dsimp; rw [mul_comm]; exact Nat.div_add_mod r.1 P

/-- Complexified parity-sector submatrix of `H^{(N, P)}` on Fock states `{p, 2 + p, …, 2M + p}`
(`p = 0` for even parity, `p = 1` for odd parity). -/
noncomputable def paritySectorMatrix (ℏω EJ lam : ℝ) (N P p M : ℕ) (hM : 2 * M + p ≤ N) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.of fun r s ↦
    (truncatedHamiltonian ℏω EJ lam N P ⟨2 * r.1 + p, by omega⟩ ⟨2 * s.1 + p, by omega⟩ : ℂ)

/-- Diagonal block `A_k` of the parity-sector Hamiltonian `H^{(N, P)}` on states
`{p, 2 + p, …, 2M + p}` grouped into blocks of size `P` (zero beyond block `M / P`). -/
noncomputable def paritySectorDiagBlock (ℏω EJ lam : ℝ) (N P p M : ℕ)
    (hP : 0 < P) (hM : 2 * M + p ≤ N) (k : ℕ) :
    Matrix (Fin (parityBlockSize M P k)) (Fin (parityBlockSize M P k)) ℂ :=
  if hk : k < M / P + 1 then
    Matrix.of fun a b ↦
      paritySectorMatrix ℏω EJ lam N P p M hM
        (parityBlockEquiv M hP ⟨⟨k, hk⟩, a⟩) (parityBlockEquiv M hP ⟨⟨k, hk⟩, b⟩)
  else 0

/-- Superdiagonal coupling block `B_k` of the parity-sector Hamiltonian `H^{(N, P)}` connecting
block `k` to block `k + 1` (zero beyond block `M / P - 1`). -/
noncomputable def paritySectorOffDiagBlock (ℏω EJ lam : ℝ) (N P p M : ℕ)
    (hP : 0 < P) (hM : 2 * M + p ≤ N) (k : ℕ) :
    Matrix (Fin (parityBlockSize M P k)) (Fin (parityBlockSize M P (k + 1))) ℂ :=
  if hk : k < M / P then
    Matrix.of fun a b ↦
      paritySectorMatrix ℏω EJ lam N P p M hM
        (parityBlockEquiv M hP ⟨⟨k, by omega⟩, a⟩)
        (parityBlockEquiv M hP ⟨⟨k + 1, by omega⟩, b⟩)
  else 0

/-- Every diagonal block `A_k` of the parity-sector Hamiltonian is Hermitian. -/
theorem isHermitian_paritySectorDiagBlock (ℏω EJ lam : ℝ) (N P p M : ℕ)
    (hP : 0 < P) (hM : 2 * M + p ≤ N) (k : ℕ) :
    (paritySectorDiagBlock ℏω EJ lam N P p M hP hM k).IsHermitian := by
  by_cases hk : k < M / P + 1
  · ext a b
    simp only [conjTranspose_apply, paritySectorDiagBlock, hk, ↓reduceDIte, paritySectorMatrix,
      Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    have hH := congrFun (congrFun (isHermitian_truncatedHamiltonian ℏω EJ lam N P)
      ⟨2 * (parityBlockEquiv M hP ⟨⟨k, hk⟩, a⟩).1 + p, by omega⟩)
      ⟨2 * (parityBlockEquiv M hP ⟨⟨k, hk⟩, b⟩).1 + p, by omega⟩
    simp only [conjTranspose_apply, star_trivial] at hH
    exact_mod_cast hH
  · simp [paritySectorDiagBlock, hk]

/-- **Block-tridiagonal structure of `H^{(N, P)}` parity sectors**: reindexing the parity-sector
matrix on `{p, 2 + p, …, 2M + p}` by `parityBlockEquiv M hP` yields an exact `blockTridiagMatrix`
with diagonal blocks `paritySectorDiagBlock` and superdiagonal blocks
`paritySectorOffDiagBlock`. -/
theorem paritySectorMatrix_reindex_eq_blockTridiag (ℏω EJ lam : ℝ) (N P p M : ℕ)
    (hP : 0 < P) (hM : 2 * M + p ≤ N) :
    (paritySectorMatrix ℏω EJ lam N P p M hM).submatrix
        (parityBlockEquiv M hP) (parityBlockEquiv M hP) =
      blockTridiagMatrix (M / P)
        (paritySectorDiagBlock ℏω EJ lam N P p M hP hM)
        (paritySectorOffDiagBlock ℏω EJ lam N P p M hP hM) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [submatrix_apply, blockTridiagMatrix, Matrix.of_apply]
  by_cases hij : i.1 = j.1
  · obtain rfl : i = j := Fin.ext hij
    simp [paritySectorDiagBlock, i.2]
  · simp only [hij, ↓reduceDIte]
    by_cases h1 : i.1 + 1 = j.1
    · have hi : i.1 < M / P := by omega
      simp only [h1, ↓reduceDIte, paritySectorOffDiagBlock, hi, Matrix.of_apply]
      refine congrArg₂ (paritySectorMatrix ℏω EJ lam N P p M hM) ?_ ?_
      · exact congrArg (parityBlockEquiv M hP) (Sigma.ext (Fin.ext rfl) HEq.rfl)
      · exact congrArg (parityBlockEquiv M hP) (Sigma.ext (Fin.ext h1.symm)
          ((Fin.heq_ext_iff (by simp [h1])).mpr (by simp)))
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.1 + 1 = i.1
      · have hj : j.1 < M / P := by omega
        simp only [h2, ↓reduceDIte, conjTranspose_apply, paritySectorOffDiagBlock, hj,
          Matrix.of_apply]
        have hsym : paritySectorMatrix ℏω EJ lam N P p M hM
              (parityBlockEquiv M hP ⟨i, a⟩) (parityBlockEquiv M hP ⟨j, b⟩) =
            star (paritySectorMatrix ℏω EJ lam N P p M hM
              (parityBlockEquiv M hP ⟨j, b⟩) (parityBlockEquiv M hP ⟨i, a⟩)) := by
          have hH := congrFun (congrFun (isHermitian_truncatedHamiltonian ℏω EJ lam N P)
            ⟨2 * (parityBlockEquiv M hP ⟨i, a⟩).1 + p, by omega⟩)
            ⟨2 * (parityBlockEquiv M hP ⟨j, b⟩).1 + p, by omega⟩
          simp only [conjTranspose_apply, star_trivial] at hH
          simp only [paritySectorMatrix, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
          exact_mod_cast hH.symm
        rw [hsym]
        refine congrArg star (congrArg₂ (paritySectorMatrix ℏω EJ lam N P p M hM) ?_ ?_)
        · exact congrArg (parityBlockEquiv M hP) (Sigma.ext (Fin.ext rfl) HEq.rfl)
        · exact congrArg (parityBlockEquiv M hP) (Sigma.ext (Fin.ext h2.symm)
            ((Fin.heq_ext_iff (by simp [h2])).mpr (by simp)))
      · simp only [h2, ↓reduceDIte]
        have haP : a.1 < P := lt_of_lt_parityBlockSize hP a.2
        have hbP : b.1 < P := lt_of_lt_parityBlockSize hP b.2
        have hdiff_gt : P < Int.natAbs
            (((parityBlockEquiv M hP ⟨i, a⟩).1 : ℤ) - ((parityBlockEquiv M hP ⟨j, b⟩).1 : ℤ)) := by
          change P < Int.natAbs (((i.1 * P + a.1 : ℕ) : ℤ) - ((j.1 * P + b.1 : ℕ) : ℤ))
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have h2le : i.1 + 2 ≤ j.1 := by omega
            have hmul : (i.1 + 2) * P ≤ j.1 * P := Nat.mul_le_mul_right P h2le
            have hexp : (i.1 + 2) * P = i.1 * P + 2 * P := by ring
            omega
          · have h2le : j.1 + 2 ≤ i.1 := by omega
            have hmul : (j.1 + 2) * P ≤ i.1 * P := Nat.mul_le_mul_right P h2le
            have hexp : (j.1 + 2) * P = j.1 * P + 2 * P := by ring
            omega
        have hne_fin : (⟨2 * (parityBlockEquiv M hP ⟨i, a⟩).1 + p, by omega⟩ : Fin (N + 1)) ≠
            ⟨2 * (parityBlockEquiv M hP ⟨j, b⟩).1 + p, by omega⟩ := by
          intro h
          have hv : 2 * (parityBlockEquiv M hP ⟨i, a⟩).1 + p =
              2 * (parityBlockEquiv M hP ⟨j, b⟩).1 + p := congrArg Fin.val h
          omega
        have hnotle : ¬ Int.natAbs
            (((2 * (parityBlockEquiv M hP ⟨i, a⟩).1 + p : ℕ) : ℤ) -
              ((2 * (parityBlockEquiv M hP ⟨j, b⟩).1 + p : ℕ) : ℤ)) ≤ 2 * P := by
          omega
        simp only [paritySectorMatrix, Matrix.of_apply, truncatedHamiltonian_apply,
          hne_fin, ↓reduceIte, hnotle, mul_zero, sub_zero, Complex.ofReal_zero]

/-- Even-parity specialization (`p = 0, M = N / 2`, where `M / P = N / (2P)`) of
`paritySectorMatrix_reindex_eq_blockTridiag`. -/
theorem truncatedHamiltonian_even_blockTridiag (ℏω EJ lam : ℝ) (N : ℕ) {P : ℕ} (hP : 0 < P) :
    (paritySectorMatrix ℏω EJ lam N P 0 (N / 2) (by omega)).submatrix
        (parityBlockEquiv (N / 2) hP) (parityBlockEquiv (N / 2) hP) =
      blockTridiagMatrix (N / 2 / P)
        (paritySectorDiagBlock ℏω EJ lam N P 0 (N / 2) hP (by omega))
        (paritySectorOffDiagBlock ℏω EJ lam N P 0 (N / 2) hP (by omega)) :=
  paritySectorMatrix_reindex_eq_blockTridiag ℏω EJ lam N P 0 (N / 2) hP (by omega)

/-- **Theorem 6.6 applied directly to `H^{(N, P)}` parity sectors**: whenever all inner Schur
complements `S_1(E), …, S_K(E)` of the parity-sector block-tridiagonal form are invertible, `E` is
a secular root of `paritySectorMatrix ℏω EJ lam N P p M hM` iff `det(G_{00}(E)⁻¹) = 0`. -/
theorem truncatedHamiltonian_parity_secular_iff (ℏω EJ lam : ℝ) (N P p M : ℕ)
    (hP : 0 < P) (hM : 2 * M + p ≤ N) (E : ℂ)
    (hinv : ∀ j : Fin (M / P),
      IsUnit (blockCFInvAt (M / P)
        (paritySectorDiagBlock ℏω EJ lam N P p M hP hM)
        (paritySectorOffDiagBlock ℏω EJ lam N P p M hP hM) E (j.1 + 1))) :
    (paritySectorMatrix ℏω EJ lam N P p M hM - E • 1).det = 0 ↔
      (blockCFInv (M / P)
        (paritySectorDiagBlock ℏω EJ lam N P p M hP hM)
        (paritySectorOffDiagBlock ℏω EJ lam N P p M hP hM) E).det = 0 := by
  have hsub : (paritySectorMatrix ℏω EJ lam N P p M hM - E • 1).submatrix
        (parityBlockEquiv M hP) (parityBlockEquiv M hP) =
      blockTridiagMatrix (M / P)
        (paritySectorDiagBlock ℏω EJ lam N P p M hP hM)
        (paritySectorOffDiagBlock ℏω EJ lam N P p M hP hM) - E • 1 := by
    rw [← paritySectorMatrix_reindex_eq_blockTridiag ℏω EJ lam N P p M hP hM]
    ext x y
    simp [Matrix.one_apply, (parityBlockEquiv M hP).injective.eq_iff]
  rw [← Matrix.det_submatrix_equiv_self (parityBlockEquiv M hP), hsub]
  exact isEigenvalue_blockTridiag_iff_det_blockCFInv_zero (M / P) _ _ E hinv

/-! ## Section 3: Scalar `P = 1` Reduction (Eq. 1570) -/

/-- Scalar continued fraction denominator `A_0 - E - |B_0|² / (A_1 - E - ⋯)` (Eq. 1570). -/
noncomputable def scalarCFInv : (K : ℕ) → (ℕ → ℂ) → (ℕ → ℂ) → ℂ → ℂ
  | 0, a, _, E => a 0 - E
  | K + 1, a, b, E =>
      a 0 - E - ((‖b 0‖ ^ 2 : ℝ) : ℂ) /
        scalarCFInv K (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)) E

/-- **Scalar `P = 1` reduction (Eq. 1570)**: for block size `d _ = 1`, `blockCFInv` reduces
identically to the scalar Jacobi continued fraction `scalarCFInv`. -/
theorem blockCFInv_finOne_eq_scalar :
    ∀ (K : ℕ) (a b : ℕ → ℂ) (E : ℂ),
      blockCFInv K (d := fun _ ↦ 1) (fun k ↦ Matrix.of fun _ _ ↦ a k)
        (fun k ↦ Matrix.of fun _ _ ↦ b k) E 0 0 = scalarCFInv K a b E
  | 0, a, _, E => by simp [blockCFInv, blockCFInvAt, scalarCFInv]
  | K + 1, a, b, E => by
    have ih := blockCFInv_finOne_eq_scalar K (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)) E
    simp only [blockCFInv, blockCFInvAt_succ_zero, scalarCFInv] at ih ⊢
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      conjTranspose_apply, Matrix.inv_subsingleton, diagonal_apply_eq, Ring.inverse_eq_inv', ih]
    have hnorm : b 0 * star (b 0) = ((‖b 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [div_eq_mul_inv, ← hnorm]; ring

/-! ## Section 4: Non-Vacuity and Eq. (1562) Factor-Order Witness -/

/-- Concrete `K = 1`, `2 × 2`-block Hermitian witness demonstrating joint satisfiability of
Theorem 6.6 (`det_blockTridiag_sub_scalar` with non-symmetric real coupling block `B₀`, as in
`H^{(N, 2)}`) and showing that the transposed factor order `A₀ - E I - B₀ᴴ S₁⁻¹ B₀` from
Eq. gives a different Schur complement and determinant at `E = 0`. -/
theorem blockCF_nonHermitian_order_witness :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
      if k = 0 then 0 else Matrix.diagonal ![1, 2]
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ !![0, 0; 1, 0]
    (∀ k ≤ 1, (A k).IsHermitian) ∧
      IsUnit (blockCFInvAt 1 (d := fun _ ↦ 2) A B 0 1) ∧
      (blockTridiagMatrix 1 (d := fun _ ↦ 2) A B - (0 : ℂ) • 1).det =
        (blockCFInvAt 1 (d := fun _ ↦ 2) A B 0 1).det *
          (blockCFInv 1 (d := fun _ ↦ 2) A B 0).det ∧
      (blockCFInv 1 (d := fun _ ↦ 2) A B 0) ≠
        A 0 - (0 : ℂ) • 1 - (B 0)ᴴ * (A 1 - (0 : ℂ) • 1)⁻¹ * B 0 := by
  intro A B
  have hA : ∀ k ≤ 1, (A k).IsHermitian := fun k _ ↦ by
    by_cases hk : k = 0
    · simp [A, hk]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, hk, conjTranspose_apply]
  have hS1 : blockCFInvAt 1 (d := fun _ ↦ 2) A B 0 1 = Matrix.diagonal ![1, 2] := by
    simp [blockCFInvAt, A]
  have hdet1 : (blockCFInvAt 1 (d := fun _ ↦ 2) A B 0 1).det = 2 := by
    rw [hS1, Matrix.det_diagonal]; simp [Fin.prod_univ_two]
  have hu1 : IsUnit (blockCFInvAt 1 (d := fun _ ↦ 2) A B 0 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet1]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hdet := det_blockTridiag_sub_scalar 1 (d := fun _ ↦ 2) A B 0 (fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0; exact hu1)
  simp only [Fin.prod_univ_one] at hdet
  refine ⟨hA, hu1, hdet, fun hbad ↦ ?_⟩
  have hinv_diag : (Matrix.diagonal ![(1 : ℂ), 2])⁻¹ = Matrix.diagonal ![(1 : ℂ), (2 : ℂ)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h00 := congrFun (congrFun hbad 0) 0
  simp only [blockCFInv, blockCFInvAt_succ_zero, blockCFInvAt_zero_base, A, B, zero_smul,
    sub_zero, ↓reduceIte, Nat.one_ne_zero, hinv_diag] at h00
  norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    conjTranspose_apply] at h00

end Papers.arxiv_2601_04407
