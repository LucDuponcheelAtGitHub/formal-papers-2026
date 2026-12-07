module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Pratap Chauhan, Projesh Nath
   Choudhury, "SNT-Rank: Kronecker Products and Euclidean Distance Matrices", arXiv:2607.27037v1,
   https://arxiv.org/abs/2607.27037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2607_27037.Kronecker

import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.PolynomialOrder
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Euclidean Distance Matrices and Logarithmic SNT-Rank Upper Bounds

This module formalizes Euclidean distance matrices and the logarithmic SNT-rank upper bounds
(Theorem 1.1 and Corollaries 4.2–4.4) from Sections 1 and 4 of Bharat Pratap Chauhan and Projesh
Nath Choudhury, *SNT-Rank: Kronecker Products and Euclidean Distance Matrices* (`arXiv:2607.27037`).

## Main declarations

* `Papers.arxiv_2607_27037.edmMatrix`:
  the Euclidean distance matrix `A(x_1, ..., x_n) = ((x_i - x_j)^2)_{i,j}` (Eq. (1.1)).
* `Papers.arxiv_2607_27037.sntRank_edm_nat_two_mul_le`:
  the doubling recurrence `st_+(A(1, ..., 2n)) ≤ st_+(A(1, ..., n)) + 2` (Eq. (4.3)).
* `Papers.arxiv_2607_27037.sntRank_edm_nat_le_clog`,
  `Papers.arxiv_2607_27037.sntRank_edm_nat_le`:
  Theorem 1.1, `st_+(A(1, ..., n)) ≤ 2 ⌈log_2 n⌉`.
* `Papers.arxiv_2607_27037.sntRank_edm_int_le_clog`,
  `Papers.arxiv_2607_27037.sntRank_edm_int_le`:
  Corollary 4.2 for monotone integer sequences.
* `Papers.arxiv_2607_27037.sntRank_edm_harmonic_le_clog`,
  `Papers.arxiv_2607_27037.sntRank_edm_harmonic_le`:
  Corollary 4.3 for the harmonic sequence `(1, 1/2, ..., 1/n)`.
* `Papers.arxiv_2607_27037.sntRank_edm_rat_le_clog`,
  `Papers.arxiv_2607_27037.sntRank_edm_rat_le`:
  Corollary 4.4 for arbitrary rational parameters.

## Source correspondence

Corresponds to `SNT-rank-v4.tex` (`arXiv:2607.27037`), Section 1
(lines 130–145) and Section 4 (lines 1015–1273):
* Eq. (1.1): `edmMatrix`.
* Eq. (4.3): `sntRank_edm_nat_two_mul_le`.
* Theorem 1.1: `sntRank_edm_nat_le_clog`, `sntRank_edm_nat_le`.
* Corollary 4.2: `sntRank_edm_int_le_clog`, `sntRank_edm_int_le`.
* Corollary 4.3 (lines 1197–1228): `sntRank_edm_harmonic_le_clog`, `sntRank_edm_harmonic_le`.
* Corollary 4.4: `sntRank_edm_rat_le_clog`, `sntRank_edm_rat_le`.
-/

@[expose] public section

namespace Papers.arxiv_2607_27037

open Matrix
open scoped Kronecker

/-! ### 1. Euclidean distance matrices and basic invariance properties -/

/-- Given a family `x : ι → ℝ`, `edmMatrix x` is the symmetric nonnegative Euclidean distance
matrix `((x i - x j) ^ 2)_{i, j}`. -/
def edmMatrix {ι : Type*} (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (x i - x j) ^ 2

/-- Definitional expansion of `edmMatrix`. -/
theorem edmMatrix_def {ι : Type*} (x : ι → ℝ) :
    edmMatrix x = Matrix.of fun i j ↦ (x i - x j) ^ 2 :=
  rfl

@[simp]
theorem edmMatrix_apply {ι : Type*} (x : ι → ℝ) (i j : ι) :
    edmMatrix x i j = (x i - x j) ^ 2 :=
  rfl

/-- Every Euclidean distance matrix belongs to `𝒮_ι^+`. -/
theorem isSymmNonneg_edmMatrix {ι : Type*} (x : ι → ℝ) :
    IsSymmNonneg (edmMatrix x) := by
  refine ⟨Matrix.ext fun i j ↦ ?_, fun i j ↦ sq_nonneg _⟩
  simp only [Matrix.transpose_apply, edmMatrix_apply]
  ring

/-- Every diagonal entry of a Euclidean distance matrix vanishes. -/
theorem edmMatrix_diag {ι : Type*} (x : ι → ℝ) (i : ι) :
    edmMatrix x i i = 0 := by
  simp

@[simp]
theorem edmMatrix_submatrix {ι ι' : Type*} (x : ι → ℝ) (f : ι' → ι) :
    (edmMatrix x).submatrix f f = edmMatrix (x ∘ f) := by
  ext i j
  simp

/-- Simultaneously reindexing rows and columns of a Euclidean distance matrix reindexes its
parameter vector. -/
theorem edmMatrix_reindex {ι ι' : Type*} (e : ι ≃ ι') (x : ι → ℝ) :
    Matrix.reindex e e (edmMatrix x) = edmMatrix (x ∘ e.symm) := by
  ext i j
  simp

@[simp]
theorem edmMatrix_add_const {ι : Type*} (x : ι → ℝ) (c : ℝ) :
    edmMatrix (fun i ↦ x i + c) = edmMatrix x := by
  ext i j
  simp [add_sub_add_right_eq_sub]

@[simp]
theorem edmMatrix_smul {ι : Type*} (c : ℝ) (x : ι → ℝ) :
    edmMatrix (fun i ↦ c * x i) = c ^ 2 • edmMatrix x := by
  ext i j
  simp only [edmMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Pulling back parameters of a Euclidean distance matrix by any map `f` does not increase
SNT-rank. -/
theorem sntRank_edmMatrix_submatrix_le {ι ι' : Type*} [Finite ι] (x : ι → ℝ) (f : ι' → ι) :
    sntRank (edmMatrix (x ∘ f)) ≤ sntRank (edmMatrix x) := by
  rw [← edmMatrix_submatrix]
  exact sntRank_submatrix_le (isSymmNonneg_edmMatrix x) f

/-- Permuting parameters of a Euclidean distance matrix preserves SNT-rank. -/
theorem sntRank_edmMatrix_reindex {ι ι' : Type*} (e : ι ≃ ι') (x : ι → ℝ) :
    sntRank (edmMatrix (x ∘ e.symm)) = sntRank (edmMatrix x) := by
  rw [← edmMatrix_reindex]
  exact sntRank_reindex e (edmMatrix x)

/-- Scaling parameters of a Euclidean distance matrix by a nonzero scalar preserves SNT-rank. -/
theorem sntRank_edmMatrix_smul {ι : Type*} {c : ℝ} (hc : c ≠ 0) (x : ι → ℝ) :
    sntRank (edmMatrix (fun i ↦ c * x i)) = sntRank (edmMatrix x) := by
  rw [edmMatrix_smul, sntRank_smul_of_pos (sq_pos_of_ne_zero hc)]

/-! ### 2. Auxiliary 2 × 2 matrices and the doubling recurrence -/

/-- The `2 × 2` all-ones matrix `J_2` has SNT-rank `1`. -/
theorem sntRank_allOnes_two :
    sntRank !![(1 : ℝ), 1; 1, 1] = 1 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, 1]
  have hJ_symm : IsSymmNonneg J :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
     by intro i j; fin_cases i <;> fin_cases j <;> norm_num [J]⟩
  have hJ_eq : J = Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.vecMulVec_apply]
  have hle : sntRank J ≤ 1 := hJ_eq ▸ sntRank_vecMulVec_self_le fun _ ↦ zero_le_one
  have hne : sntRank J ≠ 0 := by
    intro h0
    have hJ0 := (sntRank_eq_zero_iff hJ_symm).mp h0
    have := congr_fun (congr_fun hJ0 0) 0
    simp [J] at this
  change sntRank J = 1
  omega

/-- The `2 × 2` reversal matrix `[[0, 1], [1, 0]]` has SNT-rank `2`. -/
theorem sntRank_swap_two :
    sntRank !![(0 : ℝ), 1; 1, 0] = 2 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
  have hS_symm : IsSymmNonneg S :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
     by intro i j; fin_cases i <;> fin_cases j <;> norm_num [S]⟩
  have hrk : S.rank = 2 := by
    have hdet : S.det ≠ 0 := by simp [S, Matrix.det_fin_two]
    simpa using Matrix.rank_of_det_ne_zero hdet
  exact sntRank_eq_two_of_rank_eq_two hS_symm hrk

private def foldHalfEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr i => ⟨2 * n - 1 - i.1, by omega⟩
  invFun k :=
    if hk : k.1 < n then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨2 * n - 1 - k.1, by omega⟩
  left_inv s := by
    rcases s with i | i
    · simp [i.2]
    · have hnot : ¬ 2 * n - 1 - i.1 < n := by omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv k := by
    by_cases hk : k.1 < n
    · simp [hk]
    · simp only [hk, ↓reduceDIte, Fin.ext_iff]
      omega

private def finTwoProdSumEquiv (α : Type*) : Fin 2 × α ≃ α ⊕ α where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun
    | Sum.inl a => (0, a)
    | Sum.inr a => (1, a)
  left_inv p := by
    rcases p with ⟨b, a⟩
    fin_cases b <;> rfl
  right_inv s := by
    rcases s with a | a <;> rfl

/-- For every `n : ℕ`, `st_+(A(1, ..., 2n)) ≤ st_+(A(1, ..., n)) + 2`. -/
theorem sntRank_edm_nat_two_mul_le (n : ℕ) :
    sntRank (edmMatrix fun i : Fin (2 * n) ↦ (i.1 + 1 : ℝ)) ≤
      sntRank (edmMatrix fun i : Fin n ↦ (i.1 + 1 : ℝ)) + 2 := by
  let x₂ : Fin (2 * n) → ℝ := fun i ↦ (i.1 + 1 : ℝ)
  let Mα : Matrix (Fin n) (Fin n) ℝ := edmMatrix fun i : Fin n ↦ (i.1 + 1 : ℝ)
  let u : Fin n → ℝ := fun i ↦ 2 * (n : ℝ) - 2 * (i.1 : ℝ) - 1
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u u
  have hu : ∀ i : Fin n, 0 ≤ u i := by
    intro i
    have hi : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
    dsimp [u]
    linarith
  have hX_symm : IsSymmNonneg X :=
    ⟨by ext i j; simp [X, Matrix.vecMulVec_apply, mul_comm],
     fun i j ↦ mul_nonneg (hu i) (hu j)⟩
  have hX_snt : sntRank X ≤ 1 := sntRank_vecMulVec_self_le hu
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, 1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
  have hJ_symm : IsSymmNonneg J :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
     by intro i j; fin_cases i <;> fin_cases j <;> norm_num [J]⟩
  have hS_symm : IsSymmNonneg S :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
     by intro i j; fin_cases i <;> fin_cases j <;> norm_num [S]⟩
  have hMα_symm : IsSymmNonneg Mα := isSymmNonneg_edmMatrix _
  have hre : sntRank (edmMatrix x₂) = sntRank (edmMatrix (x₂ ∘ foldHalfEquiv n)) := by
    simpa [Function.comp_def] using
      (sntRank_edmMatrix_reindex (foldHalfEquiv n).symm x₂).symm
  have hdecomp : edmMatrix (x₂ ∘ foldHalfEquiv n) =
      Matrix.reindex (finTwoProdSumEquiv (Fin n)) (finTwoProdSumEquiv (Fin n))
        (J ⊗ₖ Mα + S ⊗ₖ X) := by
    ext s t
    rcases s with i | i <;> rcases t with j | j
    · simp [x₂, foldHalfEquiv, finTwoProdSumEquiv, Mα, J, S, Matrix.kroneckerMap_apply]
    · have hj : (2 * n - 1 - j.1 : ℕ) + 1 = 2 * n - j.1 := by omega
      have hj_cast : ((2 * n - 1 - j.1 : ℕ) : ℝ) = 2 * (n : ℝ) - (j.1 : ℝ) - 1 := by
        have h1 : (((2 * n - 1 - j.1 : ℕ) + 1 : ℕ) : ℝ) = ((2 * n - j.1 : ℕ) : ℝ) := by
          exact_mod_cast hj
        have hjle : j.1 ≤ 2 * n := by omega
        push_cast [hjle] at h1
        linarith
      suffices ((i.1 : ℝ) + 1 - (((2 * n - 1 - j.1 : ℕ) : ℝ) + 1)) ^ 2 =
          ((i.1 : ℝ) + 1 - ((j.1 : ℝ) + 1)) ^ 2 + u i * u j by
        simpa [x₂, foldHalfEquiv, finTwoProdSumEquiv, Mα, X, J, S, Matrix.vecMulVec_apply] using
          this
      rw [hj_cast]
      dsimp [u]
      ring
    · have hi : (2 * n - 1 - i.1 : ℕ) + 1 = 2 * n - i.1 := by omega
      have hi_cast : ((2 * n - 1 - i.1 : ℕ) : ℝ) = 2 * (n : ℝ) - (i.1 : ℝ) - 1 := by
        have h1 : (((2 * n - 1 - i.1 : ℕ) + 1 : ℕ) : ℝ) = ((2 * n - i.1 : ℕ) : ℝ) := by
          exact_mod_cast hi
        have hile : i.1 ≤ 2 * n := by omega
        push_cast [hile] at h1
        linarith
      suffices (((2 * n - 1 - i.1 : ℕ) : ℝ) + 1 - ((j.1 : ℝ) + 1)) ^ 2 =
          ((i.1 : ℝ) + 1 - ((j.1 : ℝ) + 1)) ^ 2 + u i * u j by
        simpa [x₂, foldHalfEquiv, finTwoProdSumEquiv, Mα, X, J, S, Matrix.vecMulVec_apply] using
          this
      rw [hi_cast]
      dsimp [u]
      ring
    · have hi : (2 * n - 1 - i.1 : ℕ) + 1 = 2 * n - i.1 := by omega
      have hj : (2 * n - 1 - j.1 : ℕ) + 1 = 2 * n - j.1 := by omega
      have hi_cast : ((2 * n - 1 - i.1 : ℕ) : ℝ) = 2 * (n : ℝ) - (i.1 : ℝ) - 1 := by
        have h1 : (((2 * n - 1 - i.1 : ℕ) + 1 : ℕ) : ℝ) = ((2 * n - i.1 : ℕ) : ℝ) := by
          exact_mod_cast hi
        have hile : i.1 ≤ 2 * n := by omega
        push_cast [hile] at h1
        linarith
      have hj_cast : ((2 * n - 1 - j.1 : ℕ) : ℝ) = 2 * (n : ℝ) - (j.1 : ℝ) - 1 := by
        have h1 : (((2 * n - 1 - j.1 : ℕ) + 1 : ℕ) : ℝ) = ((2 * n - j.1 : ℕ) : ℝ) := by
          exact_mod_cast hj
        have hjle : j.1 ≤ 2 * n := by omega
        push_cast [hjle] at h1
        linarith
      suffices (((2 * n - 1 - i.1 : ℕ) : ℝ) + 1 - (((2 * n - 1 - j.1 : ℕ) : ℝ) + 1)) ^ 2 =
          ((i.1 : ℝ) + 1 - ((j.1 : ℝ) + 1)) ^ 2 by
        simpa [x₂, foldHalfEquiv, finTwoProdSumEquiv, Mα, J, S] using this
      rw [hi_cast, hj_cast]
      ring
  calc
    sntRank (edmMatrix fun i : Fin (2 * n) ↦ (i.1 + 1 : ℝ))
      = sntRank (edmMatrix (x₂ ∘ foldHalfEquiv n)) := hre
    _ = sntRank (J ⊗ₖ Mα + S ⊗ₖ X) := by rw [hdecomp, sntRank_reindex]
    _ ≤ sntRank (J ⊗ₖ Mα) + sntRank (S ⊗ₖ X) :=
      sntRank_add_le (hJ_symm.kronecker hMα_symm) (hS_symm.kronecker hX_symm)
    _ ≤ sntRank J * sntRank Mα + sntRank S * sntRank X :=
      Nat.add_le_add (sntRank_kronecker_le hJ_symm hMα_symm) (sntRank_kronecker_le hS_symm hX_symm)
    _ ≤ 1 * sntRank Mα + 2 * 1 := by
      rw [sntRank_allOnes_two, sntRank_swap_two]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hX_snt) _
    _ = sntRank (edmMatrix fun i : Fin n ↦ (i.1 + 1 : ℝ)) + 2 := by ring

/-! ### 3. Logarithmic SNT-rank upper bounds for Euclidean distance matrices -/

private theorem sntRank_edm_nat_two_pow_le (k : ℕ) :
    sntRank (edmMatrix fun i : Fin (2 ^ k) ↦ (i.1 + 1 : ℝ)) ≤ 2 * k := by
  induction k with
  | zero =>
    have h0 : (edmMatrix fun i : Fin (2 ^ 0) ↦ (i.1 + 1 : ℝ)) = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [h0, sntRank_zero]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    let e : Fin (2 * 2 ^ k) ≃ Fin (2 ^ (k + 1)) := finCongr hpow.symm
    have hcomp : (fun i : Fin (2 ^ (k + 1)) ↦ (i.1 + 1 : ℝ)) ∘ e =
        fun i : Fin (2 * 2 ^ k) ↦ (i.1 + 1 : ℝ) := by
      ext i
      simp [e]
    have hre : sntRank (edmMatrix fun i : Fin (2 ^ (k + 1)) ↦ (i.1 + 1 : ℝ)) =
        sntRank (edmMatrix fun i : Fin (2 * 2 ^ k) ↦ (i.1 + 1 : ℝ)) := by
      rw [← hcomp]
      simpa using (sntRank_edmMatrix_reindex e.symm
        (fun i : Fin (2 ^ (k + 1)) ↦ (i.1 + 1 : ℝ))).symm
    rw [hre]
    calc
      sntRank (edmMatrix fun i : Fin (2 * 2 ^ k) ↦ (i.1 + 1 : ℝ))
        ≤ sntRank (edmMatrix fun i : Fin (2 ^ k) ↦ (i.1 + 1 : ℝ)) + 2 :=
          sntRank_edm_nat_two_mul_le (2 ^ k)
      _ ≤ 2 * k + 2 := Nat.add_le_add_right ih 2
      _ = 2 * (k + 1) := by ring

/-- For every `n : ℕ`, `st_+(A(1, ..., n)) ≤ 2 * Nat.clog 2 n`. -/
theorem sntRank_edm_nat_le_clog (n : ℕ) :
    sntRank (edmMatrix fun i : Fin n ↦ (i.1 + 1 : ℝ)) ≤ 2 * Nat.clog 2 n := by
  let k := Nat.clog 2 n
  have hle : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  let f : Fin n → Fin (2 ^ k) := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hle⟩
  have hcomp : (fun j : Fin (2 ^ k) ↦ (j.1 + 1 : ℝ)) ∘ f =
      fun i : Fin n ↦ (i.1 + 1 : ℝ) := rfl
  calc
    sntRank (edmMatrix fun i : Fin n ↦ (i.1 + 1 : ℝ))
      = sntRank (edmMatrix ((fun j : Fin (2 ^ k) ↦ (j.1 + 1 : ℝ)) ∘ f)) := by rw [hcomp]
    _ ≤ sntRank (edmMatrix fun j : Fin (2 ^ k) ↦ (j.1 + 1 : ℝ)) :=
      sntRank_edmMatrix_submatrix_le _ f
    _ ≤ 2 * k := sntRank_edm_nat_two_pow_le k

private lemma clog_two_eq_natCeil_logb (n : ℕ) :
    Nat.clog 2 n = ⌈Real.logb 2 (n : ℝ)⌉₊ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hiff : ∀ k : ℕ, Nat.clog 2 n ≤ k ↔ ⌈Real.logb 2 (n : ℝ)⌉₊ ≤ k := fun k ↦ by
    rw [Nat.clog_le_iff_le_pow (by decide), Nat.ceil_le, Real.logb,
      div_le_iff₀ hlog2_pos, Real.log_le_iff_le_exp hn_pos]
    have hexp : Real.exp ((k : ℝ) * Real.log 2) = ((2 ^ k : ℕ) : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos h2_pos, Real.rpow_natCast]
      norm_cast
    rw [hexp, Nat.cast_le]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- For every `n : ℕ`, `st_+(A(1, ..., n)) ≤ 2 ⌈log_2 n⌉`. -/
theorem sntRank_edm_nat_le (n : ℕ) :
    sntRank (edmMatrix fun i : Fin n ↦ (i.1 + 1 : ℝ)) ≤ 2 * ⌈Real.logb 2 n⌉₊ := by
  have hlog : Nat.clog 2 n = ⌈Real.logb 2 (n : ℝ)⌉₊ := clog_two_eq_natCeil_logb n
  rw [← hlog]
  exact sntRank_edm_nat_le_clog n

/-- If `x_1 ≤ x_2 ≤ ... ≤ x_n` are integers, then
`st_+(A(x_1, ..., x_n)) ≤ 2 * Nat.clog 2 (x_n - x_1 + 1).toNat`. -/
theorem sntRank_edm_int_le_clog {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) (hx : Monotone x) :
    sntRank (edmMatrix fun i ↦ (x i : ℝ)) ≤
      2 * Nat.clog 2 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ - x ⟨0, hn⟩ + 1).toNat := by
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let m : ℕ := (x i₁ - x i₀ + 1).toNat
  have h01 : x i₀ ≤ x i₁ := hx (Nat.zero_le _)
  have hm_cast : (m : ℤ) = x i₁ - x i₀ + 1 := Int.toNat_of_nonneg (by omega)
  let f : Fin n → Fin m := fun i ↦ ⟨(x i - x i₀).toNat, by
    have h0i : x i₀ ≤ x i := hx (Nat.zero_le i.1)
    have hi1 : x i ≤ x i₁ := hx (Nat.le_sub_one_of_lt i.2)
    omega⟩
  have hshift : edmMatrix (fun i : Fin n ↦ (x i : ℝ)) =
      edmMatrix ((fun j : Fin m ↦ (j.1 + 1 : ℝ)) ∘ f) := by
    rw [← edmMatrix_add_const (fun i : Fin n ↦ (x i : ℝ)) (1 - (x i₀ : ℝ))]
    ext i j
    have h0i : x i₀ ≤ x i := hx (Nat.zero_le i.1)
    have h0j : x i₀ ≤ x j := hx (Nat.zero_le j.1)
    have hfi : ((x i - x i₀).toNat : ℝ) = (x i : ℝ) - (x i₀ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr h0i)
    have hfj : ((x j - x i₀).toNat : ℝ) = (x j : ℝ) - (x i₀ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr h0j)
    simp only [edmMatrix_apply, Function.comp_apply, f]
    rw [hfi, hfj]
    ring
  calc
    sntRank (edmMatrix fun i ↦ (x i : ℝ))
      = sntRank (edmMatrix ((fun j : Fin m ↦ (j.1 + 1 : ℝ)) ∘ f)) := by rw [hshift]
    _ ≤ sntRank (edmMatrix fun j : Fin m ↦ (j.1 + 1 : ℝ)) :=
      sntRank_edmMatrix_submatrix_le _ f
    _ ≤ 2 * Nat.clog 2 m := sntRank_edm_nat_le_clog m

/-- If `x_1 ≤ x_2 ≤ ... ≤ x_n` are integers, then
`st_+(A(x_1, ..., x_n)) ≤ 2 ⌈log_2(x_n - x_1 + 1)⌉`. -/
theorem sntRank_edm_int_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) (hx : Monotone x) :
    sntRank (edmMatrix fun i ↦ (x i : ℝ)) ≤
      2 * ⌈Real.logb 2 ((x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ - x ⟨0, hn⟩ + 1 : ℤ) : ℝ)⌉₊ := by
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let m : ℕ := (x i₁ - x i₀ + 1).toNat
  have h01 : x i₀ ≤ x i₁ := hx (Nat.zero_le _)
  have hm_real : (m : ℝ) = ((x i₁ - x i₀ + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hlog : Nat.clog 2 m = ⌈Real.logb 2 (m : ℝ)⌉₊ := clog_two_eq_natCeil_logb m
  calc
    sntRank (edmMatrix fun i ↦ (x i : ℝ))
      ≤ 2 * Nat.clog 2 m := sntRank_edm_int_le_clog hn x hx
    _ = 2 * ⌈Real.logb 2 (m : ℝ)⌉₊ := by rw [hlog]
    _ = 2 * ⌈Real.logb 2 ((x i₁ - x i₀ + 1 : ℤ) : ℝ)⌉₊ := by rw [hm_real]

/-- For the harmonic sequence `x_i = 1 / i`, `st_+(A(1, 1/2, ..., 1/n)) ≤ 2 * Nat.clog 2 n`. -/
theorem sntRank_edm_harmonic_le_clog (n : ℕ) :
    sntRank (edmMatrix fun i : Fin n ↦ (1 : ℝ) / (i.1 + 1 : ℝ)) ≤ 2 * Nat.clog 2 n := by
  let d : Fin n → ℝ := fun i ↦ (1 : ℝ) / (i.1 + 1 : ℝ) ^ 2
  have hd : ∀ i : Fin n, 0 < d i := fun i ↦ by
    dsimp [d]
    positivity
  have hdiag : edmMatrix (fun i : Fin n ↦ (1 : ℝ) / (i.1 + 1 : ℝ)) =
      Matrix.diagonal d * (edmMatrix fun i : Fin n ↦ (i.1 + 1 : ℝ)) * (Matrix.diagonal d)ᵀ := by
    ext i j
    have hi : (i.1 : ℝ) + 1 ≠ 0 := by positivity
    have hj : (j.1 : ℝ) + 1 ≠ 0 := by positivity
    simp only [edmMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, d]
    field_simp [hi, hj]
    ring
  rw [hdiag, sntRank_conj_diagonal_pos hd]
  exact sntRank_edm_nat_le_clog n

/-- For the harmonic sequence `x_i = 1 / i`, `st_+(A(1, 1/2, ..., 1/n)) ≤ 2 ⌈log_2 n⌉`. -/
theorem sntRank_edm_harmonic_le (n : ℕ) :
    sntRank (edmMatrix fun i : Fin n ↦ (1 : ℝ) / (i.1 + 1 : ℝ)) ≤ 2 * ⌈Real.logb 2 n⌉₊ := by
  have hlog : Nat.clog 2 n = ⌈Real.logb 2 (n : ℝ)⌉₊ := clog_two_eq_natCeil_logb n
  rw [← hlog]
  exact sntRank_edm_harmonic_le_clog n

/-- For rational parameters `x_i = p_i / q_i` with `p_i ∈ ℤ` and `q_i ∈ ℕ_{> 0}`, setting
`Q := lcm(q_1, ..., q_n)` and `y_i := (Q / q_i) * p_i`,
`st_+(A(x_1, ..., x_n)) ≤ 2 * Nat.clog 2 (max_i y_i - min_i y_i + 1).toNat`. -/
theorem sntRank_edm_rat_le_clog {n : ℕ} (hn : 0 < n) (p : Fin n → ℤ) (q : Fin n → ℕ)
    (hq : ∀ i, 0 < q i) :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let Q := Finset.univ.lcm q
    let y : Fin n → ℤ := fun i ↦ ((Q / q i : ℕ) : ℤ) * p i
    sntRank (edmMatrix fun i ↦ (p i : ℝ) / (q i : ℝ)) ≤
      2 * Nat.clog 2
        (Finset.univ.sup' Finset.univ_nonempty y -
          Finset.univ.inf' Finset.univ_nonempty y + 1).toNat := by
  intro _ Q y
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    rcases Finset.lcm_eq_zero_iff.mp hQ0 with ⟨i, _, hqi0⟩
    exact (hq i).ne' hqi0
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero hQ_ne
  have hy_eq : (fun i : Fin n ↦ (y i : ℝ)) =
      fun i : Fin n ↦ (Q : ℝ) * ((p i : ℝ) / (q i : ℝ)) := by
    ext i
    have hdvd : q i ∣ Q := Finset.dvd_lcm (Finset.mem_univ i)
    have hmul : (Q / q i) * q i = Q := Nat.div_mul_cancel hdvd
    have hmul_real : ((Q / q i : ℕ) : ℝ) * (q i : ℝ) = (Q : ℝ) := by exact_mod_cast hmul
    have hqi_ne : (q i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq i).ne'
    simp only [y, Int.cast_mul, Int.cast_natCast]
    field_simp [hqi_ne]
    linear_combination (p i : ℝ) * hmul_real
  let σ : Equiv.Perm (Fin n) := Tuple.sort y
  have hy_sort : Monotone (y ∘ σ) := Tuple.monotone_sort y
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hmax : (y ∘ σ) i₁ = Finset.univ.sup' Finset.univ_nonempty y := by
    apply le_antisymm (Finset.le_sup' y (Finset.mem_univ _))
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hle : σ.symm i ≤ i₁ := Nat.le_sub_one_of_lt (σ.symm i).2
    simpa [Function.comp_apply] using hy_sort hle
  have hmin : (y ∘ σ) i₀ = Finset.univ.inf' Finset.univ_nonempty y := by
    apply le_antisymm _ (Finset.inf'_le y (Finset.mem_univ _))
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    have hle : i₀ ≤ σ.symm i := Nat.zero_le _
    simpa [Function.comp_apply] using hy_sort hle
  calc
    sntRank (edmMatrix fun i ↦ (p i : ℝ) / (q i : ℝ))
      = sntRank (edmMatrix fun i ↦ (Q : ℝ) * ((p i : ℝ) / (q i : ℝ))) :=
        (sntRank_edmMatrix_smul (Nat.cast_ne_zero.mpr hQ_pos.ne') _).symm
    _ = sntRank (edmMatrix fun i ↦ (y i : ℝ)) := by rw [← hy_eq]
    _ = sntRank (edmMatrix ((fun i ↦ (y i : ℝ)) ∘ σ)) :=
      (sntRank_edmMatrix_reindex σ.symm _).symm
    _ ≤ 2 * Nat.clog 2 ((y ∘ σ) i₁ - (y ∘ σ) i₀ + 1).toNat :=
      sntRank_edm_int_le_clog hn (y ∘ σ) hy_sort
    _ = 2 * Nat.clog 2
          (Finset.univ.sup' Finset.univ_nonempty y -
            Finset.univ.inf' Finset.univ_nonempty y + 1).toNat := by
      rw [hmax, hmin]

/-- For rational parameters `x_i = p_i / q_i` with `p_i ∈ ℤ` and `q_i ∈ ℕ_{> 0}`, setting
`Q := lcm(q_1, ..., q_n)` and `y_i := (Q / q_i) * p_i`,
`st_+(A(x_1, ..., x_n)) ≤ 2 ⌈log_2(max_i y_i - min_i y_i + 1)⌉`. -/
theorem sntRank_edm_rat_le {n : ℕ} (hn : 0 < n) (p : Fin n → ℤ) (q : Fin n → ℕ)
    (hq : ∀ i, 0 < q i) :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let Q := Finset.univ.lcm q
    let y : Fin n → ℤ := fun i ↦ ((Q / q i : ℕ) : ℤ) * p i
    sntRank (edmMatrix fun i ↦ (p i : ℝ) / (q i : ℝ)) ≤
      2 * ⌈Real.logb 2
        ((Finset.univ.sup' Finset.univ_nonempty y -
          Finset.univ.inf' Finset.univ_nonempty y + 1 : ℤ) : ℝ)⌉₊ := by
  intro _ Q y
  let m : ℕ :=
    (Finset.univ.sup' Finset.univ_nonempty y - Finset.univ.inf' Finset.univ_nonempty y + 1).toNat
  have hle : Finset.univ.inf' Finset.univ_nonempty y ≤ Finset.univ.sup' Finset.univ_nonempty y :=
    le_trans (Finset.inf'_le y (Finset.mem_univ ⟨0, hn⟩))
      (Finset.le_sup' y (Finset.mem_univ ⟨0, hn⟩))
  have hm_real : (m : ℝ) =
      ((Finset.univ.sup' Finset.univ_nonempty y -
        Finset.univ.inf' Finset.univ_nonempty y + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hlog : Nat.clog 2 m = ⌈Real.logb 2 (m : ℝ)⌉₊ := clog_two_eq_natCeil_logb m
  calc
    sntRank (edmMatrix fun i ↦ (p i : ℝ) / (q i : ℝ))
      ≤ 2 * Nat.clog 2 m := sntRank_edm_rat_le_clog hn p q hq
    _ = 2 * ⌈Real.logb 2 (m : ℝ)⌉₊ := by rw [hlog]
    _ = 2 * ⌈Real.logb 2
          ((Finset.univ.sup' Finset.univ_nonempty y -
            Finset.univ.inf' Finset.univ_nonempty y + 1 : ℤ) : ℝ)⌉₊ := by
      rw [hm_real]

end Papers.arxiv_2607_27037
