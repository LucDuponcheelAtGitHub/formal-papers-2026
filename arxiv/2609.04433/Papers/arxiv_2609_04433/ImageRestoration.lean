module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Juan R. Torregrosa,
   "Improving the efficiency of a Hyperpower method for approximating inverse matrices",
   arXiv:2609.04433 (v1), https://arxiv.org/abs/2609.04433v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Benchmark Matrix Families and Tikhonov Regularization in Image Restoration

This module formalizes the mathematical matrix constructions and spectral contraction bounds
from Section 5 and Subsection 5.1 (*Application to digital image
restoration*) of Cordero and Torregrosa, *Improving the efficiency of a Hyperpower method for
approximating inverse matrices* (`arXiv:2609.04433v1`).

## Main declarations

- `Papers.arxiv_2609_04433.lehmerMatrix`, `Papers.arxiv_2609_04433.lehmerMatrix_isSymm`,
  `Papers.arxiv_2609_04433.trace_lehmerMatrix`: the symmetric `n × n` Lehmer matrix and
  its trace identity `tr(A) = n`.
- `Papers.arxiv_2609_04433.riemannMatrix`, `Papers.arxiv_2609_04433.riemannMatrix_not_isSymm`:
  the `n × n` Riemann matrix and counterexample showing non-symmetry for `n ≥ 2`.
- `Papers.arxiv_2609_04433.hilbertHalfMatrix` and
  `Papers.arxiv_2609_04433.hilbertHalfMatrix_isSymm`: the symmetric Hankel test matrix
  `a_{i,j} = 0.5 / (n - i - j + 1.5)`.
- `Papers.arxiv_2609_04433.leslieMatrix` and
  `Papers.arxiv_2609_04433.det_leslieMatrix`: the `n × n` Leslie population matrix and
  its determinant formula `(-1)^(n-1) f_n ∏_{i=1}^{n-1} s_i`.
- `Papers.arxiv_2609_04433.tikhonovMatrix`, `Papers.arxiv_2609_04433.tikhonovMatrix_posDef`,
  `Papers.arxiv_2609_04433.tikhonovMatrix_isUnit`: symmetric positive definiteness and
  invertibility of `A_reg = Aᵀ A + λ I` for `λ > 0`.
- `Papers.arxiv_2609_04433.tikhonovInitApprox`,
  `Papers.arxiv_2609_04433.tikhonov_initial_residual_quadratic_bound`,
  `Papers.arxiv_2609_04433.tikhonov_initial_residual_spectralRadius_real_lt_one`, and
  `Papers.arxiv_2609_04433.tikhonov_initial_residual_spectralRadius_lt_one`: quadratic-form
  contraction and direct spectral radius bound `ρ(I - A_reg X₀) < 1` for
  `X₀ = A_regᵀ / ‖A_reg‖_F²`.

## Source correspondence

- Section 5 (`ex_article.tex:350-383`, benchmark matrices): `lehmerMatrix`,
  `lehmerMatrix_isSymm`, `trace_lehmerMatrix`, `riemannMatrix`, `riemannMatrix_not_isSymm`,
  `hilbertHalfMatrix`, `hilbertHalfMatrix_isSymm`, `leslieMatrix`, `det_leslieMatrix`,
  `isUnit_leslieMatrix`.
- Subsection 5.1 (`ex_article.tex:454-485`, *Application to digital image restoration*):
  `tikhonovMatrix`, `tikhonovMatrix_isSymm`, `tikhonovMatrix_posDef`, `tikhonovMatrix_isUnit`,
  `tikhonovInitApprox`, `tikhonov_initial_residual_quadratic_bound`,
  `tikhonov_initial_residual_spectralRadius_real_lt_one`,
  `tikhonov_initial_residual_spectralRadius_lt_one`.

## Formalization Notes

- In `ex_article.tex:359-367` (Section 5, description of Table 6), the Riemann matrix is
  informally referred to as symmetric, whereas `a_{i,j} = i - 1` for `i ∣ j` and `-1` otherwise is
  non-symmetric for `n ≥ 2` (`a_{1,2} = 0 ≠ -1 = a_{2,1}`, proved in `riemannMatrix_not_isSymm`).
-/

public section

namespace Papers.arxiv_2609_04433

open scoped Matrix

section BenchmarkMatrices

/-- The `n × n` Lehmer matrix `a_{i,j} = min(i+1, j+1) / max(i+1, j+1)` (0-indexed `Fin n`). -/
@[expose] noncomputable def lehmerMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i ≤ j then ((i.1 + 1 : ℕ) : ℝ) / ((j.1 + 1 : ℕ) : ℝ)
    else ((j.1 + 1 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ)

/-- Unfolding lemma for `lehmerMatrix`. -/
theorem lehmerMatrix_apply (n : ℕ) (i j : Fin n) :
    lehmerMatrix n i j =
      if i ≤ j then ((i.1 + 1 : ℕ) : ℝ) / ((j.1 + 1 : ℕ) : ℝ)
      else ((j.1 + 1 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := rfl

/-- Every Lehmer matrix is symmetric (`Aᵀ = A`). -/
theorem lehmerMatrix_isSymm (n : ℕ) : (lehmerMatrix n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, lehmerMatrix_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h1 : ¬ (j ≤ i) := not_le.mpr hlt
    have h2 : i ≤ j := le_of_lt hlt
    simp [h1, h2]
  · simp
  · have h1 : j ≤ i := le_of_lt hgt
    have h2 : ¬ (i ≤ j) := not_le.mpr hgt
    simp [h1, h2]

/-- The trace of the `n × n` Lehmer matrix equals `n`. -/
theorem trace_lehmerMatrix (n : ℕ) : Matrix.trace (lehmerMatrix n) = (n : ℝ) := by
  rw [Matrix.trace]
  have hdiag : ∀ i : Fin n, Matrix.diag (lehmerMatrix n) i = 1 := by
    intro i
    simp only [Matrix.diag_apply, lehmerMatrix_apply, le_refl, ↓reduceIte]
    have hne : ((i.1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.1)
    exact div_self hne
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag i]
  simp

/-- The `n × n` shifted Hilbert/Hankel benchmark matrix
`a_{i,j} = 0.5 / (n - (i + 1) - (j + 1) + 1.5)` (0-indexed `Fin n`). -/
@[expose] noncomputable def hilbertHalfMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (0.5 : ℝ) / ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ) + 1.5)

/-- Unfolding lemma for `hilbertHalfMatrix`. -/
theorem hilbertHalfMatrix_apply (n : ℕ) (i j : Fin n) :
    hilbertHalfMatrix n i j =
      (0.5 : ℝ) / ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ) + 1.5) := rfl

/-- `hilbertHalfMatrix n` is symmetric (`Aᵀ = A`). -/
theorem hilbertHalfMatrix_isSymm (n : ℕ) : (hilbertHalfMatrix n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hilbertHalfMatrix_apply]
  ring_nf

/-- The `n × n` Leslie population matrix with top row `f` and subdiagonal `s`
(`s_i` at `(i+1, i)`). -/
@[expose] def leslieMatrix {n : ℕ} (f s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then f j
    else if i.1 = j.1 + 1 then s j
    else 0

/-- Unfolding lemma for `leslieMatrix`. -/
theorem leslieMatrix_apply {n : ℕ} (f s : Fin n → ℝ) (i j : Fin n) :
    leslieMatrix f s i j =
      if i.1 = 0 then f j
      else if i.1 = j.1 + 1 then s j
      else 0 := rfl

/-- Determinant of the `(m + 1) × (m + 1)` Leslie matrix:
`det(L) = (-1)^m f_m ∏_{i=0}^{m-1} s_i`. -/
theorem det_leslieMatrix : ∀ (m : ℕ) (f s : Fin (m + 1) → ℝ),
    (leslieMatrix f s).det = (-1 : ℝ) ^ m * f (Fin.last m) * ∏ i : Fin m, s i.castSucc
  | 0, f, s => by
    have h1 : leslieMatrix f s = Matrix.of fun (_ _ : Fin 1) ↦ f 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp [leslieMatrix_apply]
    rw [h1, Matrix.det_fin_one]
    simp
  | m + 1, f, s => by
    rw [Matrix.det_succ_column_zero]
    have hsum : ∀ i : Fin (m + 2),
        (-1 : ℝ) ^ (i : ℕ) * leslieMatrix f s i 0 *
            ((leslieMatrix f s).submatrix i.succAbove Fin.succ).det =
          if i = 0 then
            f 0 * ((leslieMatrix f s).submatrix (0 : Fin (m + 2)).succAbove Fin.succ).det
          else if i = 1 then
            -s 0 * ((leslieMatrix f s).submatrix (1 : Fin (m + 2)).succAbove Fin.succ).det
          else 0 := by
      intro i
      rcases i with ⟨_ | _ | k, hk⟩
      · simp [leslieMatrix_apply]
      · simp [leslieMatrix_apply]
      · have hne0 : (⟨k + 2, hk⟩ : Fin (m + 2)) ≠ 0 := by
          intro h; cases h
        have hne1 : (⟨k + 2, hk⟩ : Fin (m + 2)) ≠ 1 := by
          intro h; cases h
        simp [leslieMatrix_apply, hne0, hne1]
    have hcol0 : ((leslieMatrix f s).submatrix Fin.succ Fin.succ).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last m)
      intro i
      simp only [Matrix.submatrix_apply, leslieMatrix_apply, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Fin.val_last]
      have hne : i.1 ≠ m + 1 := by omega
      simp [hne]
    have hsub1 : (leslieMatrix f s).submatrix (1 : Fin (m + 2)).succAbove Fin.succ =
        leslieMatrix (fun j : Fin (m + 1) ↦ f j.succ) (fun j : Fin (m + 1) ↦ s j.succ) := by
      ext i j
      simp only [Matrix.submatrix_apply, leslieMatrix_apply, Fin.val_succ]
      rcases i with ⟨_ | k, hk⟩
      · simp [Fin.succAbove]
      · have hle : (1 : Fin (m + 2)) ≤ (⟨k + 1, hk⟩ : Fin (m + 1)).castSucc := by
          rcases m with _ | m
          · omega
          · simp [Fin.le_def]
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        simp
    rw [Finset.sum_congr rfl fun i _ ↦ hsum i, Finset.sum_eq_single 1]
    · have h10 : (1 : Fin (m + 2)) ≠ 0 := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
      simp only [h10, ↓reduceIte, hsub1, det_leslieMatrix m]
      have hprod : ∏ i : Fin (m + 1), s i.castSucc =
          s (0 : Fin (m + 1)).castSucc * ∏ i : Fin m, s i.succ.castSucc :=
        Fin.prod_univ_succ (fun i : Fin (m + 1) ↦ s i.castSucc)
      have hlast : f (Fin.last m).succ = f (Fin.last (m + 1)) := rfl
      have hcast0 : s (0 : Fin (m + 1)).castSucc = s 0 := rfl
      have hprod_eq : (∏ i : Fin m, s i.succ.castSucc) = ∏ i : Fin m, s i.castSucc.succ := rfl
      rw [hlast, hprod, hcast0, ← hprod_eq, pow_succ']
      ring
    · intro i _ hi1
      rcases i with ⟨_ | _ | k, hk⟩
      · simp [Fin.succAbove_zero, hcol0]
      · exact absurd rfl hi1
      · have hne0 : (⟨k + 2, hk⟩ : Fin (m + 2)) ≠ 0 := by intro h; cases h
        simp [hne0, hi1]
    · intro h1
      exact absurd (Finset.mem_univ 1) h1

/-- The `(m + 1) × (m + 1)` Leslie matrix is invertible (`IsUnit`) whenever `f_m ≠ 0` and
`s_i ≠ 0` for all `i < m`. -/
theorem isUnit_leslieMatrix {m : ℕ} {f s : Fin (m + 1) → ℝ}
    (hf : f (Fin.last m) ≠ 0) (hs : ∀ i : Fin m, s i.castSucc ≠ 0) :
    IsUnit (leslieMatrix f s) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_leslieMatrix]
  refine IsUnit.mk0 _ ?_
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num)) hf) ?_
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs i

/-- The `n × n` Riemann matrix (`ex_article.tex:360-366`), with 0-indexed entry
`(i : ℝ)` if `(i + 1) ∣ (j + 1)` and `-1` otherwise. -/
@[expose] def riemannMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i.1 + 1) ∣ (j.1 + 1) then (i.1 : ℝ) else (-1 : ℝ)

/-- Unfolding lemma for `riemannMatrix`. -/
theorem riemannMatrix_apply (n : ℕ) (i j : Fin n) :
    riemannMatrix n i j = if (i.1 + 1) ∣ (j.1 + 1) then (i.1 : ℝ) else (-1 : ℝ) := rfl

/-- For every `n ≥ 2`, the Riemann matrix is not symmetric (`a_{1,2} = 0 ≠ -1 = a_{2,1}` in
1-based indexing). -/
theorem riemannMatrix_not_isSymm {n : ℕ} (hn : 2 ≤ n) : ¬ (riemannMatrix n).IsSymm := by
  intro hsym
  have h01 : (riemannMatrix n)ᵀ ⟨0, by omega⟩ ⟨1, by omega⟩ =
      riemannMatrix n ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    congrFun (congrFun hsym ⟨0, by omega⟩) ⟨1, by omega⟩
  simp [Matrix.transpose_apply, riemannMatrix_apply] at h01

end BenchmarkMatrices

section TikhonovDef

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Tikhonov-regularized normal matrix `A_reg = Aᵀ A + λ I` (`\lambda > 0`) used in Subsection 5.1
(*Application to digital image restoration*). -/
@[expose] def tikhonovMatrix (A : Matrix n n ℝ) (lam : ℝ) : Matrix n n ℝ :=
  Aᵀ * A + lam • (1 : Matrix n n ℝ)

/-- Unfolding lemma for `tikhonovMatrix`. -/
theorem tikhonovMatrix_def (A : Matrix n n ℝ) (lam : ℝ) :
    tikhonovMatrix A lam = Aᵀ * A + lam • (1 : Matrix n n ℝ) := rfl

/-- `A_reg = Aᵀ A + λ I` is symmetric (`A_regᵀ = A_reg`). -/
theorem tikhonovMatrix_isSymm (A : Matrix n n ℝ) (lam : ℝ) :
    (tikhonovMatrix A lam).IsSymm := by
  rw [Matrix.IsSymm, tikhonovMatrix_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- For every `λ > 0`, `A_reg = Aᵀ A + λ I` is symmetric positive definite (`Matrix.PosDef`). -/
theorem tikhonovMatrix_posDef (A : Matrix n n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (tikhonovMatrix A lam).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨tikhonovMatrix_isSymm A lam, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [tikhonovMatrix_def, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ dotProduct (A *ᵥ x) (A *ᵥ x) := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h2 : 0 < dotProduct x x := by
    rw [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ?_
    have hex : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  nlinarith

/-- For every `λ > 0`, `A_reg = Aᵀ A + λ I` is invertible (`IsUnit`). -/
theorem tikhonovMatrix_isUnit (A : Matrix n n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (tikhonovMatrix A lam) :=
  (tikhonovMatrix_posDef A hlam).isUnit

end TikhonovDef

section FrobeniusInitialization

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedSpace

/-- Initial inverse approximation `X₀ = A_regᵀ / ‖A_reg‖_F²` from Subsection 5.1. -/
@[expose] noncomputable def tikhonovInitApprox (A : Matrix n n ℝ) (lam : ℝ) : Matrix n n ℝ :=
  (1 / ‖tikhonovMatrix A lam‖ ^ 2) • (tikhonovMatrix A lam)ᵀ

/-- Unfolding lemma for `tikhonovInitApprox`. -/
theorem tikhonovInitApprox_def (A : Matrix n n ℝ) (lam : ℝ) :
    tikhonovInitApprox A lam = (1 / ‖tikhonovMatrix A lam‖ ^ 2) • (tikhonovMatrix A lam)ᵀ := rfl

private lemma dotProduct_self_le_frobenius_norm_sq_mul (M : Matrix n n ℝ) (x : n → ℝ) :
    dotProduct (M *ᵥ x) (M *ᵥ x) ≤ ‖M‖ ^ 2 * dotProduct x x := by
  have hcs : ∀ i : n, ((M *ᵥ x) i) ^ 2 ≤ (∑ j : n, M i j ^ 2) * ∑ j : n, x j ^ 2 := by
    intro i
    simpa [Matrix.mulVec, dotProduct] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j ↦ M i j) x)
  have hsum : ∑ i : n, ((M *ᵥ x) i) ^ 2 ≤ (∑ i : n, ∑ j : n, M i j ^ 2) * ∑ j : n, x j ^ 2 := by
    calc
      ∑ i : n, ((M *ᵥ x) i) ^ 2 ≤ ∑ i : n, ((∑ j : n, M i j ^ 2) * ∑ j : n, x j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hcs i
      _ = (∑ i : n, ∑ j : n, M i j ^ 2) * ∑ j : n, x j ^ 2 := by
        rw [← Finset.sum_mul]
  have hfrob : ‖M‖ ^ 2 = ∑ i : n, ∑ j : n, M i j ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hnonneg : 0 ≤ ∑ i : n, ∑ j : n, ‖M i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num [Real.norm_eq_abs]
  have hdot1 : dotProduct (M *ᵥ x) (M *ᵥ x) = ∑ i : n, ((M *ᵥ x) i) ^ 2 := by
    simp [dotProduct, sq]
  have hdot2 : dotProduct x x = ∑ j : n, x j ^ 2 := by
    simp [dotProduct, sq]
  rw [hdot1, hdot2, hfrob]
  exact hsum

/-- Quadratic-form spectral contraction for the Tikhonov initial guess
`X₀ = A_regᵀ / ‖A_reg‖_F²` (`\lambda > 0`, `[Nonempty n]`): for every vector `x`,
`0 ≤ ⟪x, (I - A_reg X₀) x⟫ ≤ (1 - λ² / ‖A_reg‖_F²) ⟪x, x⟫` with `0 < λ² / ‖A_reg‖_F² ≤ 1`. -/
theorem tikhonov_initial_residual_quadratic_bound [Nonempty n] (A : Matrix n n ℝ)
    {lam : ℝ} (hlam : 0 < lam) (x : n → ℝ) :
    let Areg := tikhonovMatrix A lam
    let X₀ := tikhonovInitApprox A lam
    0 < lam ^ 2 / ‖Areg‖ ^ 2 ∧
      lam ^ 2 / ‖Areg‖ ^ 2 ≤ 1 ∧
      0 ≤ dotProduct x ((1 - Areg * X₀) *ᵥ x) ∧
      dotProduct x ((1 - Areg * X₀) *ᵥ x) ≤
        (1 - lam ^ 2 / ‖Areg‖ ^ 2) * dotProduct x x := by
  intro Areg X₀
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hdiag_ge : lam ≤ Areg i₀ i₀ := by
    simp only [Areg, tikhonovMatrix_def, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one]
    have hsum : 0 ≤ ∑ j : n, A j i₀ * A j i₀ :=
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    linarith
  have hnorm_ge : lam ≤ ‖Areg‖ := by
    have hentry := Matrix.norm_apply_le_frobenius_norm Areg i₀ i₀
    rw [Real.norm_eq_abs] at hentry
    exact le_trans hdiag_ge (le_trans (le_abs_self _) hentry)
  have hnorm_pos : 0 < ‖Areg‖ := lt_of_lt_of_le hlam hnorm_ge
  have hnorm_sq_pos : 0 < ‖Areg‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hratio_pos : 0 < lam ^ 2 / ‖Areg‖ ^ 2 := div_pos (sq_pos_of_pos hlam) hnorm_sq_pos
  have hratio_le : lam ^ 2 / ‖Areg‖ ^ 2 ≤ 1 := by
    rw [div_le_one hnorm_sq_pos]
    nlinarith
  have hsymm : Aregᵀ = Areg := tikhonovMatrix_isSymm A lam
  have hquad_id : dotProduct x ((1 - Areg * X₀) *ᵥ x) =
      dotProduct x x - (1 / ‖Areg‖ ^ 2) * dotProduct (Areg *ᵥ x) (Areg *ᵥ x) := by
    have hX₀ : X₀ = (1 / ‖Areg‖ ^ 2) • Areg := by
      dsimp only [X₀, Areg]
      rw [tikhonovInitApprox_def]
      exact congrArg ((1 / ‖tikhonovMatrix A lam‖ ^ 2) • ·) (tikhonovMatrix_isSymm A lam)
    rw [hX₀, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvec : x ᵥ* Areg = Areg *ᵥ x := by
      calc
        x ᵥ* Areg = x ᵥ* Aregᵀ := by rw [hsymm]
        _ = Areg *ᵥ x := Matrix.vecMul_transpose Areg x
    rw [hvec]
  have hupper_norm : dotProduct (Areg *ᵥ x) (Areg *ᵥ x) ≤ ‖Areg‖ ^ 2 * dotProduct x x :=
    dotProduct_self_le_frobenius_norm_sq_mul Areg x
  have hlower_lam : lam * dotProduct x x ≤ dotProduct x (Areg *ᵥ x) := by
    dsimp only [Areg]
    rw [tikhonovMatrix_def, Matrix.add_mulVec, dotProduct_add,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ dotProduct (A *ᵥ x) (A *ᵥ x) := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    linarith
  have hcs_vec : (dotProduct x (Areg *ᵥ x)) ^ 2 ≤
      dotProduct x x * dotProduct (Areg *ᵥ x) (Areg *ᵥ x) := by
    simpa [dotProduct, sq] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) x (Areg *ᵥ x))
  have hxx_nonneg : 0 ≤ dotProduct x x := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hlower_sq : lam ^ 2 * dotProduct x x ≤ dotProduct (Areg *ᵥ x) (Areg *ᵥ x) := by
    by_cases hxx0 : dotProduct x x = 0
    · rw [hxx0, mul_zero, dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    · have hxx_pos : 0 < dotProduct x x := lt_of_le_of_ne hxx_nonneg (Ne.symm hxx0)
      have hpos_lam : 0 ≤ lam * dotProduct x x := mul_nonneg (le_of_lt hlam) hxx_nonneg
      have hsq : (lam * dotProduct x x) ^ 2 ≤ (dotProduct x (Areg *ᵥ x)) ^ 2 := by
        nlinarith
      have hmul_le : dotProduct x x * (lam ^ 2 * dotProduct x x) ≤
          dotProduct x x * dotProduct (Areg *ᵥ x) (Areg *ᵥ x) := by
        nlinarith
      exact le_of_mul_le_mul_left hmul_le hxx_pos
  refine ⟨hratio_pos, hratio_le, ?_, ?_⟩
  · rw [hquad_id]
    have hdiv : (1 / ‖Areg‖ ^ 2) * dotProduct (Areg *ᵥ x) (Areg *ᵥ x) ≤ dotProduct x x := by
      rw [one_div, inv_mul_le_iff₀ hnorm_sq_pos]
      exact hupper_norm
    linarith
  · rw [hquad_id]
    have hdiv : lam ^ 2 / ‖Areg‖ ^ 2 * dotProduct x x ≤
        (1 / ‖Areg‖ ^ 2) * dotProduct (Areg *ᵥ x) (Areg *ᵥ x) := by
      have heq : lam ^ 2 / ‖Areg‖ ^ 2 * dotProduct x x =
          (1 / ‖Areg‖ ^ 2) * (lam ^ 2 * dotProduct x x) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hlower_sq (by positivity)
    linarith

private lemma tikhonov_initial_residual_isSymm (A : Matrix n n ℝ) (lam : ℝ) :
    (1 - tikhonovMatrix A lam * tikhonovInitApprox A lam).IsSymm := by
  have hsymm : (tikhonovMatrix A lam)ᵀ = tikhonovMatrix A lam := tikhonovMatrix_isSymm A lam
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    tikhonovInitApprox_def, Matrix.transpose_smul, Matrix.transpose_transpose, hsymm,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Real spectral radius contraction for the Tikhonov initial residual (`ex_article.tex:471-474`,
`482-485`, Subsection 5.1): for `λ > 0` and `[Nonempty n]`,
`spectralRadius ℝ (I - A_reg X₀) ≤ 1 - λ² / ‖A_reg‖_F² < 1`. -/
theorem tikhonov_initial_residual_spectralRadius_real_lt_one [Nonempty n] (A : Matrix n n ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let Areg := tikhonovMatrix A lam
    let X₀ := tikhonovInitApprox A lam
    spectralRadius ℝ (1 - Areg * X₀) ≤ ENNReal.ofReal (1 - lam ^ 2 / ‖Areg‖ ^ 2) ∧
      spectralRadius ℝ (1 - Areg * X₀) < 1 := by
  intro Areg X₀
  set M : Matrix n n ℝ := 1 - Areg * X₀
  set r : ℝ := 1 - lam ^ 2 / ‖Areg‖ ^ 2
  obtain ⟨i₀⟩ := ‹Nonempty n›
  obtain ⟨_, hratio_le, _, _⟩ := tikhonov_initial_residual_quadratic_bound A hlam (Pi.single i₀ 1)
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hratio_le
  have hr_lt_one : r < 1 := by
    obtain ⟨hratio_pos, _, _, _⟩ :=
      tikhonov_initial_residual_quadratic_bound A hlam (Pi.single i₀ 1)
    dsimp only [r]
    linarith
  have hspec_le : spectralRadius ℝ M ≤ ENNReal.ofReal r := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hnotUnit : ¬ IsUnit (algebraMap ℝ (Matrix n n ℝ) μ - M) :=
      spectrum.mem_iff.mp hμ
    have hdet : (μ • (1 : Matrix n n ℝ) - M).det = 0 := by
      have halg : algebraMap ℝ (Matrix n n ℝ) μ - M = μ • (1 : Matrix n n ℝ) - M := by
        rw [Algebra.algebraMap_eq_smul_one]
      rw [halg, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnotUnit
      exact hnotUnit
    obtain ⟨v, hv0, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hMv : M *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
      exact hv_eq.symm
    have hvv_pos : 0 < dotProduct v v := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
      rw [dotProduct]
      refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    obtain ⟨_, _, hq_low, hq_high⟩ := tikhonov_initial_residual_quadratic_bound A hlam v
    have hq_eq : dotProduct v (M *ᵥ v) = μ * dotProduct v v := by
      rw [hMv, dotProduct_smul, smul_eq_mul]
    rw [hq_eq] at hq_low hq_high
    have hμ_nonneg : 0 ≤ μ := nonneg_of_mul_nonneg_left hq_low hvv_pos
    have hμ_le : μ ≤ r := le_of_mul_le_mul_right hq_high hvv_pos
    have hnorm_le : ‖μ‖ ≤ r := by
      rw [Real.norm_of_nonneg hμ_nonneg]
      exact hμ_le
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  refine ⟨hspec_le, lt_of_le_of_lt hspec_le ?_⟩
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_lt_one

/-- Complex spectral radius contraction for the Tikhonov initial residual
(`ex_article.tex:471-474`, `482-485`, Subsection 5.1): for `λ > 0` and `[Nonempty n]`,
`spectralRadius ℂ ((I - A_reg X₀).map Complex.ofReal) ≤ 1 - λ² / ‖A_reg‖_F² < 1`. -/
theorem tikhonov_initial_residual_spectralRadius_lt_one [Nonempty n] (A : Matrix n n ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let Areg := tikhonovMatrix A lam
    let X₀ := tikhonovInitApprox A lam
    spectralRadius ℂ ((1 - Areg * X₀).map Complex.ofReal) ≤
        ENNReal.ofReal (1 - lam ^ 2 / ‖Areg‖ ^ 2) ∧
      spectralRadius ℂ ((1 - Areg * X₀).map Complex.ofReal) < 1 := by
  intro Areg X₀
  set M : Matrix n n ℝ := 1 - Areg * X₀
  set MC : Matrix n n ℂ := M.map Complex.ofReal
  set r : ℝ := 1 - lam ^ 2 / ‖Areg‖ ^ 2
  obtain ⟨i₀⟩ := ‹Nonempty n›
  obtain ⟨hratio_pos, hratio_le, _, _⟩ :=
    tikhonov_initial_residual_quadratic_bound A hlam (Pi.single i₀ 1)
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hratio_le
  have hr_lt_one : r < 1 := by dsimp only [r]; linarith
  have hMsymm : M.IsSymm := tikhonov_initial_residual_isSymm A lam
  have hspec_le : spectralRadius ℂ MC ≤ ENNReal.ofReal r := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hnotUnit : ¬ IsUnit (algebraMap ℂ (Matrix n n ℂ) μ - MC) :=
      spectrum.mem_iff.mp hμ
    have hdet : (μ • (1 : Matrix n n ℂ) - MC).det = 0 := by
      have halg : algebraMap ℂ (Matrix n n ℂ) μ - MC = μ • (1 : Matrix n n ℂ) - MC := by
        rw [Algebra.algebraMap_eq_smul_one]
      rw [halg, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnotUnit
      exact hnotUnit
    obtain ⟨v, hv0, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hMv : MC *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
      exact hv_eq.symm
    let x : n → ℝ := fun i ↦ (v i).re
    let y : n → ℝ := fun i ↦ (v i).im
    have hv_norm_pos : 0 < dotProduct x x + dotProduct y y := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
      have hxy : 0 < x i * x i + y i * y i := by
        by_contra hle
        push Not at hle
        have hx0 : x i = 0 := by nlinarith [mul_self_nonneg (x i), mul_self_nonneg (y i)]
        have hy0 : y i = 0 := by nlinarith [mul_self_nonneg (x i), mul_self_nonneg (y i)]
        apply hi
        exact Complex.ext hx0 hy0
      have hxsum : 0 ≤ dotProduct x x := by
        rw [dotProduct]; exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j)
      have hysum : 0 ≤ dotProduct y y := by
        rw [dotProduct]; exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (y j)
      have hxle : x i * x i ≤ dotProduct x x := by
        rw [dotProduct]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      have hyle : y i * y i ≤ dotProduct y y := by
        rw [dotProduct]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (y j)) (Finset.mem_univ i)
      linarith
    have hcross : ∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j) = 0 := by
      have hsplit : ∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j) =
          (∑ i : n, ∑ j : n, M i j * x i * y j) -
            (∑ i : n, ∑ j : n, M i j * y i * x j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
      have hswap : ∑ i : n, ∑ j : n, M i j * x i * y j =
          ∑ i : n, ∑ j : n, M i j * y i * x j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hji : M i j = M j i := congrFun (congrFun hMsymm j) i
        rw [hji]
        ring
      linarith
    have hquad_re : (dotProduct (star v) (MC *ᵥ v)).re =
        dotProduct x (M *ᵥ x) + dotProduct y (M *ᵥ y) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Matrix.mulVec, MC,
        Matrix.map_apply, Finset.mul_sum, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x, y, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im]
    have hquad_im : (dotProduct (star v) (MC *ᵥ v)).im = 0 := by
      have him : (dotProduct (star v) (MC *ᵥ v)).im =
          ∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Matrix.mulVec, MC,
          Matrix.map_apply, Finset.mul_sum, Complex.im_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [x, y, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      rw [him, hcross]
    have hstar_v : dotProduct (star v) v = ((dotProduct x x + dotProduct y y : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.ofReal_re]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [x, y, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      · simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.im_sum, Complex.ofReal_im]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
    have hrhs : dotProduct (star v) (MC *ᵥ v) =
        μ * ((dotProduct x x + dotProduct y y : ℝ) : ℂ) := by
      rw [hMv, dotProduct_smul, smul_eq_mul, hstar_v]
    have hμ_im : μ.im = 0 := by
      have him := congrArg Complex.im hrhs
      rw [hquad_im] at him
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
      exact (mul_eq_zero.mp him.symm).resolve_right (ne_of_gt hv_norm_pos)
    have hμ_re_eq : μ.re * (dotProduct x x + dotProduct y y) =
        dotProduct x (M *ᵥ x) + dotProduct y (M *ᵥ y) := by
      have hre := congrArg Complex.re hrhs
      rw [hquad_re] at hre
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
      exact hre.symm
    obtain ⟨_, _, hx_low, hx_high⟩ := tikhonov_initial_residual_quadratic_bound A hlam x
    obtain ⟨_, _, hy_low, hy_high⟩ := tikhonov_initial_residual_quadratic_bound A hlam y
    have hsum_low : 0 ≤ μ.re * (dotProduct x x + dotProduct y y) := by linarith
    have hsum_high : μ.re * (dotProduct x x + dotProduct y y) ≤
        r * (dotProduct x x + dotProduct y y) := by linarith
    have hμ_nonneg : 0 ≤ μ.re := nonneg_of_mul_nonneg_left hsum_low hv_norm_pos
    have hμ_le : μ.re ≤ r := le_of_mul_le_mul_right hsum_high hv_norm_pos
    have hμ_real : μ = (μ.re : ℂ) := Complex.ext rfl hμ_im
    have hnorm_le : ‖μ‖ ≤ r := by
      rw [hμ_real, Complex.norm_real, Real.norm_of_nonneg hμ_nonneg]
      exact hμ_le
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  refine ⟨hspec_le, lt_of_le_of_lt hspec_le ?_⟩
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_lt_one

end FrobeniusInitialization

end Papers.arxiv_2609_04433
