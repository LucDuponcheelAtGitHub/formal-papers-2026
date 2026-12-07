module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Thomas Wang, Chi-Kwong Li,
   Lek-Heng Lim, "Generalized matrix nearness problems II", arXiv:2605.30181,
   https://arxiv.org/abs/2605.30181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30181.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Norm Dependence of Generalized Matrix Nearness Problems

This module formalizes Section 4 of Wang, Li, and Lim,
*Generalized matrix nearness problems II* (`arXiv:2605.30181`):

1. **SVD block-completion reduction**: for an orthogonally invariant objective `f`, substituting
   orthogonal SVD factorizations of `B` and `C` reduces `min_X f (A - B * X * C)` to the
   unconstrained matrix completion problem `min_Y f (fromBlocks Y A₁₂ A₂₁ A₂₂)`.
2. **Hahn–Banach optimality criterion for matrix completion**: for any normed space `E` linearly
   equivalent via `e : Matrix (s ⊕ m') (t ⊕ n') ℝ ≃ₗ[ℝ] E` to `(s ⊕ m') × (t ⊕ n')` real
   matrices, `Y_*` minimizes `Y ↦ ‖e (fromBlocks Y A₁₂ A₂₁ A₂₂)‖` iff there exists a dual-norm-one
   matrix `S = fromBlocks 0 S₁₂ S₂₁ S₂₂` with
   `‖e (fromBlocks Y_* A₁₂ A₂₁ A₂₂)‖ = (Sᵀ * fromBlocks Y_* A₁₂ A₂₁ A₂₂).trace` and
   `(Sᵀ * fromBlocks Y_* A₁₂ A₂₁ A₂₂).trace = (Sᵀ * fromBlocks 0 A₁₂ A₂₁ A₂₂).trace`.
3. **Counterexample to a Mirsky-type theorem**: on `2 × 2` matrices with `A = [[0, 1], [1, 1]]`,
   `B = [[-1, 0], [0, 0]]`, `C = [[1, 0], [0, 0]]`, and rank bound `r = 1`, the rank-`1` minimizers
   under the Schatten `p`-norms for `p = 1`, `p = 2`, and `p = ∞` have uniquely determined `(0, 0)`
   entries `1` (minimum `2`), `0` (minimum `√3`), and `-1` (minimum `√2`), respectively. Hence no
   norm-independent Mirsky minimizer exists across all orthogonally invariant norms.

## Main declarations

* `Papers.arxiv_2605_30181.svdRotatedTarget`,
  `Papers.arxiv_2605_30181.svdBlockCompletionLift`,
  `Papers.arxiv_2605_30181.orthogonallyInvariant_sub_mul_eq_fromBlocks`,
  `Papers.arxiv_2605_30181.isMinOn_fromBlocks_iff_isNearnessMinimizer`: SVD block-completion
  equivalence.
* `Papers.arxiv_2605_30181.traceFunctional`,
  `Papers.arxiv_2605_30181.isMinOn_fromBlocks_iff_exists_dual_trace`: Hahn–Banach matrix
  completion optimality characterization.
* `Papers.arxiv_2605_30181.mirskyCounterexampleA`,
  `Papers.arxiv_2605_30181.mirskyCounterexampleB`,
  `Papers.arxiv_2605_30181.mirskyCounterexampleC`,
  `Papers.arxiv_2605_30181.mirskyCompletionMatrix`,
  `Papers.arxiv_2605_30181.isNearnessMinimizer_mirsky_one_iff`,
  `Papers.arxiv_2605_30181.isNearnessMinimizer_mirsky_two_iff`,
  `Papers.arxiv_2605_30181.isNearnessMinimizer_mirsky_top_iff`,
  `Papers.arxiv_2605_30181.no_mirsky_theorem_generalized_nearness`: explicit `2 × 2` Schatten
  `p ∈ {1, 2, ∞}` separation and failure of Mirsky's theorem.

## Source correspondence

Corresponds to `arXiv.tex`, Section 4 (lines 514–810):
* Equations `(4.1)`–`(4.3)`:
  `orthogonallyInvariant_sub_mul_eq_fromBlocks`, `isMinOn_fromBlocks_iff_isNearnessMinimizer`.
* Proposition 4.1 (`(4.8)`–`(4.9)`):
  `traceFunctional`, `isMinOn_fromBlocks_iff_exists_dual_trace`.
* Example 4.2 (`(4.10)`–`(4.11)`):
  `mirskyCounterexampleA`–`no_mirsky_theorem_generalized_nearness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30181

open scoped ENNReal Matrix Matrix.Norms.Frobenius

/-! ### 1. SVD Block-Completion Reduction -/

section BlockReduction

private lemma submatrix_mul_equiv {a b c a' b' c' : Type*} [Fintype b] [Fintype b']
    (M₁ : Matrix a b ℝ) (M₂ : Matrix b c ℝ) (ea : a' ≃ a) (eb : b' ≃ b) (ec : c' ≃ c) :
    (M₁ * M₂).submatrix ea ec = M₁.submatrix ea eb * M₂.submatrix eb ec := by
  ext i k
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv eb _ (fun j ↦ M₁ (ea i) j * M₂ j (ec k)) fun _ ↦ rfl).symm

private lemma submatrix_symm_self {a b a' b' : Type*}
    (M : Matrix a' b' ℝ) (ea : a' ≃ a) (eb : b' ≃ b) :
    (M.submatrix ea.symm eb.symm).submatrix ea eb = M := by
  ext i j; simp

private lemma orthogonalGroup_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.orthogonalGroup n ℝ) : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using U.2.1

private lemma orthogonalGroup_mul_transpose_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.orthogonalGroup n ℝ) : (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using U.2.2

/-- The orthogonally rotated and block-partitioned target matrix `U_Bᵀ * A * V_C` in coordinates
`s ⊕ m'` and `t ⊕ n'`. -/
@[expose] def svdRotatedTarget {m n s m' t n' : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U_B : Matrix.orthogonalGroup m ℝ) (V_C : Matrix.orthogonalGroup n ℝ)
    (em : s ⊕ m' ≃ m) (en : t ⊕ n' ≃ n) (A : Matrix m n ℝ) :
    Matrix (s ⊕ m') (t ⊕ n') ℝ :=
  ((U_B : Matrix m m ℝ)ᵀ * A * (V_C : Matrix n n ℝ)).submatrix em en

/-- The lifted `p × q` matrix `V_B * fromBlocks (SigmaB⁻¹ * (A₁₁ - Y) * SigmaC⁻¹) 0 0 0 * U_Cᵀ`
corresponding to a top-left completion block `Y : Matrix s t ℝ`. -/
@[expose] noncomputable def svdBlockCompletionLift {p q s p' t q' : Type*}
    [Fintype p] [Fintype q] [Fintype s] [Fintype t]
    [DecidableEq p] [DecidableEq q] [DecidableEq s] [DecidableEq t]
    (V_B : Matrix.orthogonalGroup p ℝ) (U_C : Matrix.orthogonalGroup q ℝ)
    (ep : s ⊕ p' ≃ p) (eq_ : t ⊕ q' ≃ q)
    (SigmaB : Matrix s s ℝ) (SigmaC : Matrix t t ℝ)
    (A₁₁ Y : Matrix s t ℝ) : Matrix p q ℝ :=
  (V_B : Matrix p p ℝ) *
    (Matrix.fromBlocks (SigmaB⁻¹ * (A₁₁ - Y) * SigmaC⁻¹)
      (0 : Matrix s q' ℝ) (0 : Matrix p' t ℝ) (0 : Matrix p' q' ℝ)).submatrix ep.symm eq_.symm *
    (U_C : Matrix q q ℝ)ᵀ

private lemma sub_mul_orthogonal_eq_fromBlocks
    {m n p q s m' p' t q' n' : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [Fintype s] [Finite m'] [Finite p'] [Fintype t] [Finite q'] [Finite n']
    [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {U_B : Matrix.orthogonalGroup m ℝ} {V_B : Matrix.orthogonalGroup p ℝ}
    {U_C : Matrix.orthogonalGroup q ℝ} {V_C : Matrix.orthogonalGroup n ℝ}
    {em : s ⊕ m' ≃ m} {ep : s ⊕ p' ≃ p} {eq_ : t ⊕ q' ≃ q} {en : t ⊕ n' ≃ n}
    {SigmaB : Matrix s s ℝ} {SigmaC : Matrix t t ℝ}
    (hB : B = (U_B : Matrix m m ℝ) *
      (Matrix.fromBlocks SigmaB (0 : Matrix s p' ℝ)
        (0 : Matrix m' s ℝ) (0 : Matrix m' p' ℝ)).submatrix em.symm ep.symm *
      (V_B : Matrix p p ℝ)ᵀ)
    (hC : C = (U_C : Matrix q q ℝ) *
      (Matrix.fromBlocks SigmaC (0 : Matrix t n' ℝ)
        (0 : Matrix q' t ℝ) (0 : Matrix q' n' ℝ)).submatrix eq_.symm en.symm *
      (V_C : Matrix n n ℝ)ᵀ)
    (X : Matrix p q ℝ) :
    (U_B : Matrix m m ℝ)ᵀ * (A - B * X * C) * (V_C : Matrix n n ℝ) =
      (Matrix.fromBlocks
        ((svdRotatedTarget U_B V_C em en A).toBlocks₁₁ -
          SigmaB *
            (((V_B : Matrix p p ℝ)ᵀ * X * (U_C : Matrix q q ℝ)).submatrix ep eq_).toBlocks₁₁ *
            SigmaC)
        (svdRotatedTarget U_B V_C em en A).toBlocks₁₂
        (svdRotatedTarget U_B V_C em en A).toBlocks₂₁
        (svdRotatedTarget U_B V_C em en A).toBlocks₂₂).submatrix em.symm en.symm := by
  let _ := Fintype.ofFinite m'
  let _ := Fintype.ofFinite p'
  let _ := Fintype.ofFinite q'
  let _ := Fintype.ofFinite n'
  let Atilde := svdRotatedTarget U_B V_C em en A
  let Xtilde := ((V_B : Matrix p p ℝ)ᵀ * X * (U_C : Matrix q q ℝ)).submatrix ep eq_
  let B₀ := Matrix.fromBlocks SigmaB (0 : Matrix s p' ℝ) (0 : Matrix m' s ℝ) (0 : Matrix m' p' ℝ)
  let C₀ := Matrix.fromBlocks SigmaC (0 : Matrix t n' ℝ) (0 : Matrix q' t ℝ) (0 : Matrix q' n' ℝ)
  have hrot :
      (U_B : Matrix m m ℝ)ᵀ * (A - B * X * C) * (V_C : Matrix n n ℝ) =
        (U_B : Matrix m m ℝ)ᵀ * A * (V_C : Matrix n n ℝ) -
          B₀.submatrix em.symm ep.symm * ((V_B : Matrix p p ℝ)ᵀ * X * (U_C : Matrix q q ℝ)) *
            C₀.submatrix eq_.symm en.symm := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hB, hC]
    congr 1
    calc (U_B : Matrix m m ℝ)ᵀ *
          (((U_B : Matrix m m ℝ) * B₀.submatrix em.symm ep.symm * (V_B : Matrix p p ℝ)ᵀ) * X *
            ((U_C : Matrix q q ℝ) * C₀.submatrix eq_.symm en.symm * (V_C : Matrix n n ℝ)ᵀ)) *
          (V_C : Matrix n n ℝ)
        = ((U_B : Matrix m m ℝ)ᵀ * (U_B : Matrix m m ℝ)) * B₀.submatrix em.symm ep.symm *
            ((V_B : Matrix p p ℝ)ᵀ * X * (U_C : Matrix q q ℝ)) *
            C₀.submatrix eq_.symm en.symm * ((V_C : Matrix n n ℝ)ᵀ * (V_C : Matrix n n ℝ)) := by
          simp only [Matrix.mul_assoc]
      _ = B₀.submatrix em.symm ep.symm * ((V_B : Matrix p p ℝ)ᵀ * X * (U_C : Matrix q q ℝ)) *
            C₀.submatrix eq_.symm en.symm := by
          rw [orthogonalGroup_transpose_mul_self U_B, orthogonalGroup_transpose_mul_self V_C,
            Matrix.one_mul, Matrix.mul_one]
  have hprod :
      (B₀.submatrix em.symm ep.symm * ((V_B : Matrix p p ℝ)ᵀ * X * (U_C : Matrix q q ℝ)) *
        C₀.submatrix eq_.symm en.symm).submatrix em en =
        Matrix.fromBlocks (SigmaB * Xtilde.toBlocks₁₁ * SigmaC)
          (0 : Matrix s n' ℝ) (0 : Matrix m' t ℝ) (0 : Matrix m' n' ℝ) := by
    rw [submatrix_mul_equiv _ _ em eq_ en, submatrix_mul_equiv _ _ em ep eq_,
      submatrix_symm_self, submatrix_symm_self]
    calc B₀ * Xtilde * C₀
        = B₀ * Matrix.fromBlocks Xtilde.toBlocks₁₁ Xtilde.toBlocks₁₂
            Xtilde.toBlocks₂₁ Xtilde.toBlocks₂₂ * C₀ := by
          rw [Matrix.fromBlocks_toBlocks]
      _ = Matrix.fromBlocks (SigmaB * Xtilde.toBlocks₁₁ * SigmaC) 0 0 0 := by
          simp [B₀, C₀, Matrix.fromBlocks_multiply]
  have hsub :
      ((U_B : Matrix m m ℝ)ᵀ * (A - B * X * C) * (V_C : Matrix n n ℝ)).submatrix em en =
        Matrix.fromBlocks (Atilde.toBlocks₁₁ - SigmaB * Xtilde.toBlocks₁₁ * SigmaC)
          Atilde.toBlocks₁₂ Atilde.toBlocks₂₁ Atilde.toBlocks₂₂ := by
    rw [hrot]
    ext (i | i) (j | j) <;>
      simp only [Matrix.sub_apply, Matrix.submatrix_apply]
    · simpa [Atilde, svdRotatedTarget, Matrix.toBlocks₁₁] using
        congrFun (congrFun hprod (Sum.inl i)) (Sum.inl j)
    · simpa [Atilde, svdRotatedTarget, Matrix.toBlocks₁₂] using
        congrFun (congrFun hprod (Sum.inl i)) (Sum.inr j)
    · simpa [Atilde, svdRotatedTarget, Matrix.toBlocks₂₁] using
        congrFun (congrFun hprod (Sum.inr i)) (Sum.inl j)
    · simpa [Atilde, svdRotatedTarget, Matrix.toBlocks₂₂] using
        congrFun (congrFun hprod (Sum.inr i)) (Sum.inr j)
  rw [← hsub]
  ext i j; simp

/-- **Orthogonal SVD objective identity**: for an orthogonally invariant function `f`,
`f (A - B * X * C)` depends on `X` solely through the top-left `s × t` block
`A₁₁ - SigmaB * X₁₁ * SigmaC` of the SVD-rotated residual. -/
theorem orthogonallyInvariant_sub_mul_eq_fromBlocks
    {m n p q s m' p' t q' n' : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [Fintype s] [Finite m'] [Finite p'] [Fintype t] [Finite q'] [Finite n']
    [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    {f : Matrix m n ℝ → ℝ} (hf : IsOrthogonallyInvariant f)
    {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {U_B : Matrix.orthogonalGroup m ℝ} {V_B : Matrix.orthogonalGroup p ℝ}
    {U_C : Matrix.orthogonalGroup q ℝ} {V_C : Matrix.orthogonalGroup n ℝ}
    {em : s ⊕ m' ≃ m} {ep : s ⊕ p' ≃ p} {eq_ : t ⊕ q' ≃ q} {en : t ⊕ n' ≃ n}
    {SigmaB : Matrix s s ℝ} {SigmaC : Matrix t t ℝ}
    (hB : B = (U_B : Matrix m m ℝ) *
      (Matrix.fromBlocks SigmaB (0 : Matrix s p' ℝ)
        (0 : Matrix m' s ℝ) (0 : Matrix m' p' ℝ)).submatrix em.symm ep.symm *
      (V_B : Matrix p p ℝ)ᵀ)
    (hC : C = (U_C : Matrix q q ℝ) *
      (Matrix.fromBlocks SigmaC (0 : Matrix t n' ℝ)
        (0 : Matrix q' t ℝ) (0 : Matrix q' n' ℝ)).submatrix eq_.symm en.symm *
      (V_C : Matrix n n ℝ)ᵀ)
    (X : Matrix p q ℝ) :
    f (A - B * X * C) =
      f ((Matrix.fromBlocks
        ((svdRotatedTarget U_B V_C em en A).toBlocks₁₁ -
          SigmaB *
            (((V_B : Matrix p p ℝ)ᵀ * X * (U_C : Matrix q q ℝ)).submatrix ep eq_).toBlocks₁₁ *
            SigmaC)
        (svdRotatedTarget U_B V_C em en A).toBlocks₁₂
        (svdRotatedTarget U_B V_C em en A).toBlocks₂₁
        (svdRotatedTarget U_B V_C em en A).toBlocks₂₂).submatrix em.symm en.symm) := by
  have hinv :
      f ((U_B : Matrix m m ℝ)ᵀ * (A - B * X * C) * (V_C : Matrix n n ℝ)) =
        f (A - B * X * C) := by
    simpa [Matrix.star_eq_conjTranspose] using
      (isOrthogonallyInvariant_def f).mp hf (star U_B) V_C (A - B * X * C)
  rw [← hinv, sub_mul_orthogonal_eq_fromBlocks hB hC X]

/-- **SVD block-completion minimizer equivalence**: when `SigmaB` and `SigmaC` are invertible,
`Y_*` globally minimizes `Y ↦ f (fromBlocks Y A₁₂ A₂₁ A₂₂)` if and only if
`V_B * fromBlocks (SigmaB⁻¹ * (A₁₁ - Y_*) * SigmaC⁻¹) 0 0 0 * U_Cᵀ` globally minimizes
`X ↦ f (A - B * X * C)`. -/
theorem isMinOn_fromBlocks_iff_isNearnessMinimizer
    {m n p q s m' p' t q' n' : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [Fintype s] [Finite m'] [Finite p'] [Fintype t] [Finite q'] [Finite n']
    [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    [DecidableEq s] [DecidableEq t]
    {f : Matrix m n ℝ → ℝ} (hf : IsOrthogonallyInvariant f)
    {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {U_B : Matrix.orthogonalGroup m ℝ} {V_B : Matrix.orthogonalGroup p ℝ}
    {U_C : Matrix.orthogonalGroup q ℝ} {V_C : Matrix.orthogonalGroup n ℝ}
    {em : s ⊕ m' ≃ m} {ep : s ⊕ p' ≃ p} {eq_ : t ⊕ q' ≃ q} {en : t ⊕ n' ≃ n}
    {SigmaB : Matrix s s ℝ} {SigmaC : Matrix t t ℝ}
    (hB : B = (U_B : Matrix m m ℝ) *
      (Matrix.fromBlocks SigmaB (0 : Matrix s p' ℝ)
        (0 : Matrix m' s ℝ) (0 : Matrix m' p' ℝ)).submatrix em.symm ep.symm *
      (V_B : Matrix p p ℝ)ᵀ)
    (hC : C = (U_C : Matrix q q ℝ) *
      (Matrix.fromBlocks SigmaC (0 : Matrix t n' ℝ)
        (0 : Matrix q' t ℝ) (0 : Matrix q' n' ℝ)).submatrix eq_.symm en.symm *
      (V_C : Matrix n n ℝ)ᵀ)
    (hSigmaB : IsUnit SigmaB) (hSigmaC : IsUnit SigmaC)
    (Ystar : Matrix s t ℝ) :
    IsMinOn
        (fun Y : Matrix s t ℝ ↦
          f ((Matrix.fromBlocks Y
            (svdRotatedTarget U_B V_C em en A).toBlocks₁₂
            (svdRotatedTarget U_B V_C em en A).toBlocks₂₁
            (svdRotatedTarget U_B V_C em en A).toBlocks₂₂).submatrix
            em.symm en.symm))
        Set.univ Ystar ↔
      IsNearnessMinimizer f A B C Set.univ
        (svdBlockCompletionLift V_B U_C ep eq_ SigmaB SigmaC
          (svdRotatedTarget U_B V_C em en A).toBlocks₁₁ Ystar) := by
  let Atilde := svdRotatedTarget U_B V_C em en A
  have heval_lift (Y : Matrix s t ℝ) :
      f (A - B * svdBlockCompletionLift V_B U_C ep eq_ SigmaB SigmaC Atilde.toBlocks₁₁ Y * C) =
        f ((Matrix.fromBlocks Y Atilde.toBlocks₁₂ Atilde.toBlocks₂₁ Atilde.toBlocks₂₂).submatrix
          em.symm en.symm) := by
    rw [orthogonallyInvariant_sub_mul_eq_fromBlocks hf hB hC]
    have hmul :
        (V_B : Matrix p p ℝ)ᵀ *
          svdBlockCompletionLift V_B U_C ep eq_ SigmaB SigmaC Atilde.toBlocks₁₁ Y *
          (U_C : Matrix q q ℝ) =
          (Matrix.fromBlocks (SigmaB⁻¹ * (Atilde.toBlocks₁₁ - Y) * SigmaC⁻¹)
            (0 : Matrix s q' ℝ) (0 : Matrix p' t ℝ) (0 : Matrix p' q' ℝ)).submatrix
            ep.symm eq_.symm := by
      simp only [svdBlockCompletionLift, ← Matrix.mul_assoc]
      rw [orthogonalGroup_transpose_mul_self V_B, Matrix.one_mul, Matrix.mul_assoc,
        orthogonalGroup_transpose_mul_self U_C, Matrix.mul_one]
    have hXtilde :
        (((V_B : Matrix p p ℝ)ᵀ *
          svdBlockCompletionLift V_B U_C ep eq_ SigmaB SigmaC Atilde.toBlocks₁₁ Y *
          (U_C : Matrix q q ℝ)).submatrix ep eq_).toBlocks₁₁ =
          SigmaB⁻¹ * (Atilde.toBlocks₁₁ - Y) * SigmaC⁻¹ := by
      rw [hmul, submatrix_symm_self]; rfl
    rw [hXtilde, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv SigmaB ((Matrix.isUnit_iff_isUnit_det SigmaB).mp hSigmaB),
      Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul SigmaC ((Matrix.isUnit_iff_isUnit_det SigmaC).mp hSigmaC),
      Matrix.mul_one, sub_sub_cancel]
  rw [isNearnessMinimizer_iff]
  refine ⟨fun hY ↦ ⟨Set.mem_univ _, fun X _ ↦ ?_⟩, fun ⟨_, hX⟩ Y _ ↦ ?_⟩
  · rw [heval_lift Ystar, orthogonallyInvariant_sub_mul_eq_fromBlocks hf hB hC X]
    exact hY (Set.mem_univ _)
  · change f ((Matrix.fromBlocks Ystar Atilde.toBlocks₁₂
        Atilde.toBlocks₂₁ Atilde.toBlocks₂₂).submatrix em.symm en.symm) ≤
      f ((Matrix.fromBlocks Y Atilde.toBlocks₁₂
        Atilde.toBlocks₂₁ Atilde.toBlocks₂₂).submatrix em.symm en.symm)
    rw [← heval_lift Ystar, ← heval_lift Y]
    exact hX (svdBlockCompletionLift V_B U_C ep eq_ SigmaB SigmaC Atilde.toBlocks₁₁ Y)
      (Set.mem_univ _)

end BlockReduction

/-! ### 2. Hahn–Banach Optimality Condition for Matrix Completion -/

section HahnBanachCompletion

/-- The continuous linear functional `φ_S(x) = tr(Sᵀ * e⁻¹(x))` induced by a real matrix `S`
on any normed space `E` linearly equivalent to `Matrix α β ℝ` via `e`. -/
@[expose] noncomputable def traceFunctional {α β E : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Matrix α β ℝ ≃ₗ[ℝ] E) (S : Matrix α β ℝ) : StrongDual ℝ E :=
  have : FiniteDimensional ℝ E := Module.Finite.equiv e
  (LinearMap.mk₂ ℝ (fun (S' : Matrix α β ℝ) (x : E) ↦ (S'ᵀ * e.symm x).trace)
    (fun _ _ _ ↦ by rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add])
    (fun _ _ _ ↦ by rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun _ _ _ ↦ by rw [map_add, Matrix.mul_add, Matrix.trace_add])
    (fun _ _ _ ↦ by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])
    S).toContinuousLinearMap

/-- Evaluation of `traceFunctional e S` at `x`. -/
@[simp]
theorem traceFunctional_apply {α β E : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Matrix α β ℝ ≃ₗ[ℝ] E) (S : Matrix α β ℝ) (x : E) :
    traceFunctional e S x = (Sᵀ * e.symm x).trace := by
  simp [traceFunctional]

private lemma trace_transpose_mul_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (S X : Matrix α β ℝ) :
    (Sᵀ * X).trace = ∑ i : α, ∑ j : β, S i j * X i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma exists_traceFunctional_eq {α β E : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Matrix α β ℝ ≃ₗ[ℝ] E) (g : StrongDual ℝ E) :
    ∃ S : Matrix α β ℝ, traceFunctional e S = g := by
  classical
  refine ⟨Matrix.of fun i j ↦ g (e (Matrix.single i j 1)), ContinuousLinearMap.ext fun x ↦ ?_⟩
  rw [traceFunctional_apply, trace_transpose_mul_eq_sum]
  have hx : x = ∑ i : α, ∑ j : β, e.symm x i j • e (Matrix.single i j (1 : ℝ)) := by
    apply e.symm.injective
    ext a b
    simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.single, smul_eq_mul, ite_and]
    simp
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma exists_off_block11_index {s m' t n' : Type*}
    [Nonempty (s ⊕ m')] [Nonempty (t ⊕ n')] [Nonempty (m' ⊕ n')] :
    ∃ (p₀ : s ⊕ m') (q₀ : t ⊕ n'), ∀ (i : s) (j : t), ¬ (p₀ = Sum.inl i ∧ q₀ = Sum.inl j) := by
  rcases ‹Nonempty (m' ⊕ n')› with ⟨i₀⟩ | ⟨j₀⟩
  · obtain ⟨q₀⟩ := ‹Nonempty (t ⊕ n')›
    exact ⟨Sum.inr i₀, q₀, fun _ _ h ↦ nomatch h.1⟩
  · obtain ⟨p₀⟩ := ‹Nonempty (s ⊕ m')›
    exact ⟨p₀, Sum.inr j₀, fun _ _ h ↦ nomatch h.2⟩

/-- **Hahn–Banach optimality characterization for matrix completion**: for any normed space `E`
linearly equivalent to `Matrix (s ⊕ m') (t ⊕ n') ℝ` via `e`, `Y_*` minimizes
`Y ↦ ‖e (fromBlocks Y A₁₂ A₂₁ A₂₂)‖` if and only if there exists a dual-norm-one matrix
`S = fromBlocks 0 S₁₂ S₂₁ S₂₂` with
`‖e (fromBlocks Y_* A₁₂ A₂₁ A₂₂)‖ = (Sᵀ * fromBlocks Y_* A₁₂ A₂₁ A₂₂).trace` and
`(Sᵀ * fromBlocks Y_* A₁₂ A₂₁ A₂₂).trace = (Sᵀ * fromBlocks 0 A₁₂ A₂₁ A₂₂).trace`. -/
theorem isMinOn_fromBlocks_iff_exists_dual_trace
    {s m' t n' E : Type*} [Fintype s] [Fintype m'] [Fintype t] [Fintype n']
    [Nonempty (s ⊕ m')] [Nonempty (t ⊕ n')] [Nonempty (m' ⊕ n')]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Matrix (s ⊕ m') (t ⊕ n') ℝ ≃ₗ[ℝ] E)
    (A₁₂ : Matrix s n' ℝ) (A₂₁ : Matrix m' t ℝ) (A₂₂ : Matrix m' n' ℝ)
    (Ystar : Matrix s t ℝ) :
    (∀ Y : Matrix s t ℝ,
      ‖e (Matrix.fromBlocks Ystar A₁₂ A₂₁ A₂₂)‖ ≤ ‖e (Matrix.fromBlocks Y A₁₂ A₂₁ A₂₂)‖) ↔
      ∃ (S₁₂ : Matrix s n' ℝ) (S₂₁ : Matrix m' t ℝ) (S₂₂ : Matrix m' n' ℝ),
        let S := Matrix.fromBlocks (0 : Matrix s t ℝ) S₁₂ S₂₁ S₂₂
        ‖traceFunctional e S‖ = 1 ∧
          ‖e (Matrix.fromBlocks Ystar A₁₂ A₂₁ A₂₂)‖ =
            (Sᵀ * Matrix.fromBlocks Ystar A₁₂ A₂₁ A₂₂).trace ∧
          (Sᵀ * Matrix.fromBlocks Ystar A₁₂ A₂₁ A₂₂).trace =
            (Sᵀ * Matrix.fromBlocks 0 A₁₂ A₂₁ A₂₂).trace := by
  classical
  have : FiniteDimensional ℝ E := Module.Finite.equiv e
  constructor
  · intro hmin
    set Mstar : E := e (Matrix.fromBlocks Ystar A₁₂ A₂₁ A₂₂)
    set β : ℝ := ‖Mstar‖
    rcases eq_or_lt_of_le (norm_nonneg Mstar) with hβ0 | hβpos
    · have hM0 : Mstar = 0 := norm_eq_zero.mp hβ0.symm
      obtain ⟨p₀, q₀, hpq⟩ := exists_off_block11_index (s := s) (m' := m') (t := t) (n' := n')
      let E₀ : Matrix (s ⊕ m') (t ⊕ n') ℝ := Matrix.single p₀ q₀ 1
      let f₀ : StrongDual ℝ E := traceFunctional e E₀
      have hf₀_eval : f₀ (e E₀) = 1 := by
        rw [traceFunctional_apply, e.symm_apply_apply, trace_transpose_mul_eq_sum]
        simp [E₀, Matrix.single, mul_ite, ite_and]
      have hf₀_norm : ‖f₀‖ ≠ 0 := fun h0 ↦ by
        have : f₀ = 0 := norm_eq_zero.mp h0
        rw [this, zero_apply] at hf₀_eval
        exact zero_ne_one hf₀_eval
      let S : Matrix (s ⊕ m') (t ⊕ n') ℝ := ‖f₀‖⁻¹ • E₀
      have hS11 : S.toBlocks₁₁ = 0 := by
        ext i j; simp [S, E₀, Matrix.toBlocks₁₁, Matrix.single, hpq i j]
      have hS_eq :
          Matrix.fromBlocks (0 : Matrix s t ℝ) S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ = S := by
        rw [← hS11, Matrix.fromBlocks_toBlocks]
      have hM0_mat : Matrix.fromBlocks Ystar A₁₂ A₂₁ A₂₂ = 0 := by
        simpa [Mstar] using congrArg e.symm hM0
      have hA0 : Matrix.fromBlocks (0 : Matrix s t ℝ) A₁₂ A₂₁ A₂₂ = 0 := by
        ext (i | i) (j | j)
        · simp
        · simpa using congrFun (congrFun hM0_mat (Sum.inl i)) (Sum.inr j)
        · simpa using congrFun (congrFun hM0_mat (Sum.inr i)) (Sum.inl j)
        · simpa using congrFun (congrFun hM0_mat (Sum.inr i)) (Sum.inr j)
      refine ⟨S.toBlocks₁₂, S.toBlocks₂₁, S.toBlocks₂₂, ?_, ?_, ?_⟩
      · rw [hS_eq]
        have hfunc : traceFunctional e S = ‖f₀‖⁻¹ • f₀ := by
          ext x; simp [S, f₀, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul]
        rw [hfunc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f₀)),
          inv_mul_cancel₀ hf₀_norm]
      · rw [hS_eq, show β = 0 from hβ0.symm, hM0_mat, Matrix.mul_zero, Matrix.trace_zero]
      · rw [hS_eq, hM0_mat, hA0]
    · let A₀ : E := e (Matrix.fromBlocks 0 A₁₂ A₂₁ A₂₂)
      have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ by
        have hle := hmin 0
        change β ≤ ‖A₀‖ at hle
        rw [h0, norm_zero] at hle
        linarith
      obtain ⟨p₀, q₀, hpq_ne⟩ : ∃ p₀ q₀, e.symm A₀ p₀ q₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hA₀_ne (e.symm.injective (Matrix.ext fun p q ↦ by
          rw [hall p q, map_zero, Matrix.zero_apply]))
      have hp₀q₀_off : ∀ (i : s) (j : t), ¬ (p₀ = Sum.inl i ∧ q₀ = Sum.inl j) := by
        intro i j ⟨hp, hq⟩; apply hpq_ne; simp [A₀, hp, hq]
      let paramMap : Matrix s t ℝ × ℝ →ₗ[ℝ] E :=
        { toFun := fun p ↦ e (Matrix.fromBlocks p.1 0 0 0) + p.2 • A₀
          map_add' := fun p q ↦ by
            apply e.symm.injective
            simp only [map_add, LinearEquiv.symm_apply_apply]
            ext (i | i) (j | j) <;> simp [add_smul, add_add_add_comm]
          map_smul' := fun r p ↦ by
            apply e.symm.injective
            simp only [map_add, map_smul, LinearEquiv.symm_apply_apply, RingHom.id_apply]
            ext i j
            rcases i with i | i
            · rcases j with j | j <;> simp [mul_assoc, mul_add]
            · rcases j with j | j <;> simp [mul_assoc] }
      let V : Submodule ℝ E := LinearMap.range paramMap
      let ψ : StrongDual ℝ E :=
        LinearMap.toContinuousLinearMap
          { toFun := fun x ↦ (β / e.symm A₀ p₀ q₀) * e.symm x p₀ q₀
            map_add' := fun x y ↦ by simp [map_add, mul_add]
            map_smul' := fun r x ↦ by simp [map_smul, RingHom.id_apply]; ring }
      have hψ_eval (Y : Matrix s t ℝ) (z : ℝ) :
          ψ (e (Matrix.fromBlocks Y 0 0 0) + z • A₀) = β * z := by
        have hY0 : (Matrix.fromBlocks Y (0 : Matrix s n' ℝ)
            (0 : Matrix m' t ℝ) (0 : Matrix m' n' ℝ)) p₀ q₀ = 0 := by
          rcases p₀ with i | i <;> rcases q₀ with j | j <;>
            first | exact False.elim (hp₀q₀_off i j ⟨rfl, rfl⟩) | simp
        have h1 : e.symm (e (Matrix.fromBlocks Y (0 : Matrix s n' ℝ)
            (0 : Matrix m' t ℝ) (0 : Matrix m' n' ℝ)) + z • A₀) p₀ q₀ = z * e.symm A₀ p₀ q₀ := by
          rw [map_add, map_smul, e.symm_apply_apply, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, hY0, zero_add]
        change (β / e.symm A₀ p₀ q₀) *
          e.symm (e (Matrix.fromBlocks Y 0 0 0) + z • A₀) p₀ q₀ = β * z
        rw [h1, mul_comm z, ← mul_assoc, div_mul_cancel₀ _ hpq_ne]
      let φ : StrongDual ℝ V := ψ.comp V.subtypeL
      have hφ_le_one : ‖φ‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound φ zero_le_one fun v ↦ ?_
        rw [one_mul]
        rcases v with ⟨x, ⟨Y, z⟩, rfl⟩
        change ‖ψ (e (Matrix.fromBlocks Y 0 0 0) + z • A₀)‖ ≤
          ‖e (Matrix.fromBlocks Y 0 0 0) + z • A₀‖
        rw [hψ_eval, Real.norm_eq_abs, abs_mul, abs_of_pos hβpos]
        rcases eq_or_ne z 0 with rfl | hz
        · simp
        · have hx_eq :
              e (Matrix.fromBlocks Y 0 0 0) + z • A₀ =
                z • e (Matrix.fromBlocks (z⁻¹ • Y) A₁₂ A₂₁ A₂₂) := by
            apply e.symm.injective
            simp only [map_add, map_smul, LinearEquiv.symm_apply_apply]
            ext (i | i) (j | j) <;> simp [A₀, mul_inv_cancel_left₀ hz]
          rw [hx_eq, norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_left (hmin (z⁻¹ • Y)) (abs_nonneg z)
      have hMstar_decomp : Mstar = e (Matrix.fromBlocks Ystar 0 0 0) + (1 : ℝ) • A₀ := by
        apply e.symm.injective
        simp only [map_add, map_smul, LinearEquiv.symm_apply_apply]
        ext (i | i) (j | j) <;> simp [Mstar, A₀]
      have hMstar_mem : Mstar ∈ V := ⟨(Ystar, 1), hMstar_decomp.symm⟩
      have hφ_eq_one : ‖φ‖ = 1 := by
        refine le_antisymm hφ_le_one ?_
        have hle := φ.le_opNorm ⟨Mstar, hMstar_mem⟩
        have hφ_M : φ ⟨Mstar, hMstar_mem⟩ = β := by
          change ψ Mstar = β; rw [hMstar_decomp, hψ_eval, mul_one]
        have hnorm_sub : ‖(⟨Mstar, hMstar_mem⟩ : V)‖ = β := rfl
        rw [hφ_M, hnorm_sub, Real.norm_eq_abs, abs_of_pos hβpos] at hle
        exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hβpos
      obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq V φ
      obtain ⟨S, rfl⟩ := exists_traceFunctional_eq e g
      have hS11 : S.toBlocks₁₁ = 0 := by
        have hmemY : e (Matrix.fromBlocks S.toBlocks₁₁ (0 : Matrix s n' ℝ)
            (0 : Matrix m' t ℝ) (0 : Matrix m' n' ℝ)) ∈ V := ⟨(S.toBlocks₁₁, 0), by simp [paramMap]⟩
        have htr0 :
            (Sᵀ * Matrix.fromBlocks S.toBlocks₁₁ (0 : Matrix s n' ℝ)
              (0 : Matrix m' t ℝ) (0 : Matrix m' n' ℝ)).trace = 0 := by
          have := hg_ext ⟨_, hmemY⟩
          change traceFunctional e S _ = φ ⟨_, hmemY⟩ at this
          rw [traceFunctional_apply, e.symm_apply_apply] at this
          have hφ0 : φ ⟨_, hmemY⟩ = 0 := by
            change ψ (e (Matrix.fromBlocks S.toBlocks₁₁ 0 0 0)) = 0
            rw [← add_zero (e (Matrix.fromBlocks S.toBlocks₁₁ 0 0 0)), ← zero_smul ℝ A₀,
              hψ_eval, mul_zero]
          exact this.trans hφ0
        have hsum_sq : ∑ i : s, ∑ j : t, (S.toBlocks₁₁ i j) ^ 2 = 0 := by
          rw [trace_transpose_mul_eq_sum] at htr0
          simpa [Fintype.sum_sum_type, Matrix.toBlocks₁₁, sq] using htr0
        ext i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hsum_sq i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp hi j
          (Finset.mem_univ j))
      have hS_eq :
          Matrix.fromBlocks (0 : Matrix s t ℝ) S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ = S := by
        rw [← hS11, Matrix.fromBlocks_toBlocks]
      have htr_Mstar : (Sᵀ * Matrix.fromBlocks Ystar A₁₂ A₂₁ A₂₂).trace = β := by
        have := hg_ext ⟨Mstar, hMstar_mem⟩
        change traceFunctional e S Mstar = φ ⟨Mstar, hMstar_mem⟩ at this
        have hφ_M : φ ⟨Mstar, hMstar_mem⟩ = β := by
          change ψ Mstar = β; rw [hMstar_decomp, hψ_eval, mul_one]
        simpa [Mstar, traceFunctional_apply] using this.trans hφ_M
      have htr_A₀ : (Sᵀ * Matrix.fromBlocks 0 A₁₂ A₂₁ A₂₂).trace = β := by
        have hA₀_mem : A₀ ∈ V := ⟨(0, 1), by simp [paramMap]⟩
        have := hg_ext ⟨A₀, hA₀_mem⟩
        change traceFunctional e S A₀ = φ ⟨A₀, hA₀_mem⟩ at this
        have hφ_A : φ ⟨A₀, hA₀_mem⟩ = β := by
          change ψ A₀ = β
          rw [show A₀ = e (Matrix.fromBlocks (0 : Matrix s t ℝ) 0 0 0) + (1 : ℝ) • A₀
            by simp, hψ_eval, mul_one]
        simpa [A₀, traceFunctional_apply] using this.trans hφ_A
      refine ⟨S.toBlocks₁₂, S.toBlocks₂₁, S.toBlocks₂₂, ?_, ?_, ?_⟩
      · rw [hS_eq, hg_norm, hφ_eq_one]
      · rw [hS_eq]; exact htr_Mstar.symm
      · rw [hS_eq]; exact htr_Mstar.trans htr_A₀.symm
  · rintro ⟨S₁₂, S₂₁, S₂₂, hS_norm, hS_eq₁, hS_eq₂⟩ Y
    let S := Matrix.fromBlocks (0 : Matrix s t ℝ) S₁₂ S₂₁ S₂₂
    have htr_indep :
        (Sᵀ * Matrix.fromBlocks Y A₁₂ A₂₁ A₂₂).trace =
          (Sᵀ * Matrix.fromBlocks 0 A₁₂ A₂₁ A₂₂).trace := by
      have hdecomp :
          Matrix.fromBlocks Y A₁₂ A₂₁ A₂₂ =
            Matrix.fromBlocks Y 0 0 0 + Matrix.fromBlocks 0 A₁₂ A₂₁ A₂₂ := by
        rw [Matrix.fromBlocks_add, add_zero, zero_add, zero_add, zero_add]
      rw [hdecomp, Matrix.mul_add, Matrix.trace_add]
      have hzero : (Sᵀ * Matrix.fromBlocks Y 0 0 0).trace = 0 := by
        simp [S, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.trace]
      rw [hzero, zero_add]
    have hle_norm :
        (Sᵀ * Matrix.fromBlocks Y A₁₂ A₂₁ A₂₂).trace ≤
          ‖traceFunctional e S (e (Matrix.fromBlocks Y A₁₂ A₂₁ A₂₂))‖ := by
      rw [traceFunctional_apply, e.symm_apply_apply]
      exact Real.le_norm_self _
    calc ‖e (Matrix.fromBlocks Ystar A₁₂ A₂₁ A₂₂)‖
        = (Sᵀ * Matrix.fromBlocks Ystar A₁₂ A₂₁ A₂₂).trace := hS_eq₁
      _ = (Sᵀ * Matrix.fromBlocks 0 A₁₂ A₂₁ A₂₂).trace := hS_eq₂
      _ = (Sᵀ * Matrix.fromBlocks Y A₁₂ A₂₁ A₂₂).trace := htr_indep.symm
      _ ≤ ‖traceFunctional e S (e (Matrix.fromBlocks Y A₁₂ A₂₁ A₂₂))‖ := hle_norm
      _ ≤ ‖traceFunctional e S‖ * ‖e (Matrix.fromBlocks Y A₁₂ A₂₁ A₂₂)‖ :=
          (traceFunctional e S).le_opNorm _
      _ = ‖e (Matrix.fromBlocks Y A₁₂ A₂₁ A₂₂)‖ := by rw [hS_norm, one_mul]

end HahnBanachCompletion

/-! ### 3. Counterexample to a Mirsky-Type Theorem -/

section MirskyCounterexample

/-- The `2 × 2` target matrix `[[0, 1], [1, 1]]` in the Mirsky counterexample. -/
@[expose] def mirskyCounterexampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1

/-- The `2 × 2` left multiplier `[[-1, 0], [0, 0]]` in the Mirsky counterexample. -/
@[expose] def mirskyCounterexampleB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0

/-- The `2 × 2` right multiplier `[[1, 0], [0, 0]]` in the Mirsky counterexample. -/
@[expose] def mirskyCounterexampleC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- The `2 × 2` partially completed matrix `[[x, 1], [1, 1]]` parameterized by `x : ℝ`. -/
@[expose] def mirskyCompletionMatrix (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then x else 1

/-- Evaluating `A - B * X * C` on the Mirsky counterexample yields
`mirskyCompletionMatrix (X 0 0)`. -/
theorem mirskyCounterexample_sub_mul_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    mirskyCounterexampleA - mirskyCounterexampleB * X * mirskyCounterexampleC =
      mirskyCompletionMatrix (X 0 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mirskyCounterexampleA, mirskyCounterexampleB, mirskyCounterexampleC,
      mirskyCompletionMatrix, Matrix.mul_apply]

private lemma single_zero_zero_mem_rankConstraintSet_one (x : ℝ) :
    Matrix.single (0 : Fin 2) (0 : Fin 2) x ∈ rankConstraintSet 1 := by
  have hvec :
      Matrix.single (0 : Fin 2) (0 : Fin 2) x =
        Matrix.vecMulVec (fun i : Fin 2 ↦ if i = 0 then x else 0)
          (fun j : Fin 2 ↦ if j = 0 then 1 else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single, Matrix.vecMulVec_apply]
  change (Matrix.single (0 : Fin 2) (0 : Fin 2) x).rank ≤ 1
  rw [hvec]; exact Matrix.rank_vecMulVec_le _ _

private def swap2Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

open scoped Matrix.Norms.L2Operator in
private lemma swap2Mat_opNorm_le_one : ‖swap2Mat‖ ≤ 1 := by
  have horth : swap2Matᵀ * swap2Mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swap2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 := Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self horth
    (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1)
  rwa [Matrix.transpose_one, Matrix.mul_one] at h1

private lemma swap2Mat_trace_mul_completion (x : ℝ) :
    (swap2Matᵀ * mirskyCompletionMatrix x).trace = 2 := by
  simp only [swap2Mat, mirskyCompletionMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two]
  norm_num

/-- For `p = 1` (nuclear norm), `mirskyCompletionMatrix 1` has nuclear norm `2`. -/
theorem schattenExtendedNorm_one_mirskyCompletion_one :
    schattenExtendedNorm 1 (mirskyCompletionMatrix 1) = 2 := by
  rw [schattenExtendedNorm_one]
  have hvec :
      mirskyCompletionMatrix 1 =
        Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mirskyCompletionMatrix, Matrix.vecMulVec_apply]
  have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by norm_num)]; simp
  rw [hvec, Matrix.nuclearNorm_vecMulVec, hnorm, Real.mul_self_sqrt (by norm_num)]

/-- For `p = 1` (nuclear norm), `schattenExtendedNorm 1 (mirskyCompletionMatrix x) ≥ 2` for all
`x : ℝ`. -/
theorem schattenExtendedNorm_one_mirskyCompletion_ge (x : ℝ) :
    2 ≤ schattenExtendedNorm 1 (mirskyCompletionMatrix x) := by
  rw [schattenExtendedNorm_one]
  have hdual :=
    Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm swap2Mat (mirskyCompletionMatrix x)
  rw [swap2Mat_trace_mul_completion x, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdual
  nlinarith [swap2Mat_opNorm_le_one, Matrix.nuclearNorm_nonneg (mirskyCompletionMatrix x)]

/-- For `p = 1` (nuclear norm), `schattenExtendedNorm 1 (mirskyCompletionMatrix x) = 2` if and
only if `x = 1`. -/
theorem schattenExtendedNorm_one_mirskyCompletion_eq_two_iff (x : ℝ) :
    schattenExtendedNorm 1 (mirskyCompletionMatrix x) = 2 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ schattenExtendedNorm_one_mirskyCompletion_one⟩
  rw [schattenExtendedNorm_one] at h
  let t : ℝ := x - 1
  let Mt : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then t else if i = 1 ∧ j = 1 then -t else 1
  have hMt_norm :
      @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ)
        Matrix.instL2OpNormedAddCommGroup.toNorm Mt ≤ Real.sqrt (t ^ 2 + 1) := by
    rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)]
    intro v
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Mt, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, and_self, ↓reduceIte,
      zero_ne_one, and_false, false_and, one_ne_zero, Real.norm_eq_abs, sq_abs]
    linarith
  have htr : (Mtᵀ * mirskyCompletionMatrix x).trace = 2 + t ^ 2 := by
    simp only [Mt, mirskyCompletionMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, and_self, ↓reduceIte,
      zero_ne_one, and_false, false_and, one_ne_zero]
    dsimp only [t]
    ring
  have hdual :=
    Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm Mt (mirskyCompletionMatrix x)
  rw [h, htr, abs_of_pos (by positivity)] at hdual
  have hle_sq : (2 + t ^ 2) ^ 2 ≤ (Real.sqrt (t ^ 2 + 1) * 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (hdual.trans (mul_le_mul_of_nonneg_right hMt_norm (by norm_num))) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hle_sq
  have ht0 : t ^ 4 ≤ 0 := by nlinarith
  have ht_eq : t = 0 := eq_zero_of_pow_eq_zero (le_antisymm ht0 (by positivity))
  dsimp only [t] at ht_eq
  linarith

/-- For `p = 2` (Frobenius norm),
`schattenExtendedNorm 2 (mirskyCompletionMatrix x) ^ 2 = x ^ 2 + 3`. -/
theorem schattenExtendedNorm_two_mirskyCompletion_sq (x : ℝ) :
    schattenExtendedNorm 2 (mirskyCompletionMatrix x) ^ 2 = x ^ 2 + 3 := by
  rw [schattenExtendedNorm_two, ← Matrix.frobeniusBilin_self_eq_norm_sq,
    Matrix.frobeniusBilin_apply]
  simp only [mirskyCompletionMatrix, Matrix.of_apply, Fin.sum_univ_two, and_self, ite_true,
    one_ne_zero, and_false, false_and, ite_false]
  ring

/-- For `p = 2` (Frobenius norm), `schattenExtendedNorm 2 (mirskyCompletionMatrix x) ≥ √3` for all
`x : ℝ`. -/
theorem schattenExtendedNorm_two_mirskyCompletion_ge (x : ℝ) :
    Real.sqrt 3 ≤ schattenExtendedNorm 2 (mirskyCompletionMatrix x) := by
  rw [schattenExtendedNorm_two]
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  rw [← schattenExtendedNorm_two, schattenExtendedNorm_two_mirskyCompletion_sq]
  nlinarith [sq_nonneg x]

/-- For `p = 2` (Frobenius norm), `schattenExtendedNorm 2 (mirskyCompletionMatrix x) = √3` if and
only if `x = 0`. -/
theorem schattenExtendedNorm_two_mirskyCompletion_eq_sqrt_three_iff (x : ℝ) :
    schattenExtendedNorm 2 (mirskyCompletionMatrix x) = Real.sqrt 3 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsq : schattenExtendedNorm 2 (mirskyCompletionMatrix x) ^ 2 = Real.sqrt 3 ^ 2 := by rw [h]
    rw [schattenExtendedNorm_two_mirskyCompletion_sq, Real.sq_sqrt (by norm_num)] at hsq
    nlinarith
  · rintro rfl
    rw [schattenExtendedNorm_two, ← Real.sqrt_sq (norm_nonneg _), ← schattenExtendedNorm_two,
      schattenExtendedNorm_two_mirskyCompletion_sq]
    norm_num

/-- For `p = ⊤` (spectral norm), `mirskyCompletionMatrix (-1)` has spectral norm `√2`. -/
theorem schattenExtendedNorm_top_mirskyCompletion_neg_one :
    schattenExtendedNorm ⊤ (mirskyCompletionMatrix (-1)) = Real.sqrt 2 := by
  rw [schattenExtendedNorm_top]
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (Real.sqrt_nonneg 2)]
    intro v
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [mirskyCompletionMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
    norm_num; linarith
  · let v₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
    have hv₀ : ‖v₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v₀]
    have hAv₀ : ‖(mirskyCompletionMatrix (-1)).toEuclideanLin v₀‖ = Real.sqrt 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by norm_num), Fin.sum_univ_two]
      simp only [mirskyCompletionMatrix, v₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (mirskyCompletionMatrix (-1)) v₀
    rwa [hv₀, mul_one, hAv₀] at hle

/-- For `p = ⊤` (spectral norm), `schattenExtendedNorm ⊤ (mirskyCompletionMatrix x) ≥ √2` for all
`x : ℝ`. -/
theorem schattenExtendedNorm_top_mirskyCompletion_ge (x : ℝ) :
    Real.sqrt 2 ≤ schattenExtendedNorm ⊤ (mirskyCompletionMatrix x) := by
  rw [schattenExtendedNorm_top]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lt_two : Real.sqrt 2 < 2 := by nlinarith
  let a : ℝ := Real.sqrt (2 - Real.sqrt 2) / 2
  let b : ℝ := Real.sqrt (2 + Real.sqrt 2) / 2
  let lam₁ : ℝ := (Real.sqrt 2 + 1) / (2 * Real.sqrt 2)
  let lam₂ : ℝ := (Real.sqrt 2 - 1) / (2 * Real.sqrt 2)
  let u₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then a else b
  let u₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then -b else a
  let S_inf : Matrix (Fin 2) (Fin 2) ℝ :=
    lam₁ • Matrix.vecMulVec u₁ u₁ + (-lam₂) • Matrix.vecMulVec u₂ u₂
  have ha_sq : a ^ 2 = (2 - Real.sqrt 2) / 4 := by
    dsimp only [a]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hb_sq : b ^ 2 = (2 + Real.sqrt 2) / 4 := by
    dsimp only [b]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hab : a * b = Real.sqrt 2 / 4 := by
    refine (sq_eq_sq₀ (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
      (div_nonneg (Real.sqrt_nonneg _) (by norm_num))) (by positivity)).mp ?_
    rw [mul_pow, ha_sq, hb_sq, div_pow]; nlinarith
  have hu₁ : ‖WithLp.toLp 2 u₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u₁, ↓reduceIte, Fin.isValue, one_ne_zero, Real.norm_eq_abs, sq_abs]
    linarith
  have hu₂ : ‖WithLp.toLp 2 u₂‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u₂, ↓reduceIte, Fin.isValue, one_ne_zero, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hlam₂_pos : 0 < lam₂ := div_pos (by nlinarith) (by positivity)
  have hS_nuc : Matrix.nuclearNorm S_inf ≤ 1 := by
    calc Matrix.nuclearNorm S_inf
        ≤ Matrix.nuclearNorm (lam₁ • Matrix.vecMulVec u₁ u₁) +
            Matrix.nuclearNorm ((-lam₂) • Matrix.vecMulVec u₂ u₂) :=
          Matrix.nuclearNorm_add_le _ _
      _ = |lam₁| * (‖WithLp.toLp 2 u₁‖ * ‖WithLp.toLp 2 u₁‖) +
            |-lam₂| * (‖WithLp.toLp 2 u₂‖ * ‖WithLp.toLp 2 u₂‖) := by
          rw [Matrix.nuclearNorm_smul, Matrix.nuclearNorm_smul,
            Matrix.nuclearNorm_vecMulVec, Matrix.nuclearNorm_vecMulVec]
      _ = lam₁ + lam₂ := by
          rw [hu₁, hu₂, abs_neg, abs_of_pos (by positivity), abs_of_pos hlam₂_pos]; ring
      _ = 1 := by
          dsimp only [lam₁, lam₂]; field_simp [hs2_pos.ne']; ring
  have haa : a * a = (2 - Real.sqrt 2) / 4 := by linarith [sq a]
  have hbb : b * b = (2 + Real.sqrt 2) / 4 := by linarith [sq b]
  have h00 : S_inf 0 0 = 0 := by
    simp only [S_inf, u₁, u₂, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, ↓reduceIte, mul_neg, neg_mul, neg_neg]
    rw [haa, hbb]; dsimp only [lam₁, lam₂]; field_simp [hs2_pos.ne']; nlinarith
  have h01 : S_inf 0 1 = 1 / (2 * Real.sqrt 2) := by
    simp only [S_inf, u₁, u₂, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, ↓reduceIte, Fin.isValue, one_ne_zero, neg_mul]
    rw [mul_comm b a, hab]; dsimp only [lam₁, lam₂]; field_simp [hs2_pos.ne']; nlinarith
  have h10 : S_inf 1 0 = 1 / (2 * Real.sqrt 2) := by
    simp only [S_inf, u₁, u₂, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, ↓reduceIte, Fin.isValue, one_ne_zero, mul_neg, neg_mul]
    rw [mul_comm b a, hab]; dsimp only [lam₁, lam₂]; field_simp [hs2_pos.ne']; nlinarith
  have h11 : S_inf 1 1 = 1 / Real.sqrt 2 := by
    simp only [S_inf, u₁, u₂, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, ↓reduceIte, Fin.isValue, one_ne_zero, neg_mul]
    rw [haa, hbb]; dsimp only [lam₁, lam₂]; field_simp [hs2_pos.ne']; nlinarith
  have htr : ((mirskyCompletionMatrix x)ᵀ * S_inf).trace = Real.sqrt 2 := by
    simp only [mirskyCompletionMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two]
    rw [h00, h01, h10, h11]; norm_num; field_simp [hs2_pos.ne']; nlinarith
  have hdual :=
    Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (mirskyCompletionMatrix x) S_inf
  rw [htr, abs_of_pos hs2_pos, ← Matrix.spectralNorm_eq_l2OpNorm] at hdual
  nlinarith [Matrix.spectralNorm_nonneg (mirskyCompletionMatrix x)]

/-- For `p = ⊤` (spectral norm), `schattenExtendedNorm ⊤ (mirskyCompletionMatrix x) = √2` if and
only if `x = -1`. -/
theorem schattenExtendedNorm_top_mirskyCompletion_eq_sqrt_two_iff (x : ℝ) :
    schattenExtendedNorm ⊤ (mirskyCompletionMatrix x) = Real.sqrt 2 ↔ x = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ schattenExtendedNorm_top_mirskyCompletion_neg_one⟩
  rw [schattenExtendedNorm_top] at h
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]; norm_num
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (mirskyCompletionMatrix x) v
  rw [h] at hle
  have hsq : ‖(mirskyCompletionMatrix x).toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), hv_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    at hsq
  simp only [mirskyCompletionMatrix, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two] at hsq
  norm_num at hsq; nlinarith

private lemma isNearnessMinimizer_mirsky_iff_of_char
    {p : ℝ≥0∞} {x₀ m₀ : ℝ}
    (hge : ∀ x : ℝ, m₀ ≤ schattenExtendedNorm p (mirskyCompletionMatrix x))
    (heq : ∀ x : ℝ, schattenExtendedNorm p (mirskyCompletionMatrix x) = m₀ ↔ x = x₀)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNearnessMinimizer (schattenExtendedNorm p) mirskyCounterexampleA
        mirskyCounterexampleB mirskyCounterexampleC (rankConstraintSet 1) X ↔
      X ∈ rankConstraintSet 1 ∧ X 0 0 = x₀ := by
  rw [isNearnessMinimizer_iff]
  refine ⟨fun ⟨hX_rank, hmin⟩ ↦ ⟨hX_rank, ?_⟩, fun ⟨hX_rank, hX00⟩ ↦ ⟨hX_rank, fun Y _ ↦ ?_⟩⟩
  · have hle := hmin _ (single_zero_zero_mem_rankConstraintSet_one x₀)
    rw [mirskyCounterexample_sub_mul_eq, mirskyCounterexample_sub_mul_eq] at hle
    have h00 : (Matrix.single (0 : Fin 2) (0 : Fin 2) x₀) 0 0 = x₀ := by simp [Matrix.single]
    rw [h00, (heq x₀).mpr rfl] at hle
    exact (heq (X 0 0)).mp (le_antisymm hle (hge (X 0 0)))
  · rw [mirskyCounterexample_sub_mul_eq, mirskyCounterexample_sub_mul_eq, hX00, (heq x₀).mpr rfl]
    exact hge (Y 0 0)

/-- Characterization of rank-`1` minimizers for `p = 1` (nuclear norm): `X` is a global minimizer
of `schattenExtendedNorm 1 (A - B * X * C)` over `rankConstraintSet 1` if and only if
`X.rank ≤ 1` and `X 0 0 = 1`. -/
theorem isNearnessMinimizer_mirsky_one_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNearnessMinimizer (schattenExtendedNorm 1) mirskyCounterexampleA
        mirskyCounterexampleB mirskyCounterexampleC (rankConstraintSet 1) X ↔
      X ∈ rankConstraintSet 1 ∧ X 0 0 = 1 :=
  isNearnessMinimizer_mirsky_iff_of_char
    schattenExtendedNorm_one_mirskyCompletion_ge
    schattenExtendedNorm_one_mirskyCompletion_eq_two_iff X

/-- Characterization of rank-`1` minimizers for `p = 2` (Frobenius norm): `X` is a global
minimizer of `schattenExtendedNorm 2 (A - B * X * C)` over `rankConstraintSet 1` if and only if
`X.rank ≤ 1` and `X 0 0 = 0`. -/
theorem isNearnessMinimizer_mirsky_two_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNearnessMinimizer (schattenExtendedNorm 2) mirskyCounterexampleA
        mirskyCounterexampleB mirskyCounterexampleC (rankConstraintSet 1) X ↔
      X ∈ rankConstraintSet 1 ∧ X 0 0 = 0 :=
  isNearnessMinimizer_mirsky_iff_of_char
    schattenExtendedNorm_two_mirskyCompletion_ge
    schattenExtendedNorm_two_mirskyCompletion_eq_sqrt_three_iff X

/-- Characterization of rank-`1` minimizers for `p = ⊤` (spectral norm): `X` is a global minimizer
of `schattenExtendedNorm ⊤ (A - B * X * C)` over `rankConstraintSet 1` if and only if
`X.rank ≤ 1` and `X 0 0 = -1`. -/
theorem isNearnessMinimizer_mirsky_top_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNearnessMinimizer (schattenExtendedNorm ⊤) mirskyCounterexampleA
        mirskyCounterexampleB mirskyCounterexampleC (rankConstraintSet 1) X ↔
      X ∈ rankConstraintSet 1 ∧ X 0 0 = -1 :=
  isNearnessMinimizer_mirsky_iff_of_char
    schattenExtendedNorm_top_mirskyCompletion_ge
    schattenExtendedNorm_top_mirskyCompletion_eq_sqrt_two_iff X

/-- **Failure of Mirsky's theorem for rank-constrained generalized matrix nearness**:
each of the Schatten `p`-norm problems (`p ∈ {1, 2, ∞}`) on the `2 × 2` Mirsky counterexample
attains its rank-`1` global minimum, yet their minimizer sets are pairwise disjoint (`X 0 0` equals
`1`, `0`, and `-1` respectively), so no norm-independent minimizer exists. -/
theorem no_mirsky_theorem_generalized_nearness :
    (∃ X₁, IsNearnessMinimizer (schattenExtendedNorm 1) mirskyCounterexampleA
      mirskyCounterexampleB mirskyCounterexampleC (rankConstraintSet 1) X₁) ∧
    (∃ X₂, IsNearnessMinimizer (schattenExtendedNorm 2) mirskyCounterexampleA
      mirskyCounterexampleB mirskyCounterexampleC (rankConstraintSet 1) X₂) ∧
    (∃ X_inf, IsNearnessMinimizer (schattenExtendedNorm ⊤) mirskyCounterexampleA
      mirskyCounterexampleB mirskyCounterexampleC (rankConstraintSet 1) X_inf) ∧
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      IsNearnessMinimizer (schattenExtendedNorm 1) mirskyCounterexampleA
        mirskyCounterexampleB mirskyCounterexampleC (rankConstraintSet 1) X ∧
      IsNearnessMinimizer (schattenExtendedNorm 2) mirskyCounterexampleA
        mirskyCounterexampleB mirskyCounterexampleC (rankConstraintSet 1) X ∧
      IsNearnessMinimizer (schattenExtendedNorm ⊤) mirskyCounterexampleA
        mirskyCounterexampleB mirskyCounterexampleC (rankConstraintSet 1) X := by
  refine ⟨⟨Matrix.single 0 0 1, (isNearnessMinimizer_mirsky_one_iff _).mpr
      ⟨single_zero_zero_mem_rankConstraintSet_one 1, by simp [Matrix.single]⟩⟩,
    ⟨Matrix.single 0 0 0, (isNearnessMinimizer_mirsky_two_iff _).mpr
      ⟨single_zero_zero_mem_rankConstraintSet_one 0, by simp [Matrix.single]⟩⟩,
    ⟨Matrix.single 0 0 (-1), (isNearnessMinimizer_mirsky_top_iff _).mpr
      ⟨single_zero_zero_mem_rankConstraintSet_one (-1), by simp [Matrix.single]⟩⟩, ?_⟩
  rintro ⟨X, h1, h2, _⟩
  have hx1 := ((isNearnessMinimizer_mirsky_one_iff X).mp h1).2
  have hx2 := ((isNearnessMinimizer_mirsky_two_iff X).mp h2).2
  linarith

end MirskyCounterexample

end Papers.arxiv_2605_30181
