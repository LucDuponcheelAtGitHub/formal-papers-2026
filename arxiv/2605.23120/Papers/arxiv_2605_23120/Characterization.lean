module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "The Closure of LCD-to-GI
   Reductions via Generalized Inner Products", arXiv:2605.23120 (v2),
   https://arxiv.org/abs/2605.23120v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2605_23120.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Complete Characterization of GI-Reducible Codes and Reduction Algorithm

This module formalizes the hull dimension bound, the complete algebraic characterization of
GI-reducible linear codes, permutation invariants of Euclidean hulls, and the explicit reduction
algorithm from the permutation equivalence problem to weighted directed graph isomorphism from
Keita Ishizuka, *"The Closure of LCD-to-GI Reductions via Generalized Inner Products"*
(`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.abs_rank_add_sub_rank_le`: matrix rank perturbation inequality
  `|rank(A + B) - rank(A)| ≤ rank(B)`.
* `Papers.arxiv_2605_23120.mHull_one_eq_euclideanHull`: bridge identifying `mHull 1 C` with the
  canonical Euclidean hull `C.euclideanHull`.
* `Papers.arxiv_2605_23120.abs_finrank_mHull_sub_finrank_hull_le_one`: dimension bound
  `|dim Hull_M(C) - dim Hull(C)| ≤ 1` for nondegenerate `M = aI + bJ`.
* `Papers.arxiv_2605_23120.orthogonal_and_isLCD_of_compl_hull`,
  `Papers.arxiv_2605_23120.exists_hull_orthogonal_complement`: orthogonal hull decomposition
  `C = Hull(C) ⊥ U` with `U` Euclidean LCD.
* `Papers.arxiv_2605_23120.det_fromBlocks_schur`: Schur complement determinant formula
  `det [A, B; C, D] = det(A) * det(D - C A⁻¹ B)`.
* `Papers.arxiv_2605_23120.isGIReducible_iff`,
  `Papers.arxiv_2605_23120.isGIReducible_iff_forall_ne_zero`: complete characterization of
  GI-reducible codes as Euclidean LCD codes together with hull-dimension-`1` codes whose hull
  pairs nontrivially with the all-ones vector.
* `Papers.arxiv_2605_23120.isGIReducible_iff_isLCD_of_ringChar_eq_two`,
  `Papers.arxiv_2605_23120.isGIReducible_iff_isLCD_of_card_eq_two_pow`: collapse of
  GI-reducibility to the Euclidean LCD condition in characteristic `2` (`q = 2^m`).
* `Papers.arxiv_2605_23120.euclideanHull_permCode`,
  `Papers.arxiv_2605_23120.finrank_euclideanHull_permCode`,
  `Papers.arxiv_2605_23120.dotProduct_one_vecMul_permMatrix`,
  `Papers.arxiv_2605_23120.euclideanHull_permCode_span_singleton`: permutation invariants of the
  Euclidean hull and coordinate sum.
* `Papers.arxiv_2605_23120.isMLCD_affineAllOnes_of_hull_eq_span_singleton`: in odd
  characteristic, a code with `Hull(C) = span {x}` and `x ⬝ᵥ 1 ≠ 0` is `(aI + bJ)`-LCD for every
  nondegenerate `aI + bJ` with `b ≠ 0`.
* `Papers.arxiv_2605_23120.GIReductionResult`,
  `Papers.arxiv_2605_23120.giReductionAlg`,
  `Papers.arxiv_2605_23120.giReductionAlg_eq_equiv_iff`,
  `Papers.arxiv_2605_23120.not_isPermutationEquivalent_of_giReductionAlg_eq_notEquiv`,
  `Papers.arxiv_2605_23120.giReductionAlg_eq_notEquiv_iff`,
  `Papers.arxiv_2605_23120.giReductionAlg_eq_notGIReducible_iff`,
  `Papers.arxiv_2605_23120.giReductionAlg_decides_of_isGIReducible`,
  `Papers.arxiv_2605_23120.giReductionAlg_equiv_witness_zmod3`,
  `Papers.arxiv_2605_23120.giReductionAlg_notEquiv_witness_zmod3`,
  `Papers.arxiv_2605_23120.giReductionAlg_notGIReducible_witness_zmod3`: PEP-to-GI reduction
  algorithm, complete soundness and completeness theorems, and non-vacuity witnesses for all three
  output branches over `ZMod 3`.

## Source correspondence

* Section 2.3:
  * `\label{thm:dimension_bound}`: `abs_finrank_mHull_sub_finrank_hull_le_one` (via rank
    perturbation `abs_rank_add_sub_rank_le` and canonical hull bridge `mHull_one_eq_euclideanHull`).
* Section 4:
  * Orthogonal hull decomposition: `orthogonal_and_isLCD_of_compl_hull`,
    `exists_hull_orthogonal_complement`.
  * `\label{lem:schur_complement}`: `det_fromBlocks_schur`.
  * `\label{thm:gi_reducible_count}`: `isGIReducible_iff`, `isGIReducible_iff_forall_ne_zero`.
  * `\label{cor:char2}`: `isGIReducible_iff_isLCD_of_ringChar_eq_two`,
    `isGIReducible_iff_isLCD_of_card_eq_two_pow`.
* Section 5:
  * `\label{lem:invariants}`: `euclideanHull_permCode`, `finrank_euclideanHull_permCode`,
    `dotProduct_one_vecMul_permMatrix`, `euclideanHull_permCode_span_singleton`.
  * `\label{lem:any_b}`: `isMLCD_affineAllOnes_of_hull_eq_span_singleton`.
  * `\label{alg:gi_reduction}` & `\label{thm:alg_correct}`: `GIReductionResult`, `giReductionAlg`,
    `giReductionAlg_eq_equiv_iff`, `not_isPermutationEquivalent_of_giReductionAlg_eq_notEquiv`,
    `giReductionAlg_eq_notEquiv_iff`, `giReductionAlg_eq_notGIReducible_iff`,
    `giReductionAlg_decides_of_isGIReducible`, `giReductionAlg_equiv_witness_zmod3`,
    `giReductionAlg_notEquiv_witness_zmod3`, `giReductionAlg_notGIReducible_witness_zmod3`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule TauCeti
open scoped Matrix

section Characterization

variable {F : Type*} [Field F]

private lemma rank_add_le {m n : Type*} [Fintype n] (A B : Matrix m n F) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change (A + B) *ᵥ x ∈ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hmono : Module.finrank F ↥(LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank F ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change Module.finrank F ↥(LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank F ↥(LinearMap.range A.mulVecLin) +
      Module.finrank F ↥(LinearMap.range B.mulVecLin)
  omega

private lemma rank_neg_eq {m n : Type*} [Fintype n] (B : Matrix m n F) :
    (-B).rank = B.rank := by
  have hrange : LinearMap.range (-B).mulVecLin = LinearMap.range B.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [Matrix.mulVec_neg, hx]⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by rw [Matrix.mulVec_neg, neg_neg, hx]⟩⟩
  change Module.finrank F ↥(LinearMap.range (-B).mulVecLin) =
    Module.finrank F ↥(LinearMap.range B.mulVecLin)
  rw [hrange]

/-- Rank perturbation inequality: for any `m × n` matrices `A, B` over a field `F`,
`|rank(A + B) - rank(A)| ≤ rank(B)`. -/
theorem abs_rank_add_sub_rank_le {m n : Type*} [Fintype n]
    (A B : Matrix m n F) :
    |((A + B).rank : ℤ) - (A.rank : ℤ)| ≤ (B.rank : ℤ) := by
  have h₁ : (A + B).rank ≤ A.rank + B.rank := rank_add_le A B
  have h₂ : A.rank ≤ (A + B).rank + B.rank := by
    have h := rank_add_le (A + B) (-B)
    rwa [add_neg_cancel_right, rank_neg_eq] at h
  rw [abs_le]
  constructor <;> omega

private lemma rank_smul_of_ne_zero {m n : Type*} [Fintype n]
    {c : F} (hc : c ≠ 0) (A : Matrix m n F) :
    (c • A).rank = A.rank := by
  have hrange : LinearMap.range (c • A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, ?_⟩⟩
    · rwa [Matrix.mulVec_smul]
    · rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hx]
  change Module.finrank F ↥(LinearMap.range (c • A).mulVecLin) =
    Module.finrank F ↥(LinearMap.range A.mulVecLin)
  rw [hrange]

private lemma rank_outer_le_one {m n : Type*} [Fintype n]
    (u : m → F) (w : n → F) :
    (Matrix.of fun i j ↦ u i * w j).rank ≤ 1 := by
  let R : Matrix m n F := Matrix.of fun i j ↦ u i * w j
  have hle : LinearMap.range R.mulVecLin ≤ Submodule.span F {u} := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨w ⬝ᵥ x, ?_⟩
    ext i
    simp only [R, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hspan : Module.finrank F ↥(Submodule.span F {u}) ≤ 1 := by
    by_cases hu : u = 0
    · subst hu
      rw [Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hu]
  calc
    R.rank = Module.finrank F ↥(LinearMap.range R.mulVecLin) := rfl
    _ ≤ Module.finrank F ↥(Submodule.span F {u}) := Submodule.finrank_mono hle
    _ ≤ 1 := hspan

private lemma rank_le_height {k n : ℕ} (A : Matrix (Fin k) (Fin n) F) :
    A.rank ≤ k := by
  calc
    A.rank = Module.finrank F ↥(LinearMap.range A.mulVecLin) := rfl
    _ ≤ Module.finrank F (Fin k → F) := Submodule.finrank_le _
    _ = k := Module.finrank_fin_fun F

/-- Entrywise expansion of a generalized Gram product `P * (aI + bJ) * Qᵀ` in terms of Euclidean
dot products and coordinate sums. -/
private lemma mul_affineAllOnes_mul_transpose_apply {ρ σ : Type*} {n : ℕ}
    (P : Matrix ρ (Fin n) F) (Q : Matrix σ (Fin n) F) (a b : F) (i : ρ) (j : σ) :
    (P * affineAllOnes (n := n) a b * Qᵀ) i j =
      a * (P.row i ⬝ᵥ Q.row j) +
        b * (P.row i ⬝ᵥ (1 : Fin n → F)) * (Q.row j ⬝ᵥ (1 : Fin n → F)) := by
  simp only [Matrix.mul_apply, affineAllOnes_apply, Matrix.transpose_apply, Matrix.row,
    dotProduct, Pi.one_apply, mul_one]
  calc
    ∑ k : Fin n, (∑ l : Fin n, P i l * ((if l = k then a else 0) + b)) * Q j k
      = ∑ k : Fin n, (P i k * a + (∑ l : Fin n, P i l) * b) * Q j k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    _ = a * (∑ k : Fin n, P i k * Q j k) +
          b * (∑ l : Fin n, P i l) * (∑ k : Fin n, Q j k) := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- `mHull 1 C` coincides with the canonical Euclidean hull `C.euclideanHull`. -/
theorem mHull_one_eq_euclideanHull {n : ℕ} (C : LinearCode F (Fin n)) :
    mHull (1 : Matrix (Fin n) (Fin n) F) C = C.euclideanHull := by
  rw [Submodule.euclideanHull_def, mHull_one]

private lemma finrank_hull_eq_sub_rank {k n : ℕ}
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    Module.finrank F ↥(C ⊓ C.euclideanDual) = k - (G * Gᵀ).rank := by
  rw [← mHull_one C]
  simpa only [Matrix.mul_one] using
    finrank_mHull_eq_sub_rank hG hli (1 : Matrix (Fin n) (Fin n) F)

/-- Hull dimension bound: for any linear code `C` of length `n` over `F` and any invertible
structure matrix `M = aI + bJ`, the `M`-hull and Euclidean hull dimensions differ by at most `1`:
`|dim Hull_M(C) - dim Hull(C)| ≤ 1`. -/
theorem abs_finrank_mHull_sub_finrank_hull_le_one {n : ℕ}
    (C : LinearCode F (Fin n)) {a b : F} (hunit : IsUnit (affineAllOnes (n := n) a b)) :
    |(Module.finrank F ↥(mHull (affineAllOnes a b) C) : ℤ) -
      (Module.finrank F ↥(C ⊓ C.euclideanDual) : ℤ)| ≤ 1 := by
  rcases le_or_gt n 1 with hn1 | hn2
  · have hm : Module.finrank F ↥(mHull (affineAllOnes a b) C) ≤ n :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)
    have he : Module.finrank F ↥(C ⊓ C.euclideanDual) ≤ n :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)
    rw [abs_le]
    constructor <;> omega
  · have ha : a ≠ 0 := ((isUnit_affineAllOnes_iff hn2 a b).mp hunit).1
    obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
    have hm_dim : Module.finrank F ↥(mHull (affineAllOnes a b) C) =
        Module.finrank F C - (G * affineAllOnes a b * Gᵀ).rank :=
      finrank_mHull_eq_sub_rank hG hli (affineAllOnes a b)
    have he_dim : Module.finrank F ↥(C ⊓ C.euclideanDual) =
        Module.finrank F C - (G * Gᵀ).rank :=
      finrank_hull_eq_sub_rank hG hli
    have hr₁ : (G * affineAllOnes a b * Gᵀ).rank ≤ Module.finrank F C := rank_le_height _
    have hr₂ : (G * Gᵀ).rank ≤ Module.finrank F C := rank_le_height _
    let v : Fin (Module.finrank F C) → F := fun i ↦ G.row i ⬝ᵥ (1 : Fin n → F)
    let R : Matrix (Fin (Module.finrank F C)) (Fin (Module.finrank F C)) F :=
      Matrix.of fun i j ↦ (a⁻¹ * b * v i) * v j
    have hgram : a⁻¹ • (G * affineAllOnes a b * Gᵀ) = G * Gᵀ + R := by
      ext i j
      rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        mul_affineAllOnes_mul_transpose_apply G G a b i j]
      have hGGt : (G * Gᵀ) i j = G.row i ⬝ᵥ G.row j := by
        simp [Matrix.mul_apply, Matrix.row, dotProduct]
      simp only [hGGt, R, v, Matrix.of_apply]
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      ring
    have hrank_eq : (G * affineAllOnes a b * Gᵀ).rank = (G * Gᵀ + R).rank := by
      rw [← rank_smul_of_ne_zero (inv_ne_zero ha) (G * affineAllOnes a b * Gᵀ), hgram]
    have hpert := abs_rank_add_sub_rank_le (G * Gᵀ) R
    have hR : R.rank ≤ 1 := rank_outer_le_one (fun i ↦ a⁻¹ * b * v i) v
    rw [hm_dim, he_dim, hrank_eq]
    rw [abs_le] at hpert ⊢
    constructor <;> omega

/-- Any subspace `U ≤ C` complementary to the Euclidean hull `C ⊓ C.euclideanDual` inside `C` is
Euclidean-orthogonal to `C ⊓ C.euclideanDual` and is itself an LCD code. -/
theorem orthogonal_and_isLCD_of_compl_hull {n : ℕ} {C U : LinearCode F (Fin n)}
    (hUC : U ≤ C) (hsup : (C ⊓ C.euclideanDual) ⊔ U = C)
    (hdisj : Disjoint (C ⊓ C.euclideanDual) U) :
    (∀ x ∈ C ⊓ C.euclideanDual, ∀ u ∈ U, x ⬝ᵥ u = 0) ∧ U.IsLCD := by
  have horth : ∀ x ∈ C ⊓ C.euclideanDual, ∀ u ∈ U, x ⬝ᵥ u = 0 := by
    intro x hx u hu
    exact Submodule.mem_euclideanDual'.mp hx.2 u (hUC hu)
  refine ⟨horth, Submodule.isLCD_iff_forall.mpr ?_⟩
  intro u hu huU
  have huC : u ∈ C := hUC hu
  have huDual : u ∈ C.euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro y hy
    rw [← hsup, Submodule.mem_sup] at hy
    obtain ⟨x, hx, v, hv, rfl⟩ := hy
    rw [add_dotProduct, horth x hx u hu, huU v hv, add_zero]
  exact (Submodule.mem_bot F).mp (hdisj.le_bot ⟨⟨huC, huDual⟩, hu⟩)

/-- Every linear code `C` admits an orthogonal decomposition `C = (C ⊓ C.euclideanDual) ⊥ U` where
`U ≤ C` is complementary to `C ⊓ C.euclideanDual` in `C` and `U` is an LCD code. -/
theorem exists_hull_orthogonal_complement {n : ℕ} (C : LinearCode F (Fin n)) :
    ∃ U : LinearCode F (Fin n),
      U ≤ C ∧ (C ⊓ C.euclideanDual) ⊔ U = C ∧ Disjoint (C ⊓ C.euclideanDual) U ∧ U.IsLCD := by
  let Hsub : Submodule F C := (C ⊓ C.euclideanDual).comap C.subtype
  obtain ⟨W, hW⟩ := Hsub.exists_isCompl
  let U : LinearCode F (Fin n) := W.map C.subtype
  have hUC : U ≤ C := Submodule.map_subtype_le C W
  have hsup : (C ⊓ C.euclideanDual) ⊔ U = C := by
    apply le_antisymm (sup_le inf_le_left hUC)
    intro x hx
    have htop : (⟨x, hx⟩ : C) ∈ Hsub ⊔ W := by
      rw [hW.sup_eq_top]
      exact Submodule.mem_top
    rw [Submodule.mem_sup] at htop
    obtain ⟨a, ha, b, hb, hab⟩ := htop
    have hx_eq : x = (a : Fin n → F) + (b : Fin n → F) :=
      (congrArg Subtype.val hab).symm
    rw [hx_eq]
    exact Submodule.add_mem_sup ha (Submodule.mem_map_of_mem hb)
  have hdisj : Disjoint (C ⊓ C.euclideanDual) U := by
    rw [Submodule.disjoint_def]
    intro x hxH hxU
    rw [Submodule.mem_map] at hxU
    obtain ⟨w, hwW, rfl⟩ := hxU
    have hwH : w ∈ Hsub := hxH
    have hw0 : w = 0 := (Submodule.mem_bot F).mp (hW.disjoint.le_bot ⟨hwH, hwW⟩)
    simp [hw0]
  exact ⟨U, hUC, hsup, hdisj, (orthogonal_and_isLCD_of_compl_hull hUC hsup hdisj).2⟩

/-- Schur complement determinant formula for block matrices over a field: when `A` is invertible,
`det [A, B; C, D] = det(A) * det(D - C * A⁻¹ * B)`. -/
theorem det_fromBlocks_schur {κ μ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix κ κ F} (hA : IsUnit A)
    (B : Matrix κ μ F) (C : Matrix μ κ F) (D : Matrix μ μ F) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hAdet
  exact Matrix.det_fromBlocks₁₁ A B C D

/-- Any linear code of length `n ≤ 1` over a field `F` is Euclidean LCD. -/
private lemma isLCD_of_le_one {n : ℕ} (hn : n ≤ 1) (C : LinearCode F (Fin n)) :
    C.IsLCD := by
  rw [Submodule.isLCD_iff_forall]
  intro x hx horth
  have hxx : x ⬝ᵥ x = 0 := horth x hx
  ext i
  have hi : (i : ℕ) < n := i.isLt
  have hn1 : n = 1 := by omega
  subst hn1
  fin_cases i
  simp only [dotProduct, Fin.sum_univ_one, mul_eq_zero, or_self] at hxx
  exact hxx

/-- Exact Schur-complement Gram determinant formula for a code `C = (F ∙ x) ⊥ U` whose Euclidean
hull is spanned by a nonzero vector `x`. -/
private lemma det_gram_hull_one {n m : ℕ}
    {C U : LinearCode F (Fin n)} {x : Fin n → F}
    (hxH : x ∈ C ⊓ C.euclideanDual) (hx0 : x ≠ 0)
    (hspan : Submodule.span F {x} = C ⊓ C.euclideanDual)
    (hUC : U ≤ C) (hsup : (C ⊓ C.euclideanDual) ⊔ U = C)
    (hdisj : Disjoint (C ⊓ C.euclideanDual) U)
    {G' : Matrix (Fin m) (Fin n) F} (hG' : U.IsGeneratorMatrix G')
    (hli' : LinearIndependent F G'.row) (a b : F) :
    let X : Matrix (Fin 1) (Fin n) F := Matrix.of fun _ ↦ x
    let G : Matrix (Fin 1 ⊕ Fin m) (Fin n) F := Matrix.fromRows X G'
    C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
      (G * affineAllOnes a b * Gᵀ).det =
        b * (x ⬝ᵥ (1 : Fin n → F)) ^ 2 * a ^ m * (G' * G'ᵀ).det := by
  intro X G
  have hX_gen : X.generatedBy = C ⊓ C.euclideanDual := by
    rw [← hspan, Matrix.generatedBy_eq_span_rows]
    congr 1
    ext v
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hi.symm, fun hv ↦ ⟨0, hv.symm⟩⟩
  have hG_gen : C.IsGeneratorMatrix G := by
    rw [LinearCode.isGeneratorMatrix_def]
    rw [Matrix.generatedBy_fromRows, hX_gen, (LinearCode.isGeneratorMatrix_def U G').mp hG', hsup]
  have hG_li : LinearIndependent F G.row := by
    rw [← Matrix.vecMul_injective_iff]
    intro c₁ c₂ hc
    dsimp only at hc
    have hdiff : (c₁ - c₂) ᵥ* G = 0 := by
      rw [Matrix.sub_vecMul, hc, sub_self]
    set d := c₁ - c₂
    have hd_split : d (Sum.inl 0) • x + (d ∘ Sum.inr) ᵥ* G' = 0 := by
      ext j
      have hj := congrFun hdiff j
      simp only [G, X, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.of_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply] at hj ⊢
      exact hj
    have hd_inl_mem : d (Sum.inl 0) • x ∈ C ⊓ C.euclideanDual :=
      Submodule.smul_mem _ _ hxH
    have hd_inr_mem : (d ∘ Sum.inr) ᵥ* G' ∈ U :=
      (LinearCode.isGeneratorMatrix_def U G').mp hG' ▸
        Matrix.mem_generatedBy_iff.mpr ⟨d ∘ Sum.inr, rfl⟩
    have hd_eq_neg : d (Sum.inl 0) • x = -((d ∘ Sum.inr) ᵥ* G') :=
      eq_neg_of_add_eq_zero_left hd_split
    have hd_inl_U : d (Sum.inl 0) • x ∈ U := by
      rw [hd_eq_neg]
      exact U.neg_mem hd_inr_mem
    have hsmul0 : d (Sum.inl 0) • x = 0 :=
      (Submodule.mem_bot F).mp (hdisj.le_bot ⟨hd_inl_mem, hd_inl_U⟩)
    have hd0 : d (Sum.inl 0) = 0 := (smul_eq_zero.mp hsmul0).resolve_right hx0
    have hd_inr0 : (d ∘ Sum.inr) ᵥ* G' = 0 := by
      simpa only [hd0, zero_smul, zero_add] using hd_split
    have hd_inr_eq : d ∘ Sum.inr = 0 :=
      (Matrix.vecMul_injective_iff.mpr hli') (hd_inr0.trans (Matrix.zero_vecMul G').symm)
    ext r
    have hdr : d r = 0 := by
      rcases r with i | j
      · fin_cases i; exact hd0
      · exact congrFun hd_inr_eq j
    exact sub_eq_zero.mp hdr
  refine ⟨hG_gen, hG_li, ?_⟩
  have hxx : x ⬝ᵥ x = 0 := Submodule.mem_euclideanDual.mp hxH.2 x hxH.1
  have horth_U : ∀ i : Fin m, x ⬝ᵥ G'.row i = 0 := by
    intro i
    have hiU : G'.row i ∈ U :=
      (LinearCode.isGeneratorMatrix_def U G').mp hG' ▸ Matrix.row_mem_generatedBy G' i
    exact (orthogonal_and_isLCD_of_compl_hull hUC hsup hdisj).1 x hxH (G'.row i) hiU
  let s : F := x ⬝ᵥ (1 : Fin n → F)
  let w : Fin m → F := fun i ↦ G'.row i ⬝ᵥ (1 : Fin n → F)
  let A_blk : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ ↦ b * s ^ 2
  let B_blk : Matrix (Fin 1) (Fin m) F := Matrix.of fun _ j ↦ b * s * w j
  let C_blk : Matrix (Fin m) (Fin 1) F := Matrix.of fun i _ ↦ b * w i * s
  let D_blk : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun i j ↦ a * (G' * G'ᵀ) i j + b * w i * w j
  have hrow_inl : ∀ i : Fin 1, G.row (Sum.inl i) = x := by
    intro i; ext k; rfl
  have hrow_inr : ∀ i : Fin m, G.row (Sum.inr i) = G'.row i := by
    intro i; ext k; rfl
  have hblock : G * affineAllOnes a b * Gᵀ = Matrix.fromBlocks A_blk B_blk C_blk D_blk := by
    ext r c
    rw [mul_affineAllOnes_mul_transpose_apply]
    rcases r with i | i <;> rcases c with j | j
    · rw [hrow_inl i, hrow_inl j, Matrix.fromBlocks_apply₁₁, hxx]
      simp only [A_blk, Matrix.of_apply, s]
      ring
    · rw [hrow_inl i, hrow_inr j, Matrix.fromBlocks_apply₁₂, horth_U j]
      simp only [B_blk, Matrix.of_apply, s, w]
      ring
    · have hi0 : G'.row i ⬝ᵥ x = 0 := by
        rw [dotProduct_comm]
        exact horth_U i
      rw [hrow_inr i, hrow_inl j, Matrix.fromBlocks_apply₂₁, hi0]
      simp only [C_blk, Matrix.of_apply, s, w]
      ring
    · rw [hrow_inr i, hrow_inr j, Matrix.fromBlocks_apply₂₂]
      have hGGt : (G' * G'ᵀ) i j = G'.row i ⬝ᵥ G'.row j := by
        simp [Matrix.mul_apply, Matrix.row, dotProduct]
      simp only [D_blk, Matrix.of_apply, hGGt, w]
  rw [hblock]
  by_cases hbs : b * s = 0
  · have hbs2 : b * s ^ 2 = 0 := by
      calc
        b * s ^ 2 = (b * s) * s := by ring
        _ = 0 := by rw [hbs, zero_mul]
    have hrow0 : ∀ c : Fin 1 ⊕ Fin m,
        Matrix.fromBlocks A_blk B_blk C_blk D_blk (Sum.inl 0) c = 0 := by
      intro c
      rcases c with j | j
      · fin_cases j
        simp [A_blk, hbs2]
      · simp [B_blk, hbs]
    rw [Matrix.det_eq_zero_of_row_eq_zero (Sum.inl 0) hrow0]
    change (0 : F) = (b * s ^ 2) * a ^ m * (G' * G'ᵀ).det
    rw [hbs2, zero_mul, zero_mul]
  · have hb0 : b ≠ 0 := left_ne_zero_of_mul hbs
    have hs0 : s ≠ 0 := right_ne_zero_of_mul hbs
    have hbs2_ne : b * s ^ 2 ≠ 0 := mul_ne_zero hb0 (pow_ne_zero 2 hs0)
    have hA_det : A_blk.det = b * s ^ 2 := by
      simp [A_blk]
    have hA_unit : IsUnit A_blk := by
      rw [Matrix.isUnit_iff_isUnit_det, hA_det]
      exact isUnit_iff_ne_zero.mpr hbs2_ne
    have hA_inv : A_blk⁻¹ = Matrix.of fun _ _ ↦ (b * s ^ 2)⁻¹ := by
      apply Matrix.inv_eq_left_inv
      ext i j; fin_cases i; fin_cases j
      simp only [A_blk, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply,
        ↓reduceIte, inv_mul_cancel₀ hbs2_ne]
    have hschur_sub : D_blk - C_blk * A_blk⁻¹ * B_blk = a • (G' * G'ᵀ) := by
      rw [hA_inv]
      ext i j
      simp only [D_blk, C_blk, B_blk, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hcancel : b * w i * s * (b * s ^ 2)⁻¹ * (b * s * w j) = b * w i * w j := by
        calc
          b * w i * s * (b * s ^ 2)⁻¹ * (b * s * w j)
            = ((b * s ^ 2) * (b * s ^ 2)⁻¹) * (b * w i * w j) := by ring
          _ = b * w i * w j := by rw [mul_inv_cancel₀ hbs2_ne, one_mul]
      rw [hcancel, add_sub_cancel_right]
    rw [det_fromBlocks_schur hA_unit B_blk C_blk D_blk, hA_det, hschur_sub, Matrix.det_smul,
      Fintype.card_fin]
    ring

/-- Over any field where `(2 : F) = 0`, the square of the coordinate sum of `x` equals
`x ⬝ᵥ x`. -/
private lemma sq_dotProduct_one_eq_dotProduct_self_of_two_eq_zero (h2 : (2 : F) = 0)
    {n : ℕ} (x : Fin n → F) :
    (x ⬝ᵥ (1 : Fin n → F)) ^ 2 = x ⬝ᵥ x := by
  classical
  have hsum : ∀ s : Finset (Fin n), (∑ i ∈ s, x i) ^ 2 = ∑ i ∈ s, x i ^ 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_sq, ih]
      have hmid : 2 * x i * ∑ j ∈ s, x j = 0 := by rw [h2, zero_mul, zero_mul]
      rw [hmid, add_zero]
  calc
    (x ⬝ᵥ (1 : Fin n → F)) ^ 2 = (∑ i : Fin n, x i) ^ 2 := by simp [dotProduct]
    _ = ∑ i : Fin n, x i ^ 2 := hsum Finset.univ
    _ = x ⬝ᵥ x := by simp [dotProduct, sq]

/-- Exact characterization of `(aI + bJ)`-LCD codes when `dim Hull(C) = 1`. -/
private lemma isMLCD_affineAllOnes_iff_of_finrank_hull_eq_one {n : ℕ}
    {C : LinearCode F (Fin n)} (hhull : Module.finrank F ↥(C ⊓ C.euclideanDual) = 1)
    {a b : F} (ha : a ≠ 0) :
    IsMLCD (affineAllOnes a b) C ↔
      b ≠ 0 ∧ ∃ x ∈ C ⊓ C.euclideanDual, x ⬝ᵥ (1 : Fin n → F) ≠ 0 := by
  have hne_bot : C ⊓ C.euclideanDual ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hhull
    exact zero_ne_one hhull
  obtain ⟨x₀, hx₀H, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan : Submodule.span F {x₀} = C ⊓ C.euclideanDual := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hx₀0, hhull]
  obtain ⟨U, hUC, hsup, hdisj, hULCD⟩ := exists_hull_orthogonal_complement C
  obtain ⟨G', hG', hli'⟩ := U.exists_isGeneratorMatrix
  obtain ⟨hG, hli, hdet⟩ :=
    det_gram_hull_one hx₀H hx₀0 hspan hUC hsup hdisj hG' hli' a b
  have hdetU : (G' * G'ᵀ).det ≠ 0 :=
    (LinearCode.isLCD_iff_det_mul_transpose_ne_zero hG' hli').mp hULCD
  have ham : a ^ Module.finrank F U ≠ 0 := pow_ne_zero _ ha
  rw [isMLCD_iff_det_gram_ne_zero hG hli (affineAllOnes a b), hdet]
  constructor
  · intro hne
    have hbs : b * (x₀ ⬝ᵥ (1 : Fin n → F)) ^ 2 ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    exact ⟨left_ne_zero_of_mul hbs, x₀, hx₀H,
      (pow_ne_zero_iff (by decide : 2 ≠ 0)).mp (right_ne_zero_of_mul hbs)⟩
  · rintro ⟨hb0, x, hxH, hx1⟩
    rw [← hspan, Submodule.mem_span_singleton] at hxH
    obtain ⟨c, rfl⟩ := hxH
    rw [smul_dotProduct, smul_eq_mul] at hx1
    have hx₀1 : x₀ ⬝ᵥ (1 : Fin n → F) ≠ 0 := right_ne_zero_of_mul hx1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 (pow_ne_zero 2 hx₀1)) ham) hdetU

private lemma exists_param_of_two_ne_zero (h2ne : (2 : F) ≠ 0) (n : ℕ) :
    ∃ b : F, b ≠ 0 ∧ 1 + (n : F) * b ≠ 0 := by
  by_cases h1 : 1 + (n : F) * 1 ≠ 0
  · exact ⟨1, one_ne_zero, h1⟩
  · push Not at h1
    refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
    have hn_eq : (n : F) = -1 := by linear_combination h1
    rw [hn_eq, neg_mul_neg, one_mul, one_add_one_eq_two]
    exact h2ne

/-- Complete characterization of GI-reducible codes: a linear code `C` of length `n` over a field
`F` is GI-reducible if and only if either `C` is Euclidean LCD, or its Euclidean hull has
dimension `1` and contains a vector pairing nontrivially with the all-ones vector. -/
theorem isGIReducible_iff {n : ℕ} (C : LinearCode F (Fin n)) :
    IsGIReducible C ↔
      C.IsLCD ∨
        (Module.finrank F ↥(C ⊓ C.euclideanDual) = 1 ∧
          ∃ x ∈ C ⊓ C.euclideanDual, x ⬝ᵥ (1 : Fin n → F) ≠ 0) := by
  rw [isGIReducible_iff_exists_isMLCD]
  constructor
  · rintro ⟨a, b, hunit, hMLCD⟩
    have hm0 : Module.finrank F ↥(mHull (affineAllOnes a b) C) = 0 := by
      rw [(isMLCD_iff_mHull_eq_bot (affineAllOnes a b) C).mp hMLCD, finrank_bot]
    have hbound := abs_finrank_mHull_sub_finrank_hull_le_one C hunit
    rw [hm0, abs_le] at hbound
    have hhull_le : Module.finrank F ↥(C ⊓ C.euclideanDual) ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhull_le with hh0 | hh1
    · left
      rwa [Submodule.isLCD_iff_inf_eq_bot, ← Submodule.finrank_eq_zero]
    · right
      have hn2 : 2 ≤ n := by
        by_contra hn
        have hLCD := isLCD_of_le_one (by omega) C
        rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD, finrank_bot] at hh1
        exact zero_ne_one hh1
      have ha : a ≠ 0 := ((isUnit_affineAllOnes_iff hn2 a b).mp hunit).1
      exact ⟨hh1, ((isMLCD_affineAllOnes_iff_of_finrank_hull_eq_one hh1 ha).mp hMLCD).2⟩
  · rintro (hLCD | ⟨hh1, x, hxH, hx1⟩)
    · refine ⟨1, 0, ?_, ?_⟩
      · rw [affineAllOnes_one_zero]; exact isUnit_one
      · rw [affineAllOnes_one_zero, isMLCD_one_iff]; exact hLCD
    · have hn2 : 2 ≤ n := by
        by_contra hn
        have hLCD := isLCD_of_le_one (by omega) C
        rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD, finrank_bot] at hh1
        exact zero_ne_one hh1
      have h2ne : (2 : F) ≠ 0 := by
        intro h2
        have hsq := sq_dotProduct_one_eq_dotProduct_self_of_two_eq_zero h2 x
        rw [Submodule.mem_euclideanDual.mp hxH.2 x hxH.1] at hsq
        exact hx1 (sq_eq_zero_iff.mp hsq)
      obtain ⟨b, hb0, hnb⟩ := exists_param_of_two_ne_zero h2ne n
      refine ⟨1, b, (isUnit_affineAllOnes_iff hn2 1 b).mpr ⟨one_ne_zero, hnb⟩, ?_⟩
      exact (isMLCD_affineAllOnes_iff_of_finrank_hull_eq_one hh1 one_ne_zero).mpr
        ⟨hb0, x, hxH, hx1⟩

/-- Companion characterization of GI-reducible codes quantifying over all nonzero vectors of the
one-dimensional Euclidean hull. -/
theorem isGIReducible_iff_forall_ne_zero {n : ℕ} (C : LinearCode F (Fin n)) :
    IsGIReducible C ↔
      C.IsLCD ∨
        (Module.finrank F ↥(C ⊓ C.euclideanDual) = 1 ∧
          ∀ x ∈ C ⊓ C.euclideanDual, x ≠ 0 → x ⬝ᵥ (1 : Fin n → F) ≠ 0) := by
  rw [isGIReducible_iff]
  refine or_congr_right (and_congr_right fun hh1 ↦ ?_)
  have hne_bot : C ⊓ C.euclideanDual ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hh1
    exact zero_ne_one hh1
  obtain ⟨x₀, hx₀H, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan : Submodule.span F {x₀} = C ⊓ C.euclideanDual := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hx₀0, hh1]
  constructor
  · rintro ⟨x, hxH, hx1⟩ y hyH hy0
    rw [← hspan, Submodule.mem_span_singleton] at hxH hyH
    obtain ⟨cx, rfl⟩ := hxH
    obtain ⟨cy, rfl⟩ := hyH
    rw [smul_dotProduct, smul_eq_mul] at hx1 ⊢
    have hcy0 : cy ≠ 0 := fun h ↦ hy0 (by simp [h])
    exact mul_ne_zero hcy0 (right_ne_zero_of_mul hx1)
  · intro hforall
    exact ⟨x₀, hx₀H, hforall x₀ hx₀H hx₀0⟩

/-- In characteristic `2`, GI-reducibility collapses to the Euclidean LCD condition: a linear code
`C` over `F` is GI-reducible if and only if `C` is LCD. -/
theorem isGIReducible_iff_isLCD_of_ringChar_eq_two (hchar : ringChar F = 2) {n : ℕ}
    (C : LinearCode F (Fin n)) :
    IsGIReducible C ↔ C.IsLCD := by
  have h2 : (2 : F) = 0 := by
    have hcast : ((2 : ℕ) : F) = 0 := (ringChar.spec F 2).mpr (by rw [hchar])
    simpa using hcast
  rw [isGIReducible_iff]
  refine ⟨fun h ↦ h.elim id fun ⟨_, x, hxH, hx1⟩ ↦ ?_, Or.inl⟩
  have hsq := sq_dotProduct_one_eq_dotProduct_self_of_two_eq_zero h2 x
  rw [Submodule.mem_euclideanDual.mp hxH.2 x hxH.1] at hsq
  exact False.elim (hx1 (sq_eq_zero_iff.mp hsq))

/-- Over any finite field of cardinality `q = 2^m`, a linear code `C` is GI-reducible if and only
if `C` is Euclidean LCD. -/
theorem isGIReducible_iff_isLCD_of_card_eq_two_pow [Fintype F] {m : ℕ}
    (hq : Fintype.card F = 2 ^ m) {n : ℕ} (C : LinearCode F (Fin n)) :
    IsGIReducible C ↔ C.IsLCD := by
  have hcard0 : (Fintype.card F : F) = 0 := by
    simp
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hgt : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  rw [hq, Nat.cast_pow, Nat.cast_ofNat] at hcard0
  have h2 : (2 : F) = 0 := (pow_eq_zero_iff hm0).mp hcard0
  have hchar : ringChar F = 2 := by
    have hdiv : ringChar F ∣ 2 := ringChar.dvd (by simpa using h2)
    obtain ⟨p, hp⟩ := CharP.exists F
    have hrc : ringChar F = p := ringChar.eq F p
    rw [hrc] at hdiv ⊢
    rcases CharP.char_is_prime_or_zero F p with hpr | rfl
    · exact (Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hpr.ne_one
    · exact absurd (CharP.cast_eq_zero_iff F 0 2 |>.mp (by simpa using h2)) (by decide)
  exact isGIReducible_iff_isLCD_of_ringChar_eq_two hchar C

end Characterization

section ReductionAlgorithm

section AlgorithmInvariants

variable {F : Type*} [Field F]

/-- Permutation equivariance of the Euclidean hull: `Hull(C P) = Hull(C) P`. -/
theorem euclideanHull_permCode {n : ℕ} (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)) :
    (permCode C π).euclideanHull = permCode C.euclideanHull π := by
  rw [permCode_def, Submodule.euclideanHull_map_funCongrLeft, ← permCode_def]

/-- Permutation invariance of the Euclidean hull dimension: `dim Hull(C P) = dim Hull(C)`. -/
theorem finrank_euclideanHull_permCode {n : ℕ} (C : LinearCode F (Fin n))
    (π : Equiv.Perm (Fin n)) :
    Module.finrank F (permCode C π).euclideanHull = Module.finrank F C.euclideanHull := by
  rw [euclideanHull_permCode, finrank_permCode]

/-- Permutation invariance of the coordinate sum `(x P, 1) = (x, 1)`. -/
theorem dotProduct_one_vecMul_permMatrix {n : ℕ} (x : Fin n → F) (π : Equiv.Perm (Fin n)) :
    (x ᵥ* π.permMatrix F) ⬝ᵥ (1 : Fin n → F) = x ⬝ᵥ (1 : Fin n → F) := by
  rw [Matrix.vecMul_permMatrix]
  simp only [dotProduct, Function.comp_apply, Pi.one_apply, mul_one]
  exact Equiv.sum_comp π.symm x

/-- If `Hull(C) = span {x}`, then `Hull(C P) = span {x P}` for every permutation `π`. -/
theorem euclideanHull_permCode_span_singleton {n : ℕ} {C : LinearCode F (Fin n)}
    {x : Fin n → F} (hhull : C.euclideanHull = Submodule.span F {x})
    (π : Equiv.Perm (Fin n)) :
    (permCode C π).euclideanHull = Submodule.span F {x ᵥ* π.permMatrix F} := by
  have hx :
      (LinearEquiv.funCongrLeft F F π.symm : (Fin n → F) →ₗ[F] (Fin n → F)) x =
        x ᵥ* π.permMatrix F :=
    (Matrix.vecMul_permMatrix π).symm
  rw [euclideanHull_permCode, hhull, permCode_def, Submodule.map_span, Set.image_singleton, hx]

/-- If a linear code `C` has one-dimensional Euclidean hull `Hull(C) = span {x}` with
`x ⬝ᵥ 1 ≠ 0`, then `C` is `(aI + bJ)`-LCD for every nondegenerate structure matrix `aI + bJ`
with `b ≠ 0`. -/
theorem isMLCD_affineAllOnes_of_hull_eq_span_singleton {n : ℕ}
    {C : LinearCode F (Fin n)} {x : Fin n → F}
    (hhull : C.euclideanHull = Submodule.span F {x})
    (hx1 : x ⬝ᵥ (1 : Fin n → F) ≠ 0)
    {a b : F} (hunit : IsUnit (affineAllOnes (n := n) a b)) (hb : b ≠ 0) :
    IsMLCD (affineAllOnes a b) C := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx1 (zero_dotProduct _)
  have hdim : Module.finrank F ↥(C ⊓ C.euclideanDual) = 1 := by
    rw [← Submodule.euclideanHull_def, hhull, finrank_span_singleton hx0]
  have hn2 : 2 ≤ n := by
    by_contra hn
    have hLCD := isLCD_of_le_one (by omega) C
    rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD, finrank_bot] at hdim
    exact zero_ne_one hdim
  have ha : a ≠ 0 := ((isUnit_affineAllOnes_iff hn2 a b).mp hunit).1
  have hxH : x ∈ C ⊓ C.euclideanDual := by
    rw [← Submodule.euclideanHull_def, hhull]
    exact Submodule.subset_span (Set.mem_singleton x)
  exact (isMLCD_affineAllOnes_iff_of_finrank_hull_eq_one hdim ha).mpr ⟨hb, x, hxH, hx1⟩

end AlgorithmInvariants

/-- Three-valued decision outcome of the permutation-equivalence-to-GI reduction procedure. -/
inductive GIReductionResult where
  /-- The two input codes are permutation equivalent (`C₁ ≅ C₂`). -/
  | equiv
  /-- The two input codes are not permutation equivalent (`C₁ ≇ C₂`). -/
  | notEquiv
  /-- The input codes lie outside the GI-reducible regime. -/
  | notGIReducible
  deriving DecidableEq, Repr

section GeneralFieldAlgorithm

variable {F : Type*} [Field F]

private lemma dite_eq_then {α : Sort*} {p : Prop} [Decidable p] (hp : p)
    (f : p → α) (e : α) : (if h : p then f h else e) = f hp := by
  split_ifs
  rfl

private lemma finrank_hull_eq_of_isPermutationEquivalent {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (heq : IsPermutationEquivalent C₁ C₂) :
    Module.finrank F ↥(C₁ ⊓ C₁.euclideanDual) =
      Module.finrank F ↥(C₂ ⊓ C₂.euclideanDual) := by
  rw [isPermutationEquivalent_iff_exists_permCode] at heq
  obtain ⟨π, rfl⟩ := heq
  rw [← Submodule.euclideanHull_def, ← Submodule.euclideanHull_def,
    finrank_euclideanHull_permCode]

private lemma isGIReducible_iff_of_isPermutationEquivalent {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (heq : IsPermutationEquivalent C₁ C₂) :
    IsGIReducible C₁ ↔ IsGIReducible C₂ := by
  have hdir : ∀ {A B : LinearCode F (Fin n)}, IsPermutationEquivalent A B →
      IsGIReducible A → IsGIReducible B := by
    intro A B hAB hA
    rw [isPermutationEquivalent_iff_exists_permCode] at hAB
    obtain ⟨π, rfl⟩ := hAB
    rw [isGIReducible_iff_exists_isMLCD] at hA ⊢
    obtain ⟨a, b, hunit, hLCD⟩ := hA
    exact ⟨a, b, hunit, hLCD.permCode π⟩
  exact ⟨hdir heq, hdir heq.symm⟩

private lemma isPermutationEquivalent_iff_genProj_one_of_hull_zero {k n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C₂.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row)
    (hh₁ : k - (G₁ * G₁ᵀ).rank = 0) (hh₂ : k - (G₂ * G₂ᵀ).rank = 0) :
    IsGIReducible C₁ ∧ IsGIReducible C₂ ∧
      (IsPermutationEquivalent C₁ C₂ ↔ IsGraphIso (genProj G₁ 1) (genProj G₂ 1)) := by
  have hLCD₁ : C₁.IsLCD := by
    rw [Submodule.isLCD_iff_inf_eq_bot, ← Submodule.finrank_eq_zero,
      finrank_hull_eq_sub_rank hG₁ hli₁, hh₁]
  have hLCD₂ : C₂.IsLCD := by
    rw [Submodule.isLCD_iff_inf_eq_bot, ← Submodule.finrank_eq_zero,
      finrank_hull_eq_sub_rank hG₂ hli₂, hh₂]
  have hproj₁ : codeProj C₁ 1 = genProj G₁ 1 :=
    codeProj_eq_genProj hG₁ hli₁ Matrix.transpose_one ((isMLCD_one_iff C₁).mpr hLCD₁)
  have hproj₂ : codeProj C₂ 1 = genProj G₂ 1 :=
    codeProj_eq_genProj hG₂ hli₂ Matrix.transpose_one ((isMLCD_one_iff C₂).mpr hLCD₂)
  have hbardet := bardet_gi_reduction hLCD₁ hLCD₂
  rw [hproj₁, hproj₂] at hbardet
  exact ⟨(isGIReducible_iff C₁).mpr (Or.inl hLCD₁),
    (isGIReducible_iff C₂).mpr (Or.inl hLCD₂), hbardet⟩

private lemma exists_leftKer_of_hull_one {k n : ℕ}
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hh1 : k - (G * Gᵀ).rank = 1) :
    ∃ c : Fin k → F, c ≠ 0 ∧ c ᵥ* (G * Gᵀ) = 0 := by
  have hhull : Module.finrank F C.euclideanHull = 1 := by
    rw [Submodule.euclideanHull_def]
    exact (finrank_hull_eq_sub_rank hG hli).trans hh1
  have hker_dim : Module.finrank F (LinearMap.ker (G * Gᵀ).vecMulLinear) = 1 := by
    rw [(hG.kerMulTransposeEquivEuclideanHull hli).finrank_eq, hhull]
  have hne_bot : LinearMap.ker (G * Gᵀ).vecMulLinear ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_dim
    exact zero_ne_one hker_dim
  obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨c, hc0, LinearMap.mem_ker.mp hc_mem⟩

private lemma euclideanHull_eq_span_vecMul_of_leftKer {k n : ℕ}
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hh1 : k - (G * Gᵀ).rank = 1) {c : Fin k → F}
    (hc0 : c ≠ 0) (hc_ker : c ᵥ* (G * Gᵀ) = 0) :
    C.euclideanHull = Submodule.span F {c ᵥ* G} := by
  have hhull : Module.finrank F C.euclideanHull = 1 := by
    rw [Submodule.euclideanHull_def]
    exact (finrank_hull_eq_sub_rank hG hli).trans hh1
  let e := hG.kerMulTransposeEquivEuclideanHull hli
  let a : LinearMap.ker (G * Gᵀ).vecMulLinear := ⟨c, LinearMap.mem_ker.mpr hc_ker⟩
  have hx_mem : c ᵥ* G ∈ C.euclideanHull := by
    have h := (e a).2
    rwa [hG.coe_kerMulTransposeEquivEuclideanHull_apply hli a] at h
  have hx0 : c ᵥ* G ≠ 0 := by
    intro hx
    exact hc0 ((Matrix.vecMul_injective_iff.mpr hli) (hx.trans (Matrix.zero_vecMul G).symm))
  apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
  · rwa [Submodule.span_singleton_le_iff_mem]
  · rw [finrank_span_singleton hx0, hhull]

private lemma dotProduct_one_ne_zero_iff_isGIReducible_of_hull_eq_span {n : ℕ}
    {C : LinearCode F (Fin n)} {x : Fin n → F} (hx0 : x ≠ 0)
    (hspan : C.euclideanHull = Submodule.span F {x}) :
    x ⬝ᵥ (1 : Fin n → F) ≠ 0 ↔ IsGIReducible C := by
  have hhull : Module.finrank F ↥(C ⊓ C.euclideanDual) = 1 := by
    rw [← Submodule.euclideanHull_def, hspan, finrank_span_singleton hx0]
  have hxH : x ∈ C ⊓ C.euclideanDual := by
    rw [← Submodule.euclideanHull_def, hspan]
    exact Submodule.subset_span (Set.mem_singleton x)
  rw [isGIReducible_iff_forall_ne_zero]
  constructor
  · intro hx1
    refine Or.inr ⟨hhull, fun y hyH hy0 ↦ ?_⟩
    rw [← Submodule.euclideanHull_def, hspan, Submodule.mem_span_singleton] at hyH
    obtain ⟨a, rfl⟩ := hyH
    have ha0 : a ≠ 0 := fun h ↦ hy0 (by simp [h])
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero ha0 hx1
  · rintro (hLCD | ⟨-, hforall⟩)
    · rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD, finrank_bot] at hhull
      exact False.elim (zero_ne_one hhull)
    · exact hforall x hxH hx0

private lemma two_ne_zero_of_mem_hull_dotProduct_one_ne_zero {n : ℕ}
    {C : LinearCode F (Fin n)} {x : Fin n → F}
    (hxH : x ∈ C.euclideanHull) (hx1 : x ⬝ᵥ (1 : Fin n → F) ≠ 0) :
    (2 : F) ≠ 0 := by
  intro h2
  have hsq := sq_dotProduct_one_eq_dotProduct_self_of_two_eq_zero h2 x
  rw [Submodule.euclideanHull_def] at hxH
  rw [Submodule.mem_euclideanDual.mp hxH.2 x hxH.1] at hsq
  exact hx1 (sq_eq_zero_iff.mp hsq)

private lemma default_b_spec (h2ne : (2 : F) ≠ 0) (n : ℕ) [Decidable (1 + (n : F) ≠ 0)] :
    let b : F := if 1 + (n : F) ≠ 0 then 1 else -1
    b ≠ 0 ∧ 1 + (n : F) * b ≠ 0 := by
  dsimp only
  split_ifs with h1
  · exact ⟨one_ne_zero, by simpa only [mul_one] using h1⟩
  · push Not at h1
    refine ⟨neg_ne_zero.mpr one_ne_zero, ?_⟩
    have hn_eq : (n : F) = -1 := by linear_combination h1
    rw [hn_eq, neg_mul_neg, one_mul, one_add_one_eq_two]
    exact h2ne

private lemma isPermutationEquivalent_iff_genProj_default_of_hull_one {k n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C₂.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row)
    {x₁ x₂ : Fin n → F}
    (hspan₁ : C₁.euclideanHull = Submodule.span F {x₁})
    (hspan₂ : C₂.euclideanHull = Submodule.span F {x₂})
    (hx₁ : x₁ ⬝ᵥ (1 : Fin n → F) ≠ 0) (hx₂ : x₂ ⬝ᵥ (1 : Fin n → F) ≠ 0)
    [Decidable (1 + (n : F) ≠ 0)] :
    let b : F := if 1 + (n : F) ≠ 0 then 1 else -1
    IsPermutationEquivalent C₁ C₂ ↔
      IsGraphIso (genProj G₁ (affineAllOnes 1 b)) (genProj G₂ (affineAllOnes 1 b)) := by
  intro b
  have hx₁0 : x₁ ≠ 0 := by rintro rfl; exact hx₁ (zero_dotProduct _)
  have hx₁H : x₁ ∈ C₁.euclideanHull := hspan₁ ▸ Submodule.subset_span (Set.mem_singleton x₁)
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_mem_hull_dotProduct_one_ne_zero hx₁H hx₁
  have hn2 : 2 ≤ n := by
    by_contra hn
    have hLCD := isLCD_of_le_one (by omega) C₁
    have hdim : Module.finrank F ↥(C₁ ⊓ C₁.euclideanDual) = 1 := by
      rw [← Submodule.euclideanHull_def, hspan₁, finrank_span_singleton hx₁0]
    rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD, finrank_bot] at hdim
    exact zero_ne_one hdim
  obtain ⟨hb0, hnb⟩ := default_b_spec h2ne n
  have hunit : IsUnit (affineAllOnes (n := n) 1 b) :=
    (isUnit_affineAllOnes_iff hn2 1 b).mpr ⟨one_ne_zero, hnb⟩
  have hMLCD₁ : IsMLCD (affineAllOnes 1 b) C₁ :=
    isMLCD_affineAllOnes_of_hull_eq_span_singleton hspan₁ hx₁ hunit hb0
  have hMLCD₂ : IsMLCD (affineAllOnes 1 b) C₂ :=
    isMLCD_affineAllOnes_of_hull_eq_span_singleton hspan₂ hx₂ hunit hb0
  have hproj₁ : codeProj C₁ (affineAllOnes 1 b) = genProj G₁ (affineAllOnes 1 b) :=
    codeProj_eq_genProj hG₁ hli₁ (transpose_affineAllOnes 1 b) hMLCD₁
  have hproj₂ : codeProj C₂ (affineAllOnes 1 b) = genProj G₂ (affineAllOnes 1 b) :=
    codeProj_eq_genProj hG₂ hli₂ (transpose_affineAllOnes 1 b) hMLCD₂
  have hred := isPermutationEquivalent_iff_isGraphIso_affineAllOnes hMLCD₁ hMLCD₂
  rwa [hproj₁, hproj₂] at hred

/-- PEP-to-GI reduction algorithm on `k × n` generator matrices `G₁, G₂`: computes Euclidean hull
dimensions `hᵢ = k - rank(Gᵢ Gᵢᵀ)`, rejects unequal hull dimensions, flags `hᵢ ≥ 2` as not
GI-reducible, reduces LCD codes via `M = 1`, and in the `h₁ = h₂ = 1` branch extracts hull
generators `xᵢ = cᵢ ᵥ* Gᵢ` from the left kernels of `Gᵢ Gᵢᵀ`, compares the coordinate-sum
invariants `xᵢ ⬝ᵥ 1 ≠ 0`, and reduces GI-reducible pairs via `M = I + b J` with
`b ≠ 0` and `1 + n * b ≠ 0`. -/
def giReductionAlg {k n : ℕ}
    (G₁ G₂ : Matrix (Fin k) (Fin n) F) : GIReductionResult := by
  classical
  let h₁ := k - (G₁ * G₁ᵀ).rank
  let h₂ := k - (G₂ * G₂ᵀ).rank
  exact
    if h₁ ≠ h₂ then
      .notEquiv
    else if 2 ≤ h₁ then
      .notGIReducible
    else if h₁ = 0 then
      if IsGraphIso (genProj G₁ 1) (genProj G₂ 1) then .equiv else .notEquiv
    else
      let x₁ : Fin n → F :=
        if hc₁ : ∃ c : Fin k → F, c ≠ 0 ∧ c ᵥ* (G₁ * G₁ᵀ) = 0 then hc₁.choose ᵥ* G₁ else 0
      let x₂ : Fin n → F :=
        if hc₂ : ∃ c : Fin k → F, c ≠ 0 ∧ c ᵥ* (G₂ * G₂ᵀ) = 0 then hc₂.choose ᵥ* G₂ else 0
      let s₁ : Prop := x₁ ⬝ᵥ (1 : Fin n → F) ≠ 0
      let s₂ : Prop := x₂ ⬝ᵥ (1 : Fin n → F) ≠ 0
      if ¬ (s₁ ↔ s₂) then
        .notEquiv
      else if ¬ s₁ then
        .notGIReducible
      else
        let b : F := if 1 + (n : F) ≠ 0 then 1 else -1
        let M : Matrix (Fin n) (Fin n) F := affineAllOnes 1 b
        if IsGraphIso (genProj G₁ M) (genProj G₂ M) then .equiv else .notEquiv

private lemma giReductionAlg_spec {k n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C₂.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row) :
    (giReductionAlg G₁ G₂ = .equiv ↔
        IsGIReducible C₁ ∧ IsGIReducible C₂ ∧ IsPermutationEquivalent C₁ C₂) ∧
      (giReductionAlg G₁ G₂ = .notEquiv → ¬ IsPermutationEquivalent C₁ C₂) ∧
      (giReductionAlg G₁ G₂ = .notGIReducible ↔
        Module.finrank F ↥(C₁ ⊓ C₁.euclideanDual) = Module.finrank F ↥(C₂ ⊓ C₂.euclideanDual) ∧
          ¬ IsGIReducible C₁ ∧ ¬ IsGIReducible C₂) := by
  classical
  have hhull₁ : Module.finrank F ↥(C₁ ⊓ C₁.euclideanDual) = k - (G₁ * G₁ᵀ).rank :=
    finrank_hull_eq_sub_rank hG₁ hli₁
  have hhull₂ : Module.finrank F ↥(C₂ ⊓ C₂.euclideanDual) = k - (G₂ * G₂ᵀ).rank :=
    finrank_hull_eq_sub_rank hG₂ hli₂
  dsimp only [giReductionAlg]
  by_cases hne : k - (G₁ * G₁ᵀ).rank ≠ k - (G₂ * G₂ᵀ).rank
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    have hnot_eq : ¬ IsPermutationEquivalent C₁ C₂ := fun heq ↦
      hne (hhull₁ ▸ hhull₂ ▸ finrank_hull_eq_of_isPermutationEquivalent heq)
    refine ⟨?_, fun _ ↦ hnot_eq, ?_⟩
    · refine ⟨fun h ↦ absurd h (by decide), fun ⟨_, _, heq⟩ ↦ False.elim (hnot_eq heq)⟩
    · rw [hhull₁, hhull₂]
      simp [hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    push Not at hne
    by_cases hge2 : 2 ≤ k - (G₁ * G₁ᵀ).rank
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hge2 h]
      have hnot₁ : ¬ IsGIReducible C₁ := by
        rw [isGIReducible_iff]
        rintro (hLCD₁ | ⟨hh1, -⟩)
        · rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD₁, finrank_bot] at hhull₁; omega
        · omega
      have hnot₂ : ¬ IsGIReducible C₂ := by
        rw [isGIReducible_iff]
        rintro (hLCD₂ | ⟨hh2, -⟩)
        · rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD₂, finrank_bot] at hhull₂; omega
        · omega
      refine ⟨by simp [hnot₁], fun h ↦ absurd h (by decide), ?_⟩
      rw [hhull₁, hhull₂]
      simp [hne, hnot₁, hnot₂]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge2]
      by_cases heq0 : k - (G₁ * G₁ᵀ).rank = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq0 h]
        obtain ⟨hGI₁, hGI₂, hbardet⟩ := isPermutationEquivalent_iff_genProj_one_of_hull_zero
          hG₁ hli₁ hG₂ hli₂ heq0 (hne.symm.trans heq0)
        split_ifs with hiso
        · exact ⟨by simp [hGI₁, hGI₂, hbardet.mpr hiso], fun h ↦ absurd h (by decide),
            by simp [hGI₁]⟩
        · exact ⟨by simp [hGI₁, hGI₂, hbardet, hiso], fun _ ↦ mt hbardet.mp hiso, by simp [hGI₁]⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq0]
        have hh₁ : k - (G₁ * G₁ᵀ).rank = 1 := by omega
        have hh₂ : k - (G₂ * G₂ᵀ).rank = 1 := by omega
        have hc₁ : ∃ c : Fin k → F, c ≠ 0 ∧ c ᵥ* (G₁ * G₁ᵀ) = 0 :=
          exists_leftKer_of_hull_one hG₁ hli₁ hh₁
        have hc₂ : ∃ c : Fin k → F, c ≠ 0 ∧ c ᵥ* (G₂ * G₂ᵀ) = 0 :=
          exists_leftKer_of_hull_one hG₂ hli₂ hh₂
        rw [dite_eq_then hc₁, dite_eq_then hc₂]
        set x₁ := hc₁.choose ᵥ* G₁
        set x₂ := hc₂.choose ᵥ* G₂
        have hx₁0 : x₁ ≠ 0 := fun hx ↦ hc₁.choose_spec.1
          ((Matrix.vecMul_injective_iff.mpr hli₁) (hx.trans (Matrix.zero_vecMul G₁).symm))
        have hx₂0 : x₂ ≠ 0 := fun hx ↦ hc₂.choose_spec.1
          ((Matrix.vecMul_injective_iff.mpr hli₂) (hx.trans (Matrix.zero_vecMul G₂).symm))
        have hspan₁ : C₁.euclideanHull = Submodule.span F {x₁} :=
          euclideanHull_eq_span_vecMul_of_leftKer hG₁ hli₁ hh₁
            hc₁.choose_spec.1 hc₁.choose_spec.2
        have hspan₂ : C₂.euclideanHull = Submodule.span F {x₂} :=
          euclideanHull_eq_span_vecMul_of_leftKer hG₂ hli₂ hh₂
            hc₂.choose_spec.1 hc₂.choose_spec.2
        have hs₁_iff : x₁ ⬝ᵥ (1 : Fin n → F) ≠ 0 ↔ IsGIReducible C₁ :=
          dotProduct_one_ne_zero_iff_isGIReducible_of_hull_eq_span hx₁0 hspan₁
        have hs₂_iff : x₂ ⬝ᵥ (1 : Fin n → F) ≠ 0 ↔ IsGIReducible C₂ :=
          dotProduct_one_ne_zero_iff_isGIReducible_of_hull_eq_span hx₂0 hspan₂
        by_cases hneq_s : ¬ (x₁ ⬝ᵥ (1 : Fin n → F) ≠ 0 ↔ x₂ ⬝ᵥ (1 : Fin n → F) ≠ 0)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneq_s h]
          refine ⟨⟨fun h ↦ absurd h (by decide), ?_⟩, ?_, ⟨fun h ↦ absurd h (by decide), ?_⟩⟩
          · rintro ⟨hGI₁, hGI₂, -⟩
            exact False.elim (hneq_s ⟨fun _ ↦ hs₂_iff.mpr hGI₂, fun _ ↦ hs₁_iff.mpr hGI₁⟩)
          · intro _ heq
            exact hneq_s (hs₁_iff.trans ((isGIReducible_iff_of_isPermutationEquivalent heq).trans
              hs₂_iff.symm))
          · rintro ⟨-, hn₁, hn₂⟩
            exact False.elim (hneq_s ⟨fun hs₁ ↦ False.elim (hn₁ (hs₁_iff.mp hs₁)),
              fun hs₂ ↦ False.elim (hn₂ (hs₂_iff.mp hs₂))⟩)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneq_s]
          push Not at hneq_s
          by_cases hns₁ : ¬ x₁ ⬝ᵥ (1 : Fin n → F) ≠ 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hns₁ h]
            have hns₂ : ¬ x₂ ⬝ᵥ (1 : Fin n → F) ≠ 0 := mt hneq_s.mpr hns₁
            have hn₁ : ¬ IsGIReducible C₁ := mt hs₁_iff.mpr hns₁
            have hn₂ : ¬ IsGIReducible C₂ := mt hs₂_iff.mpr hns₂
            refine ⟨by simp [hn₁], fun h ↦ absurd h (by decide), ?_⟩
            rw [hhull₁, hhull₂]
            exact iff_of_true rfl ⟨hne, hn₁, hn₂⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hns₁]
            push Not at hns₁
            have hs₂ : x₂ ⬝ᵥ (1 : Fin n → F) ≠ 0 := hneq_s.mp hns₁
            have hGI₁ : IsGIReducible C₁ := hs₁_iff.mp hns₁
            have hGI₂ : IsGIReducible C₂ := hs₂_iff.mp hs₂
            have hred := isPermutationEquivalent_iff_genProj_default_of_hull_one
              hG₁ hli₁ hG₂ hli₂ hspan₁ hspan₂ hns₁ hs₂
            by_cases hiso : IsGraphIso
                (genProj G₁ (affineAllOnes 1 (if 1 + (n : F) ≠ 0 then 1 else -1)))
                (genProj G₂ (affineAllOnes 1 (if 1 + (n : F) ≠ 0 then 1 else -1)))
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiso h]
              exact ⟨iff_of_true rfl ⟨hGI₁, hGI₂, hred.mpr hiso⟩, fun h ↦ absurd h (by decide),
                by simp [hGI₁]⟩
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiso]
              exact ⟨⟨fun h ↦ absurd h (by decide),
                fun ⟨_, _, heq⟩ ↦ False.elim (hiso (hred.mp heq))⟩,
                fun _ ↦ mt hred.mp hiso, by simp [hGI₁]⟩

/-- Soundness and completeness of `giReductionAlg` for `.equiv`: the algorithm returns `.equiv`
if and only if both input codes are GI-reducible and they are permutation equivalent. -/
theorem giReductionAlg_eq_equiv_iff {k n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C₂.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row) :
    giReductionAlg G₁ G₂ = .equiv ↔
      IsGIReducible C₁ ∧ IsGIReducible C₂ ∧ IsPermutationEquivalent C₁ C₂ :=
  (giReductionAlg_spec hG₁ hli₁ hG₂ hli₂).1

/-- Soundness of `giReductionAlg` for `.notEquiv`: whenever the algorithm returns `.notEquiv`, the
two input codes are genuinely not permutation equivalent. -/
theorem not_isPermutationEquivalent_of_giReductionAlg_eq_notEquiv {k n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C₂.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row)
    (hout : giReductionAlg G₁ G₂ = .notEquiv) :
    ¬ IsPermutationEquivalent C₁ C₂ :=
  (giReductionAlg_spec hG₁ hli₁ hG₂ hli₂).2.1 hout

/-- Exact characterization of `.notGIReducible`: `giReductionAlg` returns `.notGIReducible` if and
only if the two input codes have equal Euclidean hull dimension and neither code is
GI-reducible. -/
theorem giReductionAlg_eq_notGIReducible_iff {k n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C₂.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row) :
    giReductionAlg G₁ G₂ = .notGIReducible ↔
      Module.finrank F ↥(C₁ ⊓ C₁.euclideanDual) = Module.finrank F ↥(C₂ ⊓ C₂.euclideanDual) ∧
        ¬ IsGIReducible C₁ ∧ ¬ IsGIReducible C₂ :=
  (giReductionAlg_spec hG₁ hli₁ hG₂ hli₂).2.2

/-- Exact characterization of `.notEquiv`: `giReductionAlg` returns `.notEquiv` if and only if
`C₁` and `C₂` are not permutation equivalent and either they have distinct Euclidean hull
dimensions or at least one of them is GI-reducible. -/
theorem giReductionAlg_eq_notEquiv_iff {k n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C₂.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row) :
    giReductionAlg G₁ G₂ = .notEquiv ↔
      ¬ IsPermutationEquivalent C₁ C₂ ∧
        (Module.finrank F ↥(C₁ ⊓ C₁.euclideanDual) ≠
          Module.finrank F ↥(C₂ ⊓ C₂.euclideanDual) ∨
          IsGIReducible C₁ ∨ IsGIReducible C₂) := by
  constructor
  · intro hout
    have hneq := not_isPermutationEquivalent_of_giReductionAlg_eq_notEquiv hG₁ hli₁ hG₂ hli₂ hout
    refine ⟨hneq, ?_⟩
    by_contra h
    push Not at h
    have hunred : giReductionAlg G₁ G₂ = .notGIReducible :=
      (giReductionAlg_eq_notGIReducible_iff hG₁ hli₁ hG₂ hli₂).mpr ⟨h.1, h.2.1, h.2.2⟩
    rw [hout] at hunred
    exact absurd hunred (by decide)
  · rintro ⟨hneq, hdom⟩
    have hne_equiv : giReductionAlg G₁ G₂ ≠ .equiv := by
      rw [ne_eq, giReductionAlg_eq_equiv_iff hG₁ hli₁ hG₂ hli₂]
      exact fun h ↦ hneq h.2.2
    have hne_unred : giReductionAlg G₁ G₂ ≠ .notGIReducible := by
      rw [ne_eq, giReductionAlg_eq_notGIReducible_iff hG₁ hli₁ hG₂ hli₂]
      rintro ⟨heq_dim, hn₁, hn₂⟩
      rcases hdom with hne_dim | h₁ | h₂
      · exact hne_dim heq_dim
      · exact hn₁ h₁
      · exact hn₂ h₂
    rcases hres : giReductionAlg G₁ G₂ with _ | _ | _
    · exact absurd hres hne_equiv
    · rfl
    · exact absurd hres hne_unred

/-- Complete decision guarantee on the GI-reducible domain: whenever at least one of `C₁, C₂` is
GI-reducible, `giReductionAlg G₁ G₂` never returns `.notGIReducible` and decides permutation
equivalence between `C₁` and `C₂` completely. -/
theorem giReductionAlg_decides_of_isGIReducible {k n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C₂.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row)
    (hGI : IsGIReducible C₁ ∨ IsGIReducible C₂) :
    (giReductionAlg G₁ G₂ = .equiv ↔ IsPermutationEquivalent C₁ C₂) ∧
      (giReductionAlg G₁ G₂ = .notEquiv ↔ ¬ IsPermutationEquivalent C₁ C₂) := by
  refine ⟨?_, ?_⟩
  · rw [giReductionAlg_eq_equiv_iff hG₁ hli₁ hG₂ hli₂]
    refine ⟨fun h ↦ h.2.2, fun heq ↦ ?_⟩
    have hiff := isGIReducible_iff_of_isPermutationEquivalent heq
    rcases hGI with h₁ | h₂
    · exact ⟨h₁, hiff.mp h₁, heq⟩
    · exact ⟨hiff.mpr h₂, h₂, heq⟩
  · rw [giReductionAlg_eq_notEquiv_iff hG₁ hli₁ hG₂ hli₂]
    exact and_iff_left (Or.inr hGI)

end GeneralFieldAlgorithm

section ZModThreeWitnesses

/-- Concrete non-vacuity witness for the `.equiv` branch of `giReductionAlg` on non-LCD `[4, 2]₃`
codes over `ZMod 3`: `G₁ = !![1, 1, 0, 0; 0, 1, 1, 0]` and `G₂ = !![1, 1, 0, 0; 1, 0, 1, 0]` both
generate `[4, 2]₃` codes with `1`-dimensional Euclidean hulls that are GI-reducible via `I + J`
and permutation equivalent via `(0 1)`, so `giReductionAlg G₁ G₂ = .equiv`. -/
theorem giReductionAlg_equiv_witness_zmod3 :
    let G₁ : Matrix (Fin 2) (Fin 4) (ZMod 3) := !![1, 1, 0, 0; 0, 1, 1, 0]
    let G₂ : Matrix (Fin 2) (Fin 4) (ZMod 3) := !![1, 1, 0, 0; 1, 0, 1, 0]
    let C₁ : LinearCode (ZMod 3) (Fin 4) := G₁.generatedBy
    let C₂ : LinearCode (ZMod 3) (Fin 4) := G₂.generatedBy
    C₁.IsGeneratorMatrix G₁ ∧
      LinearIndependent (ZMod 3) G₁.row ∧
      C₂.IsGeneratorMatrix G₂ ∧
      LinearIndependent (ZMod 3) G₂.row ∧
      ¬ C₁.IsLCD ∧
      ¬ C₂.IsLCD ∧
      Module.finrank (ZMod 3) ↥(C₁ ⊓ C₁.euclideanDual) = 1 ∧
      Module.finrank (ZMod 3) ↥(C₂ ⊓ C₂.euclideanDual) = 1 ∧
      IsGIReducible C₁ ∧
      IsGIReducible C₂ ∧
      IsPermutationEquivalent C₁ C₂ ∧
      giReductionAlg G₁ G₂ = .equiv := by
  intro G₁ G₂ C₁ C₂
  have hG₁ : C₁.IsGeneratorMatrix G₁ := Matrix.isGeneratorMatrix_generatedBy G₁
  have hG₂ : C₂.IsGeneratorMatrix G₂ := Matrix.isGeneratorMatrix_generatedBy G₂
  have hli₁ : LinearIndependent (ZMod 3) G₁.row := by
    rw [← Matrix.vecMul_injective_iff]
    decide
  have hli₂ : LinearIndependent (ZMod 3) G₂.row := by
    rw [← Matrix.vecMul_injective_iff]
    decide
  have hnot_lcd₁ : ¬ C₁.IsLCD := by
    rw [massey_isLCD_iff_isUnit hG₁ hli₁, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    decide
  have hnot_lcd₂ : ¬ C₂.IsLCD := by
    rw [massey_isLCD_iff_isUnit hG₂ hli₂, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    decide
  have hx₁ : (![1, 2, 1, 0] : Fin 4 → ZMod 3) ∈ C₁ ⊓ C₁.euclideanDual := by
    rw [Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · change (![1, 2, 1, 0] : Fin 4 → ZMod 3) ∈ G₁.generatedBy
      rw [Matrix.mem_generatedBy_iff]
      refine ⟨![1, 1], ?_⟩
      decide
    · rw [Submodule.mem_euclideanDual]
      intro y hy
      change y ∈ G₁.generatedBy at hy
      rw [Matrix.mem_generatedBy_iff] at hy
      obtain ⟨a, rfl⟩ := hy
      revert a
      decide
  have hx₁_ne : (![1, 2, 1, 0] : Fin 4 → ZMod 3) ≠ 0 := by decide
  have hx₁_dot : (![1, 2, 1, 0] : Fin 4 → ZMod 3) ⬝ᵥ (1 : Fin 4 → ZMod 3) ≠ 0 := by decide
  have hh₁_le : Module.finrank (ZMod 3) ↥(C₁ ⊓ C₁.euclideanDual) ≤ 1 := by
    have hfin₁ : Module.finrank (ZMod 3) ↥C₁ = 2 := by
      have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG₁ hli₁
      simpa using hcard.symm
    have hnot_so₁ : ¬ C₁.IsSelfOrthogonal := by
      intro hso
      have h0 := (Submodule.isSelfOrthogonal_iff.mp hso) (G₁.row 0)
        (Matrix.row_mem_generatedBy G₁ 0)
        (G₁.row 1) (Matrix.row_mem_generatedBy G₁ 1)
      have h1 : G₁.row 0 ⬝ᵥ G₁.row 1 = (1 : ZMod 3) := by
        simp only [G₁, Matrix.row, dotProduct, Fin.sum_univ_four]
        decide
      rw [h1] at h0
      exact one_ne_zero h0
    have hlt : C₁ ⊓ C₁.euclideanDual < C₁ := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      apply hnot_so₁
      rw [Submodule.isSelfOrthogonal_iff_le]
      exact heq.symm.trans_le inf_le_right
    have hlt_fin : Module.finrank (ZMod 3) ↥(C₁ ⊓ C₁.euclideanDual) < 2 := by
      simpa only [hfin₁] using Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hh₁_ge : 1 ≤ Module.finrank (ZMod 3) ↥(C₁ ⊓ C₁.euclideanDual) := by
    have hsp : Submodule.span (ZMod 3) {(![1, 2, 1, 0] : Fin 4 → ZMod 3)} ≤
        C₁ ⊓ C₁.euclideanDual :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₁)
    have hle := Submodule.finrank_mono hsp
    have h1 : Module.finrank (ZMod 3)
        ↥(Submodule.span (ZMod 3) {(![1, 2, 1, 0] : Fin 4 → ZMod 3)}) = 1 :=
      finrank_span_singleton hx₁_ne
    exact h1.symm.trans_le hle
  have hh₁ : Module.finrank (ZMod 3) ↥(C₁ ⊓ C₁.euclideanDual) = 1 := le_antisymm hh₁_le hh₁_ge
  have hGI₁ : IsGIReducible C₁ :=
    (isGIReducible_iff C₁).mpr (Or.inr ⟨hh₁, ![1, 2, 1, 0], hx₁, hx₁_dot⟩)
  have hperm_G : G₁ * (Equiv.swap (0 : Fin 4) 1).permMatrix (ZMod 3) = G₂ := by
    ext i j
    change (G₁ i ᵥ* (Equiv.swap (0 : Fin 4) 1).permMatrix (ZMod 3)) j = G₂ i j
    rw [Matrix.vecMul_permMatrix]
    fin_cases i <;> fin_cases j <;> decide
  have heq : IsPermutationEquivalent C₁ C₂ := by
    rw [isPermutationEquivalent_iff_exists_permCode]
    refine ⟨Equiv.swap (0 : Fin 4) 1, ?_⟩
    have hGP := generatedBy_mul_permMatrix hG₁ (Equiv.swap (0 : Fin 4) 1)
    rw [hperm_G, LinearCode.isGeneratorMatrix_def] at hGP
    exact hGP.symm
  have hGI₂ : IsGIReducible C₂ := (isGIReducible_iff_of_isPermutationEquivalent heq).mp hGI₁
  have hh₂ : Module.finrank (ZMod 3) ↥(C₂ ⊓ C₂.euclideanDual) = 1 :=
    (finrank_hull_eq_of_isPermutationEquivalent heq).symm.trans hh₁
  have halg : giReductionAlg G₁ G₂ = .equiv :=
    (giReductionAlg_decides_of_isGIReducible hG₁ hli₁ hG₂ hli₂ (Or.inl hGI₁)).1.mpr heq
  exact ⟨hG₁, hli₁, hG₂, hli₂, hnot_lcd₁, hnot_lcd₂, hh₁, hh₂, hGI₁, hGI₂, heq, halg⟩

/-- Concrete non-vacuity witness for the `.notEquiv` branch of `giReductionAlg` over `ZMod 3`:
comparing the non-LCD `[4, 2]₃` code generated by `G₁ = !![1, 1, 0, 0; 0, 1, 1, 0]` (hull
dimension `1`) against the LCD `[4, 2]₃` code generated by `G₃ = !![1, 1, 0, 0; 0, 0, 1, 1]`
(hull dimension `0`) yields `¬ IsPermutationEquivalent C₁ C₃` and
`giReductionAlg G₁ G₃ = .notEquiv`. -/
theorem giReductionAlg_notEquiv_witness_zmod3 :
    let G₁ : Matrix (Fin 2) (Fin 4) (ZMod 3) := !![1, 1, 0, 0; 0, 1, 1, 0]
    let G₃ : Matrix (Fin 2) (Fin 4) (ZMod 3) := !![1, 1, 0, 0; 0, 0, 1, 1]
    let C₁ : LinearCode (ZMod 3) (Fin 4) := G₁.generatedBy
    let C₃ : LinearCode (ZMod 3) (Fin 4) := G₃.generatedBy
    C₁.IsGeneratorMatrix G₁ ∧
      LinearIndependent (ZMod 3) G₁.row ∧
      C₃.IsGeneratorMatrix G₃ ∧
      LinearIndependent (ZMod 3) G₃.row ∧
      ¬ C₁.IsLCD ∧
      C₃.IsLCD ∧
      Module.finrank (ZMod 3) ↥(C₁ ⊓ C₁.euclideanDual) = 1 ∧
      Module.finrank (ZMod 3) ↥(C₃ ⊓ C₃.euclideanDual) = 0 ∧
      ¬ IsPermutationEquivalent C₁ C₃ ∧
      giReductionAlg G₁ G₃ = .notEquiv := by
  intro G₁ G₃ C₁ C₃
  obtain ⟨hG₁, hli₁, -, -, hnot_lcd₁, -, hh₁, -, -, -, -, -⟩ :=
    giReductionAlg_equiv_witness_zmod3
  have hG₃ : C₃.IsGeneratorMatrix G₃ := Matrix.isGeneratorMatrix_generatedBy G₃
  have hli₃ : LinearIndependent (ZMod 3) G₃.row := by
    rw [← Matrix.vecMul_injective_iff]
    decide
  have hLCD₃ : C₃.IsLCD := by
    rw [massey_isLCD_iff_isUnit hG₃ hli₃, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    decide
  have hh₃ : Module.finrank (ZMod 3) ↥(C₃ ⊓ C₃.euclideanDual) = 0 := by
    rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD₃, finrank_bot]
  have hneq : ¬ IsPermutationEquivalent C₁ C₃ := by
    intro heq
    have hdim := finrank_hull_eq_of_isPermutationEquivalent heq
    rw [hh₁, hh₃] at hdim
    exact one_ne_zero hdim
  have hGI₃ : IsGIReducible C₃ := (isGIReducible_iff C₃).mpr (Or.inl hLCD₃)
  have halg : giReductionAlg G₁ G₃ = .notEquiv :=
    (giReductionAlg_decides_of_isGIReducible hG₁ hli₁ hG₃ hli₃ (Or.inr hGI₃)).2.mpr hneq
  exact ⟨hG₁, hli₁, hG₃, hli₃, hnot_lcd₁, hLCD₃, hh₁, hh₃, hneq, halg⟩

/-- Concrete non-vacuity witness for the `.notGIReducible` branch of `giReductionAlg` over
`ZMod 3`: the `[3, 1]₃` repetition code generated by `G = !![1, 1, 1]` has `1`-dimensional
Euclidean hull orthogonal to the all-ones vector, is not GI-reducible, and satisfies
`giReductionAlg G G = .notGIReducible`. -/
theorem giReductionAlg_notGIReducible_witness_zmod3 :
    let G : Matrix (Fin 1) (Fin 3) (ZMod 3) := !![1, 1, 1]
    let C : LinearCode (ZMod 3) (Fin 3) := G.generatedBy
    C.IsGeneratorMatrix G ∧
      LinearIndependent (ZMod 3) G.row ∧
      Module.finrank (ZMod 3) C = 1 ∧
      Module.finrank (ZMod 3) ↥(C ⊓ C.euclideanDual) = 1 ∧
      IsPermutationEquivalent C C ∧
      ¬ IsGIReducible C ∧
      giReductionAlg G G = .notGIReducible := by
  intro G C
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hli : LinearIndependent (ZMod 3) G.row := by
    rw [← Matrix.vecMul_injective_iff]
    decide
  have hfin : Module.finrank (ZMod 3) C = 1 := by
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
    simpa using hcard.symm
  have hGGt : G * Gᵀ = 0 := by
    decide
  have hrank0 : (0 : Matrix (Fin 1) (Fin 1) (ZMod 3)).rank = 0 := by
    change Module.finrank (ZMod 3)
      ↥(LinearMap.range (0 : Matrix (Fin 1) (Fin 1) (ZMod 3)).mulVecLin) = 0
    have hbot : LinearMap.range (0 : Matrix (Fin 1) (Fin 1) (ZMod 3)).mulVecLin = ⊥ := by
      ext y; simp
    rw [hbot, finrank_bot]
  have hhull : Module.finrank (ZMod 3) ↥(C ⊓ C.euclideanDual) = 1 := by
    rw [finrank_hull_eq_sub_rank hG hli, hGGt, hrank0]
  have hnot_gi : ¬ IsGIReducible C := by
    rw [isGIReducible_iff]
    rintro (hLCD | ⟨-, x, hxH, hx1⟩)
    · rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD, finrank_bot] at hhull
      exact zero_ne_one hhull
    · have hxC : x ∈ G.generatedBy := hxH.1
      rw [Matrix.mem_generatedBy_iff] at hxC
      obtain ⟨a, rfl⟩ := hxC
      have hdot0 : ∀ v : Fin 1 → ZMod 3, (v ᵥ* G) ⬝ᵥ (1 : Fin 3 → ZMod 3) = 0 := by decide
      exact hx1 (hdot0 a)
  have halg : giReductionAlg G G = .notGIReducible :=
    (giReductionAlg_eq_notGIReducible_iff hG hli hG hli).mpr ⟨rfl, hnot_gi, hnot_gi⟩
  exact ⟨hG, hli, hfin, hhull, IsPermutationEquivalent.refl C, hnot_gi, halg⟩

end ZModThreeWitnesses

end ReductionAlgorithm

end Papers.arxiv_2605_23120
