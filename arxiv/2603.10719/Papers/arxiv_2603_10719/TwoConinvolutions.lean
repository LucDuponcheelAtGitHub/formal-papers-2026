module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandipan Dutta, Krishnendu Gongopadhyay,
   Rahul Mondal, "On the Product of Coninvolutory Affine Transformations", arXiv:2603.10719,
   https://arxiv.org/abs/2603.10719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Coninvolutory
public import PaperLib.LinearAlgebra.Matrix.ConinvolutoryTwo
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2603_10719.Basic
public import Papers.arxiv_2603_10719.LieAlgebra

import Mathlib.Tactic.TFAE

/-!
# Classification of Products of Two Coninvolutions in $\mathrm{Aff}(n, \mathbb{C})$

This module formalizes the characterization of $c$-reversible and strongly $c$-reversible affine
transformations in $\mathrm{Aff}(n, \mathbb{C})$, the block-diagonal Fitting decomposition into a
block without eigenvalue $1$ and a unipotent block, and the main theorem classifying products of
two coninvolutions in $\mathrm{Aff}(n, \mathbb{C})$ from Sandipan Dutta, Krishnendu Gongopadhyay,
and Rahul Mondal, *On the Product of Coninvolutory Affine Transformations* (`arXiv:2603.10719`).
All results are proved under standard Lean axioms.

## Main declarations

* `isCReversible_affOfPair_iff`: coordinate characterization of $c$-reversibility for
  $(A, v) \in \mathrm{Aff}(n, \mathbb{C})$ (Lemma 3.1).
* `isStronglyCReversible_affOfPair_iff`: coordinate characterization of strong $c$-reversibility
  for $(A, v) \in \mathrm{Aff}(n, \mathbb{C})$ (Lemma 3.2).
* `exists_conj_transPart_zero_of_isUnit_sub_one`, `exists_conj_decomp_no_eig_one_unipotent`:
  conjugation to zero translation when $1$ is not an eigenvalue of $L(g)$, and Fitting
  block-diagonal decomposition of any $g \in \mathrm{Aff}(n, \mathbb{C})$ into a block without
  eigenvalue $1$ (with zero translation) and a unipotent block (Lemma 3.3).
* `theorem_one_tfae`, `isCReversible_iff_isStronglyCReversible`,
  `isCReversible_iff_isProdConinvolutions_two`, `isCReversible_iff_linearPart_isConjReversible`,
  `isProdConinvolutions_two_iff_linearPart_isConjReversible`: equivalence of $c$-reversibility,
  strong $c$-reversibility, expressibility as a product of two coninvolutions, and
  $c$-reversibility of the linear part $L(g)$ in $\mathrm{GL}(n, \mathbb{C})$ (Theorem 1.2).
* `theorem_one_nonvacuity_witness`: explicit non-degenerate witness in $\mathrm{Aff}(4, \mathbb{C})$
  combining a hyperbolic $2 \times 2$ block and a nontrivial $2 \times 2$ unipotent Jordan block
  with nonzero non-real complex translation.

## Source correspondence

* `DGM-3.tex` (`arXiv:2603.10719v1`):
  - Section 1, Theorem 1.2 (lines 309–321) and Section 3.1 proof (lines 686–771):
    `theorem_one_tfae` and the four named equivalence theorems.
  - Section 3, Lemma 3.1 (lines 480–507): `isCReversible_affOfPair_iff`.
  - Section 3, Lemma 3.2 (lines 509–533): `isStronglyCReversible_affOfPair_iff`.
  - Section 3, Lemma 3.3 (lines 534–547):
    `exists_conj_transPart_zero_of_isUnit_sub_one`, `exists_conj_decomp_no_eig_one_unipotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_10719

open scoped Matrix

/-! ### Private matrix conjugation and block helpers -/

section PrivateHelpers

private lemma map_star_mul {m k n : Type*} [Fintype k]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_star_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℂ).map star = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma map_star_sub {m n : Type*} (A B : Matrix m n ℂ) :
    (A - B).map star = A.map star - B.map star := by
  ext i j
  simp

private lemma map_star_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (k : ℕ) :
    (A ^ k).map star = (A.map star) ^ k := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ, pow_succ, map_star_mul, ih]

private lemma isUnit_map_star {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) :
    IsUnit (A.map star) := by
  rcases hA with ⟨u, rfl⟩
  refine isUnit_iff_exists.mpr ⟨u⁻¹.1.map star, ?_, ?_⟩
  · rw [← map_star_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_star_one]
  · rw [← map_star_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_star_one]

private lemma isNilpotent_map_star {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsNilpotent A) :
    IsNilpotent (A.map star) := by
  rcases hA with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← map_star_pow, hk]
  ext i j
  simp

private lemma conjGL_inv_val {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (conjGL A)⁻¹.1 = A⁻¹.1.map star := by
  rw [← map_inv, conjGL_val]

private lemma gl_inv_val_eq_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.GeneralLinearGroup n ℂ) :
    A⁻¹.1 = A.1⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])).symm

private lemma map_star_inv_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.GeneralLinearGroup n ℂ) :
    A⁻¹.1.map star - 1 = -(A⁻¹.1.map star) * (A.1.map star - 1) := by
  rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one, ← map_star_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, map_star_one]
  abel

private lemma affOfPair_conj_eq_inv_conjAff_iff {n : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin n) ℂ) (v w : Fin n → ℂ) :
    affOfPair B w * affOfPair A v * (affOfPair B w)⁻¹ = (conjAff (affOfPair A v))⁻¹ ↔
      B.1 * A.1 * B⁻¹.1 = (conjGL A)⁻¹.1 ∧
      ((conjGL A)⁻¹.1 - 1) *ᵥ w = B.1 *ᵥ v + (conjGL A)⁻¹.1 *ᵥ star v := by
  rw [mul_inv_eq_iff_eq_mul, conjAff_affOfPair, affOfPair_inv, affOfPair_mul, affOfPair_mul,
    affOfPair_inj]
  constructor
  · rintro ⟨hlin, htr⟩
    refine ⟨?_, ?_⟩
    · have hconj : B * A * B⁻¹ = (conjGL A)⁻¹ := mul_inv_eq_iff_eq_mul.mpr hlin
      simpa only [Units.val_mul] using congrArg Units.val hconj
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      ext i
      have hi := congrFun htr i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢
      linear_combination -hi
  · rintro ⟨hlin, htr⟩
    refine ⟨?_, ?_⟩
    · have hconj : B * A * B⁻¹ = (conjGL A)⁻¹ :=
        Units.ext (by simpa only [Units.val_mul] using hlin)
      exact mul_inv_eq_iff_eq_mul.mp hconj
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec] at htr
      ext i
      have hi := congrFun htr i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢
      linear_combination -hi

private lemma eq_fromBlocksAff_of_linearPart {m₁ m₂ : ℕ} (g : AffComplex (m₁ + m₂))
    (A₁ : Matrix.GeneralLinearGroup (Fin m₁) ℂ) (A₂ : Matrix.GeneralLinearGroup (Fin m₂) ℂ)
    (hlin : (linearPart g).1 =
      (Matrix.fromBlocks A₁.1 0 0 A₂.1).reindex finSumFinEquiv finSumFinEquiv) :
    g = fromBlocksAff
      (affOfPair A₁ (fun i ↦ transPart g (Fin.castAdd m₂ i)))
      (affOfPair A₂ (fun i ↦ transPart g (Fin.natAdd m₁ i))) := by
  set g₁ := affOfPair A₁ (fun i ↦ transPart g (Fin.castAdd m₂ i))
  set g₂ := affOfPair A₂ (fun i ↦ transPart g (Fin.natAdd m₁ i))
  rw [← affOfPair_linearPart_transPart g, ← affOfPair_linearPart_transPart (fromBlocksAff g₁ g₂),
    affOfPair_inj]
  refine ⟨Units.ext ?_, ?_⟩
  · rw [hlin, linearPart_fromBlocksAff]
    simp [g₁, g₂]
  · ext k
    rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
    · change transPart g (Fin.castAdd m₂ i) = transPart (fromBlocksAff g₁ g₂) (Fin.castAdd m₂ i)
      rw [transPart_fromBlocksAff_castAdd]
      simp [g₁]
    · change transPart g (Fin.natAdd m₁ j) = transPart (fromBlocksAff g₁ g₂) (Fin.natAdd m₁ j)
      rw [transPart_fromBlocksAff_natAdd]
      simp [g₂]

end PrivateHelpers

/-! ### Coordinate characterizations of $c$-reversibility and strong $c$-reversibility -/

/-- An affine transformation $(A, v) \in \mathrm{Aff}(n, \mathbb{C})$ is $c$-reversible if and
only if there exist $B \in \mathrm{GL}(n, \mathbb{C})$ and $w \in \mathbb{C}^n$ such that
$B A B^{-1} = \overline{A}^{-1}$ and $(\overline{A}^{-1} - I_n) w = B v + \overline{A}^{-1}
\overline{v}$. -/
theorem isCReversible_affOfPair_iff {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    IsCReversible (affOfPair A v) ↔
      ∃ (B : Matrix.GeneralLinearGroup (Fin n) ℂ) (w : Fin n → ℂ),
        B.1 * A.1 * B⁻¹.1 = (conjGL A)⁻¹.1 ∧
        ((conjGL A)⁻¹.1 - 1) *ᵥ w = B.1 *ᵥ v + (conjGL A)⁻¹.1 *ᵥ star v := by
  rw [isCReversible_def]
  constructor
  · rintro ⟨h, hrev⟩
    refine ⟨linearPart h, transPart h, ?_⟩
    rw [← affOfPair_conj_eq_inv_conjAff_iff, affOfPair_linearPart_transPart]
    exact hrev
  · rintro ⟨B, w, hlin, htr⟩
    exact ⟨affOfPair B w, (affOfPair_conj_eq_inv_conjAff_iff A B v w).mpr ⟨hlin, htr⟩⟩

/-- An affine transformation $(A, v) \in \mathrm{Aff}(n, \mathbb{C})$ is strongly $c$-reversible
if and only if there exist $B \in \mathrm{GL}(n, \mathbb{C})$ and $w \in \mathbb{C}^n$ such that
$B A B^{-1} = \overline{A}^{-1}$, $B \overline{B} = I_n$,
$(\overline{A}^{-1} - I_n) w = B v + \overline{A}^{-1} \overline{v}$, and
$B \overline{w} + w = 0$. -/
theorem isStronglyCReversible_affOfPair_iff {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    IsStronglyCReversible (affOfPair A v) ↔
      ∃ (B : Matrix.GeneralLinearGroup (Fin n) ℂ) (w : Fin n → ℂ),
        B.1 * A.1 * B⁻¹.1 = (conjGL A)⁻¹.1 ∧
        B.1 * B.1.map star = 1 ∧
        ((conjGL A)⁻¹.1 - 1) *ᵥ w = B.1 *ᵥ v + (conjGL A)⁻¹.1 *ᵥ star v ∧
        B.1 *ᵥ star w + w = 0 := by
  rw [isStronglyCReversible_def]
  constructor
  · rintro ⟨h, hrev, hcon⟩
    have hrev' : affOfPair (linearPart h) (transPart h) * affOfPair A v *
        (affOfPair (linearPart h) (transPart h))⁻¹ = (conjAff (affOfPair A v))⁻¹ := by
      rwa [affOfPair_linearPart_transPart]
    have hcon' : IsConinvolution (affOfPair (linearPart h) (transPart h)) := by
      rwa [affOfPair_linearPart_transPart]
    rcases (affOfPair_conj_eq_inv_conjAff_iff A (linearPart h) v (transPart h)).mp hrev' with
      ⟨hlin, htr⟩
    rcases (isConinvolution_affOfPair_iff (linearPart h) (transPart h)).mp hcon' with ⟨hB, hw⟩
    exact ⟨linearPart h, transPart h, hlin, hB, htr, hw⟩
  · rintro ⟨B, w, hlin, hB, htr, hw⟩
    refine ⟨affOfPair B w,
      (affOfPair_conj_eq_inv_conjAff_iff A B v w).mpr ⟨hlin, htr⟩,
      (isConinvolution_affOfPair_iff B w).mpr ⟨hB, hw⟩⟩

/-! ### Fitting block-diagonal decomposition in $\mathrm{Aff}(n, \mathbb{C})$ -/

/-- If $1$ is not an eigenvalue of $L(g)$ (that is, $L(g) - I_n$ is invertible), then
$g \in \mathrm{Aff}(n, \mathbb{C})$ is conjugate in $\mathrm{Aff}(n, \mathbb{C})$ to the purely
linear transformation $(L(g), 0)$. -/
theorem exists_conj_transPart_zero_of_isUnit_sub_one {n : ℕ} (g : AffComplex n)
    (hunit : IsUnit ((linearPart g).1 - 1)) :
    ∃ k : AffComplex n, k * g * k⁻¹ = affOfPair (linearPart g) 0 := by
  let u : Fin n → ℂ := ((linearPart g).1 - 1)⁻¹ *ᵥ transPart g
  have hdet : IsUnit ((linearPart g).1 - 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : ((linearPart g).1 - 1) *ᵥ u = transPart g := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨affOfPair 1 u, ?_⟩
  conv_lhs => rw [← affOfPair_linearPart_transPart g]
  rw [affOfPair_inv, inv_one, Units.val_one, Matrix.one_mulVec, affOfPair_mul, affOfPair_mul,
    one_mul, mul_one, Units.val_one, Matrix.one_mulVec, affOfPair_inj]
  refine ⟨rfl, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmul
  rw [Matrix.mulVec_neg]
  ext i
  have hi := congrFun hmul i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
  linear_combination -hi

/-- Every affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is conjugate in
$\mathrm{Aff}(n, \mathbb{C})$ to a reindexed block-diagonal transformation
$(T, 0) \oplus (U, v_U)$ with $m_1 + m_2 = n$, $T \in \mathrm{GL}(m_1, \mathbb{C})$ having no
eigenvalue $1$ ($T - I_{m_1}$ invertible), and $U \in \mathrm{GL}(m_2, \mathbb{C})$ unipotent
($U - I_{m_2}$ nilpotent). -/
theorem exists_conj_decomp_no_eig_one_unipotent {n : ℕ} (g : AffComplex n) :
    ∃ (m₁ m₂ : ℕ) (e : Fin (m₁ + m₂) ≃ Fin n)
      (T : Matrix.GeneralLinearGroup (Fin m₁) ℂ)
      (U : Matrix.GeneralLinearGroup (Fin m₂) ℂ)
      (vU : Fin m₂ → ℂ) (k : AffComplex n),
      m₁ + m₂ = n ∧ IsUnit (T.1 - 1) ∧ IsNilpotent (U.1 - 1) ∧
      k * g * k⁻¹ = reindexAff e (fromBlocksAff (affOfPair T 0) (affOfPair U vU)) := by
  obtain ⟨m₁, m₂, eSum, T, U, P, hT, hU, hP⟩ :=
    PaperLib.Matrix.exists_isConj_fromBlocks_no_eig_one_unipotent (linearPart g)
  let e : Fin (m₁ + m₂) ≃ Fin n := finSumFinEquiv.symm.trans eSum
  have hcard : m₁ + m₂ = n := by
    simpa using Fintype.card_congr e
  let k₁ : AffComplex n := affOfPair P 0
  let g₁ : AffComplex n := k₁ * g * k₁⁻¹
  let g₂ : AffComplex (m₁ + m₂) := (reindexAff e).symm g₁
  have hg₁ : g₁ = reindexAff e g₂ := (MulEquiv.apply_symm_apply (reindexAff e) g₁).symm
  have hlin₁ : (linearPart g₁).1 = (Matrix.fromBlocks T.1 0 0 U.1).reindex eSum eSum := by
    simp only [g₁, k₁, linearPart_mul, linearPart_inv, linearPart_affOfPair, Units.val_mul]
    exact hP
  have hlin₂ : (linearPart g₂).1 =
      (Matrix.fromBlocks T.1 0 0 U.1).reindex finSumFinEquiv finSumFinEquiv := by
    have hre : (linearPart g₂).1 = (linearPart g₁).1.reindex e.symm e.symm := by
      rw [hg₁, linearPart_reindexAff]
      simp
    rw [hre, hlin₁]
    ext a b
    simp [e, Matrix.reindex_apply, Matrix.submatrix_apply]
  let vT : Fin m₁ → ℂ := fun i ↦ transPart g₂ (Fin.castAdd m₂ i)
  let vU : Fin m₂ → ℂ := fun i ↦ transPart g₂ (Fin.natAdd m₁ i)
  have hg₂ : g₂ = fromBlocksAff (affOfPair T vT) (affOfPair U vU) :=
    eq_fromBlocksAff_of_linearPart g₂ T U hlin₂
  obtain ⟨kT, hkT⟩ :=
    exists_conj_transPart_zero_of_isUnit_sub_one (affOfPair T vT) (by simpa using hT)
  rw [linearPart_affOfPair] at hkT
  let k₂ : AffComplex n := reindexAff e (fromBlocksAff kT 1)
  refine ⟨m₁, m₂, e, T, U, vU, k₂ * k₁, hcard, hT, hU, ?_⟩
  have hconj_step : (k₂ * k₁) * g * (k₂ * k₁)⁻¹ = k₂ * g₁ * k₂⁻¹ := by
    simp only [g₁, mul_inv_rev, mul_assoc]
  rw [hconj_step, hg₁, hg₂]
  dsimp only [k₂]
  rw [← map_inv, ← map_mul, ← map_mul, fromBlocksAff_inv, inv_one,
    ← fromBlocksAff_mul, ← fromBlocksAff_mul, hkT, one_mul, mul_one]

/-! ### Main classification theorem for products of two coninvolutions -/

section MainTheorem

private lemma isConjReversible_topLeft_of_fromBlocks {m₁ m₂ : ℕ}
    (T : Matrix.GeneralLinearGroup (Fin m₁) ℂ) (U : Matrix.GeneralLinearGroup (Fin m₂) ℂ)
    (hT : IsUnit (T.1 - 1)) (hU : IsNilpotent (U.1 - 1))
    (hTU : (Matrix.fromBlocks T.1 0 0 U.1).IsConjReversible) :
    T.1.IsConjReversible := by
  have hTstar : IsUnit (T.1.map star - 1) := by
    rw [← map_star_one, ← map_star_sub]
    exact isUnit_map_star hT
  have hTinv_unit : IsUnit (T⁻¹.1.map star - 1) := by
    rw [map_star_inv_sub_one T]
    exact (isUnit_map_star T⁻¹.isUnit).neg.mul hTstar
  have hUstar : IsNilpotent (U.1.map star - 1) := by
    rw [← map_star_one, ← map_star_sub]
    exact isNilpotent_map_star hU
  have hUcomm : Commute (-(U⁻¹.1.map star)) (U.1.map star - 1) := by
    rw [Commute, SemiconjBy, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, ← map_star_mul, ← map_star_mul, ← Units.val_mul,
      ← Units.val_mul, inv_mul_cancel, mul_inv_cancel]
  have hUinv_nil : IsNilpotent (U⁻¹.1.map star - 1) := by
    rcases hUstar with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [map_star_inv_sub_one U, hUcomm.mul_pow, hk, mul_zero]
  rcases (Matrix.isConjReversible_iff).mp hTU with ⟨_, B, hB⟩
  have hinv_blocks : (Matrix.fromBlocks T.1 0 0 U.1)⁻¹ = Matrix.fromBlocks T⁻¹.1 0 0 U⁻¹.1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hinv_star : (Matrix.fromBlocks T.1 0 0 U.1)⁻¹.map star =
      Matrix.fromBlocks (T⁻¹.1.map star) 0 0 (U⁻¹.1.map star) := by
    rw [hinv_blocks]
    ext (i | i) (j | j) <;> simp
  have hmul : B.1 * Matrix.fromBlocks T.1 0 0 U.1 =
      Matrix.fromBlocks (T⁻¹.1.map star) 0 0 (U⁻¹.1.map star) * B.1 := by
    rw [← hinv_star, ← hB, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.mul_one]
  let B₁ := B.1.toBlocks₁₁
  let B₂ := B.1.toBlocks₁₂
  let B₃ := B.1.toBlocks₂₁
  let B₄ := B.1.toBlocks₂₂
  have hblocks : Matrix.fromBlocks B₁ B₂ B₃ B₄ * Matrix.fromBlocks T.1 0 0 U.1 =
      Matrix.fromBlocks (T⁻¹.1.map star) 0 0 (U⁻¹.1.map star) *
        Matrix.fromBlocks B₁ B₂ B₃ B₄ := by
    simpa only [B₁, B₂, B₃, B₄, Matrix.fromBlocks_toBlocks] using hmul
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hblocks
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hblocks
  rcases (Matrix.fromBlocks_inj.mp hblocks) with ⟨h11, h12, h21, _⟩
  have hB₂ : B₂ = 0 :=
    PaperLib.Matrix.eq_zero_of_mul_eq_mul_of_isUnit_sub_one_of_isNilpotent_sub_one hTinv_unit hU h12
  have hB₃ : B₃ = 0 :=
    PaperLib.Matrix.eq_zero_of_mul_eq_mul_of_isNilpotent_sub_one_of_isUnit_sub_one hUinv_nil hT h21
  have hB_diag : B.1 = Matrix.fromBlocks B₁ 0 0 B₄ := by
    calc B.1 = Matrix.fromBlocks B₁ B₂ B₃ B₄ := (Matrix.fromBlocks_toBlocks B.1).symm
      _ = Matrix.fromBlocks B₁ 0 0 B₄ := by rw [hB₂, hB₃]
  have hBdet : IsUnit (B₁.det * B₄.det) := by
    rw [← Matrix.det_fromBlocks_zero₂₁ B₁ 0 B₄, ← hB_diag]
    exact (Matrix.isUnit_iff_isUnit_det B.1).mp B.isUnit
  have hB₁_unit : IsUnit B₁ :=
    (Matrix.isUnit_iff_isUnit_det B₁).mpr (isUnit_of_mul_isUnit_left hBdet)
  let B₁GL : Matrix.GeneralLinearGroup (Fin m₁) ℂ := hB₁_unit.unit
  have h11' : B₁GL.1 * T.1 = T⁻¹.1.map star * B₁GL.1 := h11
  refine (Matrix.isConjReversible_iff).mpr ⟨T.isUnit, B₁GL, ?_⟩
  rw [← gl_inv_val_eq_inv T]
  calc B₁GL.1 * T.1 * B₁GL⁻¹.1
      = (T⁻¹.1.map star * B₁GL.1) * B₁GL⁻¹.1 := by rw [h11']
    _ = T⁻¹.1.map star * (B₁GL.1 * B₁GL⁻¹.1) := by rw [Matrix.mul_assoc]
    _ = T⁻¹.1.map star := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

private lemma isStronglyCReversible_affOfPair_zero_of_isStronglyConjReversible {m : ℕ}
    {T : Matrix.GeneralLinearGroup (Fin m) ℂ} (hT : T.1.IsStronglyConjReversible) :
    IsStronglyCReversible (affOfPair T 0) := by
  rcases (Matrix.isStronglyConjReversible_iff).mp hT with ⟨_, B, hBrev, hBcon⟩
  rw [isStronglyCReversible_affOfPair_iff]
  refine ⟨B, 0, ?_, (Matrix.isConinvolutory_iff).mp hBcon, by simp, by simp⟩
  rw [conjGL_inv_val, gl_inv_val_eq_inv T]
  exact hBrev

/-- For any affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$, the following are
equivalent: $g$ is $c$-reversible, $g$ is strongly $c$-reversible, $g$ is a product of two
coninvolutions, and the linear part $L(g)$ is $c$-reversible in $\mathrm{GL}(n, \mathbb{C})$. -/
theorem theorem_one_tfae {n : ℕ} (g : AffComplex n) :
    List.TFAE
      [IsCReversible g,
       IsStronglyCReversible g,
       IsProdConinvolutions 2 g,
       (linearPart g).1.IsConjReversible] := by
  tfae_have 1 → 4 := by
    intro hg
    have hg' : IsCReversible (affOfPair (linearPart g) (transPart g)) := by
      rwa [affOfPair_linearPart_transPart]
    rcases (isCReversible_affOfPair_iff (linearPart g) (transPart g)).mp hg' with
      ⟨B, _, hlin, _⟩
    rw [conjGL_inv_val, gl_inv_val_eq_inv (linearPart g)] at hlin
    exact (Matrix.isConjReversible_iff).mpr ⟨(linearPart g).isUnit, B, hlin⟩
  tfae_have 2 → 1 := IsStronglyCReversible.isCReversible
  tfae_have 2 ↔ 3 := isStronglyCReversible_iff_isProdConinvolutions_two g
  tfae_have 4 → 2 := by
    intro hlin
    obtain ⟨m₁, m₂, e, T, U, vU, k, _, hT_unit, hU_nil, hconj⟩ :=
      exists_conj_decomp_no_eig_one_unipotent g
    rw [← isStronglyCReversible_conj_iff k g, hconj, isStronglyCReversible_reindexAff_iff]
    have hconj_lin : (linearPart (k * g * k⁻¹)).1.IsConjReversible := by
      simp only [linearPart_mul, linearPart_inv, Units.val_mul]
      exact (Matrix.isConjReversible_conj_iff (linearPart k) (linearPart g).1).mpr hlin
    have hblocks_rev : (Matrix.fromBlocks T.1 0 0 U.1).IsConjReversible := by
      rw [hconj, linearPart_reindexAff, linearPart_fromBlocksAff,
        linearPart_affOfPair, linearPart_affOfPair, Matrix.isConjReversible_reindex_iff,
        Matrix.isConjReversible_reindex_iff] at hconj_lin
      exact hconj_lin
    have hT_rev : T.1.IsConjReversible :=
      isConjReversible_topLeft_of_fromBlocks T U hT_unit hU_nil hblocks_rev
    have hT_scr : IsStronglyCReversible (affOfPair T 0) :=
      isStronglyCReversible_affOfPair_zero_of_isStronglyConjReversible
        ((PaperLib.Matrix.isConjReversible_iff_isStronglyConjReversible T.1).mp hT_rev)
    have hU_scr : IsStronglyCReversible (affOfPair U vU) :=
      isStronglyCReversible_of_isNilpotent_sub_one (affOfPair U vU) (by simpa using hU_nil)
    exact fromBlocksAff_isStronglyCReversible hT_scr hU_scr
  tfae_finish

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is $c$-reversible if and only if
it is strongly $c$-reversible. -/
theorem isCReversible_iff_isStronglyCReversible {n : ℕ} (g : AffComplex n) :
    IsCReversible g ↔ IsStronglyCReversible g :=
  (theorem_one_tfae g).out 1 2

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is $c$-reversible if and only if
it is a product of two coninvolutions. -/
theorem isCReversible_iff_isProdConinvolutions_two {n : ℕ} (g : AffComplex n) :
    IsCReversible g ↔ IsProdConinvolutions 2 g :=
  (theorem_one_tfae g).out 1 3

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is $c$-reversible if and only if
its linear part $L(g)$ is $c$-reversible in $\mathrm{GL}(n, \mathbb{C})$. -/
theorem isCReversible_iff_linearPart_isConjReversible {n : ℕ} (g : AffComplex n) :
    IsCReversible g ↔ (linearPart g).1.IsConjReversible :=
  (theorem_one_tfae g).out 1 4

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is a product of two
coninvolutions if and only if its linear part $L(g)$ is $c$-reversible in
$\mathrm{GL}(n, \mathbb{C})$. -/
theorem isProdConinvolutions_two_iff_linearPart_isConjReversible {n : ℕ} (g : AffComplex n) :
    IsProdConinvolutions 2 g ↔ (linearPart g).1.IsConjReversible :=
  (theorem_one_tfae g).out 3 4

end MainTheorem

/-! ### Non-vacuity witness on the intended domain -/

section Witness

private noncomputable def hyperbolicTwoGL : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := Matrix.diagonal ![(2 : ℂ), (2 : ℂ)⁻¹]
  inv := Matrix.diagonal ![(2 : ℂ)⁻¹, (2 : ℂ)]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- Non-vacuity witness in $\mathrm{Aff}(4, \mathbb{C})$: the block-diagonal transformation
$(\mathrm{diag}(2, 2^{-1}), 0) \oplus (J(1, 2), (1, i))$ has both a non-unipotent hyperbolic
block and a nontrivial unipotent Jordan block with nonzero non-real complex translation, and
satisfies all four equivalent conditions of the two-coninvolution classification theorem. -/
theorem theorem_one_nonvacuity_witness :
    ∃ g : AffComplex 4,
      ¬ IsNilpotent ((linearPart g).1 - 1) ∧
      ¬ IsUnit ((linearPart g).1 - 1) ∧
      transPart g ≠ 0 ∧
      transPart g ≠ star (transPart g) ∧
      IsCReversible g ∧
      IsStronglyCReversible g ∧
      IsProdConinvolutions 2 g ∧
      (linearPart g).1.IsConjReversible := by
  let g : AffComplex (2 + 2) :=
    fromBlocksAff (affOfPair hyperbolicTwoGL 0)
      (affOfPair (jordanBlockOneGL 2) ![(1 : ℂ), Complex.I])
  have hlin_g : (linearPart g).1 =
      (Matrix.fromBlocks hyperbolicTwoGL.1 0 0 (jordanBlockOneGL 2).1).reindex
        finSumFinEquiv finSumFinEquiv := by
    simp [g, linearPart_fromBlocksAff]
  have hhyp_scr : hyperbolicTwoGL.1.IsStronglyConjReversible :=
    (Matrix.isStronglyConjReversible_iff_isProdConinvolutory_two _).mpr
      PaperLib.Matrix.isProdConinvolutory_two_diag_two_half
  have hJ_scr : (jordanBlockOneGL 2).1.IsStronglyConjReversible := by
    rw [jordanBlockOneGL_val]
    exact PaperLib.Matrix.isStronglyConjReversible_jordanBlock_of_norm_eq_one norm_one 2
  have hlin_rev : (linearPart g).1.IsConjReversible := by
    rw [hlin_g]
    exact ((Matrix.isStronglyConjReversible_reindex_iff finSumFinEquiv _).mpr
      (Matrix.isStronglyConjReversible_fromBlocks hhyp_scr hJ_scr)).isConjReversible
  have hnot_nil : ¬ IsNilpotent ((linearPart g).1 - 1) := by
    let e₀ : Fin 4 → ℂ := Pi.single 0 1
    have h21 : (2 : ℂ) - 1 = 1 := by norm_num
    have heig : ((linearPart g).1 - 1) *ᵥ e₀ = e₀ := by
      ext i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hlin_g]
      fin_cases i <;>
        simp [e₀, h21, hyperbolicTwoGL, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv, Fin.addCases, Matrix.diagonal]
    have hpow : ∀ k : ℕ, (((linearPart g).1 - 1) ^ k) *ᵥ e₀ = e₀ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, heig, ih]
    rintro ⟨k, hk⟩
    have h0 := congrFun (hpow k) 0
    rw [hk, Matrix.zero_mulVec] at h0
    simp [e₀] at h0
  have hnot_unit : ¬ IsUnit ((linearPart g).1 - 1) := by
    let e₂ : Fin 4 → ℂ := Pi.single 2 1
    have hker : ((linearPart g).1 - 1) *ᵥ e₂ = 0 := by
      ext i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hlin_g]
      fin_cases i <;>
        simp [e₂, hyperbolicTwoGL, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv, Fin.addCases, Matrix.diagonal, Matrix.jordanBlock_apply]
    intro hunit
    rcases hunit.exists_left_inv with ⟨M, hM⟩
    have h0 : e₂ = 0 := by
      calc e₂ = 1 *ᵥ e₂ := (Matrix.one_mulVec e₂).symm
        _ = (M * ((linearPart g).1 - 1)) *ᵥ e₂ := by rw [hM]
        _ = M *ᵥ (((linearPart g).1 - 1) *ᵥ e₂) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    have h2 := congrFun h0 2
    simp [e₂] at h2
  have htr_ne : transPart g ≠ 0 := by
    intro h0
    have h2 : transPart g (Fin.natAdd 2 0) = 0 := congrFun h0 (Fin.natAdd 2 0)
    rw [transPart_fromBlocksAff_natAdd] at h2
    simp at h2
  have htr_nonreal : transPart g ≠ star (transPart g) := by
    intro hreal
    have h3 := congrFun hreal (Fin.natAdd 2 1)
    rw [Pi.star_apply, transPart_fromBlocksAff_natAdd] at h3
    simp only [transPart_affOfPair, Matrix.cons_val_one, Matrix.cons_val_zero,
      RCLike.star_def, Complex.conj_I] at h3
    have him := congrArg Complex.im h3
    norm_num at him
  exact ⟨g, hnot_nil, hnot_unit, htr_ne, htr_nonreal,
    (isCReversible_iff_linearPart_isConjReversible g).mpr hlin_rev,
    (isCReversible_iff_isStronglyCReversible g).mp
      ((isCReversible_iff_linearPart_isConjReversible g).mpr hlin_rev),
    (isProdConinvolutions_two_iff_linearPart_isConjReversible g).mpr hlin_rev,
    hlin_rev⟩

end Witness

end Papers.arxiv_2603_10719
