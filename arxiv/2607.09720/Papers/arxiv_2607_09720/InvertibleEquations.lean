module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan D. Djordjevic, Nebojsa C. Dincic,
   Mihailo Djuric, "Commutator-based Solutions to $AXA = XAX$ when $A^n = tA^2$",
   arXiv:2607.09720, https://arxiv.org/abs/2607.09720. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09720.Preliminaries
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Semisimple

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# The Invertible Core Equation $A_2 X_4 A_2 = X_4 A_2 X_4 + \widehat{Y_3} A_1 \widehat{Y_2}$

This module formalizes Section 4 (together with the invertible square-cyclic remark from
Section 2.1) of Djordjević, Dinčić, and Djurić, `arXiv:2607.09720`, solving and characterizing
the invertible core Yang–Baxter-like matrix equation `A₂ * X₄ * A₂ = X₄ * A₂ * X₄ + B₄` coupled
with the commutator constraint `A₂ * X₄ - X₄ * A₂ = Y₄`.

## Main declarations

* `Papers.arxiv_2607_09720.inv_pow_sub_two_eq_smul_one`,
  `Papers.arxiv_2607_09720.isSemisimple_mulVecLin_of_pow_eq_smul_one`,
  `Papers.arxiv_2607_09720.exists_spectral_diag_of_isUnit_pow_eq_smul_sq`,
  `Papers.arxiv_2607_09720.blockSpectralProj`,
  `Papers.arxiv_2607_09720.exists_spectral_proj_of_isUnit_pow_eq_smul_sq`:
  semisimplicity, block-diagonalization, and spectral projectors for invertible square-cyclic
  `A₂`.
* `Papers.arxiv_2607_09720.th4_1_proj`, `Papers.arxiv_2607_09720.th4_1_blockDiag`,
  `Papers.arxiv_2607_09720.th4_1_of_isUnit_pow_eq_smul_sq`: Theorem 4.1
  (Eqs. (51), (54), (52)).
* `Papers.arxiv_2607_09720.lemma_AAXAXA`, `Papers.arxiv_2607_09720.lemma_AXAXAA`: conjugation
  identities Eq. (55) and Eq. (56) (generalized to arbitrary matrix rings).
* `Papers.arxiv_2607_09720.sylCondtX4`, `Papers.arxiv_2607_09720.invHomYBME`,
  `Papers.arxiv_2607_09720.unique_syl_and_atMostOne_ybme` (plus contrapositives and spectrum
  helpers): Theorem 4.2, Corollary 4.1, and Corollary 4.2 (L1217–1228).

## Source correspondence

* `Djordjevic_Dincic_Djuric-Manuscript.tex`:
  - L225: `inv_pow_sub_two_eq_smul_one`.
  - L1025–1139 (Theorem 4.1): `isSemisimple_mulVecLin_of_pow_eq_smul_one`,
    `exists_spectral_diag_of_isUnit_pow_eq_smul_sq`,
    `exists_spectral_proj_of_isUnit_pow_eq_smul_sq`, `th4_1_proj`, `th4_1_blockDiag`,
    `th4_1_of_isUnit_pow_eq_smul_sq`.
  - L1145–1173 (Lemma 4.1, Eqs. (55)–(56)): `lemma_AAXAXA`, `lemma_AXAXAA`.
  - L1175–1215 (Theorem 4.2, Corollary 4.1): `sylCondtX4`,
    `not_exists_inhom_of_not_exists_syl`, `invHomYBME`,
    `not_exists_commutatorSol_of_not_exists_syl`.
  - L1217–1228 (Corollary 4.2): `spectrum_mul_comm`, `isUnit_of_forall_neg_notMem_spectrum`,
    `isCoprime_charpoly_mul_neg_mul_of_spectrum`, `unique_syl_and_atMostOne_ybme`.

## Formalization notes

Identities Eq. (55), Eq. (56), and Eq. (65) hold even without
invertibility or square-cyclicity of `A₂`, so those lemmas are stated in full generality.
-/

public section

namespace Papers.arxiv_2607_09720

open Matrix Polynomial

section SpectralDecomposition

/-- If an invertible matrix `A₂` satisfies `A₂ ^ n = t • A₂ ^ 2` with `2 < n`, then
`A₂ ^ (n - 2) = t • 1`. -/
theorem inv_pow_sub_two_eq_smul_one {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {A₂ : Matrix m m R} {n : ℕ} {t : R} (hA₂ : IsUnit A₂) (hn : 2 < n)
    (hpow : A₂ ^ n = t • A₂ ^ 2) : A₂ ^ (n - 2) = t • (1 : Matrix m m R) := by
  have hsq : IsUnit (A₂ ^ 2) := hA₂.pow 2
  have hdecomp : A₂ ^ n = A₂ ^ (n - 2) * A₂ ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn.le]
  rw [hdecomp] at hpow
  have hrhs : t • A₂ ^ 2 = (t • (1 : Matrix m m R)) * A₂ ^ 2 := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [hrhs] at hpow
  exact hsq.mul_left_inj.mp hpow

private lemma mulVecLin_pow {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (k : ℕ) : A.mulVecLin ^ k = (A ^ k).mulVecLin := by
  induction k with
  | zero =>
    ext x i
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, ih, ← Matrix.mulVecLin_mul]

/-- Any complex matrix `A₂` satisfying `A₂ ^ k = t • 1` with `0 < k` and `t ≠ 0` induces a
semisimple linear endomorphism `A₂.mulVecLin`. -/
theorem isSemisimple_mulVecLin_of_pow_eq_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    {A₂ : Matrix m m ℂ} {k : ℕ} {t : ℂ} (hk : 0 < k) (ht : t ≠ 0)
    (hpow : A₂ ^ k = t • (1 : Matrix m m ℂ)) : Module.End.IsSemisimple A₂.mulVecLin := by
  have hsep : (X ^ k - C t : ℂ[X]).Separable :=
    separable_X_pow_sub_C t (Nat.cast_ne_zero.mpr hk.ne') ht
  have haeval : aeval A₂.mulVecLin (X ^ k - C t : ℂ[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, mulVecLin_pow, hpow]
    ext x i
    simp
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree haeval

private lemma eigenspace_pow_apply {m : Type*}
    {f : Module.End ℂ (m → ℂ)} {μ : ℂ} {v : m → ℂ} (hv : v ∈ f.eigenspace μ) (k : ℕ) :
    (f ^ k) v = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, Module.End.mem_eigenspace_iff.mp hv,
      pow_succ', smul_comm, smul_smul, mul_comm]

/-- Spectral block-diagonalization of an invertible square-cyclic complex matrix `A₂` satisfying
`A₂ ^ n = t • A₂ ^ 2` (`2 < n`, `t ≠ 0`). -/
theorem exists_spectral_diag_of_isUnit_pow_eq_smul_sq {m : Type*} [Fintype m] [DecidableEq m]
    {A₂ : Matrix m m ℂ} {n : ℕ} {t : ℂ} (hA₂ : IsUnit A₂) (hn : 2 < n) (ht : t ≠ 0)
    (hpow : A₂ ^ n = t • A₂ ^ 2) :
    ∃ (s : ℕ) (r : Fin s → ℕ) (e : (Σ i : Fin s, Fin (r i)) ≃ m)
      (lam : Fin s → ℂ) (T : Matrix m m ℂ),
      IsUnit T ∧
      Function.Injective lam ∧
      (∀ i, (lam i) ^ (n - 2) = t) ∧
      (∀ i, 0 < r i) ∧
      ∑ i, r i = Fintype.card m ∧
      (T⁻¹ * A₂ * T).submatrix e e =
        Matrix.blockDiagonal' (fun i ↦ lam i • (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ)) := by
  have hk : A₂ ^ (n - 2) = t • (1 : Matrix m m ℂ) := inv_pow_sub_two_eq_smul_one hA₂ hn hpow
  have hss : Module.End.IsSemisimple A₂.mulVecLin :=
    isSemisimple_mulVecLin_of_pow_eq_smul_one (by omega) ht hk
  let f : Module.End ℂ (m → ℂ) := A₂.mulVecLin
  let p : ℂ[X] := X ^ (n - 2) - C t
  have hpne : p ≠ 0 := (Polynomial.monic_X_pow_sub_C t (by omega)).ne_zero
  let E : Finset ℂ := p.roots.toFinset.filter (fun μ ↦ f.eigenspace μ ≠ ⊥)
  have heig_mem : ∀ μ : ℂ, f.eigenspace μ ≠ ⊥ → μ ∈ E := by
    intro μ hμ
    obtain ⟨v, hvmem, hvne⟩ := (f.eigenspace μ).ne_bot_iff.mp hμ
    have htv : (f ^ (n - 2)) v = t • v := by
      rw [show f = A₂.mulVecLin from rfl, mulVecLin_pow, hk]
      ext i; simp
    have hsub : (μ ^ (n - 2) - t) • v = 0 := by
      rw [sub_smul, ← eigenspace_pow_apply hvmem (n - 2), htv, sub_self]
    have hroot : p.IsRoot μ := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hvne)
    exact Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hroot),
        (f.eigenspace μ).ne_bot_iff.mpr ⟨v, hvmem, hvne⟩⟩
  let s : ℕ := E.card
  let eE : Fin s ≃ E := E.equivFin.symm
  let lam : Fin s → ℂ := fun i ↦ (eE i).1
  have hlam : Function.Injective lam := Subtype.coe_injective.comp eE.injective
  have hroots : ∀ i, (lam i) ^ (n - 2) = t := by
    intro i
    have hrt : p.IsRoot (lam i) := (Polynomial.mem_roots hpne).mp
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (eE i).2).1)
    rwa [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hrt
  let V : Fin s → Submodule ℂ (m → ℂ) := fun i ↦ f.eigenspace (lam i)
  have hr_pos : ∀ i, 0 < Module.finrank ℂ (V i) := fun i ↦
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
      (Finset.mem_filter.mp (eE i).2).2)
  let r : Fin s → ℕ := fun i ↦ Module.finrank ℂ (V i)
  have hV_indep : iSupIndep V := f.eigenspaces_iSupIndep.comp hlam
  have hV_top : ⨆ i, V i = ⊤ := by
    rw [← hss.iSup_eigenspace_eq_top]
    refine le_antisymm (iSup_le fun i ↦ le_iSup (fun μ ↦ f.eigenspace μ) (lam i))
      (iSup_le fun μ ↦ ?_)
    by_cases hbot : f.eigenspace μ = ⊥
    · rw [hbot]; exact bot_le
    · let i : Fin s := eE.symm ⟨μ, heig_mem μ hbot⟩
      rw [← show lam i = μ by simp [lam, i]]
      exact le_iSup V i
  have h_int : DirectSum.IsInternal V :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hV_indep hV_top
  let b : ∀ i, Module.Basis (Fin (r i)) ℂ (V i) :=
    fun i ↦ Module.finBasisOfFinrankEq ℂ (V i) rfl
  let B : Module.Basis (Σ i : Fin s, Fin (r i)) ℂ (m → ℂ) := h_int.collectedBasis b
  have hcard : Fintype.card (Σ i : Fin s, Fin (r i)) = Fintype.card m := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  have hsum : ∑ i, r i = Fintype.card m := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using hcard
  let e : (Σ i : Fin s, Fin (r i)) ≃ m := Fintype.equivOfCardEq hcard
  let B' : Module.Basis m ℂ (m → ℂ) := B.reindex e
  let T : Matrix m m ℂ := (Pi.basisFun ℂ m).toMatrix B'
  have hT_inv : T * B'.toMatrix (Pi.basisFun ℂ m) = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ m) B'
  have hT : IsUnit T := by
    let _ : Invertible T := (Pi.basisFun ℂ m).invertibleToMatrix B'
    exact isUnit_of_invertible T
  have hf_mat : LinearMap.toMatrix (Pi.basisFun ℂ m) (Pi.basisFun ℂ m) f = A₂ := by
    ext i j; rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]; simp [f]
  have hconj : T⁻¹ * A₂ * T = LinearMap.toMatrix B' B' f := by
    rw [Matrix.inv_eq_right_inv hT_inv, ← hf_mat]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      B' (Pi.basisFun ℂ m) B' (Pi.basisFun ℂ m) f
  have hB'_sub : (LinearMap.toMatrix B' B' f).submatrix e e = LinearMap.toMatrix B B f := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp [LinearMap.toMatrix_apply, B']
  have hfV : ∀ i, Set.MapsTo f (V i) (V i) := fun i x hx ↦ by
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff.mp hx]
    exact (V i).smul_mem (lam i) hx
  have hB_diag : LinearMap.toMatrix B B f =
      Matrix.blockDiagonal' (fun i ↦ lam i • (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ)) := by
    rw [LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' h_int h_int b b hfV]
    congr 1; ext i k l
    have hrest : (f.restrict (hfV i)) (b i l) = lam i • b i l := by
      ext; exact congr_fun (Module.End.mem_eigenspace_iff.mp (b i l).2) _
    rw [LinearMap.toMatrix_apply, hrest, map_smul, (b i).repr_self, Matrix.smul_apply,
      Matrix.one_apply, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  refine ⟨s, r, e, lam, T, hT, hlam, hroots, hr_pos, hsum, ?_⟩
  rw [hconj, hB'_sub, hB_diag]

/-- Spectral projector onto the `k`-th block defined from a block-diagonalizing equivalence `e`
and invertible transition matrix `T`. -/
@[expose]
noncomputable def blockSpectralProj {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {s : ℕ} {r : Fin s → ℕ} (e : (Σ i : Fin s, Fin (r i)) ≃ m)
    (T : Matrix m m R) (k : Fin s) : Matrix m m R :=
  T * (Matrix.blockDiagonal' (fun i ↦
    if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0)).submatrix e.symm e.symm * T⁻¹

/-- Definitional characterization of `blockSpectralProj`. -/
theorem blockSpectralProj_def {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {s : ℕ} {r : Fin s → ℕ} (e : (Σ i : Fin s, Fin (r i)) ≃ m)
    (T : Matrix m m R) (k : Fin s) :
    blockSpectralProj e T k =
      T * (Matrix.blockDiagonal' (fun i ↦
        if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0)).submatrix
          e.symm e.symm * T⁻¹ :=
  rfl

private lemma submatrix_inv_mul_self_conj {m α R : Type*} [Fintype m] [DecidableEq m]
    [Fintype α] [CommRing R] (e : α ≃ m) {T : Matrix m m R} (hT : IsUnit T)
    (M N : Matrix α α R) :
    (T * M.submatrix e.symm e.symm * T⁻¹) * (T * N.submatrix e.symm e.symm * T⁻¹) =
      T * (M * N).submatrix e.symm e.symm * T⁻¹ := by
  have hinv : T⁻¹ * T = 1 := T.nonsing_inv_mul ((isUnit_iff_isUnit_det T).mp hT)
  calc (T * M.submatrix e.symm e.symm * T⁻¹) * (T * N.submatrix e.symm e.symm * T⁻¹)
      = T * M.submatrix e.symm e.symm * (T⁻¹ * T) * N.submatrix e.symm e.symm * T⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = T * (M.submatrix e.symm e.symm * N.submatrix e.symm e.symm) * T⁻¹ := by
          simp only [hinv, Matrix.mul_one, Matrix.mul_assoc]
    _ = T * (M * N).submatrix e.symm e.symm * T⁻¹ := by
          rw [Matrix.submatrix_mul_equiv M N e.symm e.symm e.symm]

private lemma conj_of_submatrix_eq {m α R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (e : α ≃ m) {T A : Matrix m m R} {D : Matrix α α R}
    (hT : IsUnit T) (hdiag : (T⁻¹ * A * T).submatrix e e = D) :
    A = T * D.submatrix e.symm e.symm * T⁻¹ := by
  have h1 : T⁻¹ * A * T = D.submatrix e.symm e.symm := by
    rw [← hdiag]; ext a b; simp [Matrix.submatrix_apply]
  calc A = (T * T⁻¹) * A * (T * T⁻¹) := by
        rw [T.mul_nonsing_inv ((isUnit_iff_isUnit_det T).mp hT), Matrix.one_mul, Matrix.mul_one]
    _ = T * (T⁻¹ * A * T) * T⁻¹ := by simp only [Matrix.mul_assoc]
    _ = T * D.submatrix e.symm e.symm * T⁻¹ := by rw [h1]

/-- Pairwise orthogonality and idempotency of `blockSpectralProj`. -/
theorem blockSpectralProj_mul {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {s : ℕ} {r : Fin s → ℕ} (e : (Σ i : Fin s, Fin (r i)) ≃ m)
    {T : Matrix m m R} (hT : IsUnit T) (i j : Fin s) :
    blockSpectralProj e T i * blockSpectralProj e T j =
      if i = j then blockSpectralProj e T i else 0 := by
  rw [blockSpectralProj_def, blockSpectralProj_def, submatrix_inv_mul_self_conj e hT,
    ← Matrix.blockDiagonal'_mul]
  by_cases hij : i = j
  · subst hij
    have hblk : (Matrix.blockDiagonal' fun k ↦
        (if k = i then (1 : Matrix (Fin (r k)) (Fin (r k)) R) else 0) *
          (if k = i then (1 : Matrix (Fin (r k)) (Fin (r k)) R) else 0)) =
        Matrix.blockDiagonal' fun k ↦
          if k = i then (1 : Matrix (Fin (r k)) (Fin (r k)) R) else 0 := by
      congr 1; ext k a b; by_cases hki : k = i <;> simp [hki]
    rw [hblk, ite_eq_left rfl]
  · have hblk : (Matrix.blockDiagonal' fun k ↦
        (if k = i then (1 : Matrix (Fin (r k)) (Fin (r k)) R) else 0) *
          (if k = j then (1 : Matrix (Fin (r k)) (Fin (r k)) R) else 0)) = 0 := by
      rw [← Matrix.blockDiagonal'_zero]; congr 1; ext k a b
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
    rw [hblk, ite_eq_right hij]; simp

/-- Reconstructing a block-scalar matrix from `blockSpectralProj`. -/
theorem sum_smul_blockSpectralProj {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {s : ℕ} {r : Fin s → ℕ} (e : (Σ i : Fin s, Fin (r i)) ≃ m)
    (T : Matrix m m R) (lam : Fin s → R) :
    ∑ k : Fin s, lam k • blockSpectralProj e T k =
      T * (Matrix.blockDiagonal' (fun i ↦
        lam i • (1 : Matrix (Fin (r i)) (Fin (r i)) R))).submatrix e.symm e.symm * T⁻¹ := by
  have hdiag : ∑ k : Fin s, lam k • Matrix.blockDiagonal' (fun i ↦
      if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0) =
      Matrix.blockDiagonal' (fun i ↦ lam i • (1 : Matrix (Fin (r i)) (Fin (r i)) R)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.blockDiagonal'_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, cast_eq, Matrix.one_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [Matrix.one_apply]
    · simp [hij]
  have hsub : ∑ k : Fin s, lam k • (Matrix.blockDiagonal' (fun i ↦
      if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0)).submatrix e.symm e.symm =
      (∑ k : Fin s, lam k • Matrix.blockDiagonal' (fun i ↦
        if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0)).submatrix
          e.symm e.symm := by
    ext a b; simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
  calc ∑ k : Fin s, lam k • blockSpectralProj e T k
      = ∑ k : Fin s, T * (lam k • (Matrix.blockDiagonal' (fun i ↦
          if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0)).submatrix
            e.symm e.symm) * T⁻¹ := Finset.sum_congr rfl fun k _ ↦ by
          rw [blockSpectralProj_def, Matrix.mul_smul, Matrix.smul_mul]
    _ = T * (∑ k : Fin s, lam k • (Matrix.blockDiagonal' (fun i ↦
          if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0)).submatrix
            e.symm e.symm) * T⁻¹ := by simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    _ = T * (Matrix.blockDiagonal' (fun i ↦
          lam i • (1 : Matrix (Fin (r i)) (Fin (r i)) R))).submatrix e.symm e.symm * T⁻¹ := by
          rw [hsub, hdiag]

/-- Resolution of the identity for `blockSpectralProj`. -/
theorem sum_blockSpectralProj {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {s : ℕ} {r : Fin s → ℕ} (e : (Σ i : Fin s, Fin (r i)) ≃ m)
    {T : Matrix m m R} (hT : IsUnit T) :
    ∑ k : Fin s, blockSpectralProj e T k = 1 := by
  have h1 := sum_smul_blockSpectralProj e T (fun _ ↦ (1 : R))
  simp only [one_smul] at h1
  rw [h1, show (fun i : Fin s ↦ (1 : Matrix (Fin (r i)) (Fin (r i)) R)) = 1 from rfl,
    Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv, Matrix.mul_one]
  exact T.mul_nonsing_inv ((isUnit_iff_isUnit_det T).mp hT)

private lemma mul_proj_eq_smul {m R : Type*} [Fintype m] [CommRing R]
    {s : ℕ} {lam : Fin s → R} {P : Fin s → Matrix m m R} {A₂ : Matrix m m R}
    (hPid : ∀ i j, P i * P j = if i = j then P i else 0) (hA : A₂ = ∑ i, lam i • P i)
    (i : Fin s) : A₂ * P i = lam i • P i := by
  rw [hA, Matrix.sum_mul]
  simp_rw [Matrix.smul_mul, hPid _ i, smul_ite, smul_zero]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

private lemma proj_mul_eq_smul {m R : Type*} [Fintype m] [CommRing R]
    {s : ℕ} {lam : Fin s → R} {P : Fin s → Matrix m m R} {A₂ : Matrix m m R}
    (hPid : ∀ i j, P i * P j = if i = j then P i else 0) (hA : A₂ = ∑ i, lam i • P i)
    (i : Fin s) : P i * A₂ = lam i • P i := by
  rw [hA, Matrix.mul_sum]
  simp_rw [Matrix.mul_smul, hPid i _, smul_ite, smul_zero]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- Spectral projector decomposition of an invertible square-cyclic complex matrix `A₂` satisfying
`A₂ ^ n = t • A₂ ^ 2` (`2 < n`, `t ≠ 0`). -/
theorem exists_spectral_proj_of_isUnit_pow_eq_smul_sq {m : Type*} [Fintype m] [DecidableEq m]
    {A₂ : Matrix m m ℂ} {n : ℕ} {t : ℂ} (hA₂ : IsUnit A₂) (hn : 2 < n) (ht : t ≠ 0)
    (hpow : A₂ ^ n = t • A₂ ^ 2) :
    ∃ (s : ℕ) (lam : Fin s → ℂ) (P : Fin s → Matrix m m ℂ),
      Function.Injective lam ∧
      (∀ i, (lam i) ^ (n - 2) = t) ∧
      (∀ i j, P i * P j = if i = j then P i else 0) ∧
      ∑ i, P i = 1 ∧
      A₂ = ∑ i, lam i • P i ∧
      (∀ i, A₂ * P i = lam i • P i) ∧
      (∀ i, P i * A₂ = lam i • P i) := by
  obtain ⟨s, r, e, lam, T, hT, hlam, hroots, -, -, hdiag⟩ :=
    exists_spectral_diag_of_isUnit_pow_eq_smul_sq hA₂ hn ht hpow
  let P : Fin s → Matrix m m ℂ := blockSpectralProj e T
  have hPid : ∀ i j, P i * P j = if i = j then P i else 0 := blockSpectralProj_mul e hT
  have hAsum : A₂ = ∑ i, lam i • P i := by
    rw [conj_of_submatrix_eq e hT hdiag, sum_smul_blockSpectralProj]
  exact ⟨s, lam, P, hlam, hroots, hPid, sum_blockSpectralProj e hT, hAsum,
    mul_proj_eq_smul hPid hAsum, proj_mul_eq_smul hPid hAsum⟩

end SpectralDecomposition

section Theorem4_1

section SpectralProjectorForm

variable {m K : Type*} [Fintype m] [DecidableEq m] [Field K]

omit [DecidableEq m] in
private lemma proj_mul_commutator_mul_proj {s : ℕ} {lam : Fin s → K} {P : Fin s → Matrix m m K}
    {A₂ : Matrix m m K} (hPid : ∀ i j, P i * P j = if i = j then P i else 0)
    (hA : A₂ = ∑ i, lam i • P i) (X : Matrix m m K) (i j : Fin s) :
    P i * (A₂ * X - X * A₂) * P j = (lam i - lam j) • (P i * X * P j) := by
  calc P i * (A₂ * X - X * A₂) * P j
      = (P i * A₂) * X * P j - P i * X * (A₂ * P j) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    _ = (lam i • P i) * X * P j - P i * X * (lam j • P j) := by
          rw [proj_mul_eq_smul hPid hA i, mul_proj_eq_smul hPid hA j]
    _ = (lam i - lam j) • (P i * X * P j) := by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, sub_smul]

omit [DecidableEq m] in
private lemma mul_proj_mul_proj_comm {s : ℕ} {lam : Fin s → K} {P : Fin s → Matrix m m K}
    {A₂ : Matrix m m K} (hPid : ∀ i j, P i * P j = if i = j then P i else 0)
    (hA : A₂ = ∑ i, lam i • P i) (Z : Matrix m m K) (i : Fin s) :
    A₂ * (P i * Z * P i) = (P i * Z * P i) * A₂ := by
  calc A₂ * (P i * Z * P i) = (A₂ * P i) * Z * P i := by simp only [Matrix.mul_assoc]
    _ = lam i • (P i * Z * P i) := by
        rw [mul_proj_eq_smul hPid hA i, Matrix.smul_mul, Matrix.smul_mul]
    _ = P i * Z * (lam i • P i) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
    _ = P i * Z * P i * A₂ := by
        rw [← proj_mul_eq_smul hPid hA i]; simp only [Matrix.mul_assoc]

private lemma sum_proj_mul_sum_proj {s : ℕ} {P : Fin s → Matrix m m K}
    (hPsum : ∑ i, P i = 1) (X : Matrix m m K) :
    X = ∑ i, ∑ j, P i * X * P j := by
  calc X = (∑ i, P i) * X * (∑ j, P j) := by rw [hPsum, Matrix.one_mul, Matrix.mul_one]
    _ = ∑ i, (P i * X) * (∑ j, P j) := by rw [Matrix.sum_mul]; simp only [Matrix.sum_mul]
    _ = ∑ i, ∑ j, P i * X * P j := Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_sum]

/-- Explicit particular solution `X_p = ∑ i, ∑ j ≠ i, (lam i - lam j)⁻¹ • (P i * Y₄ * P j)` to
`A₂ * X - X * A₂ = Y₄` under the spectral consistency condition `∀ k, P k * Y₄ * P k = 0`. -/
theorem commutator_particular_sol {s : ℕ} {lam : Fin s → K} {P : Fin s → Matrix m m K}
    {A₂ Y₄ : Matrix m m K} (hlam : Function.Injective lam)
    (hPid : ∀ i j, P i * P j = if i = j then P i else 0)
    (hPsum : ∑ i, P i = 1) (hA : A₂ = ∑ i, lam i • P i)
    (hdiag : ∀ k, P k * Y₄ * P k = 0) :
    let X_p := ∑ i, ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹ • (P i * Y₄ * P j)
    A₂ * X_p - X_p * A₂ = Y₄ := by
  intro X_p
  have hterm : ∀ i j : Fin s, j ∈ Finset.univ.erase i →
      A₂ * ((lam i - lam j)⁻¹ • (P i * Y₄ * P j)) -
        ((lam i - lam j)⁻¹ • (P i * Y₄ * P j)) * A₂ = P i * Y₄ * P j := by
    intro i j hij
    have hsub_ne : lam i - lam j ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hij).1.symm (hlam h))
    calc A₂ * ((lam i - lam j)⁻¹ • (P i * Y₄ * P j)) -
          ((lam i - lam j)⁻¹ • (P i * Y₄ * P j)) * A₂
        = (lam i - lam j)⁻¹ • ((A₂ * P i) * Y₄ * P j - P i * Y₄ * (P j * A₂)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]; simp only [Matrix.mul_assoc]
      _ = (lam i - lam j)⁻¹ • (lam i • (P i * Y₄ * P j) - lam j • (P i * Y₄ * P j)) := by
            rw [mul_proj_eq_smul hPid hA i, proj_mul_eq_smul hPid hA j, Matrix.smul_mul,
              Matrix.smul_mul, Matrix.mul_smul]
      _ = ((lam i - lam j)⁻¹ * (lam i - lam j)) • (P i * Y₄ * P j) := by
            rw [← sub_smul, smul_smul]
      _ = P i * Y₄ * P j := by rw [inv_mul_cancel₀ hsub_ne, one_smul]
  have hLHS : A₂ * X_p - X_p * A₂ =
      ∑ i, ∑ j ∈ Finset.univ.erase i, P i * Y₄ * P j := by
    simp only [X_p, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hterm i j hj
  have hRHS : Y₄ = ∑ i, ∑ j ∈ Finset.univ.erase i, P i * Y₄ * P j := by
    conv_lhs => rw [sum_proj_mul_sum_proj hPsum Y₄]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ P i * Y₄ * P j) (Finset.mem_univ i),
      hdiag i, zero_add]
  rw [hLHS, ← hRHS]

/-- Spectral consistency criterion for `A₂ * X₄ - X₄ * A₂ = Y₄`: solvable if and only if every
diagonal spectral block `P k * Y₄ * P k` vanishes. -/
theorem commutator_consistent_iff_spectral {s : ℕ} {lam : Fin s → K} {P : Fin s → Matrix m m K}
    {A₂ Y₄ : Matrix m m K} (hlam : Function.Injective lam)
    (hPid : ∀ i j, P i * P j = if i = j then P i else 0)
    (hPsum : ∑ i, P i = 1) (hA : A₂ = ∑ i, lam i • P i) :
    (∃ X₄ : Matrix m m K, A₂ * X₄ - X₄ * A₂ = Y₄) ↔ ∀ k, P k * Y₄ * P k = 0 := by
  constructor
  · rintro ⟨X₄, rfl⟩ k
    simpa only [sub_self, zero_smul] using proj_mul_commutator_mul_proj hPid hA X₄ k k
  · exact fun hdiag ↦ ⟨_, commutator_particular_sol hlam hPid hPsum hA hdiag⟩

/-- Spectral block characterization of matrices commuting with `A₂ = ∑ i, lam i • P i`. -/
theorem commute_iff_spectral_block {s : ℕ} {lam : Fin s → K} {P : Fin s → Matrix m m K}
    {A₂ : Matrix m m K} (hlam : Function.Injective lam)
    (hPid : ∀ i j, P i * P j = if i = j then P i else 0)
    (hPsum : ∑ i, P i = 1) (hA : A₂ = ∑ i, lam i • P i) (X : Matrix m m K) :
    (A₂ * X = X * A₂ ↔ ∀ i j, i ≠ j → P i * X * P j = 0) ∧
      ((∀ i j, i ≠ j → P i * X * P j = 0) ↔ X = ∑ i, P i * X * P i) := by
  have h2 : (∀ i j, i ≠ j → P i * X * P j = 0) ↔ X = ∑ i, P i * X * P i := by
    constructor
    · intro hoff
      conv_lhs => rw [sum_proj_mul_sum_proj hPsum X]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.sum_eq_single i (fun j _ hji ↦ hoff i j hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    · intro hsum i j hij
      conv_lhs => rw [hsum]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : i = k
      · subst hki
        calc P i * (P i * X * P i) * P j
            = P i * (P i * X) * (P i * P j) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPid i j, ite_eq_right hij, Matrix.mul_zero]
      · calc P i * (P k * X * P k) * P j
            = (P i * P k) * X * P k * P j := by simp only [Matrix.mul_assoc]
          _ = 0 := by
              rw [hPid i k, ite_eq_right hki, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  refine ⟨⟨fun hcomm i j hij ↦ ?_, fun hoff ↦ ?_⟩, h2⟩
  · have h0 : P i * (A₂ * X - X * A₂) * P j = 0 := by simp [hcomm]
    rw [proj_mul_commutator_mul_proj hPid hA X i j] at h0
    exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (fun h ↦ hij (hlam h)))
  · rw [h2.mp hoff, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_proj_mul_proj_comm hPid hA X i

/-- Complete spectral-projector characterization of consistency, particular solution, homogeneous
commuting solutions, and general solution for `A₂ * X₄ - X₄ * A₂ = Y₄`. -/
theorem th4_1_proj {s : ℕ} {lam : Fin s → K} {P : Fin s → Matrix m m K}
    {A₂ Y₄ : Matrix m m K} (hlam : Function.Injective lam)
    (hPid : ∀ i j, P i * P j = if i = j then P i else 0)
    (hPsum : ∑ i, P i = 1) (hA : A₂ = ∑ i, lam i • P i) :
    ((∃ X₄ : Matrix m m K, A₂ * X₄ - X₄ * A₂ = Y₄) ↔ ∀ k, P k * Y₄ * P k = 0) ∧
    ((∀ k, P k * Y₄ * P k = 0) →
      let X_p := ∑ i, ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹ • (P i * Y₄ * P j)
      A₂ * X_p - X_p * A₂ = Y₄) ∧
    (∀ X : Matrix m m K,
      (A₂ * X = X * A₂ ↔ ∀ i j, i ≠ j → P i * X * P j = 0) ∧
        ((∀ i j, i ≠ j → P i * X * P j = 0) ↔ X = ∑ i, P i * X * P i)) ∧
    ((∀ k, P k * Y₄ * P k = 0) → ∀ X₄ : Matrix m m K,
      A₂ * X₄ - X₄ * A₂ = Y₄ ↔
        ∃ Z : Fin s → Matrix m m K,
          X₄ = (∑ i, ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹ • (P i * Y₄ * P j)) +
            ∑ i, P i * Z i * P i) := by
  refine ⟨commutator_consistent_iff_spectral hlam hPid hPsum hA,
    fun hdiag ↦ commutator_particular_sol hlam hPid hPsum hA hdiag,
    fun X ↦ commute_iff_spectral_block hlam hPid hPsum hA X,
    fun hdiag X₄ ↦ ?_⟩
  set X_p := ∑ i, ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹ • (P i * Y₄ * P j)
  have hXp : A₂ * X_p - X_p * A₂ = Y₄ :=
    commutator_particular_sol hlam hPid hPsum hA hdiag
  constructor
  · intro hX₄
    have hcomm : A₂ * (X₄ - X_p) = (X₄ - X_p) * A₂ := sub_eq_zero.mp <| by
      calc A₂ * (X₄ - X_p) - (X₄ - X_p) * A₂
          = (A₂ * X₄ - X₄ * A₂) - (A₂ * X_p - X_p * A₂) := by
              rw [Matrix.mul_sub, Matrix.sub_mul]; abel
        _ = 0 := by rw [hX₄, hXp, sub_self]
    have hc := commute_iff_spectral_block hlam hPid hPsum hA (X₄ - X_p)
    exact ⟨fun _ ↦ X₄ - X_p, by rw [← hc.2.mp (hc.1.mp hcomm), add_sub_cancel]⟩
  · rintro ⟨Z, rfl⟩
    have hZh_comm : A₂ * (∑ i, P i * Z i * P i) = (∑ i, P i * Z i * P i) * A₂ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_proj_mul_proj_comm hPid hA (Z i) i
    calc A₂ * (X_p + ∑ i, P i * Z i * P i) - (X_p + ∑ i, P i * Z i * P i) * A₂
        = (A₂ * X_p - X_p * A₂) + (A₂ * (∑ i, P i * Z i * P i) -
            (∑ i, P i * Z i * P i) * A₂) := by rw [Matrix.mul_add, Matrix.add_mul]; abel
      _ = Y₄ := by rw [hXp, hZh_comm, sub_self, add_zero]

end SpectralProjectorForm

section BlockDiagonalForm

private lemma blockProj_mul_apply {R : Type*} [CommRing R] {s : ℕ} {r : Fin s → ℕ}
    (M : Matrix (Σ i : Fin s, Fin (r i)) (Σ i : Fin s, Fin (r i)) R) (k : Fin s)
    (a : Fin s) (x : Fin (r a)) (q : Σ i : Fin s, Fin (r i)) :
    (Matrix.blockDiagonal' (fun i ↦
        if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0) * M) ⟨a, x⟩ q =
      if a = k then M ⟨a, x⟩ q else 0 := by
  simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply, ← Finset.univ_sigma_univ,
    Finset.sum_sigma]
  rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca.symm])
    (fun ha_mem ↦ absurd (Finset.mem_univ a) ha_mem)]
  simp only [↓reduceDIte, cast_eq]
  by_cases ha : a = k
  · simp only [ha, ↓reduceIte, Matrix.one_apply]
    rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx.symm])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    simp
  · simp [ha]

private lemma mul_blockProj_apply {R : Type*} [CommRing R] {s : ℕ} {r : Fin s → ℕ}
    (N : Matrix (Σ i : Fin s, Fin (r i)) (Σ i : Fin s, Fin (r i)) R) (k : Fin s)
    (p : Σ i : Fin s, Fin (r i)) (b : Fin s) (y : Fin (r b)) :
    (N * Matrix.blockDiagonal' (fun i ↦
        if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0)) p ⟨b, y⟩ =
      if b = k then N p ⟨b, y⟩ else 0 := by
  simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply, ← Finset.univ_sigma_univ,
    Finset.sum_sigma]
  rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [hcb])
    (fun hb_mem ↦ absurd (Finset.mem_univ b) hb_mem)]
  simp only [↓reduceDIte, cast_eq]
  by_cases hb : b = k
  · simp only [hb, ↓reduceIte, Matrix.one_apply]
    rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy])
      (fun hy ↦ absurd (Finset.mem_univ y) hy)]
    simp
  · simp [hb]

private lemma blockProj_mul_mul_blockProj {R : Type*} [CommRing R] {s : ℕ} {r : Fin s → ℕ}
    (M : Matrix (Σ i : Fin s, Fin (r i)) (Σ i : Fin s, Fin (r i)) R) (k : Fin s) :
    Matrix.blockDiagonal' (fun i ↦
        if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0) * M *
      Matrix.blockDiagonal' (fun i ↦
        if i = k then (1 : Matrix (Fin (r i)) (Fin (r i)) R) else 0) =
      Matrix.blockDiagonal' (fun i ↦ if i = k then Matrix.blockDiag' M i else 0) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [mul_blockProj_apply, blockProj_mul_apply, Matrix.blockDiagonal'_apply]
  by_cases ha : a = k <;> by_cases hb : b = k
  · subst ha hb; simp [Matrix.blockDiag'_apply]
  · simp only [ha, ↓reduceIte, hb]; split_ifs with hab <;> [exact absurd hab.symm hb; rfl]
  · simp only [ha, ↓reduceIte, hb]; split_ifs <;> rfl
  · simp only [ha, ↓reduceIte, hb]; split_ifs <;> rfl

private lemma sum_blockSpectralProj_conj {m : Type*} [Fintype m] [DecidableEq m]
    {s : ℕ} {r : Fin s → ℕ} (e : (Σ i : Fin s, Fin (r i)) ≃ m)
    {T : Matrix m m ℂ} (hT : IsUnit T) (X : Matrix m m ℂ) :
    ∑ i, blockSpectralProj e T i * X * blockSpectralProj e T i =
      T * (Matrix.blockDiagonal' (fun i ↦
        Matrix.blockDiag' ((T⁻¹ * X * T).submatrix e e) i)).submatrix e.symm e.symm * T⁻¹ := by
  have hX : X = T * ((T⁻¹ * X * T).submatrix e e).submatrix e.symm e.symm * T⁻¹ :=
    conj_of_submatrix_eq e hT (by ext a b; simp [Matrix.submatrix_apply])
  have hterm : ∀ i : Fin s, blockSpectralProj e T i * X * blockSpectralProj e T i =
      T * (Matrix.blockDiagonal' (fun k ↦
        if k = i then Matrix.blockDiag' ((T⁻¹ * X * T).submatrix e e) k else 0)).submatrix
          e.symm e.symm * T⁻¹ := fun i ↦ by
    conv_lhs => rw [hX]
    rw [blockSpectralProj_def, submatrix_inv_mul_self_conj e hT, submatrix_inv_mul_self_conj e hT,
      blockProj_mul_mul_blockProj]
  simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2; ext a b
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  rcases eq_or_ne (e.symm a).1 (e.symm b).1 with hab | hab
  · obtain ⟨⟨k, x⟩, hka⟩ : ∃ p, e.symm a = p := ⟨e.symm a, rfl⟩
    obtain ⟨⟨l, y⟩, hlb⟩ : ∃ p, e.symm b = p := ⟨e.symm b, rfl⟩
    simp only [hka, hlb] at hab ⊢; subst hab; simp only [↓reduceDIte]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [Matrix.blockDiag'_apply]
  · simp [hab]

/-- Explicit block-diagonal basis representation of consistency, commuting matrices, and general
solutions for `A₂ * X₄ - X₄ * A₂ = Y₄`. -/
theorem th4_1_blockDiag {m : Type*} [Fintype m] [DecidableEq m]
    {s : ℕ} {r : Fin s → ℕ} (e : (Σ i : Fin s, Fin (r i)) ≃ m)
    (T A₂ Y₄ : Matrix m m ℂ) (lam : Fin s → ℂ) (hT : IsUnit T) (hlam : Function.Injective lam)
    (hA₂ : A₂ = T * (Matrix.blockDiagonal' (fun i ↦
      lam i • (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ))).submatrix e.symm e.symm * T⁻¹) :
    let P : Fin s → Matrix m m ℂ := blockSpectralProj e T
    (∀ i j, P i * P j = if i = j then P i else 0) ∧
    (∑ i, P i = 1) ∧
    (A₂ = ∑ i, lam i • P i) ∧
    ((∃ X₄ : Matrix m m ℂ, A₂ * X₄ - X₄ * A₂ = Y₄) ↔ ∀ k, P k * Y₄ * P k = 0) ∧
    (∀ X : Matrix m m ℂ, A₂ * X = X * A₂ ↔
      ∃ U : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) ℂ,
        X = T * (Matrix.blockDiagonal' U).submatrix e.symm e.symm * T⁻¹) ∧
    ((∀ k, P k * Y₄ * P k = 0) → ∀ X₄ : Matrix m m ℂ,
      A₂ * X₄ - X₄ * A₂ = Y₄ ↔
        ∃ U : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) ℂ,
          X₄ = (∑ i, ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹ • (P i * Y₄ * P j)) +
            T * (Matrix.blockDiagonal' U).submatrix e.symm e.symm * T⁻¹) := by
  intro P
  have hPid : ∀ i j, P i * P j = if i = j then P i else 0 := blockSpectralProj_mul e hT
  have hPsum : ∑ i, P i = 1 := sum_blockSpectralProj e hT
  have hAsum : A₂ = ∑ i, lam i • P i := by rw [hA₂, sum_smul_blockSpectralProj]
  have hth := th4_1_proj hlam hPid hPsum hAsum (Y₄ := Y₄)
  have hcomm_blk : ∀ X : Matrix m m ℂ, A₂ * X = X * A₂ ↔
      ∃ U : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) ℂ,
        X = T * (Matrix.blockDiagonal' U).submatrix e.symm e.symm * T⁻¹ := by
    intro X; constructor
    · intro hcomm
      have hsumX := (hth.2.2.1 X).2.mp ((hth.2.2.1 X).1.mp hcomm)
      rw [sum_blockSpectralProj_conj e hT] at hsumX
      exact ⟨fun i ↦ Matrix.blockDiag' ((T⁻¹ * X * T).submatrix e e) i, hsumX⟩
    · rintro ⟨U, rfl⟩
      have hcommD : Matrix.blockDiagonal' (fun i ↦
            lam i • (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ)) * Matrix.blockDiagonal' U =
          Matrix.blockDiagonal' U * Matrix.blockDiagonal' (fun i ↦
            lam i • (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ)) := by
        rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]; congr 1; ext i a b; simp
      rw [hA₂, submatrix_inv_mul_self_conj e hT, submatrix_inv_mul_self_conj e hT, hcommD]
  refine ⟨hPid, hPsum, hAsum, hth.1, hcomm_blk, fun hdiag X₄ ↦ ?_⟩
  rw [hth.2.2.2 hdiag X₄]
  constructor
  · rintro ⟨Z, rfl⟩
    set Zh := ∑ i, P i * Z i * P i
    have hZh_comm : A₂ * Zh = Zh * A₂ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_proj_mul_proj_comm hPid hAsum (Z i) i
    obtain ⟨U, hU⟩ := (hcomm_blk Zh).mp hZh_comm
    exact ⟨U, by rw [hU]⟩
  · rintro ⟨U, rfl⟩
    set Xh := T * (Matrix.blockDiagonal' U).submatrix e.symm e.symm * T⁻¹
    have hXh_comm : A₂ * Xh = Xh * A₂ := (hcomm_blk Xh).mpr ⟨U, rfl⟩
    exact ⟨fun _ ↦ Xh, by rw [← (hth.2.2.1 Xh).2.mp ((hth.2.2.1 Xh).1.mp hXh_comm)]⟩

/-- End-to-end spectral diagonalization and general solution of `A₂ * X₄ - X₄ * A₂ = Y₄` for an
invertible complex matrix satisfying `A₂ ^ n = t • A₂ ^ 2` (`2 < n`, `t ≠ 0`). -/
theorem th4_1_of_isUnit_pow_eq_smul_sq {m : Type*} [Fintype m] [DecidableEq m]
    {A₂ : Matrix m m ℂ} (Y₄ : Matrix m m ℂ) {n : ℕ} {t : ℂ} (hA₂ : IsUnit A₂)
    (hn : 2 < n) (ht : t ≠ 0) (hpow : A₂ ^ n = t • A₂ ^ 2) :
    ∃ (s : ℕ) (r : Fin s → ℕ) (e : (Σ i : Fin s, Fin (r i)) ≃ m)
      (lam : Fin s → ℂ) (T : Matrix m m ℂ),
      let P : Fin s → Matrix m m ℂ := blockSpectralProj e T
      IsUnit T ∧
      Function.Injective lam ∧
      (∀ i, (lam i) ^ (n - 2) = t) ∧
      (∀ i, 0 < r i) ∧
      ∑ i, r i = Fintype.card m ∧
      (∀ i j, P i * P j = if i = j then P i else 0) ∧
      (∑ i, P i = 1) ∧
      (A₂ = ∑ i, lam i • P i) ∧
      ((∃ X₄ : Matrix m m ℂ, A₂ * X₄ - X₄ * A₂ = Y₄) ↔ ∀ k, P k * Y₄ * P k = 0) ∧
      (∀ X : Matrix m m ℂ, A₂ * X = X * A₂ ↔
        ∃ U : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) ℂ,
          X = T * (Matrix.blockDiagonal' U).submatrix e.symm e.symm * T⁻¹) ∧
      ((∀ k, P k * Y₄ * P k = 0) → ∀ X₄ : Matrix m m ℂ,
        A₂ * X₄ - X₄ * A₂ = Y₄ ↔
          ∃ U : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) ℂ,
            X₄ = (∑ i, ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹ • (P i * Y₄ * P j)) +
              T * (Matrix.blockDiagonal' U).submatrix e.symm e.symm * T⁻¹) := by
  obtain ⟨s, r, e, lam, T, hT, hlam, hroots, hr_pos, hsum, hdiag⟩ :=
    exists_spectral_diag_of_isUnit_pow_eq_smul_sq hA₂ hn ht hpow
  have hbd := th4_1_blockDiag e T A₂ Y₄ lam hT hlam (conj_of_submatrix_eq e hT hdiag)
  exact ⟨s, r, e, lam, T, hT, hlam, hroots, hr_pos, hsum,
    hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2.1, hbd.2.2.2.2.2⟩

end BlockDiagonalForm

end Theorem4_1

section AuxiliaryIdentities

/-- Left conjugation identity: for any matrices `A₂, X₄, Y₄` over a ring satisfying
`A₂ * X₄ - X₄ * A₂ = Y₄`,
`A₂ ^ 2 * (X₄ * A₂ * X₄) * A₂ = A₂ * Y₄ * A₂ * X₄ * A₂ + (A₂ * X₄ * A₂) ^ 2`. -/
theorem lemma_AAXAXA {m R : Type*} [Fintype m] [DecidableEq m] [Ring R]
    {A₂ X₄ Y₄ : Matrix m m R} (hY₄ : A₂ * X₄ - X₄ * A₂ = Y₄) :
    A₂ ^ 2 * (X₄ * A₂ * X₄) * A₂ = A₂ * Y₄ * A₂ * X₄ * A₂ + (A₂ * X₄ * A₂) ^ 2 := by
  rw [← hY₄]
  simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Right conjugation identity: for any matrices `A₂, X₄, Y₄` over a ring satisfying
`A₂ * X₄ - X₄ * A₂ = Y₄`,
`A₂ * (X₄ * A₂ * X₄) * A₂ ^ 2 = (A₂ * X₄ * A₂) ^ 2 - A₂ * X₄ * A₂ * Y₄ * A₂`. -/
theorem lemma_AXAXAA {m R : Type*} [Fintype m] [DecidableEq m] [Ring R]
    {A₂ X₄ Y₄ : Matrix m m R} (hY₄ : A₂ * X₄ - X₄ * A₂ = Y₄) :
    A₂ * (X₄ * A₂ * X₄) * A₂ ^ 2 = (A₂ * X₄ * A₂) ^ 2 - A₂ * X₄ * A₂ * Y₄ * A₂ := by
  rw [← hY₄]
  simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

end AuxiliaryIdentities

section SylvesterNecessaryCondition

/-- Every solution `X₄` to the inhomogeneous Yang–Baxter-like equation
`A₂ * X₄ * A₂ - X₄ * A₂ * X₄ = B₄` with commutator `A₂ * X₄ - X₄ * A₂ = Y₄` satisfies the
Sylvester equation `Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * Y₄ * A₂ + B₄ * A₂ - A₂ * B₄`. -/
theorem sylCondtX4 {m R : Type*} [Fintype m] [Ring R]
    {A₂ B₄ X₄ Y₄ : Matrix m m R}
    (hsol : X₄ ∈ inhomYbmeSolSet A₂ B₄) (hY₄ : A₂ * X₄ - X₄ * A₂ = Y₄) :
    Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * Y₄ * A₂ + B₄ * A₂ - A₂ * B₄ := by
  have hXAX : X₄ * A₂ * X₄ = A₂ * X₄ * A₂ - B₄ := by
    rw [mem_inhomYbmeSolSet_iff] at hsol
    rw [← hsol]
    abel
  have hcomm : Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * (X₄ * A₂ * X₄) - (X₄ * A₂ * X₄) * A₂ := by
    rw [← hY₄]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hcomm, hXAX, ← hY₄]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Contrapositive inconsistency criterion: if the associated Sylvester equation
`Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * Y₄ * A₂ + B₄ * A₂ - A₂ * B₄` has no solution, then the
inhomogeneous Yang–Baxter-like commutator system is inconsistent. -/
theorem not_exists_inhom_of_not_exists_syl {m R : Type*} [Fintype m] [Ring R]
    {A₂ B₄ Y₄ : Matrix m m R}
    (hno : ¬ ∃ X₄ : Matrix m m R,
      Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * Y₄ * A₂ + B₄ * A₂ - A₂ * B₄) :
    ¬ ∃ X₄ : Matrix m m R, X₄ ∈ inhomYbmeSolSet A₂ B₄ ∧ A₂ * X₄ - X₄ * A₂ = Y₄ :=
  fun ⟨X₄, h1, h2⟩ ↦ hno ⟨X₄, sylCondtX4 h1 h2⟩

/-- Homogeneous specialization: every `X₄ ∈ commutatorSolSet A₂ Y₄` satisfies the Sylvester
equation `Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * Y₄ * A₂`. -/
theorem invHomYBME {m R : Type*} [Fintype m] [Ring R]
    {A₂ Y₄ X₄ : Matrix m m R} (hsol : X₄ ∈ commutatorSolSet A₂ Y₄) :
    Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * Y₄ * A₂ := by
  obtain ⟨hybme, hcomm⟩ := mem_commutatorSolSet_iff.mp hsol
  have hinhom : X₄ ∈ inhomYbmeSolSet A₂ 0 := by
    rw [mem_inhomYbmeSolSet_iff, hybme, sub_self]
  simpa using sylCondtX4 hinhom hcomm

/-- Contrapositive homogeneous inconsistency criterion: if
`Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * Y₄ * A₂` is unsolvable, then `commutatorSolSet A₂ Y₄` is
empty. -/
theorem not_exists_commutatorSol_of_not_exists_syl {m R : Type*} [Fintype m] [Ring R]
    {A₂ Y₄ : Matrix m m R}
    (hno : ¬ ∃ X₄ : Matrix m m R, Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * Y₄ * A₂) :
    ¬ ∃ X₄ : Matrix m m R, X₄ ∈ commutatorSolSet A₂ Y₄ :=
  fun ⟨X₄, h⟩ ↦ hno ⟨X₄, invHomYBME h⟩

/-- Two matrix products `A * B` and `B * A` over any field have identical spectra. -/
theorem spectrum_mul_comm {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (A B : Matrix m m K) : spectrum K (A * B) = spectrum K (B * A) := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_mul_comm]

/-- If `spectrum ℂ (A₂ * Y₄)` contains no pair of opposite points `μ, -μ`, then `A₂ * Y₄`, `A₂`,
and `Y₄` are automatically invertible. -/
theorem isUnit_of_forall_neg_notMem_spectrum {m : Type*} [Fintype m] [DecidableEq m]
    {A₂ Y₄ : Matrix m m ℂ}
    (hspec : ∀ μ ∈ spectrum ℂ (A₂ * Y₄), -μ ∉ spectrum ℂ (A₂ * Y₄)) :
    IsUnit (A₂ * Y₄) ∧ IsUnit A₂ ∧ IsUnit Y₄ := by
  have hAY : IsUnit (A₂ * Y₄) := by
    by_contra hnot
    have h0 : (0 : ℂ) ∈ spectrum ℂ (A₂ * Y₄) := (spectrum.zero_mem_iff ℂ).mpr hnot
    exact hspec 0 h0 (by simpa using h0)
  have hdet : IsUnit (A₂.det * Y₄.det) := by
    rw [← Matrix.det_mul]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hAY
  exact ⟨hAY, (Matrix.isUnit_iff_isUnit_det A₂).mpr (isUnit_of_mul_isUnit_left hdet),
    (Matrix.isUnit_iff_isUnit_det Y₄).mpr (isUnit_of_mul_isUnit_right hdet)⟩

/-- If `spectrum ℂ (A₂ * Y₄)` contains no pair of opposite points `μ, -μ`, then the characteristic
polynomials `(Y₄ * A₂).charpoly` and `(-A₂ * Y₄).charpoly` are coprime. -/
theorem isCoprime_charpoly_mul_neg_mul_of_spectrum {m : Type*} [Fintype m] [DecidableEq m]
    {A₂ Y₄ : Matrix m m ℂ}
    (hspec : ∀ μ ∈ spectrum ℂ (A₂ * Y₄), -μ ∉ spectrum ℂ (A₂ * Y₄)) :
    IsCoprime (Y₄ * A₂).charpoly (-A₂ * Y₄).charpoly := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
  intro μ
  by_contra hboth
  rw [not_or, not_ne_iff, not_ne_iff] at hboth
  have h1 : μ ∈ spectrum ℂ (Y₄ * A₂) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (by simpa using hboth.1)
  have h2 : μ ∈ spectrum ℂ (-A₂ * Y₄) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (by simpa using hboth.2)
  rw [spectrum_mul_comm Y₄ A₂] at h1
  rw [Matrix.neg_mul, ← spectrum.neg_eq] at h2
  exact hspec (-μ) h2 (by simpa using h1)

/-- If `spectrum ℂ (A₂ * Y₄)` contains no pair of opposite points, then the Sylvester equation
`Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * Y₄ * A₂ + B₄ * A₂ - A₂ * B₄` has a unique solution `X₄`,
and the inhomogeneous Yang–Baxter-like commutator system is either inconsistent or has only the
unique solution `X₄`. -/
theorem unique_syl_and_atMostOne_ybme {m : Type*} [Fintype m] [DecidableEq m]
    {A₂ B₄ Y₄ : Matrix m m ℂ}
    (hspec : ∀ μ ∈ spectrum ℂ (A₂ * Y₄), -μ ∉ spectrum ℂ (A₂ * Y₄)) :
    spectrum ℂ (Y₄ * A₂) = spectrum ℂ (A₂ * Y₄) ∧
    IsCoprime (Y₄ * A₂).charpoly (-A₂ * Y₄).charpoly ∧
    ∃ X₄ : Matrix m m ℂ,
      (Y₄ * A₂ * X₄ + X₄ * A₂ * Y₄ = A₂ * Y₄ * A₂ + B₄ * A₂ - A₂ * B₄) ∧
      (∀ X' : Matrix m m ℂ,
        Y₄ * A₂ * X' + X' * A₂ * Y₄ = A₂ * Y₄ * A₂ + B₄ * A₂ - A₂ * B₄ → X' = X₄) ∧
      (∀ X' : Matrix m m ℂ,
        X' ∈ inhomYbmeSolSet A₂ B₄ → A₂ * X' - X' * A₂ = Y₄ → X' = X₄) := by
  have hspec_eq : spectrum ℂ (Y₄ * A₂) = spectrum ℂ (A₂ * Y₄) := spectrum_mul_comm Y₄ A₂
  have hcop : IsCoprime (Y₄ * A₂).charpoly (-A₂ * Y₄).charpoly :=
    isCoprime_charpoly_mul_neg_mul_of_spectrum hspec
  obtain ⟨X₄, hX₄, huniq⟩ := Matrix.existsUnique_sylvester_of_isCoprime_charpoly
    (Y₄ * A₂) (-A₂ * Y₄) hcop (A₂ * Y₄ * A₂ + B₄ * A₂ - A₂ * B₄)
  have hrewrite : ∀ X : Matrix m m ℂ,
      (Y₄ * A₂) * X - X * (-A₂ * Y₄) = Y₄ * A₂ * X + X * A₂ * Y₄ := by
    intro X
    rw [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hrewrite X₄] at hX₄
  refine ⟨hspec_eq, hcop, X₄, hX₄, fun X' hX' ↦ ?_, fun X' hsol hcomm ↦ ?_⟩
  · exact huniq X' (by dsimp only; rw [hrewrite X']; exact hX')
  · exact huniq X' (by dsimp only; rw [hrewrite X']; exact sylCondtX4 hsol hcomm)

end SylvesterNecessaryCondition

end Papers.arxiv_2607_09720
